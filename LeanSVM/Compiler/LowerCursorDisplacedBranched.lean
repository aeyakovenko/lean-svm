import LeanSVM.Compiler.LowerCursorClockTs

/-!
Kernel-verified simulation for real `LeanSVM.getClockSlot` displaced 40-byte clock-buffer
regions (`rawStackAlloc 40` -> `cases` -> `sol_get_clock_sysvar` -> `ctor 0` -> `cases` ->
optional `const 0` -> `UInt64.decEq rc 0` -> `cases` (tag 1) -> `rawLoadU64` -> `ret` or `cases`).
Because `sysGetClock` on a valid aligned buffer deterministically returns `0`, both source
and IR deterministically take the ok branch and produce the exact host `Clock.slot` while
preserving all memory outside `priv x`.
-/

namespace LeanSVM.Compiler.LowerCursorDisplacedBranched

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.LowerHelpers LeanSVM.Compiler.LowerHelpers.Support
open LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerScratchObs LeanSVM.Compiler.LowerRegFacts
open LeanSVM.Compiler.LowerStackAlloc LeanSVM.Compiler.LowerStackAlloc.Cursor
open LeanSVM.Compiler.LowerDisplacedLayout LeanSVM.Compiler.LowerClockRelocate
open LeanSVM.Compiler.LowerClockNoEscape LeanSVM.Compiler.LowerClockRegionSim
open LeanSVM.Compiler.LowerCursorScratch LeanSVM.Compiler.LowerCursorScratchCompose
open LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerCursorDisplaced
open LeanSVM.Compiler.LowerCursorClockTs
open LeanSVM.Verify

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-- Check that `zeroAtom` deterministically evaluates to `0` at the `UInt64.decEq` step. -/
def zeroAtomSafe (fs : List RegFact) (vm : VarMap) (shape : BranchedClockShape)
    (rZero : VReg) : Bool :=
  match shape.zeroVar?, shape.zeroAtom with
  | some zv, .var v => v == zv
  | _, .lit (.uint64 0) => true
  | none, .var v =>
    v != shape.allocRes && v != shape.ptrVar && v != shape.s1Var &&
    v != shape.rcVar && v != shape.rcPair && v != shape.rcValVar && v != shape.s2Var &&
    decide (ValueRel vm (.var v) (.reg rZero)) && decide (RegFact.eqImm rZero 0 ∈ fs)
  | _, _ => false

/-- Check that `loadStateAtom` deterministically evaluates to `.erased` at `rawLoadU64`. -/
def branchedLoadStateSafe (vm : VarMap) (shape : BranchedClockShape) : Bool :=
  match shape.loadStateAtom with
  | .erased => true
  | .var v =>
    if v == shape.s2Var then
      (match shape.zeroVar? with | none => true | some zv => v != zv) &&
      v != shape.cmpVar
    else
      v != shape.allocRes && v != shape.ptrVar && v != shape.s1Var &&
      v != shape.rcVar && v != shape.rcPair && v != shape.rcValVar &&
      (match shape.zeroVar? with | none => true | some zv => v != zv) &&
      v != shape.cmpVar && allocErased vm (.var v)
  | .lit _ => false

private def optAvoids (r? : Option VReg) (rep : VarRep) : Bool :=
  match r? with
  | none => true
  | some r => avoids r rep

private def optJp (ctx : LowerCtx) (r? : Option VReg) (jm : List (MonoVar × Nat)) : Bool :=
  match r? with
  | none => true
  | some r => decide (jpProtected ctx r jm)

private def optNe (r? : Option VReg) (x : VReg) : Bool :=
  match r? with
  | none => true
  | some r => x != r

/-- A tail load returns the complete success value. A continuation may also
    retain the checked comparison, zero constant and unaffected input registers. -/
private def checkClockPost (n s : LowerNode) (shape : BranchedClockShape)
    (ir : BranchedClockIR) : ClockUse → Bool
  | .direct => decide (s.varMap = [(shape.loadRes, .ctorTag 0 [.reg ir.rSlot, .erased])])
  | .bind slotVar s3Var _ _ =>
      (s3Var != slotVar) &&
      varMapAvoids shape.allocRes s.varMap &&
      varMapAvoids shape.ptrVar s.varMap &&
      varMapAvoids shape.s1Var s.varMap &&
      varMapAvoids shape.rcVar s.varMap &&
      varMapAvoids shape.rcPair s.varMap &&
      varMapAvoids shape.rcValVar s.varMap &&
      varMapAvoids shape.s2Var s.varMap &&
      (match shape.zeroVar? with
        | none => true
        | some zv => zv != shape.cmpVar && zv != shape.loadRes &&
            zv != slotVar && zv != s3Var) &&
      varMapAvoids shape.loadRes s.varMap &&
      VarMap.allMem n.varMap s.varMap (fun p kept =>
        if let some rep := tsRep? shape.use.ts? ir.ts? p.1 then decide (p.2 = rep)
        else if p.1 = slotVar then decide (p.2 = .reg ir.rSlot)
        else if p.1 = s3Var then decide (p.2 = .erased)
        else if shape.zeroVar? = some p.1 then
          decide (p.2 = .constScalar 0) ||
            (match ir.rZeroImm? with
             | some rZ => decide (p.2 = .reg rZ) && (rZ != ir.rCmp) && (rZ != ir.rSlot)
             | none => false)
        else if p.1 = shape.cmpVar then
          decide (p.2 = .constScalar 1) && (shape.cmpVar != shape.loadRes)
        else kept &&
          avoids ir.rPtr p.2 && avoids ir.rRc p.2 && optAvoids ir.rZeroImm? p.2 &&
          avoids ir.rCmp p.2 && avoids ir.rSlot p.2 && tsAvoids ir.ts? p.2)

/-- Check register preservation, displaced layout geometry, ABI separation, `rc == 0` branch
    determinism, and clock pointer non-escape for a branched `getClockSlot` node using
    precomputed register facts `fs` at `n.irLoc`. Allows an inline `zeroVar` to survive
    as `.constScalar 0` when CSE reuses it after `getClockSlot`. -/
def checkBranchedClockWithFacts (fs : List RegFact) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .mem && n.callDepth?.isSome &&
  match n.succs, branchedClockSite? ctx n with
  | [j], some (shape, ir) =>
    match ctx.cert.nodes[j]? with
    | none => false
    | some s =>
      let site : Site := ⟨40, ir.off, ir.rPtr, [], []⟩
      let stepsInBlk := if ir.rZeroImm?.isSome then 4 else 3
      let zeroIrOk :=
        match ir.rZeroImm? with
        | some _ => true
        | none => decide (RegFact.eqImm ir.rZero 0 ∈ fs) &&
            ir.rZero != ir.rPtr && ir.rZero != ir.rRc
      checkStackAllocProg ctx.target ir.func site (.stackAddr ir.rPtr ir.off) &&
      branchedClockFrame ctx.target ir &&
      (allocSize? fs n.varMap shape.sizeAtom == some 40) &&
      allocErased n.varMap shape.stateAtom &&
      zeroAtomSafe fs n.varMap shape ir.rZero &&
      zeroIrOk &&
      branchedLoadStateSafe n.varMap shape &&
      (ir.rRc != ir.rPtr) &&
      optNe ir.rZeroImm? ir.rPtr &&
      optNe ir.rZeroImm? ir.rRc &&
      (ir.rCmp != ir.rPtr) &&
      (shape.s1Var != shape.ptrVar) &&
      (shape.rcVar != shape.ptrVar) &&
      (shape.rcPair != shape.ptrVar) &&
      (shape.rcValVar != shape.ptrVar) &&
      (shape.s2Var != shape.ptrVar) &&
      (shape.s2Var != shape.rcValVar) &&
      (match shape.zeroVar? with | none => true | some zv => zv != shape.ptrVar && zv != shape.rcValVar) &&
      (shape.cmpVar != shape.ptrVar) &&
      decide (findDecl ctx.source `LeanSVM.rawStackAlloc = none) &&
      decide (findDecl ctx.source `LeanSVM.rawLoadU64 = none) &&
      decide (findDecl ctx.source `UInt64.decEq = none) &&
      decide (s.srcCode = shape.body) &&
      decide (s.irLoc = ⟨n.irLoc.helperLabel?, ir.okBid, shape.use.okStmts⟩) &&
      decide (Flow n s) &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
      pendingNotAt ctx n.kont.site n.irLoc &&
      pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 } &&
      pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 2 } &&
      pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 3 } &&
      (if stepsInBlk == 4 then
        pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 4 }
      else true) &&
      pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, ir.okBid, 0⟩ &&
      (match modeOf ctx n.irLoc.helperLabel? with
        | none => true
        | some sg =>
          sg.out != ir.rPtr && sg.out != ir.rRc && optNe ir.rZeroImm? sg.out &&
          sg.out != ir.rCmp && sg.out != ir.rSlot) &&
      decide (jpProtected ctx ir.rPtr s.jpMap) &&
      decide (jpProtected ctx ir.rRc s.jpMap) &&
      optJp ctx ir.rZeroImm? s.jpMap &&
      decide (jpProtected ctx ir.rCmp s.jpMap) &&
      decide (jpProtected ctx ir.rSlot s.jpMap) &&
      checkClockTs ctx n s shape ir &&
      checkClockPost n s shape ir shape.use
  | _, _ => false

/-- Check a branched `getClockSlot` node against a hoisted `RegFactsCert`. -/
def checkBranchedClockCert (rf : RegFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .mem && checkBranchedClockWithFacts (atLoc ctx.target rf n.irLoc) ctx n

/-- Check a branched `getClockSlot` node against `computeRegFacts ctx.target`. -/
def checkBranchedClock (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkBranchedClockCert (computeRegFacts ctx.target) ctx n

private theorem matchClockCmp_spec {ptrVar rcValVar : MonoVar} {rest : MonoCode}
    {zv? : Option MonoVar} {cmpV : MonoVar} {zA : MonoAtom} {sw : Bool}
    {lR : MonoVar} {lS : MonoAtom} {use : ClockUse}
    (hcmp : matchClockCmp ptrVar rcValVar rest = some (zv?, cmpV, zA, sw, lR, lS, use)) :
    ∃ altsCmp dfltCmp okArm cmpBody,
      (match zv? with
        | some zv => rest = .letBind zv (.atom (.lit (.uint64 0))) cmpBody
        | none => rest = cmpBody) ∧
      cmpBody = .letBind cmpV (.app `UInt64.decEq
        (if sw then [zA, .var rcValVar] else [.var rcValVar, zA]))
        (.cases cmpV altsCmp dfltCmp) ∧
      altsCmp.find? (fun a => a.1 == 1) = some (1, [], okArm) ∧
      ClockArm ptrVar lR lS use okArm := by
  unfold matchClockCmp at hcmp
  split at hcmp
  · rename_i zv cmpV2 cmpFn a1 a2 cmpV3 altsCmp dfltCmp
    split at hcmp
    next hcf =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcf
      obtain ⟨rfl, rfl⟩ := hcf
      cases hfind3 : altsCmp.find? (fun a => a.1 == 1) with
      | none => simp [hfind3] at hcmp
      | some alt3 =>
        rw [hfind3] at hcmp
        have htag3 : alt3.1 = 1 := by simpa using List.find?_some hfind3
        rcases alt3 with ⟨t3, ps3, okArm⟩
        dsimp only at htag3
        subst t3
        cases ps3 with
        | cons _ _ => simp at hcmp
        | nil =>
          dsimp only at hcmp
          cases hok : matchClockOkArm ptrVar okArm with
          | none => simp [hok] at hcmp
          | some okTup =>
            rw [hok] at hcmp
            rcases okTup with ⟨lR2, lS2, use2⟩
            dsimp only at hcmp
            have hokEq := matchClockOkArm_spec hok
            split at hcmp
            next ha1 =>
              have ha1' : a1 = .var rcValVar := monoAtom_beq_var ha1
              cases hcmp
              exact ⟨altsCmp, dfltCmp, okArm,
                .letBind cmpV (.app `UInt64.decEq [.var rcValVar, zA]) (.cases cmpV altsCmp dfltCmp),
                by simp [ha1'], rfl, hfind3, hokEq⟩
            next =>
              split at hcmp
              next ha2 =>
                have ha2' : a2 = .var rcValVar := monoAtom_beq_var ha2
                cases hcmp
                exact ⟨altsCmp, dfltCmp, okArm,
                  .letBind cmpV (.app `UInt64.decEq [zA, .var rcValVar]) (.cases cmpV altsCmp dfltCmp),
                  by simp [ha2'], rfl, hfind3, hokEq⟩
              next => simp at hcmp
    next => simp at hcmp
  · rename_i cmpV2 cmpFn a1 a2 cmpV3 altsCmp dfltCmp
    split at hcmp
    next hcf =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcf
      obtain ⟨rfl, rfl⟩ := hcf
      cases hfind3 : altsCmp.find? (fun a => a.1 == 1) with
      | none => simp [hfind3] at hcmp
      | some alt3 =>
        rw [hfind3] at hcmp
        have htag3 : alt3.1 = 1 := by simpa using List.find?_some hfind3
        rcases alt3 with ⟨t3, ps3, okArm⟩
        dsimp only at htag3
        subst t3
        cases ps3 with
        | cons _ _ => simp at hcmp
        | nil =>
          dsimp only at hcmp
          cases hok : matchClockOkArm ptrVar okArm with
          | none => simp [hok] at hcmp
          | some okTup =>
            rw [hok] at hcmp
            rcases okTup with ⟨lR2, lS2, use2⟩
            dsimp only at hcmp
            have hokEq := matchClockOkArm_spec hok
            split at hcmp
            next ha1 =>
              have ha1' : a1 = .var rcValVar := monoAtom_beq_var ha1
              cases hcmp
              exact ⟨altsCmp, dfltCmp, okArm,
                .letBind cmpV (.app `UInt64.decEq [.var rcValVar, zA]) (.cases cmpV altsCmp dfltCmp),
                by simp [ha1'], rfl, hfind3, hokEq⟩
            next =>
              split at hcmp
              next ha2 =>
                have ha2' : a2 = .var rcValVar := monoAtom_beq_var ha2
                cases hcmp
                exact ⟨altsCmp, dfltCmp, okArm,
                  .letBind cmpV (.app `UInt64.decEq [zA, .var rcValVar]) (.cases cmpV altsCmp dfltCmp),
                  by simp [ha2'], rfl, hfind3, hokEq⟩
              next => simp at hcmp
    next => simp at hcmp
  · simp at hcmp

private theorem matchBranchedClockCode_spec {code : MonoCode} {shape : BranchedClockShape}
    (h : matchBranchedClockCode code = some shape) :
    ∃ altsAlloc dfltAlloc altsRc dfltRc altsCmp dfltCmp okArm cmpBody rcBody,
      code = .letBind shape.allocRes (.app `LeanSVM.rawStackAlloc [shape.sizeAtom, shape.stateAtom])
        (.cases shape.allocRes altsAlloc dfltAlloc) ∧
      altsAlloc.find? (fun a => a.1 == 0) = some (0, [shape.ptrVar, shape.s1Var],
        .letBind shape.rcVar (.externCall "sol_get_clock_sysvar" [.var shape.ptrVar])
          (.letBind shape.rcPair (.ctor 0 [.var shape.rcVar, .erased])
            (.cases shape.rcPair altsRc dfltRc))) ∧
      altsRc.find? (fun a => a.1 == 0) = some (0, [shape.rcValVar, shape.s2Var], rcBody) ∧
      (match shape.zeroVar? with
        | some zv => rcBody = .letBind zv (.atom (.lit (.uint64 0))) cmpBody
        | none => rcBody = cmpBody) ∧
      cmpBody = .letBind shape.cmpVar
        (.app `UInt64.decEq (if shape.cmpSwap then [shape.zeroAtom, .var shape.rcValVar]
          else [.var shape.rcValVar, shape.zeroAtom]))
        (.cases shape.cmpVar altsCmp dfltCmp) ∧
      altsCmp.find? (fun a => a.1 == 1) = some (1, [], okArm) ∧
      ClockArm shape.ptrVar shape.loadRes shape.loadStateAtom shape.use okArm := by
  unfold matchBranchedClockCode at h
  cases code with
  | letBind allocRes rhs k1 =>
    cases rhs with
    | app fn args =>
      cases args with
      | nil => simp at h
      | cons sizeAtom rest1 =>
        cases rest1 with
        | nil => simp at h
        | cons stateAtom rest2 =>
          cases rest2 with
          | cons _ _ => simp at h
          | nil =>
            cases k1 with
            | cases allocRes' altsAlloc dfltAlloc =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              split at h
              next hfn =>
                obtain ⟨rfl, rfl⟩ := hfn
                cases hfind1 : altsAlloc.find? (fun a => a.1 == 0) with
                | none => simp [hfind1] at h
                | some alt1 =>
                  rw [hfind1] at h
                  have htag1 : alt1.1 = 0 := by
                    simpa using List.find?_some hfind1
                  rcases alt1 with ⟨t1, ps1, b1⟩
                  dsimp only at htag1
                  subst t1
                  cases ps1 with
                  | nil => simp at h
                  | cons ptrVar ps1b =>
                    cases ps1b with
                    | nil => simp at h
                    | cons s1Var ps1c =>
                      cases ps1c with
                      | cons _ _ => simp at h
                      | nil =>
                        cases b1 with
                        | letBind rcVar rhsRc b2 =>
                          cases rhsRc with
                          | externCall sym argsRc =>
                            cases argsRc with
                            | nil => simp at h
                            | cons aRc argsRc2 =>
                              cases aRc with
                              | var ptrVar1 =>
                                cases argsRc2 with
                                | cons _ _ => simp at h
                                | nil =>
                                  cases b2 with
                                  | letBind rcPair rhsPair b3 =>
                                    cases rhsPair with
                                    | ctor tagP argsP =>
                                      cases tagP with
                                      | succ _ => simp at h
                                      | zero =>
                                        cases argsP with
                                        | nil => simp at h
                                        | cons aP1 argsP2 =>
                                          cases aP1 with
                                          | var rcVar' =>
                                            cases argsP2 with
                                            | nil => simp at h
                                            | cons aP2 argsP3 =>
                                              cases aP2 with
                                              | erased =>
                                                cases argsP3 with
                                                | cons _ _ => simp at h
                                                | nil =>
                                                  cases b3 with
                                                  | cases rcPair' altsRc dfltRc =>
                                                    by_cases hsym :
                                                        (((sym = "sol_get_clock_sysvar" ∧ ptrVar1 = ptrVar) ∧
                                                          rcVar' = rcVar) ∧ rcPair' = rcPair)
                                                    · simp only [hsym] at h
                                                      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hsym
                                                      cases hfind2 : altsRc.find? (fun a => a.1 == 0) with
                                                      | none => simp [hfind2] at h
                                                      | some alt2 =>
                                                        rw [hfind2] at h
                                                        have htag2 : alt2.1 = 0 := by
                                                          simpa using List.find?_some hfind2
                                                        rcases alt2 with ⟨t2, ps2, rest⟩
                                                        dsimp only at htag2
                                                        subst t2
                                                        cases ps2 with
                                                        | nil => simp at h
                                                        | cons rcValVar ps2b =>
                                                          cases ps2b with
                                                          | nil => simp at h
                                                          | cons s2Var ps2c =>
                                                            cases ps2c with
                                                            | cons _ _ => simp at h
                                                            | nil =>
                                                              dsimp only at h
                                                              cases hcmp : matchClockCmp ptrVar1 rcValVar rest with
                                                              | none => simp [hcmp] at h
                                                              | some tup =>
                                                                rw [hcmp] at h
                                                                rcases tup with
                                                                  ⟨zv?, cmpV, zA, sw, lR, lS, use⟩
                                                                cases h
                                                                obtain ⟨altsCmp, dfltCmp,
                                                                  okArm, cmpBody, hrestEq, hcmpEq, hfind3,
                                                                  hokEq⟩ := matchClockCmp_spec hcmp
                                                                exact ⟨altsAlloc, dfltAlloc, altsRc, dfltRc,
                                                                  altsCmp, dfltCmp, okArm,
                                                                  cmpBody, rest, rfl, hfind1, hfind2,
                                                                  hrestEq, hcmpEq, hfind3, hokEq⟩
                                                    · simp [hsym] at h
                                                  | _ => simp at h
                                              | _ => simp at h
                                          | _ => simp at h
                                    | _ => simp at h
                                  | _ => simp at h
                              | _ => simp at h
                          | _ => simp at h
                        | _ => simp at h
              next => simp at h
            | _ => simp at h
    | _ => simp at h
  | _ => simp at h

private theorem branchedClockTerm_spec {f : Func} {b : Block} {sh shape : BranchedClockShape}
    {ir : BranchedClockIR} {rPtr rRc rZero rCmp : VReg} {off : Int16} {rZeroImm? : Option VReg}
    (h : (match b.term with
      | .brCmpImm .eq rCmp2 0 errBid errArgs okBid okArgs =>
        if rCmp2 == rCmp && errArgs.isEmpty && okArgs.isEmpty then
          (findBlock? f.blocks.toList okBid).bind fun okBlk =>
            if okBlk.params.isEmpty then
              match okBlk.stmts.toList with
              | .load .b8 rSlot rPtr2 0 :: rest =>
                if rPtr2 == rPtr then
                  (clockTsRegs? sh.use rPtr rest).map fun t? =>
                    (sh, BranchedClockIR.mk f rPtr off rRc rZeroImm? rZero rCmp errBid okBid rSlot t?)
                else none
              | _ => none
            else none
        else none
      | _ => none) = some (shape, ir)) :
    sh = shape ∧ ir.func = f ∧ ir.rPtr = rPtr ∧ ir.off = off ∧ ir.rRc = rRc ∧
    ir.rZeroImm? = rZeroImm? ∧ ir.rZero = rZero ∧ ir.rCmp = rCmp ∧
    b.term = .brCmpImm .eq ir.rCmp 0 ir.errBid #[] ir.okBid #[] ∧
    ∃ okBlk okRest,
      findBlock? f.blocks.toList ir.okBid = some okBlk ∧
      okBlk.params = #[] ∧
      okBlk.stmts.toList = .load .b8 ir.rSlot ir.rPtr 0 :: okRest ∧
      clockTsRegs? sh.use ir.rPtr okRest = some ir.ts? := by
  split at h
  next rCmp2 errBid errArgs okBid okArgs hterm =>
    split at h
    next hbr =>
      simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hbr
      obtain ⟨⟨rfl, herr⟩, hok⟩ := hbr
      cases hokb : findBlock? f.blocks.toList okBid with
      | none => simp [hokb] at h
      | some okBlk =>
        rw [hokb] at h
        dsimp only [Option.bind] at h
        split at h
        next hpar =>
          have hpar' : okBlk.params = #[] := Array.isEmpty_iff.mp hpar
          cases hokst : okBlk.stmts.toList with
          | nil => simp [hokst] at h
          | cons ls lrest =>
            rw [hokst] at h
            split at h
            next rSlot rPtr2 tail hls =>
              split at h
              next hrp =>
                have hrp' : rPtr2 = rPtr := by simpa using hrp
                subst hrp'
                obtain ⟨t?, ht, h⟩ := Option.map_eq_some_iff.mp h
                cases h
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  by
                    rw [hterm, herr, hok]
                    rfl, okBlk, tail, hokb, hpar', hokst.trans hls, ht⟩
              next => simp at h
            next => simp at h
        next => simp at h
    next => simp at h
  next => simp at h

private theorem branchedClockSite?_spec {ctx : LowerCtx} {n : LowerNode}
    {shape : BranchedClockShape} {ir : BranchedClockIR}
    (h : branchedClockSite? ctx n = some (shape, ir)) :
    matchBranchedClockCode n.srcCode = some shape ∧
    n.irLoc.func? ctx.target = some ir.func ∧
    ∃ b okBlk okRest,
      findBlock? ir.func.blocks.toList n.irLoc.blockId = some b ∧
      (match ir.rZeroImm? with
        | some rZ =>
          rZ = ir.rZero ∧
          (b.stmts.toList.drop n.irLoc.stmtIdx =
            [.stackAddr ir.rPtr ir.off, .syscall (some ir.rRc) "sol_get_clock_sysvar" #[ir.rPtr],
             .constImm ir.rZero 0, .cmp .eq ir.rCmp ir.rRc ir.rZero] ∨
           b.stmts.toList.drop n.irLoc.stmtIdx =
            [.stackAddr ir.rPtr ir.off, .syscall (some ir.rRc) "sol_get_clock_sysvar" #[ir.rPtr],
             .constImm ir.rZero 0, .cmp .eq ir.rCmp ir.rZero ir.rRc])
        | none =>
          (b.stmts.toList.drop n.irLoc.stmtIdx =
            [.stackAddr ir.rPtr ir.off, .syscall (some ir.rRc) "sol_get_clock_sysvar" #[ir.rPtr],
             .cmp .eq ir.rCmp ir.rRc ir.rZero] ∨
           b.stmts.toList.drop n.irLoc.stmtIdx =
            [.stackAddr ir.rPtr ir.off, .syscall (some ir.rRc) "sol_get_clock_sysvar" #[ir.rPtr],
             .cmp .eq ir.rCmp ir.rZero ir.rRc])) ∧
      b.term = .brCmpImm .eq ir.rCmp 0 ir.errBid #[] ir.okBid #[] ∧
      findBlock? ir.func.blocks.toList ir.okBid = some okBlk ∧
      okBlk.params = #[] ∧
      okBlk.stmts.toList = .load .b8 ir.rSlot ir.rPtr 0 :: okRest ∧
      clockTsRegs? shape.use ir.rPtr okRest = some ir.ts? := by
  unfold branchedClockSite? at h
  simp only [Bind.bind, Option.bind] at h
  cases hm : matchBranchedClockCode n.srcCode with
  | none => simp [hm] at h
  | some sh =>
    rw [hm] at h
    dsimp only at h
    cases hf : n.irLoc.func? ctx.target with
    | none => simp [hf] at h
    | some f =>
      rw [hf] at h
      dsimp only at h
      cases hb : findBlock? f.blocks.toList n.irLoc.blockId with
      | none => simp [hb] at h
      | some b =>
        rw [hb] at h
        dsimp only at h
        split at h
        · next rPtr off rRc sym args rZ rCmp l r hdrop =>
          split at h
          next hsym =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hsym
            obtain ⟨rfl, rfl⟩ := hsym
            split at h
            next hlr =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hlr
              obtain ⟨rfl, rfl⟩ := hlr
              obtain ⟨rfl, hf', hp', ho', hrc', hzi', hz', hcmp', hterm, okBlk, okRest, hokb, hpar, hokst, hts⟩ :=
                branchedClockTerm_spec h
              rw [hf', hp', ho', hrc', hzi', hz', hcmp'] at *
              exact ⟨rfl, rfl, b, okBlk, okRest, hb, ⟨rfl, Or.inl hdrop⟩, hterm, hokb, hpar, hokst, hts⟩
            next =>
              split at h
              next hlr =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hlr
                obtain ⟨rfl, rfl⟩ := hlr
                obtain ⟨rfl, hf', hp', ho', hrc', hzi', hz', hcmp', hterm, okBlk, okRest, hokb, hpar, hokst, hts⟩ :=
                  branchedClockTerm_spec h
                rw [hf', hp', ho', hrc', hzi', hz', hcmp'] at *
                exact ⟨rfl, rfl, b, okBlk, okRest, hb, ⟨rfl, Or.inr hdrop⟩, hterm, hokb, hpar, hokst, hts⟩
              next => simp at h
          next => simp at h
        · next rPtr off rRc sym args rCmp l r hdrop =>
          split at h
          next hsym =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hsym
            obtain ⟨rfl, rfl⟩ := hsym
            split at h
            next hl =>
              have hl' : l = rRc := by simpa using hl
              subst hl'
              obtain ⟨rfl, hf', hp', ho', hrc', hzi', hz', hcmp', hterm, okBlk, okRest, hokb, hpar, hokst, hts⟩ :=
                branchedClockTerm_spec h
              rw [hf', hp', ho', hrc', hzi', hz', hcmp'] at *
              exact ⟨rfl, rfl, b, okBlk, okRest, hb, Or.inl hdrop, hterm, hokb, hpar, hokst, hts⟩
            next =>
              split at h
              next hr =>
                have hr' : r = rRc := by simpa using hr
                subst hr'
                obtain ⟨rfl, hf', hp', ho', hrc', hzi', hz', hcmp', hterm, okBlk, okRest, hokb, hpar, hokst, hts⟩ :=
                  branchedClockTerm_spec h
                rw [hf', hp', ho', hrc', hzi', hz', hcmp'] at *
                exact ⟨rfl, rfl, b, okBlk, okRest, hb, Or.inr hdrop, hterm, hokb, hpar, hokst, hts⟩
              next => simp at h
          next => simp at h
        · simp at h

private theorem matchBranchedClock_disjoint_straight {code : MonoCode} {sh1 : DisplacedClockShape}
    {sh2 : BranchedClockShape}
    (h1 : matchDisplacedClockCode code = some sh1)
    (h2 : matchBranchedClockCode code = some sh2) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hc2, _⟩ := matchBranchedClockCode_spec h2
  rw [hc2] at h1
  simp [matchDisplacedClockCode] at h1

private theorem eval_decEq_zero_zero (ro : MonoRodata) (mc : MonoMach) :
    evalPrim ro `UInt64.decEq [.scalar 0, .scalar 0] mc = .val (.scalar 1) mc := rfl

private theorem eval_branched_zero {env : MonoEnv} {st : IRState} {fs : List RegFact}
    {vm : VarMap} {shape : BranchedClockShape} {rZero : VReg}
    {vAlloc vPtr vS1 vRc vRcPair vRcVal vS2 : MonoVal}
    (hv : ∀ p ∈ vm, ∃ val, env.vars p.1 = some val ∧ VarRep.Matches st p.2 val) (hfs : FactsHold fs st)
    (hz : zeroAtomSafe fs vm shape rZero = true) :
    let e := ((((((env.bind shape.allocRes vAlloc).bind shape.ptrVar vPtr).bind shape.s1Var vS1).bind
      shape.rcVar vRc).bind shape.rcPair vRcPair).bind shape.rcValVar vRcVal).bind shape.s2Var vS2
    let e' := match shape.zeroVar? with
      | some zv => e.bind zv (.scalar 0)
      | none => e
    evalAtom e' shape.zeroAtom = some (.scalar 0) := by
  dsimp only
  unfold zeroAtomSafe at hz
  cases hzv : shape.zeroVar? with
  | some zv =>
    rw [hzv] at hz
    cases hza : shape.zeroAtom with
    | var v =>
      rw [hza] at hz
      have hvEq : v = zv := by simpa using hz
      subst hvEq
      simp [evalAtom, MonoEnv.bind]
    | lit l =>
      rw [hza] at hz
      cases l
      all_goals try (simp at hz)
      next w =>
        by_cases hw : w = 0
        · subst hw
          rfl
        · simp [hw] at hz
    | erased => simp [hza] at hz
  | none =>
    rw [hzv] at hz
    cases hza : shape.zeroAtom with
    | erased => simp [hza] at hz
    | lit l =>
      rw [hza] at hz
      cases l
      all_goals try (simp at hz)
      next w =>
        by_cases hw : w = 0
        · subst hw
          rfl
        · simp [hw] at hz
    | var v =>
      rw [hza] at hz
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hz
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hvr⟩, hfact⟩ := hz
      obtain ⟨val, heval, hmatch⟩ := value_sound hv hvr
      cases val
      all_goals try contradiction
      next w =>
        have hreg : st.vregs rZero = w := hmatch
        have h0 : st.vregs rZero = 0 := hfs (.eqImm rZero 0) hfact
        have hw0 : w = 0 := hreg.symm.trans h0
        subst hw0
        simp [evalAtom, MonoEnv.bind, h7, h6, h5, h4, h3, h2, h1]
        exact heval

private theorem eval_branched_loadState {env : MonoEnv} {st : IRState}
    {vm : VarMap} {shape : BranchedClockShape}
    {vAlloc vPtr vS1 vRc vRcPair vRcVal vCmp : MonoVal}
    (hv : ∀ p ∈ vm, ∃ val, env.vars p.1 = some val ∧ VarRep.Matches st p.2 val)
    (hls : branchedLoadStateSafe vm shape = true) :
    let e0 := ((((((env.bind shape.allocRes vAlloc).bind shape.ptrVar vPtr).bind shape.s1Var vS1).bind
      shape.rcVar vRc).bind shape.rcPair vRcPair).bind shape.rcValVar vRcVal).bind shape.s2Var .erased
    let e1 := match shape.zeroVar? with
      | some zv => e0.bind zv (.scalar 0)
      | none => e0
    evalAtom (e1.bind shape.cmpVar vCmp) shape.loadStateAtom = some .erased := by
  dsimp only
  unfold branchedLoadStateSafe at hls
  cases hla : shape.loadStateAtom with
  | erased => rfl
  | lit _ => simp [hla] at hls
  | var v =>
    rw [hla] at hls
    by_cases hvs2 : v = shape.s2Var
    · subst hvs2
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hls
      obtain ⟨hzne, hcmpne⟩ := hls
      cases hzv : shape.zeroVar? with
      | none =>
        simp [evalAtom, MonoEnv.bind, hcmpne]
      | some zv =>
        rw [hzv] at hzne
        have hzne' : shape.s2Var ≠ zv := by simpa using hzne
        simp [evalAtom, MonoEnv.bind, hcmpne, hzne']
    · simp only [beq_iff_eq, hvs2, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hls
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hzne⟩, hcmpne⟩, her⟩ := hls
      have horig : evalAtom env (.var v) = some .erased := allocErased_sound her hv
      cases hzv : shape.zeroVar? with
      | none =>
        simp [evalAtom, MonoEnv.bind, hcmpne, hvs2, h6, h5, h4, h3, h2, h1]
        exact horig
      | some zv =>
        rw [hzv] at hzne
        have hzne' : v ≠ zv := by simpa using hzne
        simp [evalAtom, MonoEnv.bind, hcmpne, hzne', hvs2, h6, h5, h4, h3, h2, h1]
        exact horig

private theorem setVReg_preserves_matches {r : VReg} {rep : VarRep} {v : MonoVal} {st : IRState}
    (hav : avoids r rep = true) (hm : VarRep.Matches st rep v) (w : UInt64) :
    VarRep.Matches (st.setVReg r w) rep v :=
  matches_write _ _ _ _ _ hav hm

private theorem setVReg_preserves_jp {ctx : LowerCtx} {r : VReg} {jm : List (MonoVar × Nat)}
    {jps : List (MonoVar × MonoJp)} {st : IRState}
    (hprot : jpProtected ctx r jm) (hj : JpEnvRel ctx jm jps st) (w : UInt64) :
    JpEnvRel ctx jm jps (st.setVReg r w) :=
  jp_write hprot hj w

/-- Soundness of `checkBranchedClockCert` under an externally validated `RegFactsCert`. -/
theorem branchedClock_sim_cert {priv : Input → Ptr → Prop} {ctx n}
    (rf : RegFactsCert) (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkBranchedClockCert rf ctx n = true) :
    ∀ ks x ms ic cs, ScratchRel priv ctx n ks x ms ic cs →
      StackFactsOk ctx.target rf (ic :: cs) →
      DisplacedClockReady priv ctx x ms →
      (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
          CursorObsEqOutside priv x y z) ∧
      ((∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
          ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
            StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
            ScratchRel priv ctx n' ks' x (.running code env k mc) ic' cs') ∨
       (∃ kMid mid', 0 < kMid ∧ MonoStepN ctx.source ctx.rodata kMid ms mid' ∧
          ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
            StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
            ScratchRel priv ctx n' ks' x mid' ic' cs')) := by
  unfold checkBranchedClockCert checkBranchedClockWithFacts at h
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hhead, hrest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_, hdepth⟩ := Bool.and_eq_true_iff.mp hhead
  cases hsucc : n.succs with
  | nil => simp [hsucc] at hrest
  | cons j succRest =>
    cases succRest with
    | cons _ _ => simp [hsucc] at hrest
    | nil =>
      cases hsite : branchedClockSite? ctx n with
      | none => simp [hsucc, hsite] at hrest
      | some siteTup =>
        rcases siteTup with ⟨shape, ir⟩
        rw [hsucc, hsite] at hrest
        dsimp only at hrest
        cases hnode : ctx.cert.nodes[j]? with
        | none => simp [hnode] at hrest
        | some s =>
          rw [hnode] at hrest
          dsimp only at hrest
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hrest
          obtain ⟨hL, hpost⟩ := hrest
          obtain ⟨hL, hts⟩ := hL
          have htsOk := checkClockTs_spec hts
          obtain ⟨hL, hjpSlot⟩ := hL
          obtain ⟨hL, hjpCmp⟩ := hL
          obtain ⟨hL, hjpZero⟩ := hL
          obtain ⟨hL, hjpRc⟩ := hL
          obtain ⟨hL, hjpPtr⟩ := hL
          obtain ⟨hL, houtGuard⟩ := hL
          obtain ⟨hL, hpendOk⟩ := hL
          obtain ⟨hL, hpend4⟩ := hL
          obtain ⟨hL, hpend3⟩ := hL
          obtain ⟨hL, hpend2⟩ := hL
          obtain ⟨hL, hpend1⟩ := hL
          obtain ⟨hL, hpend0⟩ := hL
          obtain ⟨hL, hsJpSub⟩ := hL
          obtain ⟨hL, hsFlow⟩ := hL
          obtain ⟨hL, hsLoc⟩ := hL
          obtain ⟨hL, hsBody⟩ := hL
          obtain ⟨hL, hnoDecEq⟩ := hL
          obtain ⟨hL, hnoLoadDecl⟩ := hL
          obtain ⟨hL, hnoAllocDecl⟩ := hL
          obtain ⟨hL, hcmpNePtr⟩ := hL
          obtain ⟨hL, hzvNe⟩ := hL
          obtain ⟨hL, hs2NeRcVal⟩ := hL
          obtain ⟨hL, hs2NePtr⟩ := hL
          obtain ⟨hL, hrcValNePtr⟩ := hL
          obtain ⟨hL, hrcPairNePtr⟩ := hL
          obtain ⟨hL, hrcNePtr⟩ := hL
          obtain ⟨hL, hs1NePtr⟩ := hL
          obtain ⟨hL, hcmpNeRPtr⟩ := hL
          obtain ⟨hL, hzNeRRc⟩ := hL
          obtain ⟨hL, hzNeRPtr⟩ := hL
          obtain ⟨hL, hrcNeRPtr⟩ := hL
          obtain ⟨hL, hloadSafe⟩ := hL
          obtain ⟨hL, hzeroIrOk⟩ := hL
          obtain ⟨hL, hzeroSafe⟩ := hL
          obtain ⟨hL, herasedSt⟩ := hL
          obtain ⟨hL, hsize40⟩ := hL
          obtain ⟨hallocProg, hdispOff⟩ := hL
          obtain ⟨hmatch, hfunc, blk0, okBlk, okRest, hblkFind, hdropSpec,
            htermSpec, hokFind, hokParams, hokStmts, htsSpec⟩ := branchedClockSite?_spec hsite
          obtain ⟨altsAlloc, dfltAlloc, altsRc, dfltRc, altsCmp, dfltCmp,
            okArm, cmpBody, rcBody, hcodeSpec, hfind1, hfind2, hrcBodyEq, hcmpBodyEq,
            hfind3, next, hokArmEq, hnext⟩ := matchBranchedClockCode_spec hmatch
          intro ks x ms ic cs hr hrf hclockReady
          obtain ⟨code, env, k, mc, hms, hcursor, hsr⟩ := hr
          obtain ⟨c, e, kont, mach, he, hc, hk, hd, hf, hb,
            ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro, hv, hj⟩ := hsr
          cases he
          subst ms
          have hff : ir.func = ic.func := Option.some.inj (hfunc.symm.trans hf)
          have hblkEq : blk0 = blk := by
            rw [← hff, hb] at hblk
            exact Option.some.inj (hblkFind.symm.trans hblk)
          subst blk0
          obtain ⟨d, hd'⟩ := Option.isSome_iff_exists.mp hdepth
          have hhere : FactsHold
              (atLoc ctx.target rf n.irLoc) ic.st :=
            cursor_atLoc (hrf ic List.mem_cons_self) hf hb hblk hstmts
          have hargsAlloc : evalAtoms env [shape.sizeAtom, shape.stateAtom] =
              some [.scalar 40, .erased] :=
            allocArgs_evalAtoms hsize40 herasedSt hhere hv
          have hoffDisp : displacedClockOff? ctx n = some ir.off := by
            unfold displacedClockOff?
            rw [hsucc]
            dsimp only
            rw [hnode]
            dsimp only
            cases hst : displacedClockSite? ctx n with
            | some tup =>
              have hstM := (displacedClockSite?_spec hst).1
              exact False.elim (matchBranchedClock_disjoint_straight hstM hmatch)
            | none =>
              simp [hsite, hsBody, hsLoc, hdispOff]
          have hcr := hclockReady code env k mc rfl n hn hc.symm ir.off d hoffDisp hd'
          dsimp only at hcr
          obtain ⟨ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4, hPa, hPb⟩ := hcr
          have hr10 : ic.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * d) := by
            rw [hsp, hd d hd']
          let a : Ptr := mc.host.stackSp - 40
          let b : Ptr := ic.st.stackPtr + signExt16 ir.off
          have hbEq : b = (x.initStackSp + UInt64.ofNat (4096 * d)) + signExt16 ir.off := by
            dsimp only [b]
            rw [hr10]
          let s1 : SvmState := SvmState.ofMemMeta mc.mem { mc.host with stackSp := a }
          let s2 : SvmState := SvmState.ofMemMeta ic.st.mem ic.env
          have hslotEq : s1.slot = s2.slot := (congrArg SvmMeta.slot hh).symm
          have hmemEq : ∀ p, ¬ priv x p → s1.mem p = s2.mem p := fun p hp => hm p hp
          have hbAdm : b ≠ 0 ∧ b.toNat < ACC_MEM_LO.toNat ∧
              b.toNat % 8 = 0 ∧ b.toNat + 40 ≤ 2 ^ 64 := by
            rw [hbEq]
            exact ⟨hb1, hb2, hb3, hb4⟩
          have hbPriv : ∀ p, inSpan b 40 p → priv x p := by
            rw [hbEq]
            exact hPb
          obtain ⟨t1, t2, hclk1, hclk2, hld1, hld2, hmemOut, hmeta1, hmeta2⟩ :=
            clock_region_mem_and_slot (priv x) a b s1 s2 hslotEq hmemEq
              ⟨ha1, ha2, ha3, ha4⟩ hbAdm hPa hbPriv
          have hcall1 : solanaSyscallSem.call "sol_get_clock_sysvar"
              (a, 0, 0, 0, 0) mc.mem { mc.host with stackSp := a } =
              some (0, t1.mem, t1.toMeta) := by
            change (match sysGetClock a s1 with
              | .ok rc t => some (rc, t.mem, t.toMeta)
              | .err _ _ => none) = _
            rw [hclk1]
          have hcall2 : solanaSyscallSem.call "sol_get_clock_sysvar"
              (b, 0, 0, 0, 0) ic.st.mem ic.env =
              some (0, t2.mem, t2.toMeta) := by
            change (match sysGetClock b s2 with
              | .ok rc t => some (rc, t.mem, t.toMeta)
              | .err _ _ => none) = _
            rw [hclk2]
          have hread1 : loadBytes t1.mem a .b8 = s1.slot := by
            have h1 : t1.readU64 a = s1.slot := by
              change SvmStep.ok (t1.readU64 a) t1 = _ at hld1
              injection hld1
            rw [← svmState_readU64_eq_loadBytes, h1]
          have hread2 : loadBytes t2.mem b .b8 = s1.slot := by
            have h2 : t2.readU64 b = s1.slot := by
              change SvmStep.ok (t2.readU64 b) t2 = _ at hld2
              injection hld2
            rw [← svmState_readU64_eq_loadBytes, h2]
          let st1 := ic.st.setVReg ir.rPtr b
          let st2 := hostResult st1 (some ir.rRc) 0 t2.mem
          let st3 := match ir.rZeroImm? with
            | some rZ => st2.setVReg rZ 0
            | none => st2
          let st4 := st3.setVReg ir.rCmp 1
          let st5 := st4.setVReg ir.rSlot s1.slot
          let icMid : IRCursor := ⟨ic.func, ir.okBid, okRest, st5, t2.toMeta⟩
          let st6 := tsState ir.ts? b s1.unixTimestamp st5
          let icEnd : IRCursor := ⟨ic.func, ir.okBid, okBlk.stmts.toList.drop shape.use.okStmts, st6, t2.toMeta⟩
          have huEq : s1.unixTimestamp = s2.unixTimestamp := (congrArg SvmMeta.unixTimestamp hh).symm
          obtain ⟨hts1, hts2⟩ := clock_ts_loads huEq ⟨ha1, ha2, ha3⟩ ⟨hbAdm.1, hbAdm.2.1, hbAdm.2.2.1⟩
            hclk1 hclk2
          have hst2Eq : st2 = (st1.setMem t2.mem).setVReg ir.rRc 0 := rfl
          have hst3Zero : st3.vregs ir.rZero = 0 := by
            cases hzi : ir.rZeroImm? with
            | some rZ =>
              rw [hzi] at hdropSpec
              have hrz : rZ = ir.rZero := hdropSpec.1
              simp [st3, hzi, hrz, IRState.setVReg]
            | none =>
              rw [hzi] at hzeroIrOk
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hzeroIrOk
              obtain ⟨⟨hfact0, hneP⟩, hneRc⟩ := hzeroIrOk
              have h0 : ic.st.vregs ir.rZero = 0 := hhere (.eqImm ir.rZero 0) hfact0
              simp [st3, hzi, hst2Eq, st1, IRState.setVReg, IRState.setMem, hneRc, hneP, h0]
          have hst3Rc : st3.vregs ir.rRc = 0 := by
            cases hzi : ir.rZeroImm? with
            | some rZ =>
              rw [hzi] at hzNeRRc
              have hne : ir.rRc ≠ rZ := by simpa [optNe] using hzNeRRc
              simp [st3, hzi, hst2Eq, IRState.setVReg, hne]
            | none =>
              simp [st3, hzi, hst2Eq, IRState.setVReg]
          have hst4Ptr : st4.vregs ir.rPtr = b := by
            cases hzi : ir.rZeroImm? with
            | some rZ =>
              rw [hzi] at hzNeRPtr
              have hneZ : ir.rPtr ≠ rZ := by simpa [optNe] using hzNeRPtr
              simp [st4, st3, hzi, hst2Eq, st1, IRState.setVReg, IRState.setMem, Ne.symm hcmpNeRPtr,
                hneZ, Ne.symm hrcNeRPtr]
            | none =>
              simp [st4, st3, hzi, hst2Eq, st1, IRState.setVReg, IRState.setMem, Ne.symm hcmpNeRPtr,
                Ne.symm hrcNeRPtr]
          have hokFind' : findBlock? ic.func.blocks.toList ir.okBid = some okBlk := by
            rw [← hff]
            exact hokFind
          have hsegMid : IRSegs ctx.target ic icMid ∧
              GuardedFuture ctx n.kont.site ic icMid := by
            cases hzi : ir.rZeroImm? with
            | some rZ =>
              rw [hzi] at hdropSpec
              have hrz : rZ = ir.rZero := hdropSpec.1
              have hst3Eq : st3 = st2.setVReg ir.rZero 0 := by
                simp [st3, hzi, hrz]
              have hstep12 : ∀ (cmpS : Stmt),
                  (cmpS = .cmp .eq ir.rCmp ir.rRc ir.rZero ∨
                   cmpS = .cmp .eq ir.rCmp ir.rZero ir.rRc) →
                  blk.stmts.toList.drop n.irLoc.stmtIdx =
                    [.stackAddr ir.rPtr ir.off,
                     .syscall (some ir.rRc) "sol_get_clock_sysvar" #[ir.rPtr],
                     .constImm ir.rZero 0, cmpS] →
                  IRSegs ctx.target ic icMid ∧ GuardedFuture ctx n.kont.site ic icMid := by
                intro cmpS hcmpOr hbd
                let c1 : IRCursor := { ic with
                  stmts := [.syscall (some ir.rRc) "sol_get_clock_sysvar" #[ir.rPtr],
                            .constImm ir.rZero 0, cmpS]
                  st := st1 }
                let c2 : IRCursor := { ic with
                  stmts := [.constImm ir.rZero 0, cmpS]
                  st := st2
                  env := t2.toMeta }
                let c3 : IRCursor := { ic with
                  stmts := [cmpS]
                  st := st3
                  env := t2.toMeta }
                let c4 : IRCursor := { ic with
                  stmts := []
                  st := st4
                  env := t2.toMeta }
                let c5 : IRCursor := ⟨ic.func, ir.okBid, .load .b8 ir.rSlot ir.rPtr 0 :: okRest,
                  st4, t2.toMeta⟩
                have hs1 : IRStep ctx.target ic c1 :=
                  .plain (hstmts.trans hbd) rfl (by simp [evalIRStmt, st1, b])
                have hs2 : IRStep ctx.target c1 c2 := by
                  refine .syscall rfl ?_
                  have hargsIr : evalCallArgs c1.st #[ir.rPtr] = (b, 0, 0, 0, 0) := by
                    simp [evalCallArgs, c1, st1, IRState.setVReg]
                  rw [hargsIr]
                  exact hcall2
                have hs3 : IRStep ctx.target c2 c3 :=
                  .plain rfl rfl (by simp [evalIRStmt, c2, hst3Eq])
                have hs4 : IRStep ctx.target c3 c4 :=
                  .plain rfl (by
                    rcases hcmpOr with rfl | rfl
                    all_goals rfl) (by
                    rcases hcmpOr with rfl | rfl
                    · simp [evalIRStmt, CmpOp.evalU64, c3, hst3Rc, hst3Zero, st4]
                    · simp [evalIRStmt, CmpOp.evalU64, c3, hst3Rc, hst3Zero, st4])
                have hs5 : IRStep ctx.target c4 c5 := by
                  have hc5 : ({ c4 with
                        bid := ir.okBid
                        stmts := okBlk.stmts.toList
                        st := LowerProofs.bindBlockParams okBlk.params #[] c4.st } : IRCursor) = c5 := by
                    simp [c5, c4, hokStmts, hokParams, LowerProofs.bindBlockParams,
                      LowerProofs.bindParallelVals]
                  rw [← hc5]
                  exact .jump rfl hblk (by
                    simp [htermSpec, evalIRTerm, CmpOp.evalU64, c4, st4, IRState.setVReg,
                      show signExt32 0 = 0 from rfl])
                    hokFind' (by simp [hokParams])
                have hs6 : IRStep ctx.target c5 icMid :=
                  .plain rfl rfl (by
                    have hmem4 : st4.mem = t2.mem := by
                      simp [st4, st3, hzi, hst2Eq, IRState.setVReg, IRState.setMem]
                    simp [evalIRStmt, c5, hst4Ptr, hmem4, st5,
                      show signExt16 0 = 0 from rfl, hread2])
                have hdrop1 : blk.stmts.toList.drop (n.irLoc.stmtIdx + 1) =
                    [.syscall (some ir.rRc) "sol_get_clock_sysvar" #[ir.rPtr],
                     .constImm ir.rZero 0, cmpS] := by
                  rw [List.drop_add_one_eq_tail_drop, hbd]
                  rfl
                have hdrop2 : blk.stmts.toList.drop (n.irLoc.stmtIdx + 2) =
                    [.constImm ir.rZero 0, cmpS] := by
                  rw [List.drop_add_one_eq_tail_drop, hdrop1]
                  rfl
                have hdrop3 : blk.stmts.toList.drop (n.irLoc.stmtIdx + 3) = [cmpS] := by
                  rw [List.drop_add_one_eq_tail_drop, hdrop2]
                  rfl
                have hdrop4 : blk.stmts.toList.drop (n.irLoc.stmtIdx + 4) = [] := by
                  rw [List.drop_add_one_eq_tail_drop, hdrop3]
                  rfl
                have hp4 : pendingNotAt ctx n.kont.site
                    { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 4 } = true := by
                  simpa [hzi] using hpend4
                refine ⟨.step hs1 (.step hs2 (.step hs3 (.step hs4 (.step hs5 (.single hs6))))), ?_⟩
                exact (GuardedFuture.single_checked (a := ic) hpend0 ⟨hf, hb, blk, hblk, hstmts⟩ hs1).trans
                  ((GuardedFuture.single_checked (a := c1) hpend1 ⟨hf, hb, blk, hblk, hdrop1.symm⟩ hs2).trans
                    ((GuardedFuture.single_checked (a := c2) hpend2 ⟨hf, hb, blk, hblk, hdrop2.symm⟩ hs3).trans
                      ((GuardedFuture.single_checked (a := c3) hpend3 ⟨hf, hb, blk, hblk, hdrop3.symm⟩ hs4).trans
                        ((GuardedFuture.single_checked (a := c4) hp4 ⟨hf, hb, blk, hblk, hdrop4.symm⟩ hs5).trans
                          (GuardedFuture.single_checked (a := c5) hpendOk
                            ⟨by simpa [IRLoc.func?] using hf, rfl, okBlk, hokFind', by simp [c5, hokStmts]⟩
                            hs6)))))
              rcases hdropSpec.2 with hbd | hbd
              · exact hstep12 _ (Or.inl rfl) hbd
              · exact hstep12 _ (Or.inr rfl) hbd
            | none =>
              rw [hzi] at hdropSpec
              have hst3Eq : st3 = st2 := by simp [st3, hzi]
              have hstep12 : ∀ (cmpS : Stmt),
                  (cmpS = .cmp .eq ir.rCmp ir.rRc ir.rZero ∨
                   cmpS = .cmp .eq ir.rCmp ir.rZero ir.rRc) →
                  blk.stmts.toList.drop n.irLoc.stmtIdx =
                    [.stackAddr ir.rPtr ir.off,
                     .syscall (some ir.rRc) "sol_get_clock_sysvar" #[ir.rPtr], cmpS] →
                  IRSegs ctx.target ic icMid ∧ GuardedFuture ctx n.kont.site ic icMid := by
                intro cmpS hcmpOr hbd
                let c1 : IRCursor := { ic with
                  stmts := [.syscall (some ir.rRc) "sol_get_clock_sysvar" #[ir.rPtr], cmpS]
                  st := st1 }
                let c2 : IRCursor := { ic with
                  stmts := [cmpS]
                  st := st2
                  env := t2.toMeta }
                let c4 : IRCursor := { ic with
                  stmts := []
                  st := st4
                  env := t2.toMeta }
                let c5 : IRCursor := ⟨ic.func, ir.okBid, .load .b8 ir.rSlot ir.rPtr 0 :: okRest,
                  st4, t2.toMeta⟩
                have hs1 : IRStep ctx.target ic c1 :=
                  .plain (hstmts.trans hbd) rfl (by simp [evalIRStmt, st1, b])
                have hs2 : IRStep ctx.target c1 c2 := by
                  refine .syscall rfl ?_
                  have hargsIr : evalCallArgs c1.st #[ir.rPtr] = (b, 0, 0, 0, 0) := by
                    simp [evalCallArgs, c1, st1, IRState.setVReg]
                  rw [hargsIr]
                  exact hcall2
                have hs4 : IRStep ctx.target c2 c4 :=
                  .plain rfl (by
                    rcases hcmpOr with rfl | rfl
                    all_goals rfl) (by
                    rcases hcmpOr with rfl | rfl
                    · simp [evalIRStmt, CmpOp.evalU64, c2, ← hst3Eq, hst3Rc, hst3Zero, st4]
                    · simp [evalIRStmt, CmpOp.evalU64, c2, ← hst3Eq, hst3Rc, hst3Zero, st4])
                have hs5 : IRStep ctx.target c4 c5 := by
                  have hc5 : ({ c4 with
                        bid := ir.okBid
                        stmts := okBlk.stmts.toList
                        st := LowerProofs.bindBlockParams okBlk.params #[] c4.st } : IRCursor) = c5 := by
                    simp [c5, c4, hokStmts, hokParams, LowerProofs.bindBlockParams,
                      LowerProofs.bindParallelVals]
                  rw [← hc5]
                  exact .jump rfl hblk (by
                    simp [htermSpec, evalIRTerm, CmpOp.evalU64, c4, st4, IRState.setVReg,
                      show signExt32 0 = 0 from rfl])
                    hokFind' (by simp [hokParams])
                have hs6 : IRStep ctx.target c5 icMid :=
                  .plain rfl rfl (by
                    have hmem4 : st4.mem = t2.mem := by
                      simp [st4, st3, hzi, hst2Eq, IRState.setVReg, IRState.setMem]
                    simp [evalIRStmt, c5, hst4Ptr, hmem4, st5,
                      show signExt16 0 = 0 from rfl, hread2])
                have hdrop1 : blk.stmts.toList.drop (n.irLoc.stmtIdx + 1) =
                    [.syscall (some ir.rRc) "sol_get_clock_sysvar" #[ir.rPtr], cmpS] := by
                  rw [List.drop_add_one_eq_tail_drop, hbd]
                  rfl
                have hdrop2 : blk.stmts.toList.drop (n.irLoc.stmtIdx + 2) = [cmpS] := by
                  rw [List.drop_add_one_eq_tail_drop, hdrop1]
                  rfl
                have hdrop3 : blk.stmts.toList.drop (n.irLoc.stmtIdx + 3) = [] := by
                  rw [List.drop_add_one_eq_tail_drop, hdrop2]
                  rfl
                refine ⟨.step hs1 (.step hs2 (.step hs4 (.step hs5 (.single hs6)))), ?_⟩
                exact (GuardedFuture.single_checked (a := ic) hpend0 ⟨hf, hb, blk, hblk, hstmts⟩ hs1).trans
                  ((GuardedFuture.single_checked (a := c1) hpend1 ⟨hf, hb, blk, hblk, hdrop1.symm⟩ hs2).trans
                    ((GuardedFuture.single_checked (a := c2) hpend2 ⟨hf, hb, blk, hblk, hdrop2.symm⟩ hs4).trans
                      ((GuardedFuture.single_checked (a := c4) hpend3 ⟨hf, hb, blk, hblk, hdrop3.symm⟩ hs5).trans
                        (GuardedFuture.single_checked (a := c5) hpendOk
                          ⟨by simpa [IRLoc.func?] using hf, rfl, okBlk, hokFind', by simp [c5, hokStmts]⟩
                          hs6))))
              rcases hdropSpec with hbd | hbd
              · exact hstep12 _ (Or.inl rfl) hbd
              · exact hstep12 _ (Or.inr rfl) hbd
          have hrPtr5 : ∀ r, ir.ts? = some r → st5.vregs ir.rPtr = b := by
            intro r hr
            have hne : ir.rPtr ≠ ir.rSlot := htsOk.ptrNeSlot hr
            simp [st5, IRState.setVReg, hne, hst4Ptr]
          have hmem5 : st5.mem = t2.mem := by
            cases hzi : ir.rZeroImm?
            all_goals simp [st5, st4, st3, hzi, hst2Eq, IRState.setVReg, IRState.setMem]
          have htail : IRSegs ctx.target icMid icEnd ∧ GuardedFuture ctx n.kont.site icMid icEnd :=
            clock_ts_ir htsOk htsSpec hf hokFind' hokStmts hrPtr5 (hmem5.symm ▸ hts2)
          have hsegAndGuard : IRSegs ctx.target ic icEnd ∧ GuardedFuture ctx n.kont.site ic icEnd :=
            ⟨hsegMid.1.trans htail.1, hsegMid.2.trans htail.2⟩
          obtain ⟨hseg, hgf⟩ := hsegAndGuard
          have hstableMid : stable (modeOf ctx n.irLoc.helperLabel?) ic.st icMid.st := by
            intro sg hsg
            rw [hsg] at houtGuard
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at houtGuard
            obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := houtGuard
            cases hzi : ir.rZeroImm? with
            | some rZ =>
              rw [hzi] at h3
              have h3' : sg.out ≠ rZ := by simpa [optNe] using h3
              simp [icMid, st5, st4, st3, hzi, hst2Eq, st1, IRState.setVReg, IRState.setMem,
                h5, h4, h3', h2, h1]
            | none =>
              simp [icMid, st5, st4, st3, hzi, hst2Eq, st1, IRState.setVReg, IRState.setMem,
                h5, h4, h2, h1]
          have hstable : stable (modeOf ctx n.irLoc.helperLabel?) ic.st icEnd.st :=
            tsState_stable htsOk b s1.unixTimestamp hstableMid
          have hframes : LowerABIEndToEnd.abiK ctx s { x with privateRegion := priv x } icEnd k ks cs := by
            have hlbl : s.irLoc.helperLabel? = n.irLoc.helperLabel? := by simp [hsLoc]
            change ABIFramesScoped ctx { x with privateRegion := priv x }
              (modeOf ctx s.irLoc.helperLabel?) icEnd s.irLoc.helperLabel? s.kont k ks cs
            rw [hlbl, hsFlow.1]
            exact ABIFramesScoped.transport hk.1 hgf hstable
          have hfacts : StackFactsOk ctx.target (computeRegFacts ctx.target) (icEnd :: cs) :=
            StackSegs_preserves_facts (compute_checked ctx.target) (StackSegs.of_segs hseg cs) hk.2
          have hjpEnd : JpEnvRel ctx s.jpMap env.jps st6 := by
            have hjp0 : JpEnvRel ctx s.jpMap env.jps ic.st := jp_subset hsJpSub hj
            have hjp1 : JpEnvRel ctx s.jpMap env.jps st1 :=
              setVReg_preserves_jp hjpPtr hjp0 b
            have hjp2a : JpEnvRel ctx s.jpMap env.jps (st1.setMem t2.mem) :=
              jp_regs_eq (a := st1) (b := st1.setMem t2.mem) rfl hjp1
            have hjp2 : JpEnvRel ctx s.jpMap env.jps st2 :=
              setVReg_preserves_jp hjpRc hjp2a 0
            have hjp3 : JpEnvRel ctx s.jpMap env.jps st3 := by
              cases hzi : ir.rZeroImm? with
              | none => simpa [st3, hzi] using hjp2
              | some rZ =>
                rw [hzi] at hjpZero
                have hjpz : jpProtected ctx rZ s.jpMap := by simpa [optJp] using hjpZero
                simpa [st3, hzi] using setVReg_preserves_jp hjpz hjp2 0
            have hjp4 : JpEnvRel ctx s.jpMap env.jps st4 :=
              setVReg_preserves_jp hjpCmp hjp3 1
            exact tsState_jp htsOk b s1.unixTimestamp (setVReg_preserves_jp hjpSlot hjp4 s1.slot)
          have hmemEnd : MemAgreeOutside (priv x) t1.mem icEnd.st.mem := by
            intro p hp
            have he : icEnd.st.mem = t2.mem := (tsState_mem _ _ _ _).trans hmem5
            rw [he]
            exact hmemOut p hp
          have hhostEnd : icEnd.env = (rebaseMach icEnd.env.stackSp ⟨t1.mem, t1.toMeta⟩).host := by
            have he : icEnd.env = ic.env := hmeta2
            rw [he]
            dsimp only [rebaseMach]
            rw [hmeta1]
            exact hh
          have hspEnd : icEnd.st.stackPtr = ic.st.stackPtr := by
            refine (tsState_stackPtr _ _ _ _).trans ?_
            cases hzi : ir.rZeroImm?
            all_goals simp [st5, st4, st3, hzi, hst2Eq, st1, IRState.setVReg, IRState.setMem]
          have hroEnd : icEnd.st.rodataBytes = ic.st.rodataBytes := by
            refine (tsState_rodata _ _ _ _).trans ?_
            cases hzi : ir.rZeroImm?
            all_goals simp [st5, st4, st3, hzi, hst2Eq, st1, IRState.setVReg, IRState.setMem]
          have hallocStep : evalRhs ctx.source ctx.rodata env mc
              (.app `LeanSVM.rawStackAlloc [shape.sizeAtom, shape.stateAtom]) =
              .val (okVal (.scalar a)) { mc with host := { mc.host with stackSp := a } } := by
            simp only [evalRhs, hargsAlloc, hnoAllocDecl]
            change evalMemPrim ctx.rodata `LeanSVM.rawStackAlloc [.scalar 40, .erased] mc = _
            rfl
          have hcodeEq : code = .letBind shape.allocRes
              (.app `LeanSVM.rawStackAlloc [shape.sizeAtom, shape.stateAtom])
              (.cases shape.allocRes altsAlloc dfltAlloc) := hc.trans hcodeSpec
          constructor
          · intro y hsHalt
            rw [hcodeEq] at hsHalt
            cases hsHalt
          · right
            let mc1 : MonoMach := { mc with host := { mc.host with stackSp := a } }
            let mc2 : MonoMach := ⟨t1.mem, t1.toMeta⟩
            let e1 := env.bind shape.allocRes (okVal (.scalar a))
            let e2 := (e1.bind shape.ptrVar (.scalar a)).bind shape.s1Var .erased
            let e3 := e2.bind shape.rcVar (.scalar 0)
            let e4 := e3.bind shape.rcPair (okVal (.scalar 0))
            let e5 := (e4.bind shape.rcValVar (.scalar 0)).bind shape.s2Var .erased
            let e6 := match shape.zeroVar? with
              | some zv => e5.bind zv (.scalar 0)
              | none => e5
            let e7 := e6.bind shape.cmpVar (.scalar 1)
            let e8 := e7.bind shape.loadRes (okVal (.scalar s1.slot))
            let e9 := afterLoad e8 s1.slot shape.use
            let e10 := tsEnv shape.use.ts? a s1.unixTimestamp e9
            have hZeroEval : evalAtom e6 shape.zeroAtom = some (.scalar 0) :=
              eval_branched_zero hv hhere hzeroSafe
            have hLdStEval : evalAtom e7 shape.loadStateAtom = some .erased :=
              eval_branched_loadState hv hloadSafe
            have hPtrAtRc : evalAtom e2 (.var shape.ptrVar) = some (.scalar a) := by
              simp [evalAtom, e2, MonoEnv.bind, Ne.symm hs1NePtr]
            have hRcValAtCmp : evalAtom e6 (.var shape.rcValVar) = some (.scalar 0) := by
              cases hzv : shape.zeroVar? with
              | none =>
                simp [evalAtom, e6, hzv, e5, MonoEnv.bind, Ne.symm hs2NeRcVal]
              | some zv =>
                rw [hzv] at hzvNe
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hzvNe
                simp [evalAtom, e6, hzv, e5, MonoEnv.bind, Ne.symm hzvNe.2, Ne.symm hs2NeRcVal]
            have hPtrAtLoad : evalAtom e7 (.var shape.ptrVar) = some (.scalar a) := by
              cases hzv : shape.zeroVar? with
              | none =>
                simp [evalAtom, e7, e6, hzv, e5, e4, e3, e2, MonoEnv.bind,
                  Ne.symm hcmpNePtr, Ne.symm hs2NePtr, Ne.symm hrcValNePtr, Ne.symm hrcPairNePtr,
                  Ne.symm hrcNePtr, Ne.symm hs1NePtr]
              | some zv =>
                rw [hzv] at hzvNe
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hzvNe
                simp [evalAtom, e7, e6, hzv, e5, e4, e3, e2, MonoEnv.bind,
                  Ne.symm hcmpNePtr, Ne.symm hzvNe.1, Ne.symm hs2NePtr, Ne.symm hrcValNePtr,
                  Ne.symm hrcPairNePtr, Ne.symm hrcNePtr, Ne.symm hs1NePtr]
            have hcmpStep : MonoStep ctx.source ctx.rodata (.running cmpBody e6 k mc2)
                (.running (.cases shape.cmpVar altsCmp dfltCmp) e7 k mc2) := by
              rw [hcmpBodyEq]
              apply MonoStep.letVal
              have hargs : evalAtoms e6
                  (if shape.cmpSwap then [shape.zeroAtom, .var shape.rcValVar]
                   else [.var shape.rcValVar, shape.zeroAtom]) =
                  some [.scalar 0, .scalar 0] := by
                cases shape.cmpSwap
                all_goals simp only [evalAtoms, hRcValAtCmp, hZeroEval, Bool.false_eq_true, ↓reduceIte]
                all_goals rfl
              simp only [evalRhs, hargs, hnoDecEq]
              exact eval_decEq_zero_zero ctx.rodata mc2
            have htailSteps : MonoStepN ctx.source ctx.rodata (unpackSteps shape.use + 3)
                (.running cmpBody e6 k mc2)
                (.running shape.body e10 k mc2) := by
              refine .succ hcmpStep ?_
              refine .succ (.casesTake (e' := e7) (b := okArm) (by
                have h1 : (1 : UInt64).toNat = 1 := rfl
                simp [casesTarget, selectAlt, e7, MonoEnv.bind, h1, hfind3, bindAll])) ?_
              rw [hokArmEq]
              refine .succ (.letVal (x := okVal (.scalar s1.slot)) (mc' := mc2) (by
                have hldA : evalAtoms e7 [.var shape.ptrVar, shape.loadStateAtom] =
                    some [.scalar a, .erased] := by
                  simp only [evalAtoms, hPtrAtLoad, hLdStEval]
                  rfl
                simp only [evalRhs, hldA, hnoLoadDecl]
                change RhsOut.val (okVal (.scalar (loadBytes t1.mem a .b8))) mc2 = _
                rw [hread1])) ?_
              exact clock_unpack_steps htsOk hnext (by simp [MonoEnv.bind])
                (by
                  have h7 : e7.vars shape.ptrVar = some (.scalar a) := hPtrAtLoad
                  by_cases hl : shape.ptrVar = shape.loadRes
                  · exact fun ht => absurd hl (htsOk.ptrNeLoad ht)
                  · exact fun _ => by simpa [e8, MonoEnv.bind, hl] using h7)
                (by
                  change loadBytes t1.mem (a + 32) .b8 = _
                  exact hts1)
            have hrcSteps : ∃ kMid, 0 < kMid ∧
                MonoStepN ctx.source ctx.rodata kMid (.running rcBody e5 k mc2)
                  (.running shape.body e10 k mc2) := by
              cases hzv : shape.zeroVar? with
              | none =>
                rw [hzv] at hrcBodyEq
                dsimp only at hrcBodyEq
                have he6 : e6 = e5 := by simp [e6, hzv]
                rw [hrcBodyEq, ← he6]
                exact ⟨_, Nat.succ_pos _, htailSteps⟩
              | some zv =>
                rw [hzv] at hrcBodyEq
                dsimp only at hrcBodyEq
                have he6 : e6 = e5.bind zv (.scalar 0) := by simp [e6, hzv]
                have hstepZ : MonoStep ctx.source ctx.rodata (.running rcBody e5 k mc2)
                    (.running cmpBody e6 k mc2) := by
                  rw [hrcBodyEq, he6]
                  exact .letVal (by simp [evalRhs, evalAtom, litVal])
                exact ⟨_, Nat.succ_pos _, .succ hstepZ htailSteps⟩
            obtain ⟨kTail, _, hTailN⟩ := hrcSteps
            have hprefix : MonoStepN ctx.source ctx.rodata (kTail + 5)
                (.running code env k mc) (.running shape.body e10 k mc2) := by
              rw [hcodeEq]
              refine .succ (.letVal hallocStep) ?_
              refine .succ (.casesTake (e' := e2)
                (b := .letBind shape.rcVar (.externCall "sol_get_clock_sysvar" [.var shape.ptrVar])
                  (.letBind shape.rcPair (.ctor 0 [.var shape.rcVar, .erased])
                    (.cases shape.rcPair altsRc dfltRc))) (by
                simp [casesTarget, selectAlt, e1, e2, MonoEnv.bind, okVal, hfind1, bindAll])) ?_
              refine .succ (.letVal (x := .scalar 0) (mc' := mc2) (by
                simp only [evalRhs, evalAtoms, hPtrAtRc, sysArgs]
                change (match solanaSyscallSem.call "sol_get_clock_sysvar"
                    (a, 0, 0, 0, 0) mc1.mem mc1.host with
                  | some (r, mem, host) => RhsOut.val (.scalar r) ⟨mem, host⟩
                  | none => RhsOut.trap) = _
                rw [hcall1])) ?_
              refine .succ (.letVal (x := okVal (.scalar 0)) (mc' := mc2) (by
                simp [evalRhs, evalAtoms, evalAtom, MonoEnv.bind, okVal])) ?_
              exact .succ (.casesTake (by
                simp [casesTarget, selectAlt, e5, e4, e3, MonoEnv.bind, okVal, hfind2, bindAll])) hTailN
            refine ⟨kTail + 5, .running shape.body e10 k mc2, by omega, hprefix,
              j, LowerCtx.mem_succsOf_of_mem (hsucc ▸ List.mem_singleton_self j), s, ks, icEnd, cs, hnode,
                StackSegs.of_segs hseg cs, ?_⟩
            have he9Jps : e10.jps = env.jps := by
              refine (tsEnv_jps _ _ _ _).trans ?_
              cases hu : shape.use
              all_goals cases hzv : shape.zeroVar?
              all_goals simp [e9, hu, afterLoad, e8, e7, e6, hzv, e5, e4, e3, e2, e1, MonoEnv.bind]
            apply scratchRel_of_rebased
            refine ⟨shape.body, e10, k, _, rfl, hsBody.symm,
              ⟨hframes, hfacts⟩, hsFlow.depth hd,
              by simpa [hsLoc, IRLoc.func?, icEnd] using hf,
              by simp [hsLoc, icEnd],
              ⟨okBlk, hokFind', by simp [hsLoc, icEnd]⟩,
              hmemEnd, hhostEnd, hspEnd.trans hsp, hroEnd.trans hro, ?_, by rwa [he9Jps]⟩
            cases hu : shape.use
            · simp only [hu, checkClockPost, decide_eq_true_eq] at hpost
              intro p hp
              rw [hpost] at hp
              obtain rfl := List.mem_singleton.mp hp
              have htn : shape.use.ts? = none := by simp [hu, ClockUse.ts?]
              have hrn : ir.ts? = none := htsOk.regs_none htn
              have h10 : e10 = e9 := by
                change tsEnv shape.use.ts? a s1.unixTimestamp e9 = e9
                rw [htn]
                rfl
              refine ⟨okVal (.scalar s1.slot), ?_, ?_⟩
              · rw [h10]
                simp [e9, hu, afterLoad, e8, MonoEnv.bind]
              · simp [VarRep.Matches, VarRep.MatchesList, okVal, icEnd, st6, hrn, tsState, st5, IRState.setVReg]
            rename_i slotVar s3Var ts? body
            simp only [hu, checkClockPost, Bool.and_eq_true, bne_iff_ne, ne_eq, VarMap.allMem_eq,
              List.all_eq_true] at hpost
            obtain ⟨hL, hsVars⟩ := hpost
            obtain ⟨hL, havLoad⟩ := hL
            obtain ⟨hL, havZero⟩ := hL
            obtain ⟨hL, havS2⟩ := hL
            obtain ⟨hL, havRcVal⟩ := hL
            obtain ⟨hL, havRcPair⟩ := hL
            obtain ⟨hL, havRc⟩ := hL
            obtain ⟨hL, havS1⟩ := hL
            obtain ⟨hL, havPtr⟩ := hL
            obtain ⟨hs3NeSlot, havAlloc⟩ := hL
            have hvarsPreserved : ∀ p ∈ s.varMap, p.1 ≠ slotVar → p.1 ≠ s3Var →
                shape.zeroVar? ≠ some p.1 → p.1 ≠ shape.cmpVar →
                tsRep? shape.use.ts? ir.ts? p.1 = none →
                ∃ v, env.vars p.1 = some v ∧ VarRep.Matches st6 p.2 v := by
              intro p hp hneSlot hneS3 hneZero hneCmp hnone
              have hcheck := hsVars p hp
              simp only [hu] at hnone
              simp only [hnone, hneSlot, hneS3, hneZero, hneCmp, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at hcheck
              obtain ⟨⟨⟨⟨⟨⟨hmem, hav1⟩, hav2⟩, hav3⟩, hav4⟩, hav5⟩, hav6⟩ := hcheck
              obtain ⟨v, hve, hvm⟩ := hv p hmem
              refine ⟨v, hve, ?_⟩
              have hm1 := setVReg_preserves_matches hav1 hvm b
              have hm2a : VarRep.Matches (st1.setMem t2.mem) p.2 v :=
                matches_regs_eq (a := st1) (b := st1.setMem t2.mem) rfl p.2 v hm1
              have hm2 := setVReg_preserves_matches hav2 hm2a 0
              have hm3 : VarRep.Matches st3 p.2 v := by
                cases hzi : ir.rZeroImm? with
                | none => simpa [st3, hzi, hst2Eq] using hm2
                | some rZ =>
                  rw [hzi] at hav3
                  simpa [st3, hzi, hst2Eq] using setVReg_preserves_matches (by simpa [optAvoids] using hav3) hm2 0
              have hm4 := setVReg_preserves_matches hav4 hm3 1
              exact tsState_matches hav6 (setVReg_preserves_matches hav5 hm4 s1.slot) b s1.unixTimestamp
            intro p hp
            have htu : shape.use.ts? = ts? := by simp [hu, ClockUse.ts?]
            cases hrep : tsRep? shape.use.ts? ir.ts? p.1 with
            | some rep =>
              have hcheck := hsVars p hp
              have hrep' := hrep
              simp only [hu] at hrep'
              simp only [hrep', decide_eq_true_eq] at hcheck
              rw [hcheck]
              exact tsRep_matches htsOk hrep a b s1.unixTimestamp e9 st5
            | none =>
            have hnew := htsOk.not_bound hrep (fun _ hx => (varMapAvoids_iff _ _).mp hx p hp)
            have he10 : e10.vars p.1 = e9.vars p.1 := tsEnv_vars hnew a s1.unixTimestamp e9
            simp only [he10]
            have hrep' := hrep
            simp only [hu] at hrep'
            by_cases hps : p.1 = slotVar
            · have hcheck := hsVars p hp
              rw [hps] at hrep'
              simp only [hps, hrep', ↓reduceIte, decide_eq_true_eq] at hcheck
              refine ⟨.scalar s1.slot, by simp [e9, hu, afterLoad, MonoEnv.bind, hps, Ne.symm hs3NeSlot], ?_⟩
              rw [hcheck]
              refine tsState_matches (htsOk.slotAvoids) ?_ b s1.unixTimestamp
              simp [VarRep.Matches, st5, IRState.setVReg]
            · by_cases hps3 : p.1 = s3Var
              · have hcheck := hsVars p hp
                rw [hps3] at hcheck hrep'
                simp only [hrep', hs3NeSlot, ↓reduceIte, decide_eq_true_eq] at hcheck
                refine ⟨.erased, by simp [e9, hu, afterLoad, MonoEnv.bind, hps3], ?_⟩
                rw [hcheck]
                simp [VarRep.Matches]
              · by_cases hpz : shape.zeroVar? = some p.1
                · have hcheck := hsVars p hp
                  simp only [hrep', hps, hps3, hpz, ↓reduceIte] at hcheck
                  rw [hpz] at havZero
                  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at havZero
                  obtain ⟨⟨⟨hzCmp, hzLoad⟩, _⟩, _⟩ := havZero
                  refine ⟨.scalar 0, ?_, ?_⟩
                  · simp [e9, hu, afterLoad, e8, e7, e6, hpz, MonoEnv.bind, hps3, hps, hzLoad, hzCmp]
                  · obtain hconst | hreg := Bool.or_eq_true_iff.mp hcheck
                    · rw [of_decide_eq_true hconst]
                      rfl
                    · cases hzi : ir.rZeroImm? with
                      | none => simp [hzi] at hreg
                      | some rZ =>
                        rw [hzi] at hreg
                        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hreg
                        obtain ⟨⟨hpr, hznc⟩, hzns⟩ := hreg
                        rw [hpr]
                        refine tsState_matches (htsOk.zeroAvoids hzi) ?_ b s1.unixTimestamp
                        simp [VarRep.Matches, st5, st4, st3, hzi, IRState.setVReg, hzns, hznc]
                · by_cases hpc : p.1 = shape.cmpVar
                  · have hcheck := hsVars p hp
                    simp only [hrep', hps, hps3, hpz, ↓reduceIte] at hcheck
                    simp only [hpc, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
                      bne_iff_ne, ne_eq] at hcheck
                    obtain ⟨hpr, hcmpNeLoad⟩ := hcheck
                    have hcmpNeS3 : shape.cmpVar ≠ s3Var := hpc ▸ hps3
                    have hcmpNeSlot : shape.cmpVar ≠ slotVar := hpc ▸ hps
                    refine ⟨.scalar 1, ?_, ?_⟩
                    · simp [e9, hu, afterLoad, e8, e7, MonoEnv.bind, hpc, hcmpNeS3, hcmpNeSlot, hcmpNeLoad]
                    · rw [hpr]
                      rfl
                  · have hne1 : p.1 ≠ shape.allocRes := (varMapAvoids_iff _ _).mp havAlloc p hp
                    have hne2 : p.1 ≠ shape.ptrVar := (varMapAvoids_iff _ _).mp havPtr p hp
                    have hne3 : p.1 ≠ shape.s1Var := (varMapAvoids_iff _ _).mp havS1 p hp
                    have hne4 : p.1 ≠ shape.rcVar := (varMapAvoids_iff _ _).mp havRc p hp
                    have hne5 : p.1 ≠ shape.rcPair := (varMapAvoids_iff _ _).mp havRcPair p hp
                    have hne6 : p.1 ≠ shape.rcValVar := (varMapAvoids_iff _ _).mp havRcVal p hp
                    have hne7 : p.1 ≠ shape.s2Var := (varMapAvoids_iff _ _).mp havS2 p hp
                    have hne9 : p.1 ≠ shape.loadRes := (varMapAvoids_iff _ _).mp havLoad p hp
                    obtain ⟨v, hve, hvm⟩ := hvarsPreserved p hp hps hps3 hpz hpc hrep
                    refine ⟨v, ?_, hvm⟩
                    cases hzv : shape.zeroVar? with
                    | none =>
                      simp [e9, hu, afterLoad, e8, e7, e6, hzv, e5, e4, e3, e2, e1, MonoEnv.bind,
                        hps3, hps, hne9, hpc, hne7, hne6, hne5, hne4, hne3, hne2, hne1, hve]
                    | some zv =>
                      have hnez : p.1 ≠ zv := by
                        intro heq
                        apply hpz
                        rw [hzv, heq]
                      simp [e9, hu, afterLoad, e8, e7, e6, hzv, e5, e4, e3, e2, e1, MonoEnv.bind,
                        hps3, hps, hne9, hpc, hnez, hne7, hne6, hne5, hne4, hne3, hne2, hne1, hve]

/-- Soundness of `checkBranchedClock`: a checked branched `getClockSlot` displaced clock-buffer
    region deterministically executes 8 to 10 source steps matched by 5 or 6 IR steps (including
    the `brCmpImm` jump to `okBlk` and `load .b8 rSlot rPtr 0`), preserving `ScratchRel` and
    every memory byte outside `priv x`. -/
theorem branchedClock_sim {priv : Input → Ptr → Prop} {ctx n}
    (hn : n ∈ ctx.cert.nodes.toList) (h : checkBranchedClock ctx n = true) :
    ScratchNodeSim priv ctx n := by
  intro ks x ms ic cs hr _ _ hclockReady
  have ⟨_, _, _, _, _, _, hsr⟩ := hr
  exact branchedClock_sim_cert (computeRegFacts ctx.target) hn h
    ks x ms ic cs hr (withFacts_rel.mp hsr).2 hclockReady

end LeanSVM.Compiler.LowerCursorDisplacedBranched

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerCursorDisplacedBranched."

#print axioms LeanSVM.Compiler.LowerCursorDisplacedBranched.branchedClock_sim
