import LeanSVM.Compiler.LowerABIInline
import LeanSVM.Compiler.LowerTailWrapper
import LeanSVM.Compiler.LowerScalarJoin
import LeanSVM.Compiler.LowerCursorCore
import LeanSVM.Compiler.LowerCursorABILift
import LeanSVM.Compiler.LowerCursorDisplaced
import LeanSVM.Compiler.LowerCursorDisplacedBranched
import LeanSVM.Compiler.LowerCursorHeader
import LeanSVM.Compiler.LowerNarrowMask

namespace LeanSVM.Compiler.LowerABIEndToEnd

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.LowerHelpers LeanSVM.Compiler.LowerHelpers.Support
open LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerScratchObs
open LeanSVM.Compiler.LowerRegFacts
open LeanSVM.Compiler.LowerNarrowMask

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-- Check that no trailing `constImm` before a jump writes the helper's ABI out-pointer, and that
    every intermediate cursor location in the suffix avoids pending inline resumes. -/
def checkJmpConstABISafe (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match LowerControl.blockAt ctx n n.irLoc.blockId with
  | none => false
  | some blk =>
    let outOk := match modeOf ctx n.irLoc.helperLabel? with
      | none => true
      | some sg =>
        (blk.stmts.toList.drop n.irLoc.stmtIdx).all fun
          | .constImm d _ => d != sg.out
          | _ => true
    let pendOk := (List.range (blk.stmts.size - n.irLoc.stmtIdx + 1)).all fun off =>
      pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + off }
    outOk && pendOk

/-- Narrow-fact node checker for arg-pack / join masks and constant-equivalent register jumps. -/
def checkNarrowNodeCertWith (outs : List OutSlotSummary) (nf : NarrowFactsCert)
    (ctx : LowerCtx) (n : LowerNode) : Bool :=
  if nf.isEmpty then false else
  match n.rule with
  | .val =>
    let fs := regFactsAtLocNarrowWith outs ctx.target nf n.irLoc
    LowerValue.checkReuseWithFacts fs ctx n
  | .scalar =>
    let fs := regFactsAtLocNarrowWith outs ctx.target nf n.irLoc
    LowerWidenZeroStep.checkWidenZeroStepWithFacts fs ctx n ||
      ScalarLift.checkFactsWithFactList fs false ctx n ||
      ScalarLift.checkFactsWithFactList fs true ctx n
  | .control =>
    match n.srcCode with
    | .jmp j args =>
      let fs := regFactsAtLocNarrowWith outs ctx.target nf n.irLoc
      LowerControl.checkJmpZeroFacts fs ctx n j args ||
        (LowerControl.checkJmpFacts fs ctx n j args &&
          OrdinaryLift.checkJumpSafe ctx n &&
          pendingNotAt ctx n.kont.site n.irLoc) ||
        (LowerControl.checkJmpConstFacts fs ctx n j args &&
          OrdinaryLift.checkJumpSafe ctx n &&
          checkJmpConstABISafe ctx n)
    | _ => false
  | .inline =>
    let fs := regFactsAtLocNarrowWith outs ctx.target nf n.irLoc
    InlineLift.checkJoinedStepReturnFacts fs ctx n
  | _ => false

def checkNarrowNodeCert (nf : NarrowFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkNarrowNodeCertWith (helperOutSummaries ctx.target nf) nf ctx n

def checkJmpConstABISafeWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match LowerControl.blockAt ctx n n.irLoc.blockId with
  | none => false
  | some blk =>
    let outOk := match tbl.modeOf n.irLoc.helperLabel? with
      | none => true
      | some sg =>
        (blk.stmts.toList.drop n.irLoc.stmtIdx).all fun
          | .constImm d _ => d != sg.out
          | _ => true
    let pendOk := (List.range (blk.stmts.size - n.irLoc.stmtIdx + 1)).all fun off =>
      pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + off }
    outOk && pendOk

theorem checkJmpConstABISafeWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkJmpConstABISafeWith (buildABITables ctx) ctx n = checkJmpConstABISafe ctx n := by
  unfold checkJmpConstABISafeWith checkJmpConstABISafe
  simp only [ABITables.modeOf_build]

def checkNarrowNodeCertWithTbl (tbl : ABITables) (outs : List OutSlotSummary)
    (nf : NarrowFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  if nf.isEmpty then false else
  match n.rule with
  | .val =>
    let fs := regFactsAtLocNarrowWith outs ctx.target nf n.irLoc
    LowerValue.checkReuseWithFacts fs ctx n
  | .scalar =>
    let fs := regFactsAtLocNarrowWith outs ctx.target nf n.irLoc
    LowerWidenZeroStep.checkWidenZeroStepWithFacts fs ctx n ||
      ScalarLift.checkFactsWithFactListTbl tbl fs false ctx n ||
      ScalarLift.checkFactsWithFactListTbl tbl fs true ctx n
  | .control =>
    match n.srcCode with
    | .jmp j args =>
      let fs := regFactsAtLocNarrowWith outs ctx.target nf n.irLoc
      LowerControl.checkJmpZeroFacts fs ctx n j args ||
        (LowerControl.checkJmpFacts fs ctx n j args &&
          OrdinaryLift.checkJumpSafeWith tbl ctx n &&
          pendingNotAt ctx n.kont.site n.irLoc) ||
        (LowerControl.checkJmpConstFacts fs ctx n j args &&
          OrdinaryLift.checkJumpSafeWith tbl ctx n &&
          checkJmpConstABISafeWith tbl ctx n)
    | _ => false
  | .inline =>
    let fs := regFactsAtLocNarrowWith outs ctx.target nf n.irLoc
    InlineLift.checkJoinedStepReturnFactsWith tbl fs ctx n
  | _ => false

theorem checkNarrowNodeCertWithTbl_build (outs : List OutSlotSummary) (nf : NarrowFactsCert)
    (ctx : LowerCtx) (n : LowerNode) :
    checkNarrowNodeCertWithTbl (buildABITables ctx) outs nf ctx n =
      checkNarrowNodeCertWith outs nf ctx n := by
  unfold checkNarrowNodeCertWithTbl checkNarrowNodeCertWith
  simp only [ScalarLift.checkFactsWithFactListTbl_build, OrdinaryLift.checkJumpSafeWith_build,
    checkJmpConstABISafeWith_build, InlineLift.checkJoinedStepReturnFactsWith_build]

def checkNarrowNode (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkNarrowNodeCert (computeNarrowFacts ctx.target) ctx n

/-- Complete syntax dispatcher with precomputed register and narrow-mask facts. -/
def validateLowerNodeABICert (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx)
    (n : LowerNode) : Bool :=
  (match n.rule with
  | .val => LowerValue.checkValue ctx n || LowerValue.checkReuseCert rf ctx n
  | .layout => LowerBoolMaterialize.checkBoolCtorMaterialize ctx n ||
      (LowerLayout.checkLayout ctx n || checkLayoutABI ctx n)
  | .scalar => LowerScalar.checkScalar ctx n || LowerScalar.checkScalarFactsCertAll rf ctx n
  | .arith => false
  | .mem => LowerMemory.checkMemory ctx n ||
      LowerStackAlloc.checkStackAllocNodeCert rf ctx n
  | .syscall => LowerEffects.checkSyscall ctx n
  | .rodata => LowerRodata.checkRodataGet ctx n
  | .control => LowerControl.checkControl ctx n
  | .ret => LowerReturn.checkReturn ctx n ||
      LowerReturn.checkReturnFacts (atLoc ctx.target rf n.irLoc) ctx n
  | .zeroFold => LowerFold.checkZeroFold ctx n
  | .inline =>
      (LowerInline.checkInline ctx n || LowerInline.checkTailCall ctx n ||
      InlineLift.checkTailCall ctx n ||
      LowerInline.checkInlineRet ctx n || InlineLift.checkInlineRet ctx n ||
      ScopedInlineLift.checkInlineBody ctx n || ScopedInlineLift.checkInlineLoopEntry ctx n ||
      LowerTailWrapper.checkTailWrapper ctx n || LowerScalarJoin.checkScalarJoinReturn ctx n ||
      LowerPairJoinReturn.checkPairJoinReturn ctx n ||
      LowerStructJoinReturn.checkStructJoinReturn ctx n) ||
      InlineLift.checkBoolJoinedStepReturn ctx n (atLoc ctx.target rf n.irLoc) ||
      LowerScalarJoin.checkScalarBoolJoinReturn (atLoc ctx.target rf n.irLoc) ctx n
  | .helperCall => checkScalarizedOkResume ctx n || checkScalarHelperPrefix ctx n || checkFallibleCall ctx n
  | .helperRet => LowerHelpers.checkHelperReturn ctx n
  | .argPack => checkArgPack ctx n
  | .fallibleRet =>
    checkFallibleReturnWithFacts (atLoc ctx.target rf n.irLoc) ctx n ||
      checkScalarizedOkReturn ctx n (atLoc ctx.target rf n.irLoc)
  | .arithDiamond => LowerArithmetic.checkArithmeticDiamond ctx n) ||
  checkNarrowNodeCert nf ctx n

/-- Complete syntax dispatcher. The ABI composition below checks which lifts are available. -/
def validateLowerNodeABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  validateLowerNodeABICert (computeRegFacts ctx.target) (computeNarrowFacts ctx.target) ctx n

/-- Complete syntax dispatcher using precomputed `ABITables` and out-slot summaries. -/
def validateLowerNodeABICertWithTbl (tbl : ABITables) (outs : List OutSlotSummary)
    (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (match n.rule with
  | .val => LowerValue.checkValue ctx n || LowerValue.checkReuseCert rf ctx n
  | .layout => LowerBoolMaterialize.checkBoolCtorMaterialize ctx n ||
      (LowerLayout.checkLayout ctx n || checkLayoutABI ctx n)
  | .scalar => LowerScalar.checkScalar ctx n || LowerScalar.checkScalarFactsCertAll rf ctx n
  | .arith => false
  | .mem => LowerMemory.checkMemory ctx n ||
      LowerStackAlloc.checkStackAllocNodeCert rf ctx n
  | .syscall => LowerEffects.checkSyscall ctx n
  | .rodata => LowerRodata.checkRodataGet ctx n
  | .control => LowerControl.checkControl ctx n
  | .ret => LowerReturn.checkReturn ctx n ||
      LowerReturn.checkReturnFacts (atLoc ctx.target rf n.irLoc) ctx n
  | .zeroFold => LowerFold.checkZeroFold ctx n
  | .inline =>
      (LowerInline.checkInline ctx n || LowerInline.checkTailCall ctx n ||
      InlineLift.checkTailCall ctx n ||
      LowerInline.checkInlineRet ctx n || InlineLift.checkInlineRetWith tbl ctx n ||
      ScopedInlineLift.checkInlineBody ctx n || ScopedInlineLift.checkInlineLoopEntry ctx n ||
      LowerTailWrapper.checkTailWrapper ctx n || LowerScalarJoin.checkScalarJoinReturn ctx n ||
      LowerPairJoinReturn.checkPairJoinReturn ctx n ||
      LowerStructJoinReturn.checkStructJoinReturn ctx n) ||
      InlineLift.checkBoolJoinedStepReturnWith tbl ctx n (atLoc ctx.target rf n.irLoc) ||
      LowerScalarJoin.checkScalarBoolJoinReturn (atLoc ctx.target rf n.irLoc) ctx n
  | .helperCall => checkScalarizedOkResumeWith tbl ctx n || checkScalarHelperPrefix ctx n ||
      checkFallibleCallWith tbl.modes ctx n
  | .helperRet => LowerHelpers.checkHelperReturn ctx n
  | .argPack => checkArgPackWith tbl.modes ctx n
  | .fallibleRet =>
    checkFallibleReturnWithFactsMode tbl.modes (atLoc ctx.target rf n.irLoc) ctx n ||
      checkScalarizedOkReturnWith tbl ctx n (atLoc ctx.target rf n.irLoc)
  | .arithDiamond => LowerArithmetic.checkArithmeticDiamond ctx n) ||
  checkNarrowNodeCertWithTbl tbl outs nf ctx n

theorem validateLowerNodeABICertWithTbl_build (rf : RegFactsCert) (nf : NarrowFactsCert)
    (ctx : LowerCtx) (n : LowerNode) :
    validateLowerNodeABICertWithTbl (buildABITables ctx) (helperOutSummaries ctx.target nf)
      rf nf ctx n = validateLowerNodeABICert rf nf ctx n := by
  unfold validateLowerNodeABICertWithTbl validateLowerNodeABICert checkNarrowNodeCert
  have hmodes : (buildABITables ctx).modes = buildModeTable ctx := rfl
  simp only [hmodes, InlineLift.checkInlineRetWith_build,
    InlineLift.checkBoolJoinedStepReturnWith_build, checkScalarizedOkResumeWith_build,
    checkFallibleCallWith_buildModeTable, checkArgPackWith_buildModeTable,
    checkFallibleReturnWithFactsMode_buildModeTable, checkScalarizedOkReturnWith_build,
    checkNarrowNodeCertWithTbl_build]

/-! Cursor-aware composition keeps intermediate memory exact and records both host cursors.
The explicit frontier obligation concerns source reachability, rather than a semantic conclusion. -/
namespace Cursor
open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerObservation LowerCertificate
open CompileProofs LowerIRBridge LowerProofs ProgramRefinement
open LowerStackAlloc LowerStackAlloc.Cursor

theorem ordinary {ctx n}
    (hsim : NodeSimulationWith (withFacts PlainK) LowerEndToEnd.EmptyPrivate ctx n)
    (hsafe : SafeCode n.srcCode) :
    SimulationFacts ctx n :=
  LowerCursorABILift.cursor_ordinary_with_kont hsim hsafe

end Cursor
namespace Cursor
open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerObservation LowerCertificate
open CompileProofs LowerIRBridge LowerProofs ProgramRefinement LowerValue SBPF Proofs
open LowerStackAlloc LowerStackAlloc.Cursor


theorem negative_offset {site : Site} (h : site.off.toInt = -(align8 site.bytes : Int)) :
    signExt16 site.off + UInt64.ofNat (align8 site.bytes) = 0 := by
  rw [LowerHelperABI.signExt16_ofInt, h]
  have he (n : Nat) : UInt64.ofInt (n : Int) = UInt64.ofNat n := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.ofInt, UInt64.toNat_ofNat']
    change ((n : Int) % ((2 ^ 64 : Nat) : Int)).toNat % 2 ^ 64 = n % 2 ^ 64
    rw [← Int.natCast_emod]
    change (n % 2 ^ 64) % 2 ^ 64 = n % 2 ^ 64
    exact Nat.mod_mod _ _
  rw [UInt64.ofInt_neg, he, UInt64.add_comm, ← UInt64.sub_eq_add_neg, UInt64.sub_self]

theorem site_code {ctx n site} (h : nodeSite? ctx n = some site) :
    ∃ dst sizeAtom stateAtom bytes body, n.srcCode = .letBind dst
      (.app `LeanSVM.rawStackAlloc [sizeAtom, stateAtom]) body ∧
      allocSize? (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc)
        n.varMap sizeAtom = some bytes ∧
      allocErased n.varMap stateAtom = true ∧ site.bytes = bytes.toNat := by
  unfold nodeSite? nodeSiteWithFacts? at h
  split at h
  next var fn sizeAtom stateAtom body he =>
    split at h
    next => contradiction
    next hf =>
      have hefn : fn = `LeanSVM.rawStackAlloc := by simpa using hf
      subst fn
      split at h
      next => contradiction
      next herased =>
        have he' : allocErased n.varMap stateAtom = true := by simpa using herased
        simp only [Bind.bind, Option.bind] at h
        split at h
        next => contradiction
        next bytes hsize =>
          dsimp only at h
          split at h
          next => contradiction
          next f hfun =>
            dsimp only at h
            split at h
            next => contradiction
            next b hb =>
              dsimp only at h
              split at h
              next d off rest hstmts =>
                cases h
                exact ⟨var, sizeAtom, stateAtom, bytes, body, he, hsize, he', rfl⟩
              next => contradiction
  next => contradiction

end Cursor
namespace Cursor
open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerObservation LowerCertificate
open CompileProofs LowerIRBridge LowerProofs ProgramRefinement LowerValue SBPF Proofs
open LowerStackAlloc LowerStackAlloc.Cursor

theorem site_tail {ctx n site dst sizeAtom stateAtom body} {ic : IRCursor} {blk : Block}
    (hcode : n.srcCode = .letBind dst
      (.app `LeanSVM.rawStackAlloc [sizeAtom, stateAtom]) body)
    (hs : nodeSite? ctx n = some site)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hstmts : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) :
    ∃ rest, ic.stmts = .stackAddr site.dst site.off :: rest ∧
      rest = blk.stmts.toList.drop (n.irLoc.stmtIdx + 1) := by
  obtain ⟨_, _, _, bytes, _, hc, hsize, herased, _⟩ := site_code hs
  cases hcode.symm.trans hc
  unfold nodeSite? nodeSiteWithFacts? at hs
  simp only [hcode, bne_self_eq_false, Bool.false_eq_true, ite_false,
    herased, Bool.not_true, hsize, hf, Bind.bind, Option.bind] at hs
  rw [← hb, hblk] at hs
  dsimp only at hs
  cases ht : blk.stmts.toList.drop n.irLoc.stmtIdx with
  | nil => simp [ht] at hs
  | cons stmt rest =>
    cases stmt
    all_goals simp only [ht] at hs
    all_goals try contradiction
    next d off =>
      cases hs
      refine ⟨rest, hstmts.trans ht, ?_⟩
      rw [List.drop_add_one_eq_tail_drop, ht]
      rfl

def checkAllocCert (rf : RegFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkStackAllocNodeCert rf ctx n && n.callDepth?.isSome

def checkAlloc (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkAllocCert (computeRegFacts ctx.target) ctx n

theorem allocation {ctx n} (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkAlloc ctx n = true) : SimulationFacts ctx n := by
  obtain ⟨hcheck, hdepth⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨dst, fn, args, body, j, site, f, s, hcode, hsucc, hsite, hfunc, hnode,
    hl, hfn, hdecl, hbody, hpres⟩ := checkStackAllocNode_sound hcheck
  obtain ⟨dst', sizeAtom, stateAtom, bytes, body', hcode', hsize, herased, hbytes⟩ := site_code hsite
  cases hcode.symm.trans hcode'
  obtain ⟨hloc, hflow, hjps, hjprot, hout, hresult, hvars⟩ := hpres
  have hinst : checkStackAllocSites ctx.target f site
      (funcAllocSites (computeRegFacts ctx.target) ctx n) (.stackAddr site.dst site.off) = true := by
    simp [checkStackAllocSites, hl]
  intro ks x ms ic cs hr hready
  obtain ⟨code, env, k, mc, hms, hcursor, hr⟩ := hr
  obtain ⟨c, e, kont, mach, he, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
    hm, hh, hsp, hro, hv, hj⟩ := hr
  cases he
  have hhere : FactsHold (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ic.st :=
    cursor_atLoc (hk.2 ic List.mem_cons_self) hf hb hblk hstmts
  have hargs : evalAtoms env [sizeAtom, stateAtom] =
      some [.scalar (UInt64.ofNat site.bytes), .erased] := by
    rw [hbytes, UInt64.ofNat_toNat]
    exact allocArgs_evalAtoms hsize herased hhere hv
  have hff : f = ic.func := Option.some.inj (hfunc.symm.trans hf)
  subst f
  obtain ⟨rest, htail, hrest⟩ := site_tail hcode hsite hf hb hblk hstmts
  obtain ⟨d, hd'⟩ := Option.isSome_iff_exists.mp hdepth
  have hfront : Frontier site mc ic.st := by
    unfold Frontier
    rw [hready code env k mc hms n hn hc.symm site hsite d hd' hcheck, hsp, hd d hd']
  let cursor := AllocationCursor.mk mc.sp mc.host.stackSp ic.env.stackSp
  have hop := stackAlloc_simulationABI_sites hinst ctx.rodata cursor mc ic ⟨hcursor, hfront⟩
  dsimp only at hop
  let ptr := ic.st.stackPtr + signExt16 site.off
  let ic' : IRCursor := { ic with stmts := rest, st := ic.st.setVReg site.dst ptr }
  have hseg : IRSegs ctx.target ic ic' := .single (.plain htail rfl hop.1)
  subst ms
  rw [hc, hcode]
  refine ⟨?_, ?_⟩
  · intro y hs
    cases hs
  · intro code' env' k' mc' hs
    cases hs with
    | letVal heval =>
      rename_i val
      have heval' : RhsOut.val (okVal (.scalar ptr))
          { mc with sp := ptr, host := { mc.host with stackSp := ptr } } =
            RhsOut.val val mc' := by
        simp only [evalRhs, hargs, hdecl] at heval
        change evalMemPrim ctx.rodata `LeanSVM.rawStackAlloc
          [.scalar (UInt64.ofNat site.bytes), .erased] mc = _ at heval
        exact hop.2.1.symm.trans heval
      cases heval'
      refine ⟨j, by simp [hsucc], s, ks, ic', cs, hnode, StackSegs.of_segs hseg cs, ?_⟩
      apply rel_of_rebased
      refine ⟨body, _, k, _, rfl, hbody.symm, ⟨hflow.move hk.1 hseg, StackSegs_preserves_facts
          (compute_checked ctx.target) (StackSegs.of_segs hseg cs) hk.2⟩, hflow.depth hd,
        ?_, ?_, ⟨blk, hblk, ?_⟩, hm, ?_, hsp, hro, ?_, ?_⟩
      · simpa [hloc, IRLoc.func?, ic'] using hf
      · simpa [hloc, ic'] using hb
      · simpa [hloc, ic'] using hrest
      · exact hh
      · intro p hp
        by_cases heq : p.1 = dst
        · have hrep := hvars p hp
          simp only [heq, ite_true] at hrep
          refine ⟨okVal (.scalar ptr), by simp [MonoEnv.bind, heq], ?_⟩
          simp [hrep, okVal, VarRep.Matches, VarRep.MatchesList, ic', IRState.setVReg]
        · have hsave := hvars p hp
          simp only [heq, ite_false] at hsave
          obtain ⟨v, he, hm⟩ := hv p hsave.1
          exact ⟨v, by simpa [MonoEnv.bind, heq] using he,
            matches_write _ _ _ _ _ hsave.2 hm⟩
      · exact jp_write hjprot (jp_subset hjps hj) ptr
    | letCall heval =>
      simp only [evalRhs, hargs, hdecl] at heval
      change evalMemPrim ctx.rodata `LeanSVM.rawStackAlloc
        [.scalar (UInt64.ofNat site.bytes), .erased] mc = _ at heval
      rw [source_allocation] at heval
      contradiction

end Cursor
namespace Cursor
open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerObservation LowerCertificate
open CompileProofs LowerIRBridge LowerProofs ProgramRefinement LowerValue SBPF Proofs
open LowerStackAlloc LowerStackAlloc.Cursor

def TerminalWith (K : KontSpec) (ctx : LowerCtx) (n : LowerNode) : Prop :=
  ∀ ks x ms ic cs, RelWith K ctx n ks x ms ic cs → ∀ y,
    MonoStepStar ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target (bottom ic cs) ic' ∧
        ic'.Ret z.retCode z.finalMem z.finalHost ∧ CursorObsEq { x with privateRegion := fun _ => False } y z

abbrev Terminal := TerminalWith PlainK
abbrev TerminalFacts := TerminalWith (withFacts PlainK)

theorem halt_nil {K : KontSpec} (hempty : EmptyOK K) {ctx n ks x ms ic cs y}
    (hr : RelWith K ctx n ks x ms ic cs)
    (hs : MonoStep ctx.source ctx.rodata ms (.halted y)) : ks = [] ∧ cs = [] := by
  obtain ⟨code, env, k, mc, hms, _, hr⟩ := hr
  obtain ⟨c, e, kont, mach, he, _, hk, _⟩ := hr
  cases he
  subst ms
  cases hs
  exact hempty hk

theorem star {K : KontSpec} (hempty : EmptyOK K) (ctx : LowerCtx)
    (hsim : ∀ n ∈ ctx.cert.nodes.toList, SimulationWith K ctx n ∨ TerminalWith K ctx n) :
    ∀ {ms t}, MonoStepStar ctx.source ctx.rodata ms t →
      ∀ y, t = .halted y → ∀ n ks x ic cs,
        n ∈ ctx.cert.nodes.toList → RelWith K ctx n ks x ms ic cs →
        StackGood ctx.target (ic :: cs) →
        (∀ s, MonoStepStar ctx.source ctx.rodata ms s → AllocationReady ctx x s) →
        ∃ ic' z, IRSegs ctx.target (bottom ic cs) ic' ∧
          ic'.Ret z.retCode z.finalMem z.finalHost ∧ CursorObsEq { x with privateRegion := fun _ => False } y z := by
  intro ms t hstar
  induction hstar with
  | refl s =>
    intro y he n ks x ic cs hn hr _ _
    obtain ⟨code, env, k, mc, hms, _⟩ := hr
    rw [hms] at he
    cases he
  | @step a b c hs hrest ih =>
    intro y he n ks x ic cs hn hr hg hinv
    rcases hsim n hn with hsim | hterm
    · have hnSim := hsim ks x a ic cs hr (hinv a (.refl _))
      cases b with
      | halted o =>
        have ho : o = y := by
          cases hrest with
          | refl => injection he
          | step h _ => cases h
        subst o
        obtain ⟨_, hcs⟩ := halt_nil hempty hr hs
        subst cs
        exact hnSim.1 y hs
      | trapped =>
        cases hrest with
        | refl => cases he
        | step h _ => cases h
      | running code env k mc =>
        obtain ⟨j, _, n', ks', ic', cs', hn', hseg, hr'⟩ := hnSim.2 code env k mc hs
        have hmem : n' ∈ ctx.cert.nodes.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn')
        obtain ⟨hg', hbot⟩ := hseg.good_bottom hg
        obtain ⟨last, z, hrun, hret, ho⟩ := ih y he n' ks' x ic' cs' hmem hr' hg'
          (fun s h => hinv s (.step hs h))
        exact ⟨last, z, (hbot ic cs ic' cs' rfl rfl).trans hrun, hret, ho⟩
    · subst c
      exact hterm ks x a ic cs hr y (.step hs hrest)

theorem relWith_of_exact {K : KontSpec} {ctx n ks x ms ic cs}
    (hr : StateRelWith K ctx n ks { x with privateRegion := fun _ => False } ms ic cs) :
    RelWith K ctx n ks x ms ic cs := by
  obtain ⟨code, env, k, mc, hms, hrest⟩ := hr
  have hr : StateRelWith K ctx n ks { x with privateRegion := fun _ => False }
      (.running code env k mc) ic cs := ⟨code, env, k, mc, rfl, hrest⟩
  obtain ⟨hc, hk, hd, hf, hb, hblk, hm, hh, hsp, hro, hv, hj⟩ := hrest
  have he : rebaseMach ic.env.stackSp mc = mc := by
    unfold rebaseMach
    rw [hh]
  subst ms
  apply rel_of_rebased
  rw [he]
  exact hr

theorem rel_of_exact {ctx n ks x ms ic cs}
    (hr : StateRel ctx n ks { x with privateRegion := fun _ => False } ms ic cs) :
    Rel ctx n ks x ms ic cs := relWith_of_exact hr

theorem relFacts_of_exact {ctx n ks x ms ic cs}
    (hr : StateRelWith (withFacts PlainK) ctx n ks { x with privateRegion := fun _ => False } ms ic cs) :
    RelFacts ctx n ks x ms ic cs := relWith_of_exact hr

theorem composeWith {K : KontSpec} (hempty : EmptyOK K) (ctx : LowerCtx) (he : EntryRelWith K ctx)
    (hsim : ∀ n ∈ ctx.cert.nodes.toList, SimulationWith K ctx n ∨ TerminalWith K ctx n)
    (x : Input)
    (hinv : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      AllocationReady ctx x s) :
    LowerScratchObs.LowerRefinesCursorAt LowerScratchObs.EmptyPrivate ctx.source ctx.rodata ctx.target x := by
  intro y hy
  unfold MonoHalts at hy
  generalize hinit : MonoState.init ctx.source x = s at hy hinv
  cases s with
  | halted o =>
    unfold MonoState.init at hinit
    split at hinit
    · split at hinit
      all_goals cases hinit
    · cases hinit
  | trapped =>
    cases hy with
    | step h _ => cases h
  | running code env k mc =>
    obtain ⟨blk, hb, n, hn, hr⟩ := he { x with privateRegion := fun _ => False } code env k mc hinit
    have hm : n ∈ ctx.cert.nodes.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn)
    obtain ⟨last, z, hrun, hret, ho⟩ := star hempty ctx hsim hy y rfl n [] x _ [] hm
      (relWith_of_exact hr) True.intro hinv
    refine ⟨z, irRun_to_halts ⟨blk, hb, last, hrun, hret⟩, ho.1, ho.2.1, ?_⟩
    intro a _
    exact ho.2.2 a (fun h => h)

abbrev compose := composeWith (K := PlainK) plain_empty
abbrev composeFacts := composeWith (K := withFacts PlainK) (withFacts_empty plain_empty)

end Cursor
namespace Cursor
open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerObservation LowerCertificate
open CompileProofs LowerIRBridge LowerProofs ProgramRefinement LowerValue SBPF Proofs
open LowerStackAlloc LowerStackAlloc.Cursor

def checkFoldedReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode, n.irLoc.func? ctx.target with
  | .letBind addr (.app `UInt64.add [p, .lit (.uint64 offset)])
      (.letBind loaded (.app `LeanSVM.rawLoadU64 [.var arg, .erased])
        (.letBind out (.proj 0 result) (.ret returned))), some f =>
    match findBlock? f.blocks.toList n.irLoc.blockId with
    | none => false
    | some b => match b.stmts.toList.drop n.irLoc.stmtIdx, b.term with
      | [.load .b8 rd base off], .ret r =>
        decide (arg = addr ∧ result = loaded ∧ returned = out ∧ r = rd ∧
          offset = signExt16 off ∧ ValueRel n.varMap p (.reg base) ∧
          findDecl ctx.source `UInt64.add = none ∧
          findDecl ctx.source `LeanSVM.rawLoadU64 = none ∧
          n.kont = .direct none ∧ n.callDepth? = some 0)
      | _, _ => false
  | _, _ => false

theorem foldedReturn_sound {ctx n} (h : checkFoldedReturn ctx n = true) : TerminalFacts ctx n := by
  unfold checkFoldedReturn at h
  split at h
  next addr p offset loaded arg out result returned f hcode hf =>
    split at h
    next => contradiction
    next b hblk =>
      split at h
      next rd base off r hstmts hterm =>
        simp only [decide_eq_true_eq] at h
        obtain ⟨rfl, rfl, rfl, rfl, hoff, hp, hadd, hload, hkont, hdepth⟩ := h
        intro ks x ms ic cs hr y hy
        obtain ⟨code, env, k, mc, hms, hcursor, hr⟩ := hr
        obtain ⟨c, e, kont, mach, he, hc, hk, hd, hf', hb, ⟨blk, hblk', hss⟩,
          hm, hh, hsp, hro, hv, hj⟩ := hr
        cases he
        have hks : ks = [] := List.length_eq_zero_iff.mp (hd 0 hdepth)
        subst ks
        have hk := hk.1
        change KontRel _ _ _ n.kont _ _ _ at hk
        rw [hkont] at hk
        cases hk with
        | nil =>
          have hfunc : f = ic.func := Option.some.inj (hf.symm.trans hf')
          subst f
          rw [← hb] at hblk
          have hb' : b = blk := Option.some.inj (hblk.symm.trans hblk')
          subst b
          obtain ⟨v, heval, hmatch⟩ := value_sound hv hp
          cases v
          all_goals try contradiction
          next ptr =>
            have hptr : ic.st.vregs base = ptr := hmatch
            have hmem : mc.mem = ic.st.mem := funext (fun a => hm a (fun h => h))
            let value := loadBytes mc.mem (ptr + offset) .b8
            have hsource : MonoStepStar ctx.source ctx.rodata ms
                (.halted ⟨value, mc.mem, mc.host⟩) := by
              rw [hms, hc, hcode]
              refine .step (.letVal (x := .scalar (ptr + offset)) (mc' := mc) ?_) ?_
              · have ha : evalAtoms env [p, .lit (.uint64 offset)] =
                    some [.scalar ptr, .scalar offset] := by
                  simp only [evalAtoms]
                  rw [heval]
                  rfl
                simp only [evalRhs, ha, hadd]
                change RhsOut.val (.scalar ((ptr + offset) &&& 18446744073709551615)) mc = _
                rw [LowerScalar.and_ones]
              refine .step (.letVal (x := okVal (.scalar value)) (mc' := mc) ?_) ?_
              · simp only [evalRhs, evalAtoms, evalAtom, MonoEnv.bind, hload, ↓reduceIte]
                rfl
              refine .step (.letVal (x := .scalar value) (mc' := mc) ?_) ?_
              · simp [evalRhs, MonoEnv.bind, okVal]
              exact .step (.retTop (by simp [MonoEnv.bind, entryCode])) (.refl _)
            have hy' := monoStepStar_deterministic_halted hy hsource
            subst y
            let ic' : IRCursor := { ic with stmts := [], st := ic.st.setVReg r value }
            have hseg : IRSegs ctx.target ic ic' := by
              apply IRSegs.single
              apply IRStep.plain (hss.trans hstmts) rfl
              simp only [evalIRStmt, hptr, ← hoff, ← hmem]
              rfl
            refine ⟨ic', ⟨value, ic.st.mem, ic.env⟩, hseg, ?_, rfl, ?_, ?_⟩
            · refine ⟨rfl, blk, hblk', ?_, rfl, rfl⟩
              simp [hterm, evalIRTerm, ic', IRState.setVReg]
            · have h := congrArg observeHost hh
              exact h.symm
            · intro a _
              exact congrFun hmem a
      next => contradiction
  next => contradiction

end Cursor
namespace Cursor
open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerObservation LowerCertificate
open CompileProofs LowerIRBridge LowerProofs ProgramRefinement LowerValue SBPF Proofs
open LowerStackAlloc LowerStackAlloc.Cursor

def checkNodeOrdinaryCert (rf : RegFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkAllocCert rf ctx n || (decide (SafeCode n.srcCode) && LowerEndToEnd.validateLowerNode ctx n) ||
    checkFoldedReturn ctx n

def checkNodeOrdinary (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkNodeOrdinaryCert (computeRegFacts ctx.target) ctx n

theorem ordinaryNode_sound {ctx n} (hn : n ∈ ctx.cert.nodes.toList) (h : checkNodeOrdinary ctx n = true) :
    SimulationFacts ctx n ∨ TerminalFacts ctx n := by
  obtain ha | hf := Bool.or_eq_true_iff.mp h
  · obtain ha | ho := Bool.or_eq_true_iff.mp ha
    · exact Or.inl (allocation hn ha)
    · obtain ⟨hsafe, hold⟩ := Bool.and_eq_true_iff.mp ho
      exact Or.inl (ordinary (lift_simulation (compute_checked ctx.target)
        (LowerEndToEnd.validateLowerNode_sound ctx n hold)) (of_decide_eq_true hsafe))
  · exact Or.inr (foldedReturn_sound hf)

def checkNodeCert (rf : RegFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkNodeOrdinaryCert rf ctx n || LowerValue.checkReuseCert rf ctx n ||
    (decide (SafeCode n.srcCode) && LowerScalar.checkScalarFactsCertAll rf ctx n)

def checkNode (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkNodeCert (computeRegFacts ctx.target) ctx n

theorem checkNode_sound {ctx n} (hn : n ∈ ctx.cert.nodes.toList) (h : checkNode ctx n = true) :
    SimulationFacts ctx n ∨ TerminalFacts ctx n := by
  obtain ho | hf := Bool.or_eq_true_iff.mp h
  · have h := ho
    obtain ho | hr := Bool.or_eq_true_iff.mp h
    · exact ordinaryNode_sound hn ho
    · apply Or.inl
      apply ordinary (reuse_simulation (K := PlainK) (fun hloc hflow hk => ?_) hr)
      · simp only [checkReuseCert, checkReuseWithFacts] at hr
        split at hr
        next dst atom body j hcode _ => simp [hcode, SafeCode, SafeRhs]
        next => simp at hr
      · simpa only [PlainK, hflow.1] using hk
  · obtain ⟨hsafe, hf⟩ := Bool.and_eq_true_iff.mp hf
    exact Or.inl (ordinary (LowerScalar.checkScalarFacts_sound ctx n hf) (of_decide_eq_true hsafe))

def validateProgramCert (rf : RegFactsCert) (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) : Bool :=
  checkMonoProgram m && checkProgramCFG p && OptimizeProofs.certifyLoweredProg p &&
    checkRodataCert p p.rodataTables && LowerEndToEnd.checkRootBinding m ro p cert &&
    cert.nodes.toList.all (checkNodeCert rf ⟨m, ro, p, cert⟩)

def validateProgram (m : MonoProgram) (ro : MonoRodata) (p : Program) (cert : LowerCert) : Bool :=
  validateProgramCert (computeRegFacts p) m ro p cert

theorem validateProgram_sound_at {m ro p cert x}
    (h : validateProgram m ro p cert = true)
    (hr : ReachableFrontierAt ⟨m, ro, p, cert⟩ x) :
    LowerScratchObs.LowerRefinesCursorAt LowerScratchObs.EmptyPrivate m ro p x := by
  simp only [validateProgram, validateProgramCert, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hroot⟩, hnodes⟩ := h
  apply composeFacts ⟨m, ro, p, cert⟩
    (lift_entry (compute_checked p) (LowerEndToEnd.checkRootBinding_sound m ro p cert hroot)) ?_ x hr
  intro n hn
  exact checkNode_sound hn (hnodes n hn)

end Cursor

/-- The observation policy selects either the unchanged exact ABI gate or the cursor-aware gate. -/
def checkABICore (ctx : LowerCtx) (n : LowerNode)
    (policy : ObservationPolicy := .exactHost) : Bool :=
  match policy with
  | .allocationCursor => Cursor.checkNode ctx n
  | .exactHost =>
    match n.rule with
    | .val => checkValueABI ctx n
    | .layout => (LowerBoolMaterialize.checkBoolCtorMaterialize ctx n && checkActionABI ctx n) ||
        ((LayoutLift.checkLayoutLocal ctx n && checkActionABI ctx n) ||
        (checkBaseABI ctx n && checkLayoutABI ctx n))
    | .scalar => ScalarLift.check ctx n
    | .mem => MemoryLift.check ctx n
    | .helperCall => checkScalarizedOkResume ctx n || checkSuspendedCall ctx n ||
        checkFallibleCallLift ctx n ||
        (checkBaseABI ctx n && (checkScalarHelperCallABI ctx n || checkFallibleCall ctx n))
    | .helperRet => checkScalarReturnLift ctx n || (checkBaseABI ctx n && checkHelperReturnABI ctx n)
    | .argPack => checkSuspendedArgPackScalar ctx n || checkFallibleCallLift ctx n ||
        (checkBaseABI ctx n && checkArgPack ctx n)
    | .fallibleRet => checkScalarizedOkReturn ctx n || checkFallibleReturnLift ctx n ||
        (checkBaseABI ctx n && checkFallibleReturn ctx n)
    | .ret => checkBaseABI ctx n && LowerReturn.checkReturn ctx n
    | .control => checkControlABI ctx n
    | .zeroFold => OrdinaryLift.Fold.checkZeroFold ctx n
    | .arithDiamond => OrdinaryLift.Arithmetic.checkArithmeticDiamond ctx n
    | .rodata => OrdinaryLift.Rodata.checkRodataGet ctx n
    | .syscall => OrdinaryLift.Effects.check ctx n
    | .inline => InlineLift.checkInline ctx n || InlineLift.checkTailCall ctx n ||
        InlineLift.checkInlineRet ctx n || LowerTailWrapper.checkTailWrapper ctx n ||
        LowerScalarJoin.checkScalarJoinReturn ctx n ||
        LowerPairJoinReturn.checkPairJoinReturn ctx n ||
        LowerStructJoinReturn.checkStructJoinReturn ctx n
    | _ => false

def checkABICoreWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode)
    (policy : ObservationPolicy := .exactHost) : Bool :=
  match policy with
  | .allocationCursor => Cursor.checkNode ctx n
  | .exactHost =>
    match n.rule with
    | .val => checkValueABIWith tbl ctx n
    | .layout => (LowerBoolMaterialize.checkBoolCtorMaterialize ctx n &&
          checkActionABIWith tbl ctx n) ||
        ((LayoutLift.checkLayoutLocal ctx n && checkActionABIWith tbl ctx n) ||
        (checkBaseABIWith tbl ctx n && checkLayoutABI ctx n))
    | .scalar => ScalarLift.checkTbl tbl ctx n
    | .mem => MemoryLift.checkWith tbl ctx n
    | .helperCall => checkScalarizedOkResumeWith tbl ctx n || checkSuspendedCallWith tbl ctx n ||
        checkFallibleCallLiftWith tbl ctx n ||
        (checkBaseABIWith tbl ctx n &&
          (checkScalarHelperCallABIWith tbl ctx n || checkFallibleCallWith tbl.modes ctx n))
    | .helperRet => checkScalarReturnLiftWith tbl ctx n ||
        (checkBaseABIWith tbl ctx n && checkHelperReturnABIWith tbl ctx n)
    | .argPack => checkSuspendedArgPackScalarWith tbl ctx n ||
        checkFallibleCallLiftWith tbl ctx n ||
        (checkBaseABIWith tbl ctx n && checkArgPackWith tbl.modes ctx n)
    | .fallibleRet => checkScalarizedOkReturnWith tbl ctx n ||
        checkFallibleReturnLiftWith tbl ctx n ||
        (checkBaseABIWith tbl ctx n && checkFallibleReturnWith tbl.modes ctx n)
    | .ret => checkBaseABIWith tbl ctx n && LowerReturn.checkReturn ctx n
    | .control => checkControlABIWith tbl ctx n
    | .zeroFold => OrdinaryLift.Fold.checkZeroFold ctx n
    | .arithDiamond => OrdinaryLift.Arithmetic.checkArithmeticDiamondWith tbl ctx n
    | .rodata => OrdinaryLift.Rodata.checkRodataGet ctx n
    | .syscall => OrdinaryLift.Effects.checkWith tbl ctx n
    | .inline => InlineLift.checkInline ctx n || InlineLift.checkTailCall ctx n ||
        InlineLift.checkInlineRetWith tbl ctx n || LowerTailWrapper.checkTailWrapper ctx n ||
        LowerScalarJoin.checkScalarJoinReturn ctx n ||
        LowerPairJoinReturn.checkPairJoinReturn ctx n ||
        LowerStructJoinReturn.checkStructJoinReturn ctx n
    | _ => false

theorem checkABICoreWith_build (ctx : LowerCtx) (n : LowerNode)
    (policy : ObservationPolicy := .exactHost) :
    checkABICoreWith (buildABITables ctx) ctx n policy = checkABICore ctx n policy := by
  unfold checkABICoreWith checkABICore
  have hmodes : (buildABITables ctx).modes = buildModeTable ctx := rfl
  simp only [hmodes, checkValueABIWith_build, checkActionABIWith_build, checkBaseABIWith_build,
    ScalarLift.checkTbl_build, MemoryLift.checkWith_build, checkScalarizedOkResumeWith_build,
    checkSuspendedCallWith_build, checkFallibleCallLiftWith_build,
    checkScalarHelperCallABIWith_build, checkFallibleCallWith_buildModeTable,
    checkScalarReturnLiftWith_build, checkHelperReturnABIWith_build,
    checkSuspendedArgPackScalarWith_build, checkArgPackWith_buildModeTable,
    checkScalarizedOkReturnWith_build, checkFallibleReturnLiftWith_build,
    checkFallibleReturnWith_buildModeTable, checkControlABIWith_build,
    OrdinaryLift.Arithmetic.checkArithmeticDiamondWith_build,
    OrdinaryLift.Effects.checkWith_build, InlineLift.checkInlineRetWith_build]

theorem checkABICore_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true) (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkABICore ctx n = true) : NodeSimulationABI ctx n := by
  cases hr : n.rule with
  | val => exact checkValueABI_sound ctx n (by simpa [checkABICore, hr] using h)
  | layout =>
    have hl : (LowerBoolMaterialize.checkBoolCtorMaterialize ctx n && checkActionABI ctx n) ||
        ((LayoutLift.checkLayoutLocal ctx n && checkActionABI ctx n) ||
          (checkBaseABI ctx n && checkLayoutABI ctx n)) = true := by
      simpa [checkABICore, hr] using h
    obtain hbool | hl := Bool.or_eq_true_iff.mp hl
    · exact BoolCtorLift.checkBoolCtorMaterialize_sound ctx n (Bool.and_eq_true_iff.mp hbool)
    · obtain hlocal | hctor := Bool.or_eq_true_iff.mp hl
      · exact LayoutLift.sound ctx n (Bool.and_eq_true_iff.mp hlocal)
      · obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hctor
        exact base_simulation hg (scratch_simulation (checkLayoutABI_sound ctx n hc))
  | scalar => exact ScalarLift.check_sound ctx n (by simpa [checkABICore, hr] using h)
  | mem => exact MemoryLift.sound ctx n (by simpa [checkABICore, hr] using h)
  | helperCall =>
    have hc : ((checkScalarizedOkResume ctx n || checkSuspendedCall ctx n) ||
        checkFallibleCallLift ctx n) ||
        (checkBaseABI ctx n && (checkScalarHelperCallABI ctx n || checkFallibleCall ctx n)) = true := by
      simpa [checkABICore, hr] using h
    obtain hlift | hc := Bool.or_eq_true_iff.mp hc
    · obtain h0 | hfl := Bool.or_eq_true_iff.mp hlift
      · obtain hok | hsc := Bool.or_eq_true_iff.mp h0
        · exact checkScalarizedOkResume_sound ctx n hok
        · exact checkSuspendedCall_sound ctx n hsc
      · exact checkFallibleCallLift_sound ctx n hn hfl
    · obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hc
      apply base_simulation hg
      obtain hs | hf := Bool.or_eq_true_iff.mp hc
      · exact checkScalarHelperCallABI_sound ctx n hn hs
      · exact scratch_simulation (checkFallibleCall_sound ctx n hn hf)
  | helperRet =>
    have hc : checkScalarReturnLift ctx n || (checkBaseABI ctx n && checkHelperReturnABI ctx n) = true := by
      simpa [checkABICore, hr] using h
    obtain hnew | hc := Bool.or_eq_true_iff.mp hc
    · exact checkScalarReturnLift_sound ctx n hkind hnew
    · obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hc
      exact base_simulation hg (checkHelperReturnABI_sound ctx n hkind hc)
  | argPack =>
    have hc : (checkSuspendedArgPackScalar ctx n || checkFallibleCallLift ctx n) ||
        (checkBaseABI ctx n && checkArgPack ctx n) = true := by
      simpa [checkABICore, hr] using h
    obtain hlift | hc := Bool.or_eq_true_iff.mp hc
    · obtain hs | hf := Bool.or_eq_true_iff.mp hlift
      · exact checkSuspendedArgPackScalar_sound ctx n hn hs
      · exact checkFallibleCallLift_sound ctx n hn hf
    · obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hc
      exact base_simulation hg (scratch_simulation (checkArgPack_sound ctx n hn hc))
  | fallibleRet =>
    have hc : (checkScalarizedOkReturn ctx n || checkFallibleReturnLift ctx n) ||
        (checkBaseABI ctx n && checkFallibleReturn ctx n) = true := by
      simpa [checkABICore, hr] using h
    obtain hlift | hc := Bool.or_eq_true_iff.mp hc
    · obtain hok | hfl := Bool.or_eq_true_iff.mp hlift
      · exact checkScalarizedOkReturn_sound ctx n hok
      · exact checkFallibleReturnLift_sound ctx n hfl
    · obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hc
      exact base_simulation hg (scratch_simulation (checkFallibleReturn_sound ctx n hc))
  | ret =>
    have hc : checkBaseABI ctx n && LowerReturn.checkReturn ctx n = true := by
      simpa [checkABICore, hr] using h
    obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hc
    exact base_simulation hg (checkReturnABI_sound ctx n hc)
  | control => exact checkControlABI_sound ctx n (by simpa [checkABICore, hr] using h)
  | zeroFold =>
    exact ordinary_simulation (OrdinaryLift.Fold.checkZeroFold_sound ctx n
      (by simpa [checkABICore, hr] using h))
  | arithDiamond =>
    exact ordinary_simulation (OrdinaryLift.Arithmetic.checkArithmeticDiamond_sound ctx n
      (by simpa [checkABICore, hr] using h))
  | rodata =>
    exact ordinary_simulation (OrdinaryLift.Rodata.checkRodataGet_sound ctx n
      (by simpa [checkABICore, hr] using h))
  | syscall =>
    exact ordinary_simulation (OrdinaryLift.Effects.sound ctx n
      (by simpa [checkABICore, hr] using h))
  | inline =>
    have hc : (((((InlineLift.checkInline ctx n || InlineLift.checkTailCall ctx n) ||
        InlineLift.checkInlineRet ctx n) || LowerTailWrapper.checkTailWrapper ctx n) ||
        LowerScalarJoin.checkScalarJoinReturn ctx n) ||
        LowerPairJoinReturn.checkPairJoinReturn ctx n) ||
        LowerStructJoinReturn.checkStructJoinReturn ctx n = true := by
      simpa [checkABICore, hr] using h
    obtain hprev00 | hstj := Bool.or_eq_true_iff.mp hc
    · obtain hprev0 | hpj := Bool.or_eq_true_iff.mp hprev00
      · obtain hprev | hsj := Bool.or_eq_true_iff.mp hprev0
        · obtain hprev2 | htw := Bool.or_eq_true_iff.mp hprev
          · obtain hentry | hret := Bool.or_eq_true_iff.mp hprev2
            · obtain hi | ht := Bool.or_eq_true_iff.mp hentry
              · exact InlineLift.checkInline_sound ctx n hi
              · exact InlineLift.checkInlineLoopBackEdge_sound ctx n ht
            · exact InlineLift.checkInlineLoopExit_sound ctx n hkind hret
          · exact LowerTailWrapper.checkTailWrapper_sound ctx n htw
        · exact LowerScalarJoin.checkScalarJoinReturn_sound ctx n hsj
      · exact LowerPairJoinReturn.checkPairJoinReturn_sound ctx n hpj
    · exact LowerStructJoinReturn.checkStructJoinReturn_sound ctx n hstj
  | _ => simp [checkABICore, hr] at h

/-- The ABI continuation includes facts about the actual operational stack. -/
abbrev certifiedK := withFacts abiK

/-- Fact-aware entry return soundness for error registers proven non-zero by `RegFacts`. -/
theorem checkReturnABIFacts_sound (ctx : LowerCtx) (n : LowerNode)
    (_hg : checkBaseABI ctx n = true)
    (h : LowerReturn.checkReturnFacts (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ctx n = true) :
    NodeSimulationWith certifiedK (ABIInvariant ctx) ctx n := by
  intro ks x ms ic cs hr _
  obtain ⟨hr, hfacts⟩ := withFacts_rel.mp hr
  have hhere : FactsHold (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ic.st := by
    obtain ⟨_, _, _, _, _, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _⟩ := hr
    exact cursor_atLoc (hfacts ic List.mem_cons_self) hf hb hblk hstmts
  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hblk,
    hm, hh, hsp, hro, hv, hj⟩ := hr
  have hdepth : n.callDepth? = some 0 := by
    have ht := h
    simp only [LowerReturn.checkReturnFacts, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.1.2
  have hkont : n.kont = .direct none := by
    have ht := h
    simp only [LowerReturn.checkReturnFacts, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.1.1.2
  have hzero : ks = [] := List.length_eq_zero_iff.mp (hd 0 hdepth)
  subst ks
  change ABIFramesScoped ctx x _ ic n.irLoc.helperLabel? n.kont k [] cs at hk
  rw [hkont] at hk
  cases hk with
  | base hfr _ _ =>
    have hknil : k = [] := List.length_eq_zero_iff.mp (Frames.length hfr)
    subst k
    have hcs := (LowerHelperABI.abi_empty hfr).2
    subst cs
    have hp : StateRel ctx n [] x ms ic [] :=
      ⟨code, env, [], mc, hms, hc, hkont ▸ KontRel.nil, hd, hf, hb, hblk,
        hm, hh, hsp, hro, hv, hj⟩
    have hs := LowerReturn.checkReturnFacts_sound _ ctx n h [] x ms ic [] hp hhere
    refine ⟨hs.1, ?_⟩
    intro code' env' k' mc' hstep
    exact False.elim (hs.2 code' env' k' mc' hstep)

/-- The ABI continuation extended with narrow-mask and arg-pack facts. -/
abbrev certifiedNarrowK := withNarrowFacts certifiedK

theorem checkNarrowNode_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkNarrowNode ctx n = true) :
    NodeSimulationWith certifiedNarrowK (ABIInvariant ctx) ctx n := by
  intro ks x ms ic cs hr _
  obtain ⟨hrC, hnf⟩ := withNarrowFacts_rel.mp hr
  obtain ⟨hrA, hrf⟩ := withFacts_rel.mp hrC
  have hrA0 := hrA
  obtain ⟨_, _, _, _, _, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _⟩ := hrA0
  have hhere : FactsHold (regFactsAtLocNarrow ctx.target (computeNarrowFacts ctx.target) n.irLoc)
      ic.st := cursor_regFactsAtLocNarrow (hnf.1 ic List.mem_cons_self) hf hb hblk hstmts
  have liftStep :
      ((∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
          ObsEq x y z) ∧
      (∀ code' env' k' mc', MonoStep ctx.source ctx.rodata ms (.running code' env' k' mc') →
        ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          StateRelWith abiK ctx n' ks' x (.running code' env' k' mc') ic' cs')) →
      (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
          ObsEq x y z) ∧
      (∀ code' env' k' mc', MonoStep ctx.source ctx.rodata ms (.running code' env' k' mc') →
        ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          StateRelWith certifiedNarrowK ctx n' ks' x (.running code' env' k' mc') ic' cs') := by
    intro ⟨ht, hn⟩
    refine ⟨ht, fun code' env' k' mc' hstep => ?_⟩
    obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hn code' env' k' mc' hstep
    exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
      withNarrowFacts_rel.mpr
        ⟨withFacts_rel.mpr ⟨hr', StackSegs_preserves_facts (compute_checked ctx.target) hseg hrf⟩,
         StackSegs_preserves_narrowFacts (computeNarrow_checked ctx.target) hseg hnf⟩⟩
  apply liftStep
  unfold checkNarrowNode checkNarrowNodeCert checkNarrowNodeCertWith at h
  split at h
  · contradiction
  dsimp only at h
  cases hrule : n.rule
  all_goals simp only [hrule] at h
  all_goals try contradiction
  · exact LowerValue.reuseWithFacts_step
      (fun hloc hflow hk => by simpa only [abiK, abiScopedK, hloc, hflow.1] using hk)
      h hrA hhere
  · obtain hw | hs := Bool.or_eq_true_iff.mp h
    · obtain hw | hf0 := Bool.or_eq_true_iff.mp hw
      · exact LowerWidenZeroStep.checkWidenZeroStepWithFacts_step
          (fun hloc hkont hk => by simpa only [abiK, abiScopedK, hloc, hkont] using hk)
          hw hrA hhere
      · exact ScalarLift.facts_step_abi hf0 hrA hhere
    · exact ScalarLift.facts_step_abi hs hrA hhere
  · cases hcode : n.srcCode
    all_goals simp only [hcode] at h
    all_goals try contradiction
    next j args =>
      obtain hz | hjc := Bool.or_eq_true_iff.mp h
      · obtain hz0 | hj := Bool.or_eq_true_iff.mp hz
        · exact LowerControl.checkJmpZeroFacts_step
            (fun hloc hflow hk => by simpa only [abiK, abiScopedK, hloc, hflow.1] using hk)
            hcode hz0 hrA hhere
        · obtain ⟨⟨hjmp, hsafe⟩, hpend⟩ := by
            simpa only [Bool.and_eq_true] using hj
          refine LowerControl.checkJmpFacts_step
            (fun {s x ic k ks cs tb tgt irArgs} hhl hflow hat hfind hstep hk => ?_)
            hcode hjmp hrA hhere
          unfold abiK abiScopedK at hk ⊢
          rw [hhl, hflow.1]
          apply ABIFramesScoped.transport hk (.single_checked hpend hat hstep)
          intro sg hsg
          have hnotmem : sg.out ∉ tb.params.toList := by
            have hfu := hat.1
            unfold OrdinaryLift.checkJumpSafe at hsafe
            rw [hsg, hfu] at hsafe
            exact of_decide_eq_true (List.all_eq_true.mp hsafe _ (List.mem_of_find?_eq_some hfind))
          have hav : ∀ pr ∈ tb.params.toList, LowerValue.avoids pr (.reg sg.out) = true := by
            intro pr hpr
            have hne : pr ≠ sg.out := fun he => hnotmem (he ▸ hpr)
            simpa [LowerValue.avoids] using hne
          exact (LowerControl.matches_bbp _ _ _ hav (v := .scalar (ic.st.vregs sg.out)) rfl).symm
      · obtain ⟨⟨hjmp, hsafe⟩, hcsafe⟩ := by
          simpa only [Bool.and_eq_true] using hjc
        refine LowerControl.checkJmpConstFacts_step
          (fun {blk idx ic0 d w rest k0} hba hge hlt hget hat hstep hk => ?_)
          (fun hk => hk)
          (fun {blk s x ic0 k0 ks cs tb tgt irArgs} hba hlt hhl hflow hat hfind hstep hk => ?_)
          hcode hjmp hrA hhere
        · unfold checkJmpConstABISafe at hcsafe
          rw [hba] at hcsafe
          obtain ⟨hout, hpendAll⟩ := Bool.and_eq_true_iff.mp hcsafe
          have hoffMem : idx - n.irLoc.stmtIdx ∈
              List.range (blk.stmts.size - n.irLoc.stmtIdx + 1) := by
            rw [List.mem_range]
            omega
          have hpend : pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := idx } = true := by
            have hp := List.all_eq_true.mp hpendAll _ hoffMem
            have heq : n.irLoc.stmtIdx + (idx - n.irLoc.stmtIdx) = idx := by omega
            simpa only [heq] using hp
          unfold abiK abiScopedK at hk ⊢
          apply ABIFramesScoped.transport hk (.single_checked hpend hat hstep)
          intro sg hsg
          rw [hsg] at hout
          have hmem : Stmt.constImm d w ∈ blk.stmts.toList.drop n.irLoc.stmtIdx := by
            have hidx : (blk.stmts.toList.drop n.irLoc.stmtIdx)[idx - n.irLoc.stmtIdx]? =
                some (.constImm d w) := by
              rw [List.getElem?_drop]
              have heq : n.irLoc.stmtIdx + (idx - n.irLoc.stmtIdx) = idx := by omega
              simpa only [heq] using hget
            exact List.mem_of_getElem? hidx
          have hne : d ≠ sg.out := by
            have hd := List.all_eq_true.mp hout _ hmem
            simpa using hd
          simp [IRState.setVReg, hne.symm]
        · unfold checkJmpConstABISafe at hcsafe
          rw [hba] at hcsafe
          obtain ⟨_, hpendAll⟩ := Bool.and_eq_true_iff.mp hcsafe
          have hoffMem : blk.stmts.size - n.irLoc.stmtIdx ∈
              List.range (blk.stmts.size - n.irLoc.stmtIdx + 1) := by
            rw [List.mem_range]
            omega
          have hpend : pendingNotAt ctx n.kont.site
              { n.irLoc with stmtIdx := blk.stmts.size } = true := by
            have hp := List.all_eq_true.mp hpendAll _ hoffMem
            have heq : n.irLoc.stmtIdx + (blk.stmts.size - n.irLoc.stmtIdx) =
                blk.stmts.size := by omega
            simpa only [heq] using hp
          unfold abiK abiScopedK at hk ⊢
          rw [hhl, hflow.1]
          apply ABIFramesScoped.transport hk (.single_checked hpend hat hstep)
          intro sg hsg
          have hnotmem : sg.out ∉ tb.params.toList := by
            have hfu : n.irLoc.func? ctx.target = some ic0.func := by
              simpa [IRLoc.func?] using hat.1
            unfold OrdinaryLift.checkJumpSafe at hsafe
            rw [hsg, hfu] at hsafe
            exact of_decide_eq_true (List.all_eq_true.mp hsafe _ (List.mem_of_find?_eq_some hfind))
          have hav : ∀ pr ∈ tb.params.toList, LowerValue.avoids pr (.reg sg.out) = true := by
            intro pr hpr
            have hne : pr ≠ sg.out := fun he => hnotmem (he ▸ hpr)
            simpa [LowerValue.avoids] using hne
          exact (LowerControl.matches_bbp _ _ _ hav (v := .scalar (ic0.st.vregs sg.out)) rfl).symm
  · exact InlineLift.checkJoinedStepReturnFacts_step h hrA hhere

private theorem checkScalarBoolJoinReturnFacts_sound (ctx : LowerCtx) (n : LowerNode)
    (h : LowerScalarJoin.checkScalarBoolJoinReturn
      (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ctx n = true) :
    NodeSimulationWith certifiedK (ABIInvariant ctx) ctx n := by
  intro ks x ms ic cs hr _
  obtain ⟨hr, hfacts⟩ := withFacts_rel.mp hr
  have hhere : FactsHold (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ic.st := by
    obtain ⟨_, _, _, _, _, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _⟩ := hr
    exact cursor_atLoc (hfacts ic List.mem_cons_self) hf hb hblk hstmts
  obtain ⟨ht, hn⟩ := LowerScalarJoin.checkScalarBoolJoinReturn_simulation _ ctx n h ks x ms ic cs hr hhere
  refine ⟨ht, ?_⟩
  intro code env k mc hs
  obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hn code env k mc hs
  exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
    withFacts_rel.mpr ⟨hr', StackSegs_preserves_facts (compute_checked ctx.target) hseg hfacts⟩⟩

def checkABICoreFactsCertWith (outs : List OutSlotSummary) (rf : RegFactsCert)
    (nf : NarrowFactsCert) (ctx : LowerCtx) (n : LowerNode)
    (policy : ObservationPolicy := .exactHost) : Bool :=
  match policy with
  | .allocationCursor => Cursor.checkNode ctx n
  | .exactHost =>
      ((checkABICore ctx n || LowerValue.checkReuseCert rf ctx n || ScalarLift.checkFactsCert rf ctx n) ||
      (let fs := atLoc ctx.target rf n.irLoc
       checkScalarizedOkReturn ctx n fs ||
         checkFallibleReturnLiftFacts fs ctx n ||
         InlineLift.checkBoolJoinedStepReturn ctx n fs ||
         (checkBaseABI ctx n && LowerReturn.checkReturnFacts fs ctx n) ||
         LowerScalarJoin.checkScalarBoolJoinReturn fs ctx n)) ||
      checkNarrowNodeCertWith outs nf ctx n

def checkABICoreFactsCertWithTbl (tbl : ABITables) (outs : List OutSlotSummary)
    (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx) (n : LowerNode)
    (policy : ObservationPolicy := .exactHost) : Bool :=
  match policy with
  | .allocationCursor => Cursor.checkNode ctx n
  | .exactHost =>
      ((checkABICoreWith tbl ctx n || LowerValue.checkReuseCert rf ctx n ||
          ScalarLift.checkFactsCertTbl tbl rf ctx n) ||
      (let fs := atLoc ctx.target rf n.irLoc
       checkScalarizedOkReturnWith tbl ctx n fs ||
         checkFallibleReturnLiftFactsWith tbl fs ctx n ||
         InlineLift.checkBoolJoinedStepReturnWith tbl ctx n fs ||
         (checkBaseABIWith tbl ctx n && LowerReturn.checkReturnFacts fs ctx n) ||
         LowerScalarJoin.checkScalarBoolJoinReturn fs ctx n)) ||
      checkNarrowNodeCertWithTbl tbl outs nf ctx n

theorem checkABICoreFactsCertWithTbl_build (outs : List OutSlotSummary) (rf : RegFactsCert)
    (nf : NarrowFactsCert) (ctx : LowerCtx) (n : LowerNode)
    (policy : ObservationPolicy := .exactHost) :
    checkABICoreFactsCertWithTbl (buildABITables ctx) outs rf nf ctx n policy =
      checkABICoreFactsCertWith outs rf nf ctx n policy := by
  unfold checkABICoreFactsCertWithTbl checkABICoreFactsCertWith
  simp only [checkABICoreWith_build, ScalarLift.checkFactsCertTbl_build,
    checkScalarizedOkReturnWith_build, checkFallibleReturnLiftFactsWith_build,
    InlineLift.checkBoolJoinedStepReturnWith_build, checkBaseABIWith_build,
    checkNarrowNodeCertWithTbl_build]

def checkABICoreFactsCert (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx) (n : LowerNode)
    (policy : ObservationPolicy := .exactHost) : Bool :=
  checkABICoreFactsCertWith (helperOutSummaries ctx.target nf) rf nf ctx n policy

def checkABICoreFacts (ctx : LowerCtx) (n : LowerNode)
    (policy : ObservationPolicy := .exactHost) : Bool :=
  checkABICoreFactsCert (computeRegFacts ctx.target) (computeNarrowFacts ctx.target) ctx n policy

theorem checkABICoreFacts_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true) (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkABICoreFacts ctx n = true) :
    NodeSimulationWith certifiedNarrowK (ABIInvariant ctx) ctx n := by
  unfold checkABICoreFacts checkABICoreFactsCert checkABICoreFactsCertWith at h
  obtain hstd | hnarr := Bool.or_eq_true_iff.mp h
  · apply narrow_lift_simulation (computeNarrow_checked ctx.target)
    obtain hold | hret := Bool.or_eq_true_iff.mp hstd
    · obtain ho | hf := Bool.or_eq_true_iff.mp hold
      · obtain ho | hr := Bool.or_eq_true_iff.mp ho
        · exact lift_simulation (compute_checked ctx.target) (checkABICore_sound ctx n hkind hn ho)
        · apply reuse_simulation (K := abiK) (fun hloc hflow hk => ?_) hr
          simpa only [abiK, abiScopedK, hloc, hflow.1] using hk
      · exact ScalarLift.checkFacts_sound ctx n hf
    · obtain hret | hsb := Bool.or_eq_true_iff.mp hret
      · obtain hret0 | hrf := Bool.or_eq_true_iff.mp hret
        · obtain hret1 | hb := Bool.or_eq_true_iff.mp hret0
          · obtain hs | hfl := Bool.or_eq_true_iff.mp hret1
            · exact checkScalarizedOkReturnFacts_sound ctx n hs
            · exact checkFallibleReturnLiftFacts_sound ctx n hfl
          · exact InlineLift.checkBoolJoinedStepReturnFacts_sound ctx n hb
        · obtain ⟨hg, hr⟩ := Bool.and_eq_true_iff.mp hrf
          exact checkReturnABIFacts_sound ctx n hg hr
      · exact checkScalarBoolJoinReturnFacts_sound ctx n hsb
  · exact checkNarrowNode_sound ctx n hnarr

/-- Exact ABI simulations also satisfy cursor observations when no call reserves private words. -/
def checkNoScratch (ctx : LowerCtx) : Bool :=
  ctx.cert.nodes.toList.all fun n =>
    match callSyntax? ctx n, siteMode? ctx n with
    | some call, some mode => decide (reservedOffsets call mode = [])
    | _, _ => true

theorem checkNoScratch_sound {ctx : LowerCtx} (h : checkNoScratch ctx = true) (x : Input)
    (ms : MonoState) : ABIScratch ctx x ms := by
  intro code env k mc _ n hn _ _ _ _ call mode hc hm _ off hoff
  have he := List.all_eq_true.mp h n hn
  simp only [hc, hm, decide_eq_true_eq] at he
  rw [he] at hoff
  contradiction

/-- Check an exact-frontier `rawStackAlloc` node under `certifiedK` (`withFacts abiK`). -/
def checkAllocABICert (rf : RegFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  Cursor.checkAllocCert rf ctx n && pendingNotAt ctx n.kont.site n.irLoc

def checkAllocABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkAllocABICert (computeRegFacts ctx.target) ctx n

/-- Allocation frontier readiness parameterized by an externally supplied `RegFactsCert`. -/
def AllocationReadyCert (rf : RegFactsCert) (ctx : LowerCtx) (x : Input) (ms : MonoState) : Prop :=
  ∀ code env k mc, ms = .running code env k mc →
    ∀ n ∈ ctx.cert.nodes.toList, n.srcCode = code →
      ∀ site, LowerStackAlloc.nodeSiteWithFacts? (atLoc ctx.target rf n.irLoc) ctx n = some site →
        ∀ d, n.callDepth? = some d →
          LowerStackAlloc.checkStackAllocNodeCert rf ctx n = true →
          mc.sp = (x.initStackSp + UInt64.ofNat (4096 * d) + Proofs.signExt16 site.off) +
            UInt64.ofNat (LowerStackAlloc.align8 site.bytes)

/-- Reachable allocation frontier parameterized by an externally supplied `RegFactsCert`. -/
def ReachableFrontierCertAt (rf : RegFactsCert) (ctx : LowerCtx) (x : Input) : Prop :=
  ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
    AllocationReadyCert rf ctx x s

private theorem checkStackAllocNodeCert_sound {rf : RegFactsCert} {ctx : LowerCtx} {n : LowerNode}
    (h : LowerStackAlloc.checkStackAllocNodeCert rf ctx n = true) :
    ∃ dst fn args body j site f s,
      n.srcCode = .letBind dst (.app fn args) body ∧ n.succs = [j] ∧
      LowerStackAlloc.nodeSiteWithFacts? (atLoc ctx.target rf n.irLoc) ctx n = some site ∧
      n.irLoc.func? ctx.target = some f ∧ ctx.cert.nodes[j]? = some s ∧
      LowerStackAlloc.LayoutSites ctx.target f site (LowerStackAlloc.funcAllocSites rf ctx n) ∧
      fn = `LeanSVM.rawStackAlloc ∧ findDecl ctx.source fn = none ∧
      s.srcCode = body ∧ LowerStackAlloc.NodePreserves ctx n s dst site := by
  unfold LowerStackAlloc.checkStackAllocNodeCert at h
  split at h
  next dst fn args body j hc hs =>
    split at h
    next => contradiction
    next =>
      split at h
      next site f s hsite hf hn =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hl, _⟩, hp⟩ := h
        exact ⟨dst, fn, args, body, j, site, f, s, hc, hs, hsite, hf, hn,
          (LowerStackAlloc.checkStackAllocSites_sound hl).1, of_decide_eq_true hp⟩
      next => contradiction
  next => contradiction

private theorem site_code_cert {rf ctx n site}
    (h : LowerStackAlloc.nodeSiteWithFacts? (atLoc ctx.target rf n.irLoc) ctx n = some site) :
    ∃ dst sizeAtom stateAtom bytes body, n.srcCode = .letBind dst
      (.app `LeanSVM.rawStackAlloc [sizeAtom, stateAtom]) body ∧
      LowerStackAlloc.allocSize? (atLoc ctx.target rf n.irLoc) n.varMap sizeAtom = some bytes ∧
      LowerStackAlloc.allocErased n.varMap stateAtom = true ∧ site.bytes = bytes.toNat := by
  unfold LowerStackAlloc.nodeSiteWithFacts? at h
  split at h
  next var fn sizeAtom stateAtom body he =>
    split at h
    next => contradiction
    next hf =>
      have hefn : fn = `LeanSVM.rawStackAlloc := by simpa using hf
      subst fn
      split at h
      next => contradiction
      next herased =>
        have he' : LowerStackAlloc.allocErased n.varMap stateAtom = true := by simpa using herased
        simp only [Bind.bind, Option.bind] at h
        split at h
        next => contradiction
        next bytes hsize =>
          dsimp only at h
          split at h
          next => contradiction
          next f hfun =>
            dsimp only at h
            split at h
            next => contradiction
            next b hb =>
              dsimp only at h
              split at h
              next d off rest hstmts =>
                cases h
                exact ⟨var, sizeAtom, stateAtom, bytes, body, he, hsize, he', rfl⟩
              next => contradiction
  next => contradiction

private theorem site_tail_cert {rf ctx n site dst sizeAtom stateAtom body} {ic : IRCursor} {blk : Block}
    (hcode : n.srcCode = .letBind dst
      (.app `LeanSVM.rawStackAlloc [sizeAtom, stateAtom]) body)
    (hs : LowerStackAlloc.nodeSiteWithFacts? (atLoc ctx.target rf n.irLoc) ctx n = some site)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hstmts : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) :
    ∃ rest, ic.stmts = .stackAddr site.dst site.off :: rest ∧
      rest = blk.stmts.toList.drop (n.irLoc.stmtIdx + 1) := by
  obtain ⟨_, _, _, bytes, _, hc, hsize, herased, _⟩ := site_code_cert hs
  cases hcode.symm.trans hc
  unfold LowerStackAlloc.nodeSiteWithFacts? at hs
  simp only [hcode, bne_self_eq_false, Bool.false_eq_true, ite_false,
    herased, Bool.not_true, hsize, hf, Bind.bind, Option.bind] at hs
  rw [← hb, hblk] at hs
  dsimp only at hs
  cases ht : blk.stmts.toList.drop n.irLoc.stmtIdx with
  | nil => simp [ht] at hs
  | cons stmt rest =>
    cases stmt
    all_goals simp only [ht] at hs
    all_goals try contradiction
    next d off =>
      cases hs
      refine ⟨rest, hstmts.trans ht, ?_⟩
      rw [List.drop_add_one_eq_tail_drop, ht]
      rfl

/-- ABI call frames bound the hardware depth of an ordinary allocation, even when
    several helper bodies contain identical source code. -/
def FrameAllocationReady (rf : RegFactsCert) (ctx : LowerCtx) (x : Input) (ms : MonoState) : Prop :=
  ∀ code env k mc, ms = .running code env k mc →
    ∀ n ∈ ctx.cert.nodes.toList, n.srcCode = code →
      ∀ site, LowerStackAlloc.nodeSiteWithFacts? (atLoc ctx.target rf n.irLoc) ctx n = some site →
        ∀ d, n.callDepth? = some d →
          LowerStackAlloc.checkStackAllocNodeCert rf ctx n = true → d ≤ k.length →
          mc.sp = (x.initStackSp + UInt64.ofNat (4096 * d) + Proofs.signExt16 site.off) +
            UInt64.ofNat (LowerStackAlloc.align8 site.bytes)

private theorem allocationABI_in_frame {priv : Input → Ptr → Prop} {ctx n}
    (rf : RegFactsCert) (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkAllocABICert rf ctx n = true) :
    ∀ ks x ms ic cs, LowerCursorDisplaced.ScratchRel priv ctx n ks x ms ic cs →
      StackFactsOk ctx.target rf (ic :: cs) →
      FrameAllocationReady rf ctx x ms →
      (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
          CursorObsEqOutside priv x y z) ∧
      (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
        ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          LowerCursorDisplaced.ScratchRel priv ctx n' ks' x (.running code env k mc) ic' cs') := by
  obtain ⟨ha, hpend⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hcheck, hdepth⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨dst, fn, args, body, j, site, f, s, hcode, hsucc, hsite, hfunc, hnode,
    hl, hfn, hdecl, hbody, hpres⟩ := checkStackAllocNodeCert_sound hcheck
  obtain ⟨dst', sizeAtom, stateAtom, bytes, body', hcode', hsize, herased, hbytes⟩ :=
    site_code_cert hsite
  cases hcode.symm.trans hcode'
  obtain ⟨hloc, hflow, hjps, hjprot, hout, hresult, hvars⟩ := hpres
  have hinst : LowerStackAlloc.checkStackAllocSites ctx.target f site
      (LowerStackAlloc.funcAllocSites rf ctx n)
      (.stackAddr site.dst site.off) = true := by
    simp [LowerStackAlloc.checkStackAllocSites, hl]
  intro ks x ms ic cs hr hrf hready
  obtain ⟨code, env, k, mc, hms, hcursor, hr⟩ := hr
  obtain ⟨c, e, kont, mach, he, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
    hm, hh, hsp, hro, hv, hj⟩ := hr
  cases he
  have hhere : FactsHold (atLoc ctx.target rf n.irLoc) ic.st :=
    cursor_atLoc (hrf ic List.mem_cons_self) hf hb hblk hstmts
  have hargs : evalAtoms env [sizeAtom, stateAtom] =
      some [.scalar (UInt64.ofNat site.bytes), .erased] := by
    rw [hbytes, UInt64.ofNat_toNat]
    exact LowerStackAlloc.allocArgs_evalAtoms hsize herased hhere hv
  have hff : f = ic.func := Option.some.inj (hfunc.symm.trans hf)
  subst f
  obtain ⟨rest, htail, hrest⟩ := site_tail_cert hcode hsite hf hb hblk hstmts
  obtain ⟨d, hd'⟩ := Option.isSome_iff_exists.mp hdepth
  have hfront : LowerStackAlloc.Frontier site mc ic.st := by
    unfold LowerStackAlloc.Frontier
    have depth := ABIFramesScoped.length_le hk.1
    rw [hd d hd'] at depth
    rw [hready code env k mc hms n hn hc.symm site hsite d hd' hcheck depth, hsp, hd d hd']
  let cursor := AllocationCursor.mk mc.sp mc.host.stackSp ic.env.stackSp
  have hop := LowerStackAlloc.stackAlloc_simulationABI_sites hinst ctx.rodata cursor mc ic
    ⟨hcursor, hfront⟩
  dsimp only at hop
  let ptr := ic.st.stackPtr + signExt16 site.off
  let ic' : IRCursor := { ic with stmts := rest, st := ic.st.setVReg site.dst ptr }
  have hstep : IRStep ctx.target ic ic' := .plain htail rfl hop.1
  have hseg : IRSegs ctx.target ic ic' := .single hstep
  have hgf : GuardedFuture ctx n.kont.site ic ic' :=
    GuardedFuture.single_checked hpend ⟨hf, hb, blk, hblk, hstmts⟩ hstep
  have hstable : stable (modeOf ctx n.irLoc.helperLabel?) ic.st ic'.st := by
    intro sg hsg
    rw [hsg] at hout
    simp [ic', IRState.setVReg, hout]
  have hframes : abiK ctx s { x with privateRegion := priv x } ic' k ks cs := by
    have hlbl : s.irLoc.helperLabel? = n.irLoc.helperLabel? := by simp [hloc]
    change ABIFramesScoped ctx { x with privateRegion := priv x }
      (modeOf ctx s.irLoc.helperLabel?) ic' s.irLoc.helperLabel? s.kont k ks cs
    rw [hlbl, hflow.1]
    exact ABIFramesScoped.transport hk.1 hgf hstable
  subst ms
  rw [hc, hcode]
  refine ⟨?_, ?_⟩
  · intro y hs
    cases hs
  · intro code' env' k' mc' hs
    cases hs with
    | letVal heval =>
      rename_i val
      have heval' : RhsOut.val (okVal (.scalar ptr))
          { mc with sp := ptr, host := { mc.host with stackSp := ptr } } =
            RhsOut.val val mc' := by
        simp only [evalRhs, hargs, hdecl] at heval
        change evalMemPrim ctx.rodata `LeanSVM.rawStackAlloc
          [.scalar (UInt64.ofNat site.bytes), .erased] mc = _ at heval
        exact hop.2.1.symm.trans heval
      cases heval'
      refine ⟨j, by simp [hsucc], s, ks, ic', cs, hnode, StackSegs.of_segs hseg cs, ?_⟩
      apply LowerCursorDisplaced.scratchRel_of_rebased
      refine ⟨body, _, k, _, rfl, hbody.symm, ⟨hframes, StackSegs_preserves_facts
          (compute_checked ctx.target) (StackSegs.of_segs hseg cs) hk.2⟩, hflow.depth hd,
        ?_, ?_, ⟨blk, hblk, ?_⟩, hm, ?_, hsp, hro, ?_, ?_⟩
      · simpa [hloc, IRLoc.func?, ic'] using hf
      · simpa [hloc, ic'] using hb
      · simpa [hloc, ic'] using hrest
      · exact hh
      · intro p hp
        by_cases heq : p.1 = dst
        · have hrep := hvars p hp
          simp only [heq, ite_true] at hrep
          refine ⟨okVal (.scalar ptr), by simp [MonoEnv.bind, heq], ?_⟩
          simp [hrep, okVal, VarRep.Matches, VarRep.MatchesList, ic', IRState.setVReg]
        · have hsave := hvars p hp
          simp only [heq, ite_false] at hsave
          obtain ⟨v, he, hm⟩ := hv p hsave.1
          exact ⟨v, by simpa [MonoEnv.bind, heq] using he,
            matches_write _ _ _ _ _ hsave.2 hm⟩
      · exact jp_write hjprot (jp_subset hjps hj) ptr
    | letCall heval =>
      simp only [evalRhs, hargs, hdecl] at heval
      change evalMemPrim ctx.rodata `LeanSVM.rawStackAlloc
        [.scalar (UInt64.ofNat site.bytes), .erased] mc = _ at heval
      rw [LowerStackAlloc.source_allocation] at heval
      contradiction

theorem allocationABI_core_cert {priv : Input → Ptr → Prop} {ctx n}
    (rf : RegFactsCert) (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkAllocABICert rf ctx n = true) :
    ∀ ks x ms ic cs, LowerCursorDisplaced.ScratchRel priv ctx n ks x ms ic cs →
      StackFactsOk ctx.target rf (ic :: cs) →
      AllocationReadyCert rf ctx x ms →
      (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
          CursorObsEqOutside priv x y z) ∧
      (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
        ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          LowerCursorDisplaced.ScratchRel priv ctx n' ks' x (.running code env k mc) ic' cs') := by
  intro ks x ms ic cs hr hrf hready
  apply allocationABI_in_frame rf hn h ks x ms ic cs hr hrf
  intro code e k mc he node mem hc site alloc d hd ha _
  exact hready code e k mc he node mem hc site alloc d hd ha

private theorem allocationABI_core {priv : Input → Ptr → Prop} {ctx n}
    (hn : n ∈ ctx.cert.nodes.toList) (h : checkAllocABI ctx n = true) :
    ∀ ks x ms ic cs, LowerCursorDisplaced.ScratchRel priv ctx n ks x ms ic cs →
      Cursor.AllocationReady ctx x ms →
      (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
          CursorObsEqOutside priv x y z) ∧
      (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
        ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          LowerCursorDisplaced.ScratchRel priv ctx n' ks' x (.running code env k mc) ic' cs') := by
  intro ks x ms ic cs hr hready
  have ⟨_, _, _, _, _, _, hsr⟩ := hr
  exact allocationABI_core_cert (computeRegFacts ctx.target) hn h ks x ms ic cs hr
    (withFacts_rel.mp hsr).2 hready

private theorem allocationABI_step {priv : Input → Ptr → Prop} {ctx n}
    (hn : n ∈ ctx.cert.nodes.toList) (h : checkAllocABI ctx n = true) :
    LowerCursorDisplaced.ScratchNodeSim priv ctx n := by
  intro ks x ms ic cs hr _ hready _
  obtain ⟨hh, hnext⟩ := allocationABI_core (priv := priv) hn h ks x ms ic cs hr hready
  exact ⟨hh, Or.inl hnext⟩

theorem allocationABI_sound {ctx n} (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkAllocABI ctx n = true) : Cursor.SimulationWith certifiedK ctx n := by
  intro ks x ms ic cs hr hready
  exact allocationABI_core (priv := EmptyPrivate) hn h ks x ms ic cs hr hready

/-- Cursor-aware ABI node gate under `certifiedNarrowK` with exact memory. -/
def checkCursorNodeABICert (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx)
    (n : LowerNode) : Bool :=
  checkAllocABICert rf ctx n ||
    (decide (LowerStackAlloc.Cursor.SafeCode n.srcCode) &&
      ((validateLowerNodeABICert rf nf ctx n && checkABICoreFactsCert rf nf ctx n) ||
        LowerCursorDisplaced.checkSafeSyscallABI ctx n)) ||
    Cursor.checkFoldedReturn ctx n

def checkCursorNodeABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkCursorNodeABICert (computeRegFacts ctx.target) (computeNarrowFacts ctx.target) ctx n

private theorem foldedReturnABI_sound {ctx n} (h : Cursor.checkFoldedReturn ctx n = true) :
    Cursor.TerminalWith certifiedK ctx n := by
  unfold Cursor.checkFoldedReturn at h
  split at h
  next addr p offset loaded arg out result returned f hcode hf =>
    split at h
    next => contradiction
    next b hblk =>
      split at h
      next rd base off r hstmts hterm =>
        simp only [decide_eq_true_eq] at h
        obtain ⟨rfl, rfl, rfl, rfl, hoff, hp, hadd, hload, hkont, hdepth⟩ := h
        intro ks x ms ic cs hr y hy
        obtain ⟨code, env, k, mc, hms, hcursor, hr⟩ := hr
        obtain ⟨c, e, kont, mach, he, hc, hk, hd, hf', hb, ⟨blk, hblk', hss⟩,
          hm, hh, hsp, hro, hv, hj⟩ := hr
        cases he
        have hks : ks = [] := List.length_eq_zero_iff.mp (hd 0 hdepth)
        subst ks
        have hk1 := hk.1
        change ABIFramesScoped ctx _ _ ic n.irLoc.helperLabel? n.kont k [] cs at hk1
        rw [hkont] at hk1
        generalize hm' : modeOf ctx n.irLoc.helperLabel? = m' at hk1
        cases hk1 with
        | base hfr _ _ =>
          cases hfr with
          | nil =>
            have hfunc : f = ic.func := Option.some.inj (hf.symm.trans hf')
            subst f
            rw [← hb] at hblk
            have hb' : b = blk := Option.some.inj (hblk.symm.trans hblk')
            subst b
            obtain ⟨v, heval, hmatch⟩ := value_sound hv hp
            cases v
            all_goals try contradiction
            next ptr =>
              have hptr : ic.st.vregs base = ptr := hmatch
              have hmem : mc.mem = ic.st.mem := funext (fun a => hm a (fun h => h))
              let value := loadBytes mc.mem (ptr + offset) .b8
              have hsource : MonoStepStar ctx.source ctx.rodata ms
                  (.halted ⟨value, mc.mem, mc.host⟩) := by
                rw [hms, hc, hcode]
                refine .step (.letVal (x := .scalar (ptr + offset)) (mc' := mc) ?_) ?_
                · have ha : evalAtoms env [p, .lit (.uint64 offset)] =
                      some [.scalar ptr, .scalar offset] := by
                    simp only [evalAtoms]
                    rw [heval]
                    rfl
                  simp only [evalRhs, ha, hadd]
                  change RhsOut.val (.scalar ((ptr + offset) &&& 18446744073709551615)) mc = _
                  rw [LowerScalar.and_ones]
                refine .step (.letVal (x := okVal (.scalar value)) (mc' := mc) ?_) ?_
                · simp only [evalRhs, evalAtoms, evalAtom, MonoEnv.bind, hload, ↓reduceIte]
                  rfl
                refine .step (.letVal (x := .scalar value) (mc' := mc) ?_) ?_
                · simp [evalRhs, MonoEnv.bind, okVal]
                exact .step (.retTop (by simp [MonoEnv.bind, entryCode])) (.refl _)
              have hy' := monoStepStar_deterministic_halted hy hsource
              subst y
              let ic' : IRCursor := { ic with stmts := [], st := ic.st.setVReg r value }
              have hseg : IRSegs ctx.target ic ic' := by
                apply IRSegs.single
                apply IRStep.plain (hss.trans hstmts) rfl
                simp only [evalIRStmt, hptr, ← hoff, ← hmem]
                rfl
              refine ⟨ic', ⟨value, ic.st.mem, ic.env⟩, hseg, ?_, rfl, ?_, ?_⟩
              · refine ⟨rfl, blk, hblk', ?_, rfl, rfl⟩
                simp [hterm, evalIRTerm, ic', IRState.setVReg]
              · have h := congrArg observeHost hh
                exact h.symm
              · intro a _
                exact congrFun hmem a
      next => contradiction
  next => contradiction

private theorem lift_cursor_narrow {ctx n}
    (h : Cursor.SimulationWith certifiedK ctx n) :
    Cursor.SimulationWith certifiedNarrowK ctx n := by
  intro ks x ms ic cs hr hready
  obtain ⟨code, env, k, mc, hms, hcur, hrN⟩ := hr
  obtain ⟨hrC, hnf⟩ := withNarrowFacts_rel.mp hrN
  obtain ⟨hh, hnext⟩ := h ks x ms ic cs ⟨code, env, k, mc, hms, hcur, hrC⟩ hready
  refine ⟨hh, ?_⟩
  intro code' env' k' mc' hstep
  obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, code1, env1, k1, mc1, heq, hcur', hr'⟩ :=
    hnext code' env' k' mc' hstep
  exact ⟨j, hj, n', ks', ic', cs', hnode, hseg, code1, env1, k1, mc1, heq, hcur',
    withNarrowFacts_rel.mpr
      ⟨hr', StackSegs_preserves_narrowFacts (computeNarrow_checked ctx.target) hseg hnf⟩⟩

private theorem lift_terminal_narrow {ctx n}
    (h : Cursor.TerminalWith certifiedK ctx n) :
    Cursor.TerminalWith certifiedNarrowK ctx n := by
  intro ks x ms ic cs hr y hy
  obtain ⟨code, env, k, mc, hms, hcur, hrN⟩ := hr
  obtain ⟨hrC, _⟩ := withNarrowFacts_rel.mp hrN
  exact h ks x ms ic cs ⟨code, env, k, mc, hms, hcur, hrC⟩ y hy

theorem checkCursorNodeABI_sound {ctx n}
    (hkind : checkFunctionKinds ctx.target = true)
    (hscratch : checkNoScratch ctx = true)
    (hn : n ∈ ctx.cert.nodes.toList) (h : checkCursorNodeABI ctx n = true) :
    Cursor.SimulationWith certifiedNarrowK ctx n ∨ Cursor.TerminalWith certifiedNarrowK ctx n := by
  unfold checkCursorNodeABI checkCursorNodeABICert at h
  obtain h1 | hfold := Bool.or_eq_true_iff.mp h
  · obtain halloc | habi := Bool.or_eq_true_iff.mp h1
    · exact Or.inl (lift_cursor_narrow (allocationABI_sound hn halloc))
    · obtain ⟨hsafe, hcore⟩ := Bool.and_eq_true_iff.mp habi
      have hsimEmpty : NodeSimulationWith certifiedNarrowK LowerEndToEnd.EmptyPrivate ctx n := by
        obtain habiCore | hsys := Bool.or_eq_true_iff.mp hcore
        · intro ks x ms ic cs hr he
          exact checkABICoreFacts_sound ctx n hkind hn (Bool.and_eq_true_iff.mp habiCore).2
            ks x ms ic cs hr
            ⟨checkNoScratch_sound hscratch x ms,
              LowerMemory.loadsOutsidePrivate_no_private x he ms⟩
        · have hbase : NodeSimulationWith (withFacts abiK) LowerEndToEnd.EmptyPrivate ctx n := by
            apply lift_simulation (compute_checked ctx.target)
            intro ks x ms ic cs hr he
            refine OrdinaryLift.Effects.checkSyscall_sound_framed
              (Bool.and_eq_true_iff.mp hsys).1 x ks ms ic cs ?_ hr
            intro _ _ _ _ _ _ mc _ _ _ mem _ mem2 _ _ _ hm hcall
            have hmeq : mc.mem = mem2 := funext fun a => hm a (he a)
            exact ⟨mem, hmeq ▸ hcall, fun _ _ => rfl⟩
          exact narrow_lift_simulation (computeNarrow_checked ctx.target) hbase
      exact Or.inl (LowerCursorABILift.cursor_ordinary_with_kont hsimEmpty (of_decide_eq_true hsafe))
  · exact Or.inr (lift_terminal_narrow (foldedReturnABI_sound hfold))

/-- Whole-program cursor-aware ABI validator with exact memory (`EmptyPrivate`) and
    full `certifiedNarrowK` (`withNarrowFacts (withFacts abiK)`) helper/inline/join lifts. -/
def validateCursorProgramABICert (rf : RegFactsCert) (nf : NarrowFactsCert)
    (m : MonoProgram) (ro : MonoRodata) (p : Program) (cert : LowerCert) : Bool :=
  checkMonoProgram m && checkProgramCFG p && OptimizeProofs.certifyLoweredProg p &&
    checkRodataCert p p.rodataTables && checkFunctionKinds p &&
    checkRootBindingABI m ro p cert && checkNodeLinksABI ⟨m, ro, p, cert⟩ &&
    checkNoScratch ⟨m, ro, p, cert⟩ &&
    cert.nodes.toList.all (checkCursorNodeABICert rf nf ⟨m, ro, p, cert⟩)

def validateCursorProgramABI (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) : Bool :=
  validateCursorProgramABICert (computeRegFacts p) (computeNarrowFacts p) m ro p cert

theorem validateCursorProgramABI_sound_at {m ro p cert x}
    (h : validateCursorProgramABI m ro p cert = true)
    (hr : Cursor.ReachableFrontierAt ⟨m, ro, p, cert⟩ x) :
    LowerRefinesCursorAt EmptyPrivate m ro p x := by
  simp only [validateCursorProgramABI, validateCursorProgramABICert, Bool.and_eq_true,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hkind⟩, hroot⟩, _⟩, hscratch⟩, hnodes⟩ := h
  exact Cursor.composeWith (K := certifiedNarrowK)
    (withNarrowFacts_empty (withFacts_empty LowerABIEndToEnd.abi_empty))
    ⟨m, ro, p, cert⟩
    (narrow_lift_entry (computeNarrow_checked p)
      (lift_entry (compute_checked p) (checkRootBindingABI_sound m ro p cert hroot)))
    (fun n hn => checkCursorNodeABI_sound hkind hscratch hn (hnodes n hn)) x hr

private theorem validateLowerNodeABICert_nil_mono (rf : RegFactsCert) (nf : NarrowFactsCert)
    (ctx : LowerCtx) (n : LowerNode)
    (h : validateLowerNodeABICert rf [] ctx n = true) :
    validateLowerNodeABICert rf nf ctx n = true := by
  unfold validateLowerNodeABICert at h ⊢
  rw [show checkNarrowNodeCert [] ctx n = false from rfl, Bool.or_false] at h
  exact Bool.or_eq_true_iff.mpr (Or.inl h)

private theorem checkABICoreFactsCert_nil_mono (rf : RegFactsCert) (nf : NarrowFactsCert)
    (ctx : LowerCtx) (n : LowerNode) (policy : ObservationPolicy)
    (h : checkABICoreFactsCert rf [] ctx n policy = true) :
    checkABICoreFactsCert rf nf ctx n policy = true := by
  cases policy with
  | allocationCursor => exact h
  | exactHost =>
    unfold checkABICoreFactsCert checkABICoreFactsCertWith at h ⊢
    rw [show checkNarrowNodeCertWith (helperOutSummaries ctx.target []) [] ctx n = false from rfl,
      Bool.or_false] at h
    exact Bool.or_eq_true_iff.mpr (Or.inl h)

private theorem checkCursorNodeABICert_nil_mono (rf : RegFactsCert) (nf : NarrowFactsCert)
    (ctx : LowerCtx) (n : LowerNode)
    (h : checkCursorNodeABICert rf [] ctx n = true) :
    checkCursorNodeABICert rf nf ctx n = true := by
  unfold checkCursorNodeABICert at h ⊢
  obtain h1 | hfold := Bool.or_eq_true_iff.mp h
  · refine Bool.or_eq_true_iff.mpr (Or.inl ?_)
    obtain ha | h2 := Bool.or_eq_true_iff.mp h1
    · exact Bool.or_eq_true_iff.mpr (Or.inl ha)
    · obtain ⟨hs, hc⟩ := Bool.and_eq_true_iff.mp h2
      refine Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨hs, ?_⟩))
      obtain habi | hsys := Bool.or_eq_true_iff.mp hc
      · obtain ⟨hv, hcore⟩ := Bool.and_eq_true_iff.mp habi
        exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr
          ⟨validateLowerNodeABICert_nil_mono rf nf ctx n hv,
            checkABICoreFactsCert_nil_mono rf nf ctx n .exactHost hcore⟩))
      · exact Bool.or_eq_true_iff.mpr (Or.inr hsys)
  · exact Bool.or_eq_true_iff.mpr (Or.inr hfold)

private theorem validateCursorProgramABICert_nil_mono (rf : RegFactsCert) (nf : NarrowFactsCert)
    (m : MonoProgram) (ro : MonoRodata) (p : Program) (cert : LowerCert)
    (h : validateCursorProgramABICert rf [] m ro p cert = true) :
    validateCursorProgramABICert rf nf m ro p cert = true := by
  unfold validateCursorProgramABICert at h ⊢
  obtain ⟨hpre, hall⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨hpre, List.all_eq_true.mpr ?_⟩
  intro n hn
  exact checkCursorNodeABICert_nil_mono rf nf ⟨m, ro, p, cert⟩ n (List.all_eq_true.mp hall n hn)

/-- Preserve the legacy validator and additionally accept the proven ABI core. -/
def validateLowerProgramABICert (rf : RegFactsCert) (nf : NarrowFactsCert)
    (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) (policy : ObservationPolicy := .exactHost) : Bool :=
  let ctx : LowerCtx := ⟨m, ro, p, cert⟩
  let outs := helperOutSummaries p nf
  let tbl := buildABITables ctx
  checkRegFacts p rf && (nf.isEmpty || checkNarrowFacts p nf) && match policy with
  | .allocationCursor =>
      Cursor.validateProgramCert rf m ro p cert ||
      validateCursorProgramABICert rf nf m ro p cert ||
      (checkNoScratch ctx &&
        (LowerEndToEnd.validateLowerProgram m ro p cert ||
      (checkMonoProgram m && checkProgramCFG p && OptimizeProofs.certifyLoweredProg p &&
        checkRodataCert p p.rodataTables && checkFunctionKinds p &&
        checkRootBindingABI m ro p cert && checkNodeLinksABI ctx &&
        cert.nodes.toList.all (fun n =>
          validateLowerNodeABICertWithTbl tbl outs rf nf ctx n &&
            checkABICoreFactsCertWithTbl tbl outs rf nf ctx n))))
  | .exactHost =>
    LowerEndToEnd.validateLowerProgram m ro p cert ||
      (checkMonoProgram m && checkProgramCFG p && OptimizeProofs.certifyLoweredProg p &&
        checkRodataCert p p.rodataTables && checkFunctionKinds p &&
        checkRootBindingABI m ro p cert && checkNodeLinksABI ctx &&
        cert.nodes.toList.all (fun n =>
          validateLowerNodeABICertWithTbl tbl outs rf nf ctx n &&
            checkABICoreFactsCertWithTbl tbl outs rf nf ctx n))

private theorem validateLowerProgramABICert_nil_to_computed (rf : RegFactsCert)
    (m : MonoProgram) (ro : MonoRodata) (p : Program) (cert : LowerCert)
    (policy : ObservationPolicy)
    (h : validateLowerProgramABICert rf [] m ro p cert policy = true) :
    validateLowerProgramABICert rf (computeNarrowFacts p) m ro p cert policy = true := by
  unfold validateLowerProgramABICert at h ⊢
  obtain ⟨⟨hrf, _⟩, hbody⟩ := by simpa only [Bool.and_eq_true] using h
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hrf,
    Bool.or_eq_true_iff.mpr (Or.inr (computeNarrow_checked p))⟩, ?_⟩
  cases policy with
  | exactHost =>
    obtain hleg | habi := Bool.or_eq_true_iff.mp hbody
    · exact Bool.or_eq_true_iff.mpr (Or.inl hleg)
    · obtain ⟨hpre, hall⟩ := Bool.and_eq_true_iff.mp habi
      refine Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨hpre, List.all_eq_true.mpr ?_⟩))
      intro n hn
      obtain ⟨hv, hc⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall n hn)
      rw [validateLowerNodeABICertWithTbl_build] at hv ⊢
      rw [checkABICoreFactsCertWithTbl_build] at hc ⊢
      exact Bool.and_eq_true_iff.mpr
        ⟨validateLowerNodeABICert_nil_mono rf _ _ n hv,
         checkABICoreFactsCert_nil_mono rf _ _ n .exactHost hc⟩
  | allocationCursor =>
    obtain hcur | hexact := Bool.or_eq_true_iff.mp hbody
    · obtain hleg | habi := Bool.or_eq_true_iff.mp hcur
      · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl hleg)))
      · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr
          (validateCursorProgramABICert_nil_mono rf _ m ro p cert habi))))
    · obtain ⟨hns, hrest⟩ := Bool.and_eq_true_iff.mp hexact
      refine Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨hns, ?_⟩))
      obtain hleg | habi := Bool.or_eq_true_iff.mp hrest
      · exact Bool.or_eq_true_iff.mpr (Or.inl hleg)
      · obtain ⟨hpre, hall⟩ := Bool.and_eq_true_iff.mp habi
        refine Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨hpre, List.all_eq_true.mpr ?_⟩))
        intro n hn
        obtain ⟨hv, hc⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall n hn)
        rw [validateLowerNodeABICertWithTbl_build] at hv ⊢
        rw [checkABICoreFactsCertWithTbl_build] at hc ⊢
        exact Bool.and_eq_true_iff.mpr
          ⟨validateLowerNodeABICert_nil_mono rf _ _ n hv,
           checkABICoreFactsCert_nil_mono rf _ _ n .exactHost hc⟩

/-- Fast syntactic check for `rawStackAlloc` nodes, which are never accepted under `.exactHost`. -/
def certHasStackAlloc (cert : LowerCert) : Bool :=
  cert.nodes.toList.any fun n =>
    match n.srcCode with
    | .letBind _ (.app `LeanSVM.rawStackAlloc _) _ => true
    | _ => false

def validateLowerProgramABI (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) (policy : ObservationPolicy := .exactHost) : Bool :=
  match policy with
  | .exactHost =>
    if certHasStackAlloc cert then false
    else
      let rf := computeRegFacts p
      validateLowerProgramABICert rf [] m ro p cert .exactHost ||
        validateLowerProgramABICert rf (computeNarrowFacts p) m ro p cert .exactHost
  | .allocationCursor =>
    let rf := computeRegFacts p
    validateLowerProgramABICert rf [] m ro p cert .allocationCursor ||
      validateLowerProgramABICert rf (computeNarrowFacts p) m ro p cert .allocationCursor

/-- Exact-host ABI validator parameterized by precomputed `rf` and `nf` certificates. -/
def validateLowerProgramABIExactWith (rf : RegFactsCert) (nf : NarrowFactsCert)
    (m : MonoProgram) (ro : MonoRodata) (p : Program) (cert : LowerCert) : Bool :=
  if certHasStackAlloc cert then false
  else
    validateLowerProgramABICert rf [] m ro p cert .exactHost ||
      validateLowerProgramABICert rf nf m ro p cert .exactHost

theorem validateLowerProgramABI_exact_eq (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) :
    validateLowerProgramABIExactWith (computeRegFacts p) (computeNarrowFacts p) m ro p cert =
      validateLowerProgramABI m ro p cert := rfl

private theorem validateLowerProgramABI_to_computed {m ro p cert policy}
    (h : validateLowerProgramABI m ro p cert policy = true) :
    validateLowerProgramABICert (computeRegFacts p) (computeNarrowFacts p) m ro p cert policy = true := by
  unfold validateLowerProgramABI at h
  cases policy with
  | exactHost =>
    dsimp only at h
    split at h
    · contradiction
    · obtain hnil | hcomp := Bool.or_eq_true_iff.mp h
      · exact validateLowerProgramABICert_nil_to_computed (computeRegFacts p) m ro p cert .exactHost hnil
      · exact hcomp
  | allocationCursor =>
    dsimp only at h
    obtain hnil | hcomp := Bool.or_eq_true_iff.mp h
    · exact validateLowerProgramABICert_nil_to_computed (computeRegFacts p) m ro p cert .allocationCursor hnil
    · exact hcomp

/-- Scratch ownership for the source states reachable from one actual runtime input. -/
def ReachableScratchAt (priv : Input → Ptr → Prop) (ctx : LowerCtx) (x : Input) : Prop :=
  ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
    ABIScratch ctx { x with privateRegion := priv x } s

/-- Scratch ownership over every runtime input. -/
def ReachableScratch (priv : Input → Ptr → Prop) (ctx : LowerCtx) : Prop :=
  ∀ x, ReachableScratchAt priv ctx x

private theorem validateLowerProgramABI_cert_sound_at (m : MonoProgram) (ro : MonoRodata)
    (p : Program) (cert : LowerCert) (priv : Input → Ptr → Prop) (x : Input)
    (h : validateLowerProgramABICert (computeRegFacts p) (computeNarrowFacts p) m ro p cert = true)
    (hscratch : ReachableScratchAt priv ⟨m, ro, p, cert⟩ x)
    (haccess : ∀ s, MonoStepStar m ro (MonoState.init m x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutsideAt priv m ro p x := by
  intro y hsource
  unfold validateLowerProgramABICert at h
  obtain ⟨⟨_, _⟩, h⟩ := by simpa only [Bool.and_eq_true] using h
  obtain hlegacy | habi := Bool.or_eq_true_iff.mp h
  · exact lowerRefines_weaken (LowerEndToEnd.validateLowerProgram_sound m ro p cert hlegacy) priv x y hsource
  · simp only [Bool.and_eq_true, List.all_eq_true] at habi
    obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hkind⟩, hroot⟩, hlinks⟩, hnodes⟩ := habi
    have hentry : EntryRelWith certifiedNarrowK ⟨m, ro, p, cert⟩ :=
      narrow_lift_entry (ctx := ⟨m, ro, p, cert⟩) (computeNarrow_checked p)
        (lift_entry (ctx := ⟨m, ro, p, cert⟩) (compute_checked p)
          (checkRootBindingABI_sound m ro p cert hroot))
    have hsim : ∀ n ∈ cert.nodes.toList,
        NodeSimulationWith certifiedNarrowK (ABIInvariant ⟨m, ro, p, cert⟩) ⟨m, ro, p, cert⟩ n := by
      intro n hn
      have hc := (hnodes n hn).2
      rw [checkABICoreFactsCertWithTbl_build] at hc
      exact checkABICoreFacts_sound _ n hkind hn hc
    let xa : Input := { x with privateRegion := priv x }
    have _hgraph := checkNodeLinksABI_graph ⟨m, ro, p, cert⟩ hlinks
    obtain ⟨z, hz, ho⟩ := simulation_compose_with
      (withNarrowFacts_empty (withFacts_empty abi_empty)) (ABIInvariant ⟨m, ro, p, cert⟩)
      ⟨m, ro, p, cert⟩ hentry hsim xa y hsource
      (fun state hs => ⟨hscratch state hs, haccess state hs⟩)
    exact ⟨z, hz, ho⟩

/-- Kernel composition requires scratch ownership and source separation only at the actual input. -/
theorem validateLowerProgramABI_sound_at (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) (priv : Input → Ptr → Prop) (x : Input)
    (h : validateLowerProgramABI m ro p cert = true)
    (hscratch : ReachableScratchAt priv ⟨m, ro, p, cert⟩ x)
    (haccess : ∀ s, MonoStepStar m ro (MonoState.init m x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutsideAt priv m ro p x :=
  validateLowerProgramABI_cert_sound_at m ro p cert priv x
    (validateLowerProgramABI_to_computed h) hscratch haccess

/-- Cursor-aware whole-program validation. Intermediate memory is exact, and every
allocation frontier is tied to actual source reachability. All other host fields remain exact. -/
theorem validateLowerProgramABI_stackAlloc_sound_at (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) (x : Input)
    (h : validateLowerProgramABI m ro p cert .allocationCursor = true)
    (hfrontier : Cursor.ReachableFrontierAt ⟨m, ro, p, cert⟩ x) :
    LowerRefinesCursorAt EmptyPrivate m ro p x := by
  have h := validateLowerProgramABI_to_computed h
  unfold validateLowerProgramABICert at h
  obtain ⟨⟨hf, hnf⟩, hc⟩ := by simpa only [Bool.and_eq_true] using h
  obtain hcur | hexact := Bool.or_eq_true_iff.mp hc
  · obtain hlegacy | habi := Bool.or_eq_true_iff.mp hcur
    · exact Cursor.validateProgram_sound_at hlegacy hfrontier
    · exact validateCursorProgramABI_sound_at habi hfrontier
  · obtain ⟨hscratch, hexact⟩ := Bool.and_eq_true_iff.mp hexact
    have hvalid : validateLowerProgramABICert (computeRegFacts p) (computeNarrowFacts p)
        m ro p cert = true := by
      simpa only [validateLowerProgramABICert, Bool.and_eq_true] using
        And.intro (And.intro hf hnf) hexact
    intro y hy
    obtain ⟨z, hz, ho⟩ := validateLowerProgramABI_cert_sound_at m ro p cert EmptyPrivate x hvalid
      (fun ms _ => checkNoScratch_sound hscratch _ ms)
      (fun ms _ => LowerMemory.loadsOutsidePrivate_no_private _ (fun _ h => h) ms) y hy
    exact ⟨z, hz, ho.cursor⟩

/-- Kernel composition with an explicit input-dependent lowering scratch policy. -/
theorem validateLowerProgramABI_sound (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) (priv : Input → Ptr → Prop)
    (h : validateLowerProgramABI m ro p cert = true)
    (hscratch : ReachableScratch priv ⟨m, ro, p, cert⟩)
    (haccess : ∀ x s, MonoStepStar m ro (MonoState.init m x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutside priv m ro p := by
  intro x
  exact validateLowerProgramABI_sound_at m ro p cert priv x h (hscratch x) (haccess x)

/-- Scratch-aware cursor relation layered with `StackNarrowFactsOk` (orthogonal to `LowerCursorDisplaced`). -/
private def NarrowScratchRel (priv : Input → Ptr → Prop) (ctx : LowerCtx) (n : LowerNode)
    (ks : List CallFrameRel) (x : Input) (ms : MonoState)
    (ic : IRCursor) (cs : List IRCursor) : Prop :=
  LowerCursorDisplaced.ScratchRel priv ctx n ks x ms ic cs ∧
    StackNarrowFactsOk ctx.target (computeNarrowFacts ctx.target) (ic :: cs)

private def NarrowScratchNodeSim (priv : Input → Ptr → Prop) (ctx : LowerCtx) (n : LowerNode)
    (ready : Input → MonoState → Prop := Cursor.AllocationReady ctx) : Prop :=
  ∀ ks x ms ic cs, NarrowScratchRel priv ctx n ks x ms ic cs →
    LowerCursorDisplaced.BoundaryABIInvariant ctx { x with privateRegion := priv x } ms →
    ready x ms →
    LowerCursorDisplaced.DisplacedClockReady priv ctx x ms →
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        CursorObsEqOutside priv x y z) ∧
    ((∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
        ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          NarrowScratchRel priv ctx n' ks' x (.running code env k mc) ic' cs') ∨
     (∃ kMid mid', 0 < kMid ∧ LowerCursorDisplaced.MonoStepN ctx.source ctx.rodata kMid ms mid' ∧
        ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          NarrowScratchRel priv ctx n' ks' x mid' ic' cs'))

private theorem lift_scratch_narrow {priv ctx n}
    (h : LowerCursorDisplaced.ScratchNodeSim priv ctx n) :
    NarrowScratchNodeSim priv ctx n := by
  intro ks x ms ic cs ⟨hsr, hnf⟩ habi hready hclock
  obtain ⟨hh, hnext⟩ := h ks x ms ic cs hsr habi hready hclock
  refine ⟨hh, ?_⟩
  rcases hnext with h1 | ⟨kMid, mid', hpos, hmulti, j, hj, n', ks', ic', cs', hnode, hseg, hsr'⟩
  · left
    intro code env k mc hstep
    obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hsr'⟩ := h1 code env k mc hstep
    exact ⟨j, hj, n', ks', ic', cs', hnode, hseg, hsr',
      StackSegs_preserves_narrowFacts (computeNarrow_checked ctx.target) hseg hnf⟩
  · right
    exact ⟨kMid, mid', hpos, hmulti, j, hj, n', ks', ic', cs', hnode, hseg, hsr',
      StackSegs_preserves_narrowFacts (computeNarrow_checked ctx.target) hseg hnf⟩

private theorem narrow_scratch_ordinary {priv ctx n}
    (hsim : NodeSimulationWith certifiedNarrowK (ABIInvariant ctx) ctx n)
    (hn : n ∈ ctx.cert.nodes.toList)
    (hsafe : LowerStackAlloc.Cursor.SafeCode n.srcCode) :
    NarrowScratchNodeSim priv ctx n := by
  intro ks x ms ic cs ⟨⟨code, env, k, mc, hms, _, hrC⟩, hnf⟩ habi _ _
  have hcode : code = n.srcCode := by
    obtain ⟨c, e, kont, mach, he, hc, _⟩ := hrC
    cases he
    exact hc
  subst ms
  have habiFull : ABIInvariant ctx { x with privateRegion := priv x } (.running code env k mc) :=
    ⟨habi.1, (habi.2 ⟨n, hn, env, k, mc, hcode ▸ rfl⟩).1⟩
  have habi' : ABIInvariant ctx { x with privateRegion := priv x }
      (.running code env k (LowerStackAlloc.Cursor.rebaseMach ic.env.stackSp mc)) :=
    (LowerCursorScratch.cursor_abiInvariant_rebase ctx { x with privateRegion := priv x }
      ic.env.stackSp code env k mc).mp habiFull
  obtain ⟨hh, hn⟩ := hsim ks { x with privateRegion := priv x } _ ic cs
    (withNarrowFacts_rel.mpr ⟨hrC, hnf⟩) habi'
  constructor
  · intro y hstep
    obtain ⟨ic', z, hseg, hret, ho⟩ := hh (LowerStackAlloc.Cursor.rebaseOutput ic.env.stackSp y)
      (LowerStackAlloc.Cursor.step_rebase _ (hcode ▸ hsafe) hstep)
    exact ⟨ic', z, hseg, hret,
      LowerCursorScratch.cursor_obs_outside_of_rebase priv x ic.env.stackSp y z ho⟩
  · left
    intro code' env' k' mc' hstep
    obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hrN'⟩ :=
      hn code' env' k' (LowerStackAlloc.Cursor.rebaseMach ic.env.stackSp mc')
        (LowerStackAlloc.Cursor.step_rebase _ (hcode ▸ hsafe) hstep)
    obtain ⟨hrC', hnf'⟩ := withNarrowFacts_rel.mp hrN'
    have hsp : ic'.env.stackSp = ic.env.stackSp := by
      obtain ⟨c, e, kont, mach, he, _, _, _, _, _, _, _, hh0, _⟩ := hrC'
      cases he
      have hs := congrArg CompileProofs.SvmMeta.stackSp hh0
      exact hs
    refine ⟨j, hj, n', ks', ic', cs', hnode, hseg, ?_, hnf'⟩
    apply LowerCursorDisplaced.scratchRel_of_rebased
    rw [hsp]
    exact hrC'

/-- Relax the syntactic frontier only when every matching node is a checked ordinary
    allocation. In particular, a displaced clock cannot justify an unrelated allocation. -/
def FrameFrontier (ctx : LowerCtx) (x : Input) (s : MonoState) : Prop :=
  (∀ code env k mc, s = .running code env k mc →
    ∀ n ∈ ctx.cert.nodes.toList, n.srcCode = code → checkAllocABI ctx n = true) ∧
  FrameAllocationReady (computeRegFacts ctx.target) ctx x s

private theorem narrow_frame_step {priv ctx n} (hn : n ∈ ctx.cert.nodes.toList)
    (sim : NarrowScratchNodeSim priv ctx n) :
    NarrowScratchNodeSim priv ctx n (fun x s => Cursor.AllocationReady ctx x s ∨ FrameFrontier ctx x s) := by
  intro ks x ms ic cs hr habi hready hclock
  rcases hready with all | ⟨ordinary, ready⟩
  · exact sim ks x ms ic cs hr habi all hclock
  obtain ⟨hsr, hnf⟩ := hr
  have checked : checkAllocABI ctx n = true := by
    obtain ⟨code, env, k, mc, hms, _, rel⟩ := hsr
    obtain ⟨_, _, _, _, eq, hc, _⟩ := rel
    cases eq
    exact ordinary code env k mc hms n hn hc.symm
  have ⟨_, _, _, _, _, _, rel⟩ := hsr
  obtain ⟨hh, step⟩ := allocationABI_in_frame (computeRegFacts ctx.target) hn checked
    ks x ms ic cs hsr (withFacts_rel.mp rel).2 ready
  refine ⟨hh, Or.inl ?_⟩
  intro code env k mc hs
  obtain ⟨j, hj, n', ks', ic', cs', node, seg, rel'⟩ := step code env k mc hs
  exact ⟨j, hj, n', ks', ic', cs', node, seg, rel',
    StackSegs_preserves_narrowFacts (computeNarrow_checked ctx.target) seg hnf⟩

private theorem narrow_scratch_star (priv : Input → Ptr → Prop) (ctx : LowerCtx)
    (hsim : ∀ n ∈ ctx.cert.nodes.toList, NarrowScratchNodeSim priv ctx n) :
    ∀ k ms y n ks x ic cs,
      LowerCursorDisplaced.MonoStepN ctx.source ctx.rodata k ms (.halted y) →
      n ∈ ctx.cert.nodes.toList →
      NarrowScratchRel priv ctx n ks x ms ic cs →
      StackGood ctx.target (ic :: cs) →
      (∀ s, MonoStepStar ctx.source ctx.rodata ms s →
        LowerCursorDisplaced.BoundaryABIInvariant ctx { x with privateRegion := priv x } s) →
      (∀ s, MonoStepStar ctx.source ctx.rodata ms s →
        Cursor.AllocationReady ctx x s ∨ FrameFrontier ctx x s) →
      (∀ s, MonoStepStar ctx.source ctx.rodata ms s →
        LowerCursorDisplaced.DisplacedClockReady priv ctx x s) →
      ∃ ic' z, IRSegs ctx.target (bottom ic cs) ic' ∧
        ic'.Ret z.retCode z.finalMem z.finalHost ∧ CursorObsEqOutside priv x y z := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro ms y n ks x ic cs hsteps hn hr hg habi hready hclock
    obtain ⟨hh, hnext⟩ := narrow_frame_step hn (hsim n hn) ks x ms ic cs hr
      (habi ms (.refl _)) (hready ms (.refl _)) (hclock ms (.refl _))
    cases hsteps with
    | zero =>
      obtain ⟨⟨code, env, k', mc, hms, _⟩, _⟩ := hr
      cases hms
    | @succ k' _ mid _ hs hrest =>
      rcases hnext with h1step | ⟨kMid, mid', hpos, hmulti, j, _, n', ks', ic', cs', hn', hseg, hr'⟩
      · cases mid with
        | halted o =>
          have ho : o = y := by
            cases hrest with
            | zero => rfl
            | succ h _ => cases h
          subst o
          have hcs : cs = [] := by
            obtain ⟨⟨code, env, kont, mc, hms, _, hsr⟩, _⟩ := hr
            obtain ⟨c, e, kt, mach, he, _, hk, _⟩ := hsr
            cases he
            subst ms
            cases hs
            exact (withFacts_empty LowerABIEndToEnd.abi_empty hk).2
          subst cs
          exact hh y hs
        | trapped =>
          cases hrest with
          | succ h _ => cases h
        | running code env kont mc =>
          obtain ⟨j, _, n', ks', ic', cs', hn', hseg, hr'⟩ := h1step code env kont mc hs
          have hmem : n' ∈ ctx.cert.nodes.toList :=
            Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn')
          obtain ⟨hg', hbot⟩ := hseg.good_bottom hg
          obtain ⟨last, z, hrun, hret, ho⟩ := ih k' (Nat.lt_succ_self k')
            (.running code env kont mc) y n' ks' x ic' cs' hrest hmem hr' hg'
            (fun s h => habi s (.step hs h))
            (fun s h => hready s (.step hs h))
            (fun s h => hclock s (.step hs h))
          exact ⟨last, z, (hbot ic cs ic' cs' rfl rfl).trans hrun, hret, ho⟩
      · obtain ⟨hle, hrem⟩ := LowerCursorDisplaced.monoStepN_prefix_halted hmulti (.succ hs hrest)
        have hlt : k' + 1 - kMid < k' + 1 := Nat.sub_lt (Nat.succ_pos k') hpos
        have hmem : n' ∈ ctx.cert.nodes.toList :=
          Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn')
        obtain ⟨hg', hbot⟩ := hseg.good_bottom hg
        have hstarMid : MonoStepStar ctx.source ctx.rodata ms mid' :=
          LowerCursorDisplaced.monoStepN_to_star hmulti
        obtain ⟨last, z, hrun, hret, ho⟩ := ih (k' + 1 - kMid) hlt
          mid' y n' ks' x ic' cs' hrem hmem hr' hg'
          (fun s h => habi s (LowerCursorDisplaced.monoStepStar_trans hstarMid h))
          (fun s h => hready s (LowerCursorDisplaced.monoStepStar_trans hstarMid h))
          (fun s h => hclock s (LowerCursorDisplaced.monoStepStar_trans hstarMid h))
        exact ⟨last, z, (hbot ic cs ic' cs' rfl rfl).trans hrun, hret, ho⟩

private theorem narrow_scratch_compose (priv : Input → Ptr → Prop) (ctx : LowerCtx)
    (he : EntryRelWith certifiedNarrowK ctx)
    (hsim : ∀ n ∈ ctx.cert.nodes.toList, NarrowScratchNodeSim priv ctx n)
    (x : Input)
    (habi : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      LowerCursorDisplaced.BoundaryABIInvariant ctx { x with privateRegion := priv x } s)
    (hready : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      Cursor.AllocationReady ctx x s ∨ FrameFrontier ctx x s)
    (hclock : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      LowerCursorDisplaced.DisplacedClockReady priv ctx x s) :
    LowerRefinesCursorAt priv ctx.source ctx.rodata ctx.target x := by
  intro y hy
  unfold MonoHalts at hy
  generalize hinit : MonoState.init ctx.source x = s at hy habi hready hclock
  cases s with
  | halted o =>
    unfold MonoState.init at hinit
    split at hinit
    · split at hinit
      all_goals cases hinit
    · cases hinit
  | trapped =>
    cases hy with
    | step h _ => cases h
  | running code env k mc =>
    obtain ⟨blk, hb, n, hn, hrN⟩ := he { x with privateRegion := priv x } code env k mc hinit
    obtain ⟨hrC, hnf⟩ := withNarrowFacts_rel.mp hrN
    have hm : n ∈ ctx.cert.nodes.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn)
    obtain ⟨steps, hsteps⟩ := LowerCursorDisplaced.monoStepN_of_star hy
    obtain ⟨last, z, hrun, hret, ho⟩ := narrow_scratch_star priv ctx hsim steps
      (.running code env k mc) y n [] x _ [] hsteps hm
      ⟨LowerCursorDisplaced.scratchRel_of_exact hrC, hnf⟩ True.intro habi hready hclock
    exact ⟨z, irRun_to_halts ⟨blk, hb, last, hrun, hret⟩, ho⟩

/-- Node gate for scratch-aware cursor validation with hoisted out-slot summaries. -/
def checkCursorScratchNodeCertWithOuts (outs : List OutSlotSummary)
    (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  LowerCursorDisplaced.checkSha256ABI ctx n ||
    LowerCursorHeader.checkLoopScalarJoinReturn ctx n ||
    LowerCursorHeader.checkRecursiveScalarHeaderCert rf ctx n ||
    LowerCursorDisplacedBranched.checkBranchedClockCert rf ctx n ||
    LowerCursorDisplaced.checkDisplacedClockCert rf ctx n ||
    checkAllocABICert rf ctx n ||
    (decide (LowerStackAlloc.Cursor.SafeCode n.srcCode) &&
      (checkABICoreFactsCertWith outs rf nf ctx n ||
        LowerCursorDisplaced.checkSafeSyscallABI ctx n))

/-- Node gate for scratch-aware cursor validation with hoisted ABI tables and out-slot summaries. -/
def checkCursorScratchNodeCertWithTbl (tbl : ABITables) (outs : List OutSlotSummary)
    (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  LowerCursorDisplaced.checkSha256ABI ctx n ||
    LowerCursorHeader.checkLoopScalarJoinReturn ctx n ||
    LowerCursorHeader.checkRecursiveScalarHeaderCert rf ctx n ||
    LowerCursorDisplacedBranched.checkBranchedClockCert rf ctx n ||
    LowerCursorDisplaced.checkDisplacedClockCert rf ctx n ||
    checkAllocABICert rf ctx n ||
    (decide (LowerStackAlloc.Cursor.SafeCode n.srcCode) &&
      (checkABICoreFactsCertWithTbl tbl outs rf nf ctx n ||
        LowerCursorDisplaced.checkSafeSyscallABI ctx n))

theorem checkCursorScratchNodeCertWithTbl_build (outs : List OutSlotSummary)
    (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx) (n : LowerNode) :
    checkCursorScratchNodeCertWithTbl (buildABITables ctx) outs rf nf ctx n =
      checkCursorScratchNodeCertWithOuts outs rf nf ctx n := by
  unfold checkCursorScratchNodeCertWithTbl checkCursorScratchNodeCertWithOuts
  simp only [checkABICoreFactsCertWithTbl_build]

/-- Node gate for scratch-aware cursor validation with ABI scratch and displaced clock regions. -/
def checkCursorScratchNodeCertWith (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx)
    (n : LowerNode) : Bool :=
  checkCursorScratchNodeCertWithOuts (helperOutSummaries ctx.target nf) rf nf ctx n

def checkCursorScratchNodeCert (rf : RegFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkCursorScratchNodeCertWith rf (computeNarrowFacts ctx.target) ctx n

def checkCursorScratchNode (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkCursorScratchNodeCertWith (computeRegFacts ctx.target) (computeNarrowFacts ctx.target) ctx n

theorem checkCursorScratchNode_sound {priv : Input → Ptr → Prop} {ctx n}
    (hkind : checkFunctionKinds ctx.target = true)
    (hn : n ∈ ctx.cert.nodes.toList) (h : checkCursorScratchNode ctx n = true) :
    NarrowScratchNodeSim priv ctx n := by
  unfold checkCursorScratchNode checkCursorScratchNodeCertWith checkCursorScratchNodeCertWithOuts at h
  obtain h1 | habi := Bool.or_eq_true_iff.mp h
  · obtain h2 | halloc := Bool.or_eq_true_iff.mp h1
    · obtain h3 | hdisp := Bool.or_eq_true_iff.mp h2
      · obtain h4 | hbr := Bool.or_eq_true_iff.mp h3
        · obtain h5 | hhdr := Bool.or_eq_true_iff.mp h4
          · obtain hsha | hlsj := Bool.or_eq_true_iff.mp h5
            · exact lift_scratch_narrow (LowerCursorDisplaced.checkSha256ABI_sim hn hsha)
            · exact lift_scratch_narrow (LowerCursorHeader.loopScalarJoinReturn_sim hn hlsj)
          · exact lift_scratch_narrow (LowerCursorHeader.recursiveScalarHeader_sim hn hhdr)
        · exact lift_scratch_narrow (LowerCursorDisplacedBranched.branchedClock_sim hn hbr)
      · exact lift_scratch_narrow (LowerCursorDisplaced.displacedClock_sim hn hdisp)
    · exact lift_scratch_narrow (allocationABI_step hn halloc)
  · obtain ⟨hsafe, hcore⟩ := Bool.and_eq_true_iff.mp habi
    obtain habiCore | hsys := Bool.or_eq_true_iff.mp hcore
    · exact narrow_scratch_ordinary (checkABICoreFacts_sound ctx n hkind hn habiCore) hn
        (of_decide_eq_true hsafe)
    · exact lift_scratch_narrow
        (LowerCursorDisplaced.checkSafeSyscallABI_scratch_sim hn (of_decide_eq_true hsafe) hsys)

private theorem checkCursorScratchNodeCertWith_nil_mono (rf : RegFactsCert) (nf : NarrowFactsCert)
    (ctx : LowerCtx) (n : LowerNode)
    (h : checkCursorScratchNodeCertWith rf [] ctx n = true) :
    checkCursorScratchNodeCertWith rf nf ctx n = true := by
  unfold checkCursorScratchNodeCertWith checkCursorScratchNodeCertWithOuts at h ⊢
  obtain h1 | h2 := Bool.or_eq_true_iff.mp h
  · exact Bool.or_eq_true_iff.mpr (Or.inl h1)
  · obtain ⟨hs, hcore⟩ := Bool.and_eq_true_iff.mp h2
    refine Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨hs, ?_⟩))
    obtain habi | hsys := Bool.or_eq_true_iff.mp hcore
    · exact Bool.or_eq_true_iff.mpr (Or.inl
        (checkABICoreFactsCert_nil_mono rf nf ctx n .exactHost habi))
    · exact Bool.or_eq_true_iff.mpr (Or.inr hsys)

/-- The ABI-aware route bounds IR call depth by the number of source continuations. -/
def checkScratchFrames (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx) : Bool :=
  let outs := helperOutSummaries ctx.target nf
  let tbl := buildABITables ctx
  checkMonoProgram ctx.source && checkProgramCFG ctx.target && OptimizeProofs.certifyLoweredProg ctx.target &&
    checkRodataCert ctx.target ctx.target.rodataTables && checkFunctionKinds ctx.target &&
    checkRootBindingABI ctx.source ctx.rodata ctx.target ctx.cert && checkNodeLinksABI ctx &&
    ctx.cert.nodes.toList.all (checkCursorScratchNodeCertWithTbl tbl outs rf nf ctx)

/-- Whole-program scratch-aware cursor validator including displaced clock buffers. -/
def validateLowerProgramABICursorScratchWith (rf : RegFactsCert) (nf : NarrowFactsCert)
    (m : MonoProgram) (ro : MonoRodata) (p : Program) (cert : LowerCert) : Bool :=
  checkRegFacts p rf && (nf.isEmpty || checkNarrowFacts p nf) &&
    (checkScratchFrames rf nf ⟨m, ro, p, cert⟩ ||
      validateLowerProgramABICert rf nf m ro p cert .allocationCursor)

def validateLowerProgramABICursorScratch (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) : Bool :=
  validateLowerProgramABICursorScratchWith (computeRegFacts p) (computeNarrowFacts p) m ro p cert

theorem validateLowerProgramABICursorScratch_with_eq (m : MonoProgram) (ro : MonoRodata)
    (p : Program) (cert : LowerCert) :
    validateLowerProgramABICursorScratchWith (computeRegFacts p) (computeNarrowFacts p)
      m ro p cert =
    validateLowerProgramABICursorScratch m ro p cert := rfl

private theorem validateLowerProgramABICursorScratch_to_computed {m ro p cert}
    (h : validateLowerProgramABICursorScratch m ro p cert = true) :
    validateLowerProgramABICursorScratchWith (computeRegFacts p) (computeNarrowFacts p)
      m ro p cert = true :=
  h

/-- Reachable displaced-clock buffer readiness for one runtime input under privacy policy `priv`. -/
def ReachableDisplacedClockAt (priv : Input → Ptr → Prop) (ctx : LowerCtx) (x : Input) : Prop :=
  ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
    LowerCursorDisplaced.DisplacedClockReady priv ctx x s

/-- Frame-specific readiness is only available on a certificate whose checked node
    simulations preserve the ABI stack relation. -/
def ReplayFrontier (ctx : LowerCtx) (x : Input) (s : MonoState) : Prop :=
  Cursor.AllocationReady ctx x s ∨
    (checkScratchFrames (computeRegFacts ctx.target) (computeNarrowFacts ctx.target) ctx = true ∧
      FrameFrontier ctx x s)

theorem validateLowerProgramABICursorScratch_sound_replay (m : MonoProgram) (ro : MonoRodata)
    (p : Program) (cert : LowerCert) (priv : Input → Ptr → Prop) (x : Input)
    (h : validateLowerProgramABICursorScratch m ro p cert = true)
    (hscratch : ReachableScratchAt priv ⟨m, ro, p, cert⟩ x)
    (haccess : ∀ s, MonoStepStar m ro (MonoState.init m x) s →
      LowerCursorDisplaced.BoundaryLoadsOutsidePrivate ⟨m, ro, p, cert⟩
        { x with privateRegion := priv x } s)
    (hfrontier : ∀ s, MonoStepStar m ro (MonoState.init m x) s →
      ReplayFrontier ⟨m, ro, p, cert⟩ x s)
    (hclock : ReachableDisplacedClockAt priv ⟨m, ro, p, cert⟩ x) :
    LowerRefinesCursorAt priv m ro p x := by
  have h := validateLowerProgramABICursorScratch_to_computed h
  unfold validateLowerProgramABICursorScratchWith at h
  obtain ⟨⟨_, _⟩, hmain⟩ := by simpa only [Bool.and_eq_true] using h
  by_cases hdisp : checkScratchFrames (computeRegFacts p) (computeNarrowFacts p) ⟨m, ro, p, cert⟩ = true
  · simp only [checkScratchFrames, Bool.and_eq_true, List.all_eq_true] at hdisp
    obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hkind⟩, hroot⟩, _⟩, hnodes⟩ := hdisp
    apply narrow_scratch_compose priv ⟨m, ro, p, cert⟩
      (narrow_lift_entry (ctx := ⟨m, ro, p, cert⟩) (computeNarrow_checked p)
        (lift_entry (ctx := ⟨m, ro, p, cert⟩) (compute_checked p)
          (checkRootBindingABI_sound m ro p cert hroot)))
      ?_ x (fun s hs => ⟨hscratch s hs, haccess s hs⟩)
      (fun s hs => (hfrontier s hs).imp_right And.right) hclock
    intro n hn
    have hnode : checkCursorScratchNode ⟨m, ro, p, cert⟩ n = true := by
      have htbl := hnodes n hn
      rw [checkCursorScratchNodeCertWithTbl_build] at htbl
      exact htbl
    exact checkCursorScratchNode_sound hkind hn hnode
  · have hcur := (Bool.or_eq_true_iff.mp hmain).resolve_left hdisp
    have hready : Cursor.ReachableFrontierAt ⟨m, ro, p, cert⟩ x :=
      fun s hs => (hfrontier s hs).resolve_right fun policy => hdisp policy.1
    have hcur' : validateLowerProgramABI m ro p cert .allocationCursor = true :=
      Bool.or_eq_true_iff.mpr (Or.inr hcur)
    exact LowerCursorScratchCompose.lowerRefinesCursorAt_mono
      (validateLowerProgramABI_stackAlloc_sound_at m ro p cert x hcur' hready)
      (fun _ hF => False.elim hF)

/-- Whole-program soundness for scratch-aware cursor validation with ABI scratch and displaced
    clock buffers, yielding `LowerRefinesCursorAt priv` ready for `LowerScratchObs` composition.
    Load separation is scoped to certificate-node boundaries (`BoundaryLoadsOutsidePrivate`),
    allowing the internally verified clock load inside a displaced clock region. -/
theorem validateLowerProgramABICursorScratch_sound_at (m : MonoProgram) (ro : MonoRodata)
    (p : Program) (cert : LowerCert) (priv : Input → Ptr → Prop) (x : Input)
    (h : validateLowerProgramABICursorScratch m ro p cert = true)
    (hscratch : ReachableScratchAt priv ⟨m, ro, p, cert⟩ x)
    (haccess : ∀ s, MonoStepStar m ro (MonoState.init m x) s →
      LowerCursorDisplaced.BoundaryLoadsOutsidePrivate ⟨m, ro, p, cert⟩
        { x with privateRegion := priv x } s)
    (hfrontier : Cursor.ReachableFrontierAt ⟨m, ro, p, cert⟩ x)
    (hclock : ReachableDisplacedClockAt priv ⟨m, ro, p, cert⟩ x) :
    LowerRefinesCursorAt priv m ro p x := by
  exact validateLowerProgramABICursorScratch_sound_replay m ro p cert priv x h hscratch haccess
    (fun s hs => Or.inl (hfrontier s hs)) hclock

end LeanSVM.Compiler.LowerABIEndToEnd
