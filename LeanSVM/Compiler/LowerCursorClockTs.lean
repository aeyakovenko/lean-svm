import LeanSVM.Compiler.LowerCursorDisplaced

/-!
The second read of a combined clock step (`lean-svm#173`): `Clock.unix_timestamp` at byte 32.

`getClockSlotAndTs` loads offsets 0 and 32 of one 40-byte buffer. The buffer is displaced, so the
source pointer and the IR `stackAddr` differ and no `VarRep` relates them. The combined step
therefore consumes both loads, and the pointer stays dead in the successor node.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.LowerCursorClockTs

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.LowerHelpers LeanSVM.Compiler.LowerHelpers.Support
open LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerStackAlloc LeanSVM.Compiler.LowerStackAlloc.Cursor
open LeanSVM.Compiler.LowerClockNoEscape
open LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerCursorDisplaced
open LeanSVM.Verify

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-! ## 1. Post-state of the second read -/

/-- Representation of a source variable bound by the second read, if it is one. -/
def tsRep? (t? : Option ClockTs) (r? : Option ClockTsRegs) (v : MonoVar) : Option VarRep :=
  match t?, r? with
  | some t, some r =>
    if v = t.ts then some (.reg r.rTs)
    else if v = t.st2 then some .erased
    else if v = t.c32 then some (.constScalar 32)
    else none
  | _, _ => none

def tsEntries (t? : Option ClockTs) (r? : Option ClockTsRegs) : VarMap :=
  match t?, r? with
  | some t, some r => [(t.ts, .reg r.rTs), (t.st2, .erased), (t.c32, .constScalar 32)]
  | _, _ => []

/-- `rep` reads none of the registers the second read writes. -/
def tsAvoids (r? : Option ClockTsRegs) (rep : VarRep) : Bool :=
  match r? with
  | none => true
  | some r => avoids r.rC rep && avoids r.rP rep && avoids r.rTs rep

def tsState (r? : Option ClockTsRegs) (b ts : UInt64) (st : IRState) : IRState :=
  match r? with
  | none => st
  | some r => ((st.setVReg r.rC 32).setVReg r.rP (b + 32)).setVReg r.rTs ts

def tsEnv (t? : Option ClockTs) (a ts : UInt64) (ρ : MonoEnv) : MonoEnv :=
  match t? with
  | none => ρ
  | some t =>
    ((((ρ.bind t.c32 (.scalar 32)).bind t.p32 (.scalar (a + 32))).bind t.res2 (okVal (.scalar ts))).bind
      t.ts (.scalar ts)).bind t.st2 .erased

/-! ## 2. The check -/

/-- Freshness, register and pending-return side conditions of the second read. -/
def checkClockTs (ctx : LowerCtx) (n s : LowerNode) (shape : BranchedClockShape)
    (ir : BranchedClockIR) : Bool :=
  match shape.use, ir.ts? with
  | .direct, none => true
  | .bind _ _ none _, none => true
  | .bind slot state (some t) _, some r =>
    decide ([shape.ptrVar, slot, state, shape.cmpVar, t.c32, t.p32, t.res2, t.ts, t.st2].Nodup) &&
    (match shape.zeroVar? with
      | none => true
      | some zv => decide (zv ∉ [t.c32, t.p32, t.res2, t.ts, t.st2])) &&
    decide (shape.ptrVar ≠ shape.loadRes) &&
    varMapAvoids t.p32 s.varMap && varMapAvoids t.res2 s.varMap &&
    decide (r.rC ≠ ir.rPtr) && decide (ir.rPtr ≠ ir.rSlot) && tsAvoids ir.ts? (.reg ir.rSlot) &&
    (match ir.rZeroImm? with | none => true | some rZ => tsAvoids ir.ts? (.reg rZ)) &&
    decide (findDecl ctx.source `UInt64.add = none) &&
    decide (findDecl ctx.source `LeanSVM.rawLoadU64 = none) &&
    pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, ir.okBid, 1⟩ &&
    pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, ir.okBid, 2⟩ &&
    pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, ir.okBid, 3⟩ &&
    (match modeOf ctx n.irLoc.helperLabel? with
      | none => true
      | some sg => sg.out != r.rC && sg.out != r.rP && sg.out != r.rTs) &&
    decide (jpProtected ctx r.rC s.jpMap) && decide (jpProtected ctx r.rP s.jpMap) &&
    decide (jpProtected ctx r.rTs s.jpMap)
  | _, _ => false

/-- What `checkClockTs` establishes. -/
structure ClockTsOk (ctx : LowerCtx) (n s : LowerNode) (shape : BranchedClockShape)
    (ir : BranchedClockIR) : Prop where
  shapes : (shape.use.ts? = none ∧ ir.ts? = none) ∨ ∃ t r, shape.use.ts? = some t ∧ ir.ts? = some r
  slotAvoids : tsAvoids ir.ts? (.reg ir.rSlot) = true
  zeroAvoids : ∀ {rZ}, ir.rZeroImm? = some rZ → tsAvoids ir.ts? (.reg rZ) = true
  ptrNeSlot : ∀ {r}, ir.ts? = some r → ir.rPtr ≠ ir.rSlot
  ptrNeLoad : shape.use.ts?.isSome = true → shape.ptrVar ≠ shape.loadRes
  src : ∀ {slot state t body}, shape.use = .bind slot state (some t) body →
    [shape.ptrVar, slot, state, shape.cmpVar, t.c32, t.p32, t.res2, t.ts, t.st2].Nodup ∧
    findDecl ctx.source `UInt64.add = none ∧ findDecl ctx.source `LeanSVM.rawLoadU64 = none
  dead : ∀ {t}, shape.use.ts? = some t → varMapAvoids t.p32 s.varMap = true ∧ varMapAvoids t.res2 s.varMap = true
  target : ∀ {r}, ir.ts? = some r → r.rC ≠ ir.rPtr ∧
    pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, ir.okBid, 1⟩ = true ∧
    pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, ir.okBid, 2⟩ = true ∧
    pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, ir.okBid, 3⟩ = true ∧
    (∀ sg, modeOf ctx n.irLoc.helperLabel? = some sg → sg.out ≠ r.rC ∧ sg.out ≠ r.rP ∧ sg.out ≠ r.rTs) ∧
    jpProtected ctx r.rC s.jpMap ∧ jpProtected ctx r.rP s.jpMap ∧ jpProtected ctx r.rTs s.jpMap

theorem ClockTsOk.regs_none {ctx n s shape ir} (h : ClockTsOk ctx n s shape ir)
    (ht : shape.use.ts? = none) : ir.ts? = none := by
  rcases h.shapes with ⟨_, hr⟩ | ⟨t, _, ht', _⟩
  · exact hr
  · rw [ht] at ht'
    cases ht'

private theorem clockTsOk_none {ctx n s shape ir} (hu : shape.use.ts? = none) (hr : ir.ts? = none) :
    ClockTsOk ctx n s shape ir where
  shapes := .inl ⟨hu, hr⟩
  slotAvoids := hr ▸ rfl
  zeroAvoids := fun _ => hr ▸ rfl
  ptrNeSlot := fun h => nomatch hr.symm.trans h
  ptrNeLoad := fun h => by simp [hu] at h
  src := fun h => nomatch (congrArg ClockUse.ts? h).symm.trans hu
  dead := fun h => nomatch hu.symm.trans h
  target := fun h => nomatch hr.symm.trans h

theorem checkClockTs_spec {ctx n s shape ir} (h : checkClockTs ctx n s shape ir = true) :
    ClockTsOk ctx n s shape ir := by
  unfold checkClockTs at h
  split at h
  next huse hir => exact clockTsOk_none (congrArg ClockUse.ts? huse) hir
  next huse hir => exact clockTsOk_none (congrArg ClockUse.ts? huse) hir
  next slot state t body r huse hir =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h, hj3⟩ := h
    obtain ⟨h, hj2⟩ := h
    obtain ⟨h, hj1⟩ := h
    obtain ⟨h, hout⟩ := h
    obtain ⟨h, hp3⟩ := h
    obtain ⟨h, hp2⟩ := h
    obtain ⟨h, hp1⟩ := h
    obtain ⟨h, hld⟩ := h
    obtain ⟨h, hadd⟩ := h
    obtain ⟨h, hzr⟩ := h
    obtain ⟨h, hslot⟩ := h
    obtain ⟨h, hne⟩ := h
    obtain ⟨h, hrc⟩ := h
    obtain ⟨h, hres⟩ := h
    obtain ⟨h, hp32⟩ := h
    obtain ⟨h, hptr⟩ := h
    obtain ⟨hnd, _⟩ := h
    have hu : shape.use.ts? = some t := congrArg ClockUse.ts? huse
    exact
      { shapes := .inr ⟨t, r, hu, hir⟩
        slotAvoids := hslot
        zeroAvoids := fun hz => by simpa [hz] using hzr
        ptrNeSlot := fun _ => hne
        ptrNeLoad := fun _ => hptr
        src := fun hu' => by
          rw [huse] at hu'
          cases hu'
          exact ⟨hnd, hadd, hld⟩
        dead := fun ht => by
          rw [hu] at ht
          cases ht
          exact ⟨hp32, hres⟩
        target := fun hr' => by
          rw [hir] at hr'
          cases hr'
          refine ⟨hrc, hp1, hp2, hp3, fun sg hsg => ?_, hj1, hj2, hj3⟩
          rw [hsg] at hout
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hout
          exact ⟨hout.1.1, hout.1.2, hout.2⟩ }
  next => cases h

/-! ## 3. Frame facts of the second read -/

theorem tsState_mem (r? : Option ClockTsRegs) (b ts : UInt64) (st : IRState) :
    (tsState r? b ts st).mem = st.mem := by
  cases r?
  all_goals rfl

theorem tsState_stackPtr (r? : Option ClockTsRegs) (b ts : UInt64) (st : IRState) :
    (tsState r? b ts st).stackPtr = st.stackPtr := by
  cases r?
  all_goals rfl

theorem tsState_rodata (r? : Option ClockTsRegs) (b ts : UInt64) (st : IRState) :
    (tsState r? b ts st).rodataBytes = st.rodataBytes := by
  cases r?
  all_goals rfl

theorem tsState_matches {r? : Option ClockTsRegs} {rep : VarRep} {v : MonoVal} {st : IRState}
    (hav : tsAvoids r? rep = true) (hm : VarRep.Matches st rep v) (b ts : UInt64) :
    VarRep.Matches (tsState r? b ts st) rep v := by
  cases r? with
  | none => exact hm
  | some r =>
    simp only [tsAvoids, Bool.and_eq_true] at hav
    exact matches_write _ _ _ _ _ hav.2 (matches_write _ _ _ _ _ hav.1.2 (matches_write _ _ _ _ _ hav.1.1 hm))

theorem tsState_stable {ctx n s shape ir} (h : ClockTsOk ctx n s shape ir) {a st : IRState} (b ts : UInt64)
    (hs : stable (modeOf ctx n.irLoc.helperLabel?) a st) :
    stable (modeOf ctx n.irLoc.helperLabel?) a (tsState ir.ts? b ts st) := by
  intro sg hsg
  refine (hs sg hsg).trans ?_
  cases hr : ir.ts? with
  | none => rfl
  | some r =>
    obtain ⟨_, _, _, _, hout, _⟩ := h.target hr
    obtain ⟨h1, h2, h3⟩ := hout sg hsg
    simp [tsState, IRState.setVReg, h1, h2, h3]

theorem tsState_jp {ctx n s shape ir} (h : ClockTsOk ctx n s shape ir) {jps : List (MonoVar × MonoJp)}
    {st : IRState} (b ts : UInt64) (hj : JpEnvRel ctx s.jpMap jps st) :
    JpEnvRel ctx s.jpMap jps (tsState ir.ts? b ts st) := by
  cases hr : ir.ts? with
  | none => exact hj
  | some r =>
    obtain ⟨_, _, _, _, _, h1, h2, h3⟩ := h.target hr
    exact jp_write h3 (jp_write h2 (jp_write h1 hj _) _) _

theorem ClockTsOk.not_bound {ctx n s shape ir} (h : ClockTsOk ctx n s shape ir) {v : MonoVar}
    (hrep : tsRep? shape.use.ts? ir.ts? v = none) (hav : ∀ x, varMapAvoids x s.varMap = true → v ≠ x) :
    ∀ t, shape.use.ts? = some t → v ≠ t.c32 ∧ v ≠ t.p32 ∧ v ≠ t.res2 ∧ v ≠ t.ts ∧ v ≠ t.st2 := by
  intro t ht
  rcases h.shapes with ⟨hn, _⟩ | ⟨t', r, ht', hr⟩
  · rw [ht] at hn
    cases hn
  obtain ⟨h1, h2⟩ := h.dead ht
  rw [ht, hr] at hrep
  unfold tsRep? at hrep
  dsimp only at hrep
  split at hrep
  · cases hrep
  split at hrep
  · cases hrep
  split at hrep
  · cases hrep
  exact ⟨‹_›, hav _ h1, hav _ h2, ‹_›, ‹_›⟩

theorem tsEnv_vars {t? : Option ClockTs} {v : MonoVar}
    (hnew : ∀ t, t? = some t → v ≠ t.c32 ∧ v ≠ t.p32 ∧ v ≠ t.res2 ∧ v ≠ t.ts ∧ v ≠ t.st2)
    (a ts : UInt64) (ρ : MonoEnv) : (tsEnv t? a ts ρ).vars v = ρ.vars v := by
  cases t? with
  | none => rfl
  | some t =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hnew t rfl
    simp [tsEnv, MonoEnv.bind, h1, h2, h3, h4, h5]

theorem tsEnv_jps (t? : Option ClockTs) (a ts : UInt64) (ρ : MonoEnv) :
    (tsEnv t? a ts ρ).jps = ρ.jps := by
  cases t?
  all_goals rfl

theorem tsRep_matches {ctx n s shape ir} (h : ClockTsOk ctx n s shape ir) {v : MonoVar} {rep : VarRep}
    (hrep : tsRep? shape.use.ts? ir.ts? v = some rep) (a b ts : UInt64) (ρ : MonoEnv) (st : IRState) :
    ∃ val, (tsEnv shape.use.ts? a ts ρ).vars v = some val ∧ VarRep.Matches (tsState ir.ts? b ts st) rep val := by
  rcases h.shapes with ⟨hn, _⟩ | ⟨t, r, ht, hr⟩
  · rw [hn] at hrep
    simp [tsRep?] at hrep
  rw [ht, hr] at hrep
  rw [ht, hr]
  have hsrc : [shape.ptrVar, t.c32, t.p32, t.res2, t.ts, t.st2].Nodup := by
    cases hu : shape.use with
    | direct => simp [hu, ClockUse.ts?] at ht
    | bind slot state t? body =>
      have ht' : t? = some t := by simpa [hu, ClockUse.ts?] using ht
      subst ht'
      refine (h.src hu).1.sublist ?_
      exact .cons_cons _ (.cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsrc
  obtain ⟨_, ⟨hcp, hcr, hcts, hcst⟩, _, _, htsst, _⟩ := hsrc
  unfold tsRep? at hrep
  dsimp only at hrep
  split at hrep
  next hv =>
    cases hrep
    refine ⟨.scalar ts, by simp [tsEnv, MonoEnv.bind, hv, htsst], ?_⟩
    simp [VarRep.Matches, tsState, IRState.setVReg]
  split at hrep
  next hv =>
    cases hrep
    exact ⟨.erased, by simp [tsEnv, MonoEnv.bind, hv], by simp [VarRep.Matches]⟩
  split at hrep
  next hv =>
    cases hrep
    refine ⟨.scalar 32, ?_, rfl⟩
    subst hv
    simp [tsEnv, MonoEnv.bind, hcp, hcr, hcts, hcst]
  cases hrep

/-! ## 4. Source and IR steps of the second read -/

private theorem u64_and_allOnes (x : UInt64) : x &&& 0xFFFFFFFFFFFFFFFF = x := by
  apply UInt64.toBitVec_inj.mp
  have hMask : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 := rfl
  rw [UInt64.toBitVec_and, hMask, BitVec.and_allOnes]

private def tsCode (ptr state : MonoVar) (t? : Option ClockTs) (body code : MonoCode) : Prop :=
  match t? with
  | none => code = body
  | some t => ∃ alts dflt,
      code = .letBind t.c32 (.atom (.lit (.uint64 32)))
        (.letBind t.p32 (.app `UInt64.add [.var ptr, .var t.c32])
          (.letBind t.res2 (.app `LeanSVM.rawLoadU64 [.var t.p32, .var state]) (.cases t.res2 alts dflt))) ∧
      alts.find? (fun a => a.1 == 0) = some (0, [t.ts, t.st2], body)

/-- The source code following the first load. -/
def ClockNext (ptr result : MonoVar) (use : ClockUse) (next : MonoCode) : Prop :=
  match use with
  | .direct => next = .ret result
  | .bind slot state t? body => ∃ alts dflt code, next = .cases result alts dflt ∧
      alts.find? (fun a => a.1 == 0) = some (0, [slot, state], code) ∧ tsCode ptr state t? body code

def ClockArm (ptr result : MonoVar) (st : MonoAtom) (use : ClockUse) (arm : MonoCode) : Prop :=
  ∃ next, arm = .letBind result (.app `LeanSVM.rawLoadU64 [.var ptr, st]) next ∧ ClockNext ptr result use next

def afterLoad (ρ : MonoEnv) (slot : UInt64) : ClockUse → MonoEnv
  | .direct => ρ
  | .bind v st _ _ => (ρ.bind v (.scalar slot)).bind st .erased

def unpackSteps : ClockUse → Nat
  | .direct => 0
  | .bind _ _ none _ => 1
  | .bind _ _ (some _) _ => 5

private theorem matchClockTs_spec {ptr state : MonoVar} {code body : MonoCode} {t : ClockTs}
    (h : matchClockTs ptr state code = some (t, body)) : tsCode ptr state (some t) body code := by
  unfold matchClockTs at h
  split at h
  · rename_i c32 off p32 addFn ptr' c32' res2 loadFn p32' state' res2' alts dflt
    split at h
    next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hc
      cases hf : alts.find? (fun a => a.1 == 0) with
      | none => simp [hf] at h
      | some alt =>
        rw [hf] at h
        have htag : alt.1 = 0 := by simpa using List.find?_some hf
        rcases alt with ⟨tag, ps, b⟩
        dsimp only at htag
        subst tag
        match ps, h with
        | [ts, st2], h =>
          cases h
          exact ⟨alts, dflt, rfl, hf⟩
    next => cases h
  · cases h

theorem monoAtom_beq_var {a : MonoAtom} {v : MonoVar}
    (h : (a == MonoAtom.var v) = true) : a = MonoAtom.var v := by
  cases a with
  | var w =>
    have hw : w = v := by
      change (w == v) = true at h
      simpa [beq_iff_eq] using h
    rw [hw]
  | lit _ => cases h
  | erased => cases h

theorem matchClockOkArm_spec {ptrVar : MonoVar} {okArm : MonoCode}
    {lR : MonoVar} {lS : MonoAtom} {use : ClockUse}
    (hok : matchClockOkArm ptrVar okArm = some (lR, lS, use)) :
    ClockArm ptrVar lR lS use okArm := by
  unfold matchClockOkArm at hok
  split at hok
  · split at hok
    · rename_i matched
      simp only [Bool.and_eq_true, beq_iff_eq] at matched
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := matched
      cases hok
      exact ⟨_, rfl, rfl⟩
    · cases hok
  · split at hok
    next hlf =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hlf
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hlf
      rename_i lR3 lS3 altsL dfltL
      cases hfl : altsL.find? (fun a => a.1 == 0) with
      | none => simp [hfl] at hok
      | some altL =>
        rw [hfl] at hok
        have htl : altL.1 = 0 := by simpa using List.find?_some hfl
        rcases altL with ⟨tl, psl, bdl⟩
        dsimp only at htl
        subst tl
        cases psl with
        | nil => simp at hok
        | cons v1 psl2 =>
          cases psl2 with
          | nil => simp at hok
          | cons v2 psl3 =>
            cases psl3 with
            | cons _ _ => simp at hok
            | nil =>
              dsimp only at hok
              split at hok
              next t body hts =>
                cases hok
                exact ⟨_, rfl, altsL, dfltL, _, rfl, hfl, matchClockTs_spec hts⟩
              next =>
                cases hok
                exact ⟨_, rfl, altsL, dfltL, _, rfl, hfl, rfl⟩
    next => simp at hok
  · simp at hok

theorem clock_unpack_steps {ctx n s shape ir} (h : ClockTsOk ctx n s shape ir) {next : MonoCode}
    (hnext : ClockNext shape.ptrVar shape.loadRes shape.use next)
    {e8 : MonoEnv} {k : List MonoFrame} {mc : MonoMach} {a slot ts : UInt64} {ro : MonoRodata}
    (hres : e8.vars shape.loadRes = some (okVal (.scalar slot)))
    (hptr : shape.use.ts?.isSome = true → e8.vars shape.ptrVar = some (.scalar a))
    (hld : loadBytes mc.mem (a + 32) .b8 = ts) :
    MonoStepN ctx.source ro (unpackSteps shape.use) (.running next e8 k mc)
      (.running shape.body (tsEnv shape.use.ts? a ts (afterLoad e8 slot shape.use)) k mc) := by
  cases hu : shape.use with
  | direct =>
    rw [hu] at hnext
    have hn : next = .ret shape.loadRes := hnext
    simp only [BranchedClockShape.body, hu, ClockUse.ts?, tsEnv, afterLoad, unpackSteps, hn]
    exact .zero _
  | bind slot' state t? body =>
    rw [hu] at hnext
    obtain ⟨alts, dflt, code, rfl, hfind, hcode⟩ := hnext
    have hb : shape.body = body := by simp [BranchedClockShape.body, hu]
    have hcases : casesTarget e8 shape.loadRes alts dflt =
        some ((e8.bind slot' (.scalar slot)).bind state .erased, code) := by
      simp [casesTarget, selectAlt, hres, okVal, hfind, bindAll]
    cases t? with
    | none =>
      have hc : code = body := hcode
      subst hc
      rw [hb]
      exact .succ (.casesTake hcases) (.zero _)
    | some t =>
      obtain ⟨alts2, dflt2, rfl, hfind2⟩ := hcode
      obtain ⟨hnd, hadd, hloadDecl⟩ := h.src hu
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      obtain ⟨⟨hps, hpst, _, hpc, _⟩, ⟨_, _, _, _, _, _, _⟩, ⟨_, hsc, hsp, _⟩, _⟩ := hnd
      have hp : e8.vars shape.ptrVar = some (.scalar a) := hptr (by simp [hu, ClockUse.ts?])
      rw [hb]
      let e9 := (e8.bind slot' (.scalar slot)).bind state .erased
      let e10 := e9.bind t.c32 (.scalar 32)
      let e11 := e10.bind t.p32 (.scalar (a + 32))
      let e12 := e11.bind t.res2 (okVal (.scalar ts))
      have hadd' : evalAtoms e10 [.var shape.ptrVar, .var t.c32] = some [.scalar a, .scalar 32] := by
        have h1 : evalAtom e10 (.var shape.ptrVar) = some (.scalar a) := by
          simp [evalAtom, e10, e9, MonoEnv.bind, hpc, hpst, hps, hp]
        have h2 : evalAtom e10 (.var t.c32) = some (.scalar 32) := by
          simp [evalAtom, e10, MonoEnv.bind]
        simp only [evalAtoms, h1, h2]
        rfl
      have hld' : evalAtoms e11 [.var t.p32, .var state] = some [.scalar (a + 32), .erased] := by
        have h1 : evalAtom e11 (.var t.p32) = some (.scalar (a + 32)) := by
          simp [evalAtom, e11, MonoEnv.bind]
        have h2 : evalAtom e11 (.var state) = some .erased := by
          simp [evalAtom, e11, e10, e9, MonoEnv.bind, hsc, hsp]
        simp only [evalAtoms, h1, h2]
        rfl
      refine .succ (.casesTake hcases) ?_
      refine .succ (.letVal (x := .scalar 32) (mc' := mc) (by simp [evalRhs, evalAtom, litVal])) ?_
      refine .succ (.letVal (x := .scalar (a + 32)) (mc' := mc) (by
        have hargs := hadd'
        dsimp only [e10, e9] at hargs
        simp only [evalRhs, hargs, hadd]
        change RhsOut.val (.scalar ((a + 32) &&& 0xFFFFFFFFFFFFFFFF)) mc = _
        rw [u64_and_allOnes])) ?_
      refine .succ (.letVal (x := okVal (.scalar ts)) (mc' := mc) (by
        have hargs := hld'
        dsimp only [e11, e10, e9] at hargs
        simp only [evalRhs, hargs, hloadDecl]
        change RhsOut.val (okVal (.scalar (loadBytes mc.mem (a + 32) .b8))) mc = _
        rw [hld])) ?_
      exact .succ (.casesTake (by
        simp [casesTarget, selectAlt, MonoEnv.bind, okVal, hfind2, bindAll, tsEnv, afterLoad,
          ClockUse.ts?])) (.zero _)

/-- Both buffers hold the host `unix_timestamp` at byte 32 after the syscall. -/
theorem clock_ts_loads {a b : Ptr} {s1 s2 t1 t2 : SvmState}
    (hu : s1.unixTimestamp = s2.unixTimestamp)
    (ha : a ≠ 0 ∧ a.toNat < ACC_MEM_LO.toNat ∧ a.toNat % 8 = 0)
    (hb : b ≠ 0 ∧ b.toNat < ACC_MEM_LO.toNat ∧ b.toNat % 8 = 0)
    (h1 : sysGetClock a s1 = .ok 0 t1) (h2 : sysGetClock b s2 = .ok 0 t2) :
    loadBytes t1.mem (a + 32) .b8 = s1.unixTimestamp ∧ loadBytes t2.mem (b + 32) .b8 = s1.unixTimestamp := by
  have key : ∀ (p : Ptr) (s : SvmState), (clockWrite p s).readU64 (p + 32) = s.unixTimestamp :=
    fun _ _ => SvmState.readU64_writeU64_same _ _ _
  rw [clock_runs a s1 ha.1 ha.2.1 ha.2.2] at h1
  rw [clock_runs b s2 hb.1 hb.2.1 hb.2.2] at h2
  injection h1 with _ h1
  injection h2 with _ h2
  subst h1 h2
  rw [← svmState_readU64_eq_loadBytes, ← svmState_readU64_eq_loadBytes, key, key]
  exact ⟨rfl, hu.symm⟩

theorem clock_ts_ir {ctx n s shape ir} (h : ClockTsOk ctx n s shape ir)
    {f : Func} {okBlk : Block} {okRest : List Stmt} {st : IRState} {env : SvmMeta} {b ts : UInt64}
    (hspec : clockTsRegs? shape.use ir.rPtr okRest = some ir.ts?)
    (hf : n.irLoc.func? ctx.target = some f)
    (hfind : findBlock? f.blocks.toList ir.okBid = some okBlk)
    (hstmts : okBlk.stmts.toList = .load .b8 ir.rSlot ir.rPtr 0 :: okRest)
    (hptr : ∀ r, ir.ts? = some r → st.vregs ir.rPtr = b)
    (hld : loadBytes st.mem (b + 32) .b8 = ts) :
    IRSegs ctx.target ⟨f, ir.okBid, okRest, st, env⟩
        ⟨f, ir.okBid, okBlk.stmts.toList.drop shape.use.okStmts, tsState ir.ts? b ts st, env⟩ ∧
      GuardedFuture ctx n.kont.site ⟨f, ir.okBid, okRest, st, env⟩
        ⟨f, ir.okBid, okBlk.stmts.toList.drop shape.use.okStmts, tsState ir.ts? b ts st, env⟩ := by
  rcases h.shapes with ⟨hn, hr⟩ | ⟨t, r, ht, hr⟩
  · have hd : okBlk.stmts.toList.drop shape.use.okStmts = okRest := by
      simp [ClockUse.okStmts, hn, hstmts]
    rw [hd, hr]
    exact ⟨.refl _, GuardedFuture.refl _⟩
  obtain ⟨hrc, hp1, hp2, hp3, _⟩ := h.target hr
  unfold clockTsRegs? at hspec
  rw [ht, hr] at hspec
  dsimp only at hspec
  split at hspec
  case h_2 => cases hspec
  rename_i rC rP rB rC' rTs rP' tail
  split at hspec
  case isFalse => cases hspec
  rename_i hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
  cases hspec
  have hd : okBlk.stmts.toList.drop shape.use.okStmts = tail := by
    simp [ClockUse.okStmts, ht, hstmts]
  rw [hd, hr]
  let st1 := st.setVReg rC' 32
  let st2 := st1.setVReg rP' (b + 32)
  let c0 : IRCursor := ⟨f, ir.okBid, .constImm rC' 32 :: .binOp .add64 rP' ir.rPtr rC' ::
    .load .b8 rTs rP' 0 :: tail, st, env⟩
  let c1 : IRCursor := ⟨f, ir.okBid, .binOp .add64 rP' ir.rPtr rC' :: .load .b8 rTs rP' 0 :: tail, st1, env⟩
  let c2 : IRCursor := ⟨f, ir.okBid, .load .b8 rTs rP' 0 :: tail, st2, env⟩
  have hs1 : IRStep ctx.target c0 c1 := .plain rfl rfl (by simp [evalIRStmt, c0, st1])
  have hadd : evalBinOp .add64 (st1.vregs ir.rPtr) (st1.vregs rC') = b + 32 := by
    have hp : st1.vregs ir.rPtr = b := by
      simp [st1, IRState.setVReg, Ne.symm hrc, hptr _ hr]
    have hc : st1.vregs rC' = 32 := by simp [st1, IRState.setVReg]
    rw [hp, hc]
    rfl
  have hs2 : IRStep ctx.target c1 c2 :=
    .plain rfl rfl (by
      change some (st1.setVReg rP' (evalBinOp .add64 (st1.vregs ir.rPtr) (st1.vregs rC'))) = some st2
      rw [hadd])
  have hs3 : IRStep ctx.target c2 ⟨f, ir.okBid, tail, tsState (some ⟨rC', rP', rTs⟩) b ts st, env⟩ :=
    .plain rfl rfl (by
      simp [evalIRStmt, c2, show signExt16 0 = 0 from rfl, hld, tsState, st2, st1])
  have hfun : ∀ i, (⟨n.irLoc.helperLabel?, ir.okBid, i⟩ : IRLoc).func? ctx.target = some f := fun _ => by
    simpa [IRLoc.func?] using hf
  have hat : ∀ i (c : IRCursor), c.func = f → c.bid = ir.okBid → c.stmts = okBlk.stmts.toList.drop i →
      (⟨n.irLoc.helperLabel?, ir.okBid, i⟩ : IRLoc).AtCursor ctx.target c :=
    fun i c hcf hcb hcs => ⟨hcf ▸ hfun i, hcb, okBlk, hcf ▸ hcb ▸ hfind, hcs⟩
  refine ⟨.step hs1 (.step hs2 (.single hs3)), ?_⟩
  exact (GuardedFuture.single_checked (a := c0) hp1 (hat 1 c0 rfl rfl (congrArg (List.drop 1) hstmts).symm) hs1).trans
    ((GuardedFuture.single_checked (a := c1) hp2 (hat 2 c1 rfl rfl (congrArg (List.drop 2) hstmts).symm) hs2).trans
      (GuardedFuture.single_checked (a := c2) hp3 (hat 3 c2 rfl rfl (congrArg (List.drop 3) hstmts).symm) hs3))

end LeanSVM.Compiler.LowerCursorClockTs

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerCursorClockTs."
