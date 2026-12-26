import LeanSVM.Compiler.LowerABIOrdinary
import LeanSVM.Compiler.LowerPairJoinReturn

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

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

theorem ordinary_simulation {ctx n} (h : OrdinaryLift.NodeSimulation ctx n) :
    NodeSimulationABI ctx n :=
  fun ks x ms ic cs hr _ => h ks x ms ic cs hr True.intro

/-- Pure source control changes keep the target cursor unchanged. -/
def checkControlZero (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .control && match n.srcCode with
  | .cases d alts dflt => LowerControl.checkFold ctx n d alts dflt
  | .jp j ps jb body => LowerControl.checkJp ctx n j ps jb body
  | .jmp j args => LowerControl.checkJmpZero ctx n j args
  | _ => false

theorem controlZero_sound {ctx n} (h : checkControlZero ctx n = true) : NodeSimulationABI ctx n := by
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  apply ordinary_simulation
  cases hc : n.srcCode with
  | cases d alts dflt =>
    exact OrdinaryLift.Control.checkFold_sound hc (by simpa only [hc] using h)
  | jp j ps jb body =>
    exact OrdinaryLift.Control.checkJp_sound hc (by simpa only [hc] using h)
  | jmp j args =>
    exact OrdinaryLift.Control.checkJmpZero_sound hc (by simpa only [hc] using h)
  | _ => simp [hc] at h

/-- Control edges retain every live ABI output pointer through parallel binding. -/
def checkControlABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkControlZero ctx n ||
    ((OrdinaryLift.Control.checkControl ctx n && OrdinaryLift.checkJumpSafe ctx n) &&
      pendingNotAt ctx n.kont.site n.irLoc)

def checkControlABIWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkControlZero ctx n ||
    ((OrdinaryLift.Control.checkControl ctx n && OrdinaryLift.checkJumpSafeWith tbl ctx n) &&
      pendingNotAt ctx n.kont.site n.irLoc)

theorem checkControlABIWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkControlABIWith (buildABITables ctx) ctx n = checkControlABI ctx n := by
  simp only [checkControlABIWith, checkControlABI, OrdinaryLift.checkJumpSafeWith_build]

theorem checkControlABI_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkControlABI ctx n = true) : NodeSimulationABI ctx n := by
  obtain hz | h := Bool.or_eq_true_iff.mp h
  · exact controlZero_sound hz
  · obtain ⟨h, hg⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.mp h
    letI : OrdinaryLift.JumpGuard ctx n := ⟨hs, hg⟩
    exact ordinary_simulation (OrdinaryLift.Control.checkControl_sound ctx n hc)

/-- Entry/helper kinds make resolved function identity determine its optional label. -/
def checkFunctionKinds (p : Program) : Bool :=
  p.entry.isEntry && p.helpers.toList.all (fun f => !f.isEntry)

private theorem resolved_label {p : Program} (hk : checkFunctionKinds p = true)
    {a b : IRLoc} {f : Func} (ha : a.func? p = some f) (hb : b.func? p = some f) :
    a.helperLabel? = b.helperLabel? := by
  obtain ⟨he, hh⟩ := Bool.and_eq_true_iff.mp hk
  have helper_kind : ∀ l g, findHelper? p.helpers.toList l = some g → g.isEntry = false := by
    intro l g hg
    have hm := List.mem_of_find?_eq_some hg
    simpa using List.all_eq_true.mp hh g hm
  have helper_label : ∀ l g, findHelper? p.helpers.toList l = some g → g.labelPrefix = l := by
    intro l g hg
    exact eq_of_beq (List.find?_some (p := fun f : Func => f.labelPrefix == l) hg)
  cases hla : a.helperLabel? with
  | none =>
    simp only [IRLoc.func?, hla, Option.some.injEq] at ha
    subst f
    cases hlb : b.helperLabel? with
    | none => rfl
    | some l =>
      simp only [IRLoc.func?, hlb] at hb
      have hf := helper_kind l p.entry hb
      simp [he] at hf
  | some l =>
    simp only [IRLoc.func?, hla] at ha
    cases hlb : b.helperLabel? with
    | none =>
      simp only [IRLoc.func?, hlb, Option.some.injEq] at hb
      subst f
      have hf := helper_kind l p.entry ha
      simp [he] at hf
    | some r =>
      simp only [IRLoc.func?, hlb] at hb
      exact congrArg some ((helper_label l f ha).symm.trans (helper_label r f hb))

/-- Scalar returns can only discharge a scalar-mode ABI frame. -/
def checkHelperReturnABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  LowerHelpers.checkHelperReturn ctx n &&
    decide (modeOf ctx n.irLoc.helperLabel? = none ∧ scalarizedOkLabel ctx n.irLoc.helperLabel? = false)

def checkHelperReturnABIWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  LowerHelpers.checkHelperReturn ctx n &&
    decide (tbl.modeOf n.irLoc.helperLabel? = none ∧
      tbl.scalarizedOkLabel n.irLoc.helperLabel? = false)

theorem checkHelperReturnABIWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkHelperReturnABIWith (buildABITables ctx) ctx n = checkHelperReturnABI ctx n := by
  unfold checkHelperReturnABIWith checkHelperReturnABI
  simp only [ABITables.modeOf_build, ABITables.scalarizedOkLabel_build]

theorem checkHelperReturnABI_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true)
    (hABI : checkHelperReturnABI ctx n = true) : CoreSimulationABI ctx n := by
  obtain ⟨h, hscalar⟩ := Bool.and_eq_true_iff.mp hABI
  have hscalarFacts := of_decide_eq_true hscalar
  have hscalar' := hscalarFacts.1
  simp only [LowerHelpers.checkHelperReturn, Bool.and_eq_true,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hdepth⟩, hedges⟩, h⟩ := h
  have hpositive : ∃ d, n.callDepth? = some (d + 1) := by
    cases heq : n.callDepth? with
    | none => simp [heq] at hdepth
    | some depth =>
      cases depth with
      | zero => simp [heq] at hdepth
      | succ d => exact ⟨d, rfl⟩
  obtain ⟨d, hpositive⟩ := hpositive
  split at h
  next v hcode =>
    obtain ⟨⟨r, a⟩, hsite⟩ := Option.isSome_iff_exists.mp h
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
      ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro, hv, hj⟩ := hrel
    change Frames ctx x (modeOf ctx n.irLoc.helperLabel?) ic.st k ks cs at hk
    rw [hscalar'] at hk
    obtain ⟨ce, rv, heval, hseg, hret⟩ := scalarReturn_run hsite ic blk hf hb hblk hstmts hv
    subst ms
    rw [hc, hcode]
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep with
      | retTop he =>
        have hlength : ks.length = d + 1 := hd _ hpositive
        cases hk with
        | nil => simp at hlength
    · intro code' env' k' mc' hstep
      cases hstep with
      | @retFrame _ _ dst _ e0 _ _ _ he =>
        rw [heval] at he
        cases he
        cases hk with
        | @cons m st dst body e0 k fr ks caller cs parent hw _ hkont =>
          change ScalarWait ctx x dst code' e0 fr caller ks.length ∧
            (IRLoc.mk parent caller.bid 0).func? ctx.target = some caller.func ∧
            (∀ sg r, modeOf ctx parent = some sg → fr.dst? = some r → sg.out ≠ r) at hw
          obtain ⟨hw, hparent, hout⟩ := hw
          obtain ⟨lbl, args, rest, s, hcall, hs, hbody, hfunc, hb', hrest,
            hstack, hro', hvars, hjps, hdepth, hdst, hprotected⟩ := hw
          have hlabel : s.irLoc.helperLabel? = parent := resolved_label hkind hfunc hparent
          have hj : fr.retNode ∈ ctx.succsOf n := by
            have hlt := Array.getElem?_eq_some_iff.mp hs
            exact ctx.mem_succsOf_any hedges hlt.1
          have hkret : LowerHelperABI.abiK ctx s x (callRet caller fr.dst? rest rv ic.st.mem ic.env) k' ks cs := by
            change Frames ctx x (modeOf ctx s.irLoc.helperLabel?) _ k' ks cs
            rw [hlabel]
            apply Frames.transport hkont
            intro sg hsg
            cases hr : fr.dst? with
            | none => rfl
            | some rd =>
              simp [callRet, hostResult, IRState.setVReg, IRState.setMem, hout sg rd hsg hr]
          refine ⟨fr.retNode, hj, s, ks, callRet caller fr.dst? rest rv ic.st.mem ic.env, cs,
            hs, (StackSegs.of_segs hseg _).trans (.step (.pop hcall hret) (.refl _)), ?_⟩
          refine ⟨_, _, _, _, rfl, hbody.symm, hkret, hdepth, hfunc, hb'.symm,
            ?_, ?_, hh, ?_, ?_, ?_, ?_⟩
          · obtain ⟨b, hb, htail⟩ := hrest
            exact ⟨b, hb, htail⟩
          · cases fr.dst?
            all_goals exact hm
          · cases fr.dst?
            all_goals exact hstack
          · cases fr.dst?
            all_goals exact hro'
          · intro p hp
            by_cases he : p.1 = dst
            · obtain ⟨r, hr, hrep⟩ := hdst p hp he
              refine ⟨.scalar rv, by simp [MonoEnv.bind, he], ?_⟩
              simp [callRet, hostResult, hr, hrep, VarRep.Matches, IRState.setVReg]
            · obtain ⟨val, hval, hmatch⟩ := hvars p hp he
              refine ⟨val, by simpa [MonoEnv.bind, he] using hval, ?_⟩
              cases hr : fr.dst? with
              | none => exact matches_mem caller.st ic.st.mem p.2 val hmatch
              | some r =>
                exact matches_write r rv _ p.2 val ((hprotected r hr).1 p hp he)
                  (matches_mem caller.st ic.st.mem p.2 val hmatch)
          · cases hr : fr.dst? with
            | none => exact jp_mem hjps ic.st.mem
            | some r => exact jp_write (hprotected r hr).2 (jp_mem hjps ic.st.mem) rv
  next => contradiction

/-- Legacy hardware frames may resume only at a direct continuation site. -/
def checkDirectBody (ctx : LowerCtx) (body : MonoCode) : Bool :=
  ctx.cert.nodes.toList.all (fun t => if t.srcCode = body then
      decide (t.kont = .direct none ∧ scalarizedOkLabel ctx t.irLoc.helperLabel? = false) else true)

/-- Legacy lifts require an ordinary continuation and exclude every label that can receive
    a suspended frame. The scalar call/return lifts handle those labels separately. -/
def checkBaseABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (!suspendedLabel ctx n.irLoc.helperLabel? && !scalarizedOkLabel ctx n.irLoc.helperLabel?) &&
    (decide (n.kont = .direct none) && match n.srcCode with
  | .letBind _ _ body =>
    n.succs.all (fun j => match ctx.cert.nodes[j]? with
      | none => false
      | some t => decide (t.kont = .direct none) &&
          !scalarizedOkLabel ctx t.irLoc.helperLabel?) && checkDirectBody ctx body
  | .ret _ => true
  | _ => false)

def checkDirectBodyWith (tbl : ABITables) (body : MonoCode) : Bool :=
  tbl.badBodyNodes.all (fun t => decide (t.srcCode ≠ body))

theorem checkDirectBodyWith_build (ctx : LowerCtx) (body : MonoCode) :
    checkDirectBodyWith (buildABITables ctx) body = checkDirectBody ctx body :=
  ABITables.badBodyNodes_build ctx body

def checkBaseABIWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (!tbl.suspendedLabel n.irLoc.helperLabel? && !tbl.scalarizedOkLabel n.irLoc.helperLabel?) &&
    (decide (n.kont = .direct none) && match n.srcCode with
  | .letBind _ _ body =>
    n.succs.all (fun j => match ctx.cert.nodes[j]? with
      | none => false
      | some t => decide (t.kont = .direct none) &&
          !tbl.scalarizedOkLabel t.irLoc.helperLabel?) && checkDirectBodyWith tbl body
  | .ret _ => true
  | _ => false)

theorem checkBaseABIWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkBaseABIWith (buildABITables ctx) ctx n = checkBaseABI ctx n := by
  unfold checkBaseABIWith checkBaseABI
  simp only [ABITables.suspendedLabel_build, ABITables.scalarizedOkLabel_build,
    checkDirectBodyWith_build]

private theorem directBody_sound {ctx body}
    (h : checkDirectBody ctx body = true) {j : Nat} {t : LowerNode}
    (ht : ctx.cert.nodes[j]? = some t) (hb : t.srcCode = body) :
    t.kont = .direct none ∧ scalarizedOkLabel ctx t.irLoc.helperLabel? = false := by
  have hm := Array.mem_toList_iff.mpr (Array.mem_of_getElem? ht)
  have hg := List.all_eq_true.mp h t hm
  simpa only [hb, ↓reduceIte, decide_eq_true_eq] using hg

theorem base_simulation {ctx n} (h : checkBaseABI ctx n = true)
    (sim : CoreSimulationABI ctx n) : NodeSimulationABI ctx n := by
  obtain ⟨hlabel, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hmode, hguard⟩ := Bool.and_eq_true_iff.mp h
  have hmode' := of_decide_eq_true hmode
  intro ks x ms ic cs hr hp
  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hl, hm, hh, hsp, hro, hv, hj⟩ := hr
  change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont k ks cs at hk
  rw [hmode'] at hk
  cases hk with
  | base hk hdirect hok =>
    have core : StateRelWith LowerHelperABI.abiK ctx n ks x ms ic cs :=
      ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hl, hm, hh, hsp, hro, hv, hj⟩
    have hs := sim ks x ms ic cs core hp
    refine ⟨hs.1, ?_⟩
    intro code' env' k' mc' hstep
    obtain ⟨j, hj, t, ks', ic', cs', ht, hsegs, hrel⟩ := hs.2 _ _ _ _ hstep
    obtain ⟨c, e, kk, mm, he, hcode, hk', hd', hf', hb', hl', hm', hh', hsp', hro', hv', hj'⟩ := hrel
    cases he
    have hfacts : t.kont = .direct none ∧ DirectKont ctx k' ∧
        scalarizedOkLabel ctx t.irLoc.helperLabel? = false := by
      rw [hms, hc] at hstep
      cases hsrc : n.srcCode with
      | letBind dst rhs body =>
        simp only [hsrc, Bool.and_eq_true] at hguard
        have htPair : t.kont = .direct none ∧
            scalarizedOkLabel ctx t.irLoc.helperLabel? = false := by
          have hg := List.all_eq_true.mp hguard.1 j
            (ctx.mem_succs_of_not_any hj (by simp only [LowerNode.anyNode, hsrc]))
          simpa only [ht, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] using hg
        refine ⟨htPair.1, ?_, htPair.2⟩
        rw [hsrc] at hstep
        cases hstep with
        | letVal _ => exact hdirect
        | letCall _ =>
          intro d b e hmem r s hs hbody
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead
            exact directBody_sound hguard.2 hs hbody
          · exact hdirect d b e htail r s hs hbody
      | ret v =>
        rw [hsrc] at hstep
        cases hstep with
        | retFrame _ =>
          have htop := hdirect _ _ _ (List.mem_cons_self ..) j t ht hcode.symm
          refine ⟨htop.1, ?_, htop.2⟩
          intro d b e hm r s hs hbody
          exact hdirect d b e (List.mem_cons_of_mem _ hm) r s hs hbody
      | _ => simp [hsrc] at hguard
    refine ⟨j, hj, t, ks', ic', cs', ht, hsegs, ?_⟩
    refine ⟨_, _, _, _, rfl, hcode, ?_, hd', hf', hb', hl', hm', hh', hsp', hro', hv', hj'⟩
    change ABIFramesScoped ctx x _ _ t.irLoc.helperLabel? t.kont _ _ _
    rw [hfacts.1]
    exact ABIFramesScoped.base hk' hfacts.2.1 hfacts.2.2
  | scalarCall _ hl _ _ _ _ _ _ => simp [hl] at hlabel
  | okCall _ hl _ _ _ _ _ => simp [hl] at hlabel
  | fallibleCall _ hl _ _ _ _ _ _ _ _ _ _ => simp [hl] at hlabel

/-- Pop either an ordinary scalar frame or a frame that suspended local recursion. -/
private theorem scalar_frames_pop {ctx x ic label dst body env k ks cs}
    (hkind : checkFunctionKinds ctx.target = true)
    (hok : scalarizedOkLabel ctx label = false)
    (h : ABIFramesScoped ctx x none ic label (.direct none) (.call dst body env :: k) ks cs) :
    ∃ fr ks' caller cs' t,
      ks = fr :: ks' ∧ cs = caller :: cs' ∧
      ScalarWait ctx x dst body env fr caller ks'.length ∧
      ctx.cert.nodes[fr.retNode]? = some t ∧
      (∀ l, Pending ctx t.kont.site l → ¬ l.AtCursor ctx.target caller) ∧
      (∀ sg r, modeOf ctx t.irLoc.helperLabel? = some sg → fr.dst? = some r → sg.out ≠ r) ∧
      ABIFramesScoped ctx x (modeOf ctx t.irLoc.helperLabel?) caller
        t.irLoc.helperLabel? t.kont k ks' cs' := by
  cases h with
  | base hk hdirect hok =>
    cases hk with
    | @cons _ _ _ _ _ _ fr ks caller cs parent hw _ hrest =>
      obtain ⟨hw, hparent, hout⟩ := hw
      obtain ⟨lbl, args, rest, t, hcall, ht, hb, hf, hwait⟩ := hw
      have hl := resolved_label hkind hf hparent
      refine ⟨fr, ks, caller, cs, t, rfl, rfl, ?_, ht, ?_, ?_, ?_⟩
      · exact ⟨lbl, args, rest, t, hcall, ht, hb, hf, hwait⟩
      · rw [(hdirect dst body env (List.mem_cons_self ..) fr.retNode t ht hb).1]
        intro l hl
        cases hl
      · simpa [hl] using hout
      · rw [(hdirect dst body env (List.mem_cons_self ..) fr.retNode t ht hb).1, hl]
        refine .base hrest (fun d b e hm => hdirect d b e (List.mem_cons_of_mem _ hm)) ?_
        simpa [hl] using (hdirect dst body env (List.mem_cons_self ..) fr.retNode t ht hb).2
  | scalarCall _ _ _ hw ht hg hp hrest => exact ⟨_, _, _, _, _, rfl, rfl, hw, ht, hg, hp, hrest⟩
  | okCall _ hl _ _ _ _ _ => simp [hok] at hl
  | fallibleCall hm _ _ _ _ _ _ _ _ _ _ _ => cases hm

/-- Scalar returns restore the saved continuation, including suspended loop frames. -/
def checkScalarReturnLift (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkHelperReturnABI ctx n && decide (n.kont = .direct none)

def checkScalarReturnLiftWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkHelperReturnABIWith tbl ctx n && decide (n.kont = .direct none)

theorem checkScalarReturnLiftWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkScalarReturnLiftWith (buildABITables ctx) ctx n = checkScalarReturnLift ctx n := by
  simp only [checkScalarReturnLiftWith, checkScalarReturnLift, checkHelperReturnABIWith_build]

theorem checkScalarReturnLift_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true)
    (hABI : checkScalarReturnLift ctx n = true) : NodeSimulationABI ctx n := by
  obtain ⟨hABI, hmode⟩ := Bool.and_eq_true_iff.mp hABI
  have hmode' := of_decide_eq_true hmode
  obtain ⟨h, hscalar⟩ := Bool.and_eq_true_iff.mp hABI
  have hscalarFacts := of_decide_eq_true hscalar
  have hscalar' := hscalarFacts.1
  simp only [LowerHelpers.checkHelperReturn, Bool.and_eq_true,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hdepth⟩, hedges⟩, h⟩ := h
  have hpositive : ∃ d, n.callDepth? = some (d + 1) := by
    cases heq : n.callDepth? with
    | none => simp [heq] at hdepth
    | some depth =>
      cases depth with
      | zero => simp [heq] at hdepth
      | succ d => exact ⟨d, rfl⟩
  obtain ⟨d, hpositive⟩ := hpositive
  split at h
  next v hcode =>
    obtain ⟨⟨r, a⟩, hsite⟩ := Option.isSome_iff_exists.mp h
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
      ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro, hv, hj⟩ := hrel
    change ABIFramesScoped ctx x (modeOf ctx n.irLoc.helperLabel?) ic n.irLoc.helperLabel? n.kont k ks cs at hk
    rw [hmode'] at hk
    rw [hscalar'] at hk
    obtain ⟨ce, rv, heval, hseg, hret⟩ := scalarReturn_run hsite ic blk hf hb hblk hstmts hv
    subst ms
    rw [hc, hcode]
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep with
      | retTop he =>
        have hlength : ks.length = d + 1 := hd _ hpositive
        cases hk with
        | base h _ _ =>
          cases h
          simp at hlength
    · intro code' env' k' mc' hstep
      cases hstep with
      | @retFrame _ _ dst _ e0 _ _ _ he =>
        rw [heval] at he
        cases he
        obtain ⟨fr, ks, caller, cs, s, rfl, rfl, hw, hs, hguard, hout, hkont⟩ :=
          scalar_frames_pop hkind hscalarFacts.2 hk
        obtain ⟨lbl, args, rest, s', hcall, hs', hbody, hfunc, hb', hrest,
          hstack, hro', hvars, hjps, hdepth, hdst, hprotected⟩ := hw
        cases Option.some.inj (hs.symm.trans hs')
        have hj : fr.retNode ∈ ctx.succsOf n := by
          have hlt := Array.getElem?_eq_some_iff.mp hs
          exact ctx.mem_succsOf_any hedges hlt.1
        have hkret : abiK ctx s x (callRet caller fr.dst? rest rv ic.st.mem ic.env) k' ks cs := by
          change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont k' ks cs
          apply ABIFramesScoped.transport hkont (.call hguard hcall)
          intro sg hsg
          cases hr : fr.dst? with
          | none => rfl
          | some rd =>
            simp [hostResult, IRState.setVReg, IRState.setMem, hout sg rd hsg hr]
        refine ⟨fr.retNode, hj, s, ks, callRet caller fr.dst? rest rv ic.st.mem ic.env, cs,
          hs, (StackSegs.of_segs hseg _).trans (.step (.pop hcall hret) (.refl _)), ?_⟩
        refine ⟨_, _, _, _, rfl, hbody.symm, hkret, hdepth, hfunc, hb'.symm,
          ?_, ?_, hh, ?_, ?_, ?_, ?_⟩
        · obtain ⟨b, hb, htail⟩ := hrest
          exact ⟨b, hb, htail⟩
        · cases fr.dst?
          all_goals exact hm
        · cases fr.dst?
          all_goals exact hstack
        · cases fr.dst?
          all_goals exact hro'
        · intro p hp
          by_cases he : p.1 = dst
          · obtain ⟨r, hr, hrep⟩ := hdst p hp he
            refine ⟨.scalar rv, by simp [MonoEnv.bind, he], ?_⟩
            simp [callRet, hostResult, hr, hrep, VarRep.Matches, IRState.setVReg]
          · obtain ⟨val, hval, hmatch⟩ := hvars p hp he
            refine ⟨val, by simpa [MonoEnv.bind, he] using hval, ?_⟩
            cases hr : fr.dst? with
            | none => exact matches_mem caller.st ic.st.mem p.2 val hmatch
            | some r =>
              exact matches_write r rv _ p.2 val ((hprotected r hr).1 p hp he)
                (matches_mem caller.st ic.st.mem p.2 val hmatch)
        · cases hr : fr.dst? with
          | none => exact jp_mem hjps ic.st.mem
          | some r => exact jp_write (hprotected r hr).2 (jp_mem hjps ic.st.mem) rv
  next => contradiction

/-- Fallible returns restore the saved continuation, including suspended inline and loop frames,
    using optional location register facts for Bool payloads. -/
def checkFallibleReturnLiftFacts (facts : List RegFact) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkFallibleReturnWithFacts facts ctx n && decide (n.kont = .direct none)

/-- Fallible returns restore the saved continuation, including suspended inline and loop frames. -/
def checkFallibleReturnLift (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkFallibleReturnLiftFacts [] ctx n

def checkFallibleReturnLiftFactsWith (tbl : ABITables) (facts : List RegFact)
    (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkFallibleReturnWithFactsMode tbl.modes facts ctx n && decide (n.kont = .direct none)

theorem checkFallibleReturnLiftFactsWith_build (facts : List RegFact) (ctx : LowerCtx)
    (n : LowerNode) :
    checkFallibleReturnLiftFactsWith (buildABITables ctx) facts ctx n =
      checkFallibleReturnLiftFacts facts ctx n := by
  unfold checkFallibleReturnLiftFactsWith checkFallibleReturnLiftFacts
  have hmodes : (buildABITables ctx).modes = buildModeTable ctx := rfl
  simp only [hmodes, checkFallibleReturnWithFactsMode_buildModeTable]

def checkFallibleReturnLiftWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkFallibleReturnLiftFactsWith tbl [] ctx n

theorem checkFallibleReturnLiftWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkFallibleReturnLiftWith (buildABITables ctx) ctx n = checkFallibleReturnLift ctx n := by
  simp only [checkFallibleReturnLiftWith, checkFallibleReturnLift,
    checkFallibleReturnLiftFactsWith_build]

theorem checkFallibleReturnLiftFacts_step (facts : List RegFact) (ctx : LowerCtx)
    (n : LowerNode) (h : checkFallibleReturnLiftFacts facts ctx n = true) :
    ∀ ks x ms ic cs, StateRelWith abiK ctx n ks x ms ic cs → ABIInvariant ctx x ms →
      FactsHold facts ic.st →
      (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧ ObsEq x y z) ∧
      (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
        ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          StateRelWith abiK ctx n' ks' x (.running code env k mc) ic' cs') := by
  obtain ⟨hf, hmode⟩ := Bool.and_eq_true_iff.mp h
  have hmode' := of_decide_eq_true hmode
  intro ks x ms ic cs hr hp hhere
  rcases Bool.or_eq_true_iff.mp hf with hpay | hu
  · refine checkPayloadReturnWithFacts_step (K := abiK) facts ctx n hpay ?_ ?_ ks x ms ic cs
      hr hp.1 hhere
    · intro x ic ks cs sg hm hk
      change ABIFramesScoped ctx x (modeOf ctx n.irLoc.helperLabel?) ic n.irLoc.helperLabel?
        n.kont [] ks cs at hk
      rw [hmode', hm] at hk
      cases hk with
      | base hfr _ _ => cases hfr
    · intro x ic dst body e k ks cs sg hm hk
      change ABIFramesScoped ctx x (modeOf ctx n.irLoc.helperLabel?) ic n.irLoc.helperLabel?
        n.kont (.call dst body e :: k) ks cs at hk
      rw [hmode', hm] at hk
      cases hk with
      | base hfr hdirect _ =>
        cases hfr with
        | @cons _ _ _ _ _ _ fr ks' caller cs' parent hw hout hrest =>
          obtain ⟨errNode, ok, err, hwf⟩ := hw
          refine ⟨fr, ks', caller, cs', parent, errNode, ok, err, rfl, rfl, hwf, hout sg rfl, ?_⟩
          intro s j resume blk tag reload t off mem host lbl args v _ hs hpar hbody
            _ _ _ _ _ _ _ hst
          have htop := hdirect dst body e (List.mem_cons_self ..) j s hs hbody
          change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _
            s.irLoc.helperLabel? s.kont k ks' cs'
          rw [htop.1, hpar]
          refine .base (Frames.transport hrest hst)
            (fun d b ev hmem => hdirect d b ev (List.mem_cons_of_mem _ hmem)) ?_
          simpa [hpar] using htop.2
      | scalarCall hnone _ _ _ _ _ _ _ => cases hnone
      | okCall hnone _ _ _ _ _ _ => cases hnone
      | @fallibleCall _ _ _ _ _ _ _ fr ks' caller cs' parent sg' errNode ok err callerKont
          hsg _ _ hwf hout hokKont herrKont hg0 hg1 hgOk hgErr hrest =>
        cases hsg
        refine ⟨fr, ks', caller, cs', parent, errNode, ok, err, rfl, rfl, hwf, hout, ?_⟩
        intro s j resume blk tag reload t off mem host lbl args v hchoice hs hpar _
          hcall hblk hbr hres hresP hresHead hloadVal hst
        let cr : IRCursor := callRet caller (some tag) [] (UInt64.ofNat t) mem host
        let mid : IRCursor :=
          { caller with bid := s.irLoc.blockId, stmts := resume.stmts.toList
                        st := (caller.st.setMem mem).setVReg tag (UInt64.ofNat t)
                        env := host }
        let cf : IRCursor :=
          { caller with bid := s.irLoc.blockId, stmts := resume.stmts.toList.tail
                        st := ((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg reload v
                        env := host }
        have hgCall : GuardedFuture ctx callerKont.site caller cr :=
          GuardedFuture.call hg0 hcall
        have hjumpStep : IRStep ctx.target cr mid := by
          have hstep := IRStep.jump (p := ctx.target) (c := cr) (blk := blk) (tb := resume)
            (args := #[]) rfl hblk hbr hres (by simp [hresP])
          simpa [cr, mid, callRet, hostResult, LowerProofs.bindBlockParams, hresP,
            bindParallelVals] using hstep
        have hgJump : GuardedFuture ctx callerKont.site cr mid :=
          GuardedFuture.single (fun l hl => hg1 l hl cr rfl rfl rfl) hjumpStep
        have hhead : resume.stmts.toList = .loadStack .b8 reload off :: resume.stmts.toList.tail := by
          obtain ⟨rest, hr⟩ := List.head?_eq_some_iff.mp hresHead
          simp [hr]
        have hloadStep : IRStep ctx.target mid cf :=
          IRStep.plain hhead rfl (by simp [mid, evalIRStmt, IRState.setVReg, IRState.setMem, hloadVal])
        have hskont : s.kont = callerKont := by
          rcases hchoice with rfl | rfl
          · exact hokKont
          · exact herrKont
        have hgLoad : GuardedFuture ctx callerKont.site mid cf := by
          apply GuardedFuture.single _ hloadStep
          intro l hl
          rcases hchoice with rfl | rfl
          · exact hgOk l hl resume mid rfl rfl hres rfl
          · exact hgErr l hl resume mid rfl rfl hres rfl
        have hfut : GuardedFuture ctx callerKont.site caller cf :=
          (hgCall.trans hgJump).trans hgLoad
        change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) cf
          s.irLoc.helperLabel? s.kont k ks' cs'
        rw [hskont, hpar]
        exact ABIFramesScoped.transport hrest hfut hst
  · refine checkUnitReturn_sound_with (K := abiK) ctx n hu ?_ ?_ ks x ms ic cs hr hp.1
    · intro x ic ks cs sg hm hk
      change ABIFramesScoped ctx x (modeOf ctx n.irLoc.helperLabel?) ic n.irLoc.helperLabel?
        n.kont [] ks cs at hk
      rw [hmode', hm] at hk
      cases hk with
      | base hfr _ _ => cases hfr
    · intro x ic dst body e k ks cs sg hm hk
      change ABIFramesScoped ctx x (modeOf ctx n.irLoc.helperLabel?) ic n.irLoc.helperLabel?
        n.kont (.call dst body e :: k) ks cs at hk
      rw [hmode', hm] at hk
      cases hk with
      | base hfr hdirect _ =>
        cases hfr with
        | @cons _ _ _ _ _ _ fr ks' caller cs' parent hw hout hrest =>
          obtain ⟨errNode, ok, err, hwf⟩ := hw
          refine ⟨fr, ks', caller, cs', parent, errNode, ok, err, rfl, rfl, hwf, hout sg rfl, ?_⟩
          intro blk okBlk tag mem host lbl args hok hpar hbody _ _ _ _ _ hst
          have htop := hdirect dst body e (List.mem_cons_self ..) fr.retNode ok hok hbody
          change ABIFramesScoped ctx x (modeOf ctx ok.irLoc.helperLabel?) _
            ok.irLoc.helperLabel? ok.kont k ks' cs'
          rw [htop.1, hpar]
          refine .base (Frames.transport hrest hst)
            (fun d b ev hmem => hdirect d b ev (List.mem_cons_of_mem _ hmem)) ?_
          simpa [hpar] using htop.2
      | scalarCall hnone _ _ _ _ _ _ _ => cases hnone
      | okCall hnone _ _ _ _ _ _ => cases hnone
      | @fallibleCall _ _ _ _ _ _ _ fr ks' caller cs' parent sg' errNode ok err callerKont
          hsg _ _ hwf hout hokKont _ hg0 hg1 _ _ hrest =>
        cases hsg
        refine ⟨fr, ks', caller, cs', parent, errNode, ok, err, rfl, rfl, hwf, hout, ?_⟩
        intro blk okBlk tag mem host lbl args _ hpar _ hcall hblk hbr hokBlk hokP hst
        let cr : IRCursor := callRet caller (some tag) [] 0 mem host
        let cf : IRCursor :=
          { caller with bid := ok.irLoc.blockId, stmts := okBlk.stmts.toList
                        st := (caller.st.setMem mem).setVReg tag 0, env := host }
        have hgCall : GuardedFuture ctx callerKont.site caller cr :=
          GuardedFuture.call hg0 hcall
        have hjumpStep : IRStep ctx.target cr cf := by
          have hstep := IRStep.jump (p := ctx.target) (c := cr) (blk := blk) (tb := okBlk)
            (args := #[]) rfl hblk hbr hokBlk (by simp [hokP])
          simpa [cr, cf, callRet, hostResult, LowerProofs.bindBlockParams, hokP,
            bindParallelVals] using hstep
        have hgJump : GuardedFuture ctx callerKont.site cr cf :=
          GuardedFuture.single (fun l hl => hg1 l hl cr rfl rfl rfl) hjumpStep
        change ABIFramesScoped ctx x (modeOf ctx ok.irLoc.helperLabel?) cf
          ok.irLoc.helperLabel? ok.kont k ks' cs'
        rw [hokKont, hpar]
        exact ABIFramesScoped.transport hrest (hgCall.trans hgJump) hst

theorem checkFallibleReturnLift_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkFallibleReturnLift ctx n = true) : NodeSimulationABI ctx n :=
  fun ks x ms ic cs hr hp =>
    checkFallibleReturnLiftFacts_step [] ctx n h ks x ms ic cs hr hp (by simp [FactsHold])

theorem checkFallibleReturnLiftFacts_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkFallibleReturnLiftFacts
      (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ctx n = true) :
    NodeSimulationWith (withFacts abiK) (ABIInvariant ctx) ctx n := by
  intro ks x ms ic cs hr hp
  obtain ⟨hr, hfacts⟩ := withFacts_rel.mp hr
  have hhere : FactsHold (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ic.st := by
    obtain ⟨_, _, _, _, _, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _⟩ := hr
    exact cursor_atLoc (hfacts ic List.mem_cons_self) hf hb hblk hstmts
  obtain ⟨ht, hn⟩ := checkFallibleReturnLiftFacts_step _ ctx n h ks x ms ic cs hr hp hhere
  refine ⟨ht, ?_⟩
  intro code env k mc hs
  obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hn code env k mc hs
  exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
    withFacts_rel.mpr ⟨hr', StackSegs_preserves_facts (compute_checked ctx.target) hseg hfacts⟩⟩

/-- Only an actual successful step may use a scalar hardware return (including erased-unit returns
    that optionally materialize a dummy constant before `.ret`). -/
def scalarizedOkReturn? (ctx : LowerCtx) (n : LowerNode)
    (facts : List RegFact := []) : Option (MonoVar × VReg × Option (VReg × UInt64)) := do
  let .ret v := n.srcCode | none
  let rep ← n.varMap.lookup? v
  let payload ← okPayload? rep
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  let .ret r := b.term | none
  let erasedMode := scalarizedOkErasedLabel ctx n.irLoc.helperLabel?
  let unitMode := scalarizedOkUnitLabel ctx n.irLoc.helperLabel?
  let unitAnyMode := scalarizedOkUnitAnyLabel ctx n.irLoc.helperLabel?
  let boolMode := scalarizedOkBoolLabel ctx n.irLoc.helperLabel?
  if erasedMode then
    if payload == .erased then
      match b.stmts.toList.drop n.irLoc.stmtIdx with
      | [] => some (v, r, none)
      | [.constImm d c] => if d == r then some (v, r, some (d, c)) else none
      | _ => none
    else none
  else if unitMode then
    if payload == .ctorTag 0 [] then
      match b.stmts.toList.drop n.irLoc.stmtIdx with
      | [] => some (v, r, none)
      | [.constImm d c] => if d == r then some (v, r, some (d, c)) else none
      | _ => none
    else none
  else if unitAnyMode then
    if payload == .erased || payload == .ctorTag 0 [] || payload == .unitAny then
      match b.stmts.toList.drop n.irLoc.stmtIdx with
      | [] => some (v, r, none)
      | [.constImm d c] => if d == r then some (v, r, some (d, c)) else none
      | _ => none
    else none
  else if b.stmts.size = n.irLoc.stmtIdx && checkPayloadReturn boolMode facts payload r &&
      payloadModeCompatible boolMode payload then some (v, r, none) else none

def checkScalarizedOkReturn (ctx : LowerCtx) (n : LowerNode) (facts : List RegFact := []) : Bool :=
  decide (n.kont = .direct none ∧ modeOf ctx n.irLoc.helperLabel? = none) &&
    scalarizedOkLabel ctx n.irLoc.helperLabel? &&
    (match n.callDepth? with | some (_ + 1) => true | _ => false) &&
    n.anyNode && (scalarizedOkReturn? ctx n facts).isSome

def scalarizedOkReturnWith? (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode)
    (facts : List RegFact := []) : Option (MonoVar × VReg × Option (VReg × UInt64)) := do
  let .ret v := n.srcCode | none
  let rep ← n.varMap.lookup? v
  let payload ← okPayload? rep
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  let .ret r := b.term | none
  let erasedMode := tbl.scalarizedOkErasedLabel n.irLoc.helperLabel?
  let unitMode := tbl.scalarizedOkUnitLabel n.irLoc.helperLabel?
  let unitAnyMode := tbl.scalarizedOkUnitAnyLabel n.irLoc.helperLabel?
  let boolMode := tbl.scalarizedOkBoolLabel n.irLoc.helperLabel?
  if erasedMode then
    if payload == .erased then
      match b.stmts.toList.drop n.irLoc.stmtIdx with
      | [] => some (v, r, none)
      | [.constImm d c] => if d == r then some (v, r, some (d, c)) else none
      | _ => none
    else none
  else if unitMode then
    if payload == .ctorTag 0 [] then
      match b.stmts.toList.drop n.irLoc.stmtIdx with
      | [] => some (v, r, none)
      | [.constImm d c] => if d == r then some (v, r, some (d, c)) else none
      | _ => none
    else none
  else if unitAnyMode then
    if payload == .erased || payload == .ctorTag 0 [] || payload == .unitAny then
      match b.stmts.toList.drop n.irLoc.stmtIdx with
      | [] => some (v, r, none)
      | [.constImm d c] => if d == r then some (v, r, some (d, c)) else none
      | _ => none
    else none
  else if b.stmts.size = n.irLoc.stmtIdx && checkPayloadReturn boolMode facts payload r &&
      payloadModeCompatible boolMode payload then some (v, r, none) else none

theorem scalarizedOkReturnWith?_build (ctx : LowerCtx) (n : LowerNode)
    (facts : List RegFact := []) :
    scalarizedOkReturnWith? (buildABITables ctx) ctx n facts =
      scalarizedOkReturn? ctx n facts := by
  unfold scalarizedOkReturnWith? scalarizedOkReturn?
  simp only [ABITables.scalarizedOkErasedLabel_build, ABITables.scalarizedOkUnitLabel_build,
    ABITables.scalarizedOkUnitAnyLabel_build, ABITables.scalarizedOkBoolLabel_build]

def checkScalarizedOkReturnWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode)
    (facts : List RegFact := []) : Bool :=
  decide (n.kont = .direct none ∧ tbl.modeOf n.irLoc.helperLabel? = none) &&
    tbl.scalarizedOkLabel n.irLoc.helperLabel? &&
    (match n.callDepth? with | some (_ + 1) => true | _ => false) &&
    n.anyNode &&
    (scalarizedOkReturnWith? tbl ctx n facts).isSome

theorem checkScalarizedOkReturnWith_build (ctx : LowerCtx) (n : LowerNode)
    (facts : List RegFact := []) :
    checkScalarizedOkReturnWith (buildABITables ctx) ctx n facts =
      checkScalarizedOkReturn ctx n facts := by
  unfold checkScalarizedOkReturnWith checkScalarizedOkReturn
  simp only [ABITables.modeOf_build, ABITables.scalarizedOkLabel_build,
    scalarizedOkReturnWith?_build]

private theorem scalarizedOkReturn_run {ctx n v r act facts}
    (hs : scalarizedOkReturn? ctx n facts = some (v, r, act))
    (ic : IRCursor) (blk : Block)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hst : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx)
    (hfacts : FactsHold facts ic.st)
    {env : MonoEnv} (hv : ∀ p ∈ n.varMap, ∃ val, env.vars p.1 = some val ∧ p.2.Matches ic.st val) :
    n.srcCode = .ret v ∧ ∃ ce rv val, env.vars v = some (.ctor 0 [val, .erased]) ∧
      ce.st.mem = ic.st.mem ∧ ce.env = ic.env ∧
      (if scalarizedOkErasedLabel ctx n.irLoc.helperLabel? then val = .erased
       else if scalarizedOkUnitLabel ctx n.irLoc.helperLabel? then val = .ctor 0 []
       else if scalarizedOkUnitAnyLabel ctx n.irLoc.helperLabel? then
         val = .erased ∨ val = .ctor 0 []
       else (okResultRep (scalarizedOkBoolLabel ctx n.irLoc.helperLabel?) r).Matches ce.st val ∧
         rv = ce.st.vregs r) ∧
      IRSegs ctx.target ic ce ∧ ce.Ret rv ce.st.mem ce.env := by
  unfold scalarizedOkReturn? at hs
  split at hs
  next v' hc =>
    cases hr : n.varMap.lookup? v' with
    | none => simp [hr] at hs
    | some rep =>
      simp only [hr, Bind.bind, Option.bind] at hs
      cases hp : okPayload? rep with
      | none => simp [hp] at hs
      | some payload =>
        simp only [hp, hf, ← hb, hblk] at hs
        split at hs
        next r' ht =>
          obtain ⟨val, hval, hm⟩ := hv _ (LowerControl.lookup_mem hr)
          have hrep : rep = .ctorTag 0 [payload, .erased] := by
            unfold okPayload? at hp
            split at hp
            next => simpa using hp
            next => contradiction
          rw [hrep] at hm
          cases val
          all_goals try simp [VarRep.Matches] at hm
          next tag vs =>
            obtain ⟨rfl, hm⟩ := hm
            cases vs with
            | nil => simp [VarRep.MatchesList] at hm
            | cons val vs =>
              cases vs with
              | nil => simp [VarRep.MatchesList] at hm
              | cons state tail =>
                cases tail
                all_goals try simp [VarRep.MatchesList] at hm
                next =>
                  have hstate : state = .erased := by
                    cases state
                    all_goals simp_all [VarRep.Matches]
                  subst state
                  cases her : scalarizedOkErasedLabel ctx n.irLoc.helperLabel? with
                  | true =>
                    simp only [her, ↓reduceIte] at hs
                    split at hs
                    next hpeq =>
                      have hpe : payload = .erased := beq_iff_eq.mp hpeq
                      subst payload
                      have hve : val = .erased := by
                        cases val
                        all_goals simp_all [VarRep.Matches]
                      subst val
                      split at hs
                      next hnil =>
                        cases hs
                        refine ⟨hc, ic, ic.st.vregs r, .erased, hval, rfl, rfl, by simp,
                          .refl _, hst.trans hnil, blk, hblk, by simp [ht, evalIRTerm], rfl, rfl⟩
                      next d c htail =>
                        split at hs
                        next hdeq =>
                          have hdr : d = r' := beq_iff_eq.mp hdeq
                          cases hs
                          refine ⟨hc, { ic with stmts := [], st := ic.st.setVReg d c }, c, .erased,
                            hval, rfl, rfl, by simp,
                            IRSegs.single (.plain (hst.trans htail) rfl rfl),
                            rfl, blk, hblk, by simp [ht, evalIRTerm, hdr, IRState.setVReg], rfl, rfl⟩
                        next => contradiction
                      next => contradiction
                    next => contradiction
                  | false =>
                    simp only [her, Bool.false_eq_true, ↓reduceIte] at hs
                    cases hun : scalarizedOkUnitLabel ctx n.irLoc.helperLabel? with
                    | true =>
                      simp only [hun, ↓reduceIte] at hs
                      split at hs
                      next hpeq =>
                        have hpu : payload = .ctorTag 0 [] := beq_iff_eq.mp hpeq
                        subst payload
                        have hvu : val = .ctor 0 [] := by
                          cases val with
                          | ctor t fs =>
                            obtain ⟨rfl, hfs⟩ := hm.1
                            cases fs with
                            | nil => rfl
                            | cons _ _ => simp [VarRep.MatchesList] at hfs
                          | _ => simp [VarRep.Matches] at hm
                        subst val
                        split at hs
                        next hnil =>
                          cases hs
                          refine ⟨hc, ic, ic.st.vregs r, .ctor 0 [], hval, rfl, rfl, by simp,
                            .refl _, hst.trans hnil, blk, hblk, by simp [ht, evalIRTerm], rfl, rfl⟩
                        next d c htail =>
                          split at hs
                          next hdeq =>
                            have hdr : d = r' := beq_iff_eq.mp hdeq
                            cases hs
                            refine ⟨hc, { ic with stmts := [], st := ic.st.setVReg d c }, c,
                              .ctor 0 [], hval, rfl, rfl, by simp,
                              IRSegs.single (.plain (hst.trans htail) rfl rfl),
                              rfl, blk, hblk, by simp [ht, evalIRTerm, hdr, IRState.setVReg], rfl, rfl⟩
                          next => contradiction
                        next => contradiction
                      next => contradiction
                    | false =>
                      simp only [hun, Bool.false_eq_true, ↓reduceIte] at hs
                      cases hua : scalarizedOkUnitAnyLabel ctx n.irLoc.helperLabel? with
                      | true =>
                        simp only [hua, ↓reduceIte] at hs
                        split at hs
                        next hpeq =>
                          have hvua : val = .erased ∨ val = .ctor 0 [] := by
                            simp only [Bool.or_eq_true, beq_iff_eq] at hpeq
                            rcases hpeq with (rfl | rfl) | rfl
                            · cases val
                              all_goals simp_all [VarRep.Matches]
                            · cases val with
                              | ctor t fs =>
                                obtain ⟨rfl, hfs⟩ := hm.1
                                cases fs with
                                | nil => exact Or.inr rfl
                                | cons _ _ => simp [VarRep.MatchesList] at hfs
                              | _ => simp [VarRep.Matches] at hm
                            · exact hm.1
                          split at hs
                          next hnil =>
                            cases hs
                            refine ⟨hc, ic, ic.st.vregs r, val, hval, rfl, rfl, by simp [hvua],
                              .refl _, hst.trans hnil, blk, hblk, by simp [ht, evalIRTerm], rfl, rfl⟩
                          next d c htail =>
                            split at hs
                            next hdeq =>
                              have hdr : d = r' := beq_iff_eq.mp hdeq
                              cases hs
                              refine ⟨hc, { ic with stmts := [], st := ic.st.setVReg d c }, c,
                                val, hval, rfl, rfl, by simp [hvua],
                                IRSegs.single (.plain (hst.trans htail) rfl rfl),
                                rfl, blk, hblk, by simp [ht, evalIRTerm, hdr, IRState.setVReg], rfl, rfl⟩
                            next => contradiction
                          next => contradiction
                        next => contradiction
                      | false =>
                        simp only [hua, Bool.false_eq_true, ↓reduceIte] at hs
                        split at hs
                        next hcheck =>
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
                          obtain ⟨⟨hend, hpay⟩, hmode⟩ := hcheck
                          cases hs
                          refine ⟨hc, ic, ic.st.vregs r, val, hval, rfl, rfl,
                            by simp [payloadReturn_sound hpay hmode hfacts hm.1],
                            .refl _, ?_, blk, hblk, by simp [ht, evalIRTerm], rfl, rfl⟩
                          rw [hst, ← hend]
                          simp
                        next => contradiction
        next => contradiction
  next => contradiction

theorem scalarizedOkReturn_simulation (ctx : LowerCtx) (n : LowerNode) (facts : List RegFact)
    (h : checkScalarizedOkReturn ctx n facts = true)
    (ks : List CallFrameRel) (x : Input) (ms : MonoState) (ic : IRCursor) (cs : List IRCursor)
    (hrel : StateRelWith abiK ctx n ks x ms ic cs) (_hInv : ABIInvariant ctx x ms)
    (hfacts : FactsHold facts ic.st) :
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧ ObsEq x y z) ∧
    (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
      ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRelWith abiK ctx n' ks' x (.running code env k mc) ic' cs') := by
  simp only [checkScalarizedOkReturn, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hmode, hscalar⟩, hok⟩, hdepth⟩, hedges⟩, hsite⟩ := h
  obtain ⟨⟨v, r, act⟩, hsite⟩ := Option.isSome_iff_exists.mp hsite
  have hpositive : ∃ d, n.callDepth? = some (d + 1) := by
    cases heq : n.callDepth? with
    | none => simp [heq] at hdepth
    | some depth =>
      cases depth with
      | zero => simp [heq] at hdepth
      | succ d => exact ⟨d, rfl⟩
  obtain ⟨d, hpositive⟩ := hpositive
  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
    ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro, hv, hj⟩ := hrel
  change ABIFramesScoped ctx x (modeOf ctx n.irLoc.helperLabel?) ic n.irLoc.helperLabel? n.kont k ks cs at hk
  rw [hmode, hscalar] at hk
  obtain ⟨hcode, ce, rv, val, heval, hcmem, hcenv, hmatch, hseg, hret⟩ :=
    scalarizedOkReturn_run hsite ic blk hf hb hblk hstmts hfacts hv
  subst ms
  rw [hc, hcode]
  refine ⟨?_, ?_⟩
  · intro y hstep
    cases hstep with
    | retTop he =>
      have hlength : ks.length = d + 1 := hd _ hpositive
      cases hk with
      | base h _ _ =>
        cases h
        simp at hlength
  · intro code' env' k' mc' hstep
    cases hstep with
    | @retFrame _ _ dst _ e0 _ _ _ he =>
      rw [heval] at he
      cases he
      cases hk with
      | base _ _ ho => simp [hok] at ho
      | scalarCall _ _ ho _ _ _ _ _ => simp [hok] at ho
      | fallibleCall _ _ ho _ _ _ _ _ _ _ _ _ => simp [hok] at ho
      | @okCall _ _ _ _ _ _ _ fr ks caller cs s _ _ hw hs hguard hout hkont =>
        obtain ⟨lbl, args, rest, s', hcall, hs', hbody, hfunc, hb', hrest,
          hstack, hro', hvars, hjps, hdepth, hdst, hprotected⟩ := hw
        cases Option.some.inj (hs.symm.trans hs')
        have hj : fr.retNode ∈ ctx.succsOf n := by
          have hlt := Array.getElem?_eq_some_iff.mp hs
          exact ctx.mem_succsOf_any hedges hlt.1
        have hkret : abiK ctx s x (callRet caller fr.dst? rest rv ce.st.mem ce.env) k' ks cs := by
          change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont k' ks cs
          apply ABIFramesScoped.transport hkont (.call hguard hcall)
          intro sg hsg
          cases hr : fr.dst? with
          | none => rfl
          | some rd =>
            simp [hostResult, IRState.setVReg, IRState.setMem, hout sg rd hsg hr]
        refine ⟨fr.retNode, hj, s, ks, callRet caller fr.dst? rest rv ce.st.mem ce.env, cs,
          hs, (StackSegs.of_segs hseg _).trans (.step (.pop hcall hret) (.refl _)), ?_⟩
        refine ⟨_, _, _, _, rfl, hbody.symm, hkret, hdepth, hfunc, hb'.symm,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · obtain ⟨b, hb, htail⟩ := hrest
          exact ⟨b, hb, htail⟩
        · rw [hcmem]
          cases fr.dst?
          all_goals exact hm
        · rw [hcenv]
          cases fr.dst?
          all_goals exact hh
        · cases fr.dst?
          all_goals exact hstack
        · cases fr.dst?
          all_goals exact hro'
        · intro p hp
          by_cases he : p.1 = dst
          · have hdp := hdst p hp he
            cases her : scalarizedOkErasedLabel ctx n.irLoc.helperLabel? with
            | true =>
              simp only [her, ↓reduceIte] at hdp hmatch
              subst val
              refine ⟨.ctor 0 [.erased, .erased], by simp [MonoEnv.bind, he], ?_⟩
              simp [hdp, VarRep.Matches, VarRep.MatchesList]
            | false =>
              simp only [her, Bool.false_eq_true, ↓reduceIte] at hdp hmatch
              cases hun : scalarizedOkUnitLabel ctx n.irLoc.helperLabel? with
              | true =>
                simp only [hun, ↓reduceIte] at hdp hmatch
                subst val
                refine ⟨.ctor 0 [.ctor 0 [], .erased], by simp [MonoEnv.bind, he], ?_⟩
                simp [hdp, VarRep.Matches, VarRep.MatchesList]
              | false =>
                simp only [hun, Bool.false_eq_true, ↓reduceIte] at hdp hmatch
                cases hua : scalarizedOkUnitAnyLabel ctx n.irLoc.helperLabel? with
                | true =>
                  simp only [hua, ↓reduceIte] at hdp hmatch
                  refine ⟨.ctor 0 [val, .erased], by simp [MonoEnv.bind, he], ?_⟩
                  simp [hdp, VarRep.Matches, VarRep.MatchesList, hmatch]
                | false =>
                  simp only [hua, Bool.false_eq_true, ↓reduceIte] at hdp hmatch
                  obtain ⟨rd, hr, hrep⟩ := hdp
                  obtain ⟨hvm, hrv⟩ := hmatch
                  refine ⟨.ctor 0 [val, .erased], by simp [MonoEnv.bind, he], ?_⟩
                  rw [hrep]
                  have hmatch' : (okResultRep (scalarizedOkBoolLabel ctx n.irLoc.helperLabel?) rd).Matches
                      (hostResult caller.st (some rd) rv ce.st.mem) val := by
                    cases hmBool : scalarizedOkBoolLabel ctx n.irLoc.helperLabel?
                    all_goals cases val
                    all_goals simp_all [okResultRep, VarRep.Matches, hostResult, IRState.setVReg]
                  simpa [callRet, hr, VarRep.Matches, VarRep.MatchesList] using hmatch'
          · obtain ⟨val, hval, hmatch⟩ := hvars p hp he
            refine ⟨val, by simpa [MonoEnv.bind, he] using hval, ?_⟩
            cases hr : fr.dst? with
            | none => exact matches_mem caller.st ce.st.mem p.2 val hmatch
            | some r =>
              exact matches_write r rv _ p.2 val ((hprotected r hr).1 p hp he)
                (matches_mem caller.st ce.st.mem p.2 val hmatch)
        · cases hr : fr.dst? with
          | none => exact jp_mem hjps ce.st.mem
          | some r => exact jp_write (hprotected r hr).2 (jp_mem hjps ce.st.mem) rv

theorem checkScalarizedOkReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkScalarizedOkReturn ctx n = true) : NodeSimulationABI ctx n := by
  intro ks x ms ic cs hr hp
  exact scalarizedOkReturn_simulation ctx n [] h ks x ms ic cs hr hp (by simp [FactsHold])

theorem checkScalarizedOkReturnFacts_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkScalarizedOkReturn ctx n (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) = true) :
    NodeSimulationWith (withFacts abiK) (ABIInvariant ctx) ctx n := by
  intro ks x ms ic cs hr hp
  obtain ⟨hr, hfacts⟩ := withFacts_rel.mp hr
  have hhere : FactsHold (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ic.st := by
    obtain ⟨_, _, _, _, _, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _⟩ := hr
    exact cursor_atLoc (hfacts ic List.mem_cons_self) hf hb hblk hstmts
  obtain ⟨ht, hn⟩ := scalarizedOkReturn_simulation ctx n _ h ks x ms ic cs hr hp hhere
  refine ⟨ht, ?_⟩
  intro code env k mc hs
  obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hn code env k mc hs
  exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
    withFacts_rel.mpr ⟨hr', StackSegs_preserves_facts (compute_checked ctx.target) hseg hfacts⟩⟩

def checkRootBindingABI (m : MonoProgram) (ro : MonoRodata) (p : Program) (c : LowerCert) : Bool :=
  LowerEndToEnd.checkRootBinding m ro p c && !scalarizedOkLabel ⟨m, ro, p, c⟩ none

theorem checkRootBindingABI_sound (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (c : LowerCert) (h : checkRootBindingABI m ro p c = true) :
    EntryRelWith abiK ⟨m, ro, p, c⟩ := by
  obtain ⟨h, hok⟩ := Bool.and_eq_true_iff.mp h
  have hok : scalarizedOkLabel ⟨m, ro, p, c⟩ none = false := by simpa using hok
  unfold LowerEndToEnd.checkRootBinding at h
  cases hd : findDecl m m.entry with
  | none => simp [hd] at h
  | some d =>
    cases hp : d.params with
    | nil => simp [hd, hp] at h
    | cons q rest =>
      cases rest with
      | nil =>
        cases hn : c.nodes[c.entry]? with
        | none => simp [hd, hp, hn] at h
        | some n =>
          simp only [hd, hp, hn, Bool.and_eq_true, decide_eq_true_eq,
            Option.isSome_iff_exists, List.all_eq_true] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨hparams, hsrc⟩, hir⟩, hjp⟩, hsite⟩, hdepth⟩, hblk⟩, hvars⟩ := h
          intro x code env k mc hinit
          have hinit' : MonoState.init m x =
              .running d.body (MonoEnv.empty.bind q (.scalar x.ptr)) []
                ⟨x.initMem, x.hostState⟩ := by
            simp [MonoState.init, hd, hp, bindAll]
          rw [hinit'] at hinit
          cases hinit
          obtain ⟨blk, hblk'⟩ := hblk
          refine ⟨blk, hblk', n, hn, ?_⟩
          refine ⟨d.body, MonoEnv.empty.bind q (.scalar x.ptr), [],
            ⟨x.initMem, x.hostState⟩, rfl, hsrc.symm, ?_, ?_, ?_, ?_,
            ⟨blk, hblk', ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · change ABIFramesScoped _ _ _ _ n.irLoc.helperLabel? n.kont [] [] []
            apply ABIFramesScoped.start hsite
            rw [hir]
            refine .base Frames.nil (by
              intro dst body env hmem
              cases hmem) hok
          · intro dd hdd
            cases hdepth' : n.callDepth? with
            | none => simp [hdepth'] at hdd
            | some dd' =>
              cases dd' with
              | zero =>
                have hdd'' : dd = 0 := by
                  have he := Option.some.inj (hdepth'.symm.trans hdd)
                  exact he.symm
                rw [hdd'']
                rfl
              | succ dd'' =>
                simp [hdepth'] at hdepth
          · simp [hir, IRLoc.func?, initCursor]
          · simp [hir, initCursor]
          · simp [hir, initCursor]
          · intro a _
            simp [initCursor, initFuncIRState]
          · rfl
          · simp [initCursor, initFuncIRState]
          · simp [initCursor, initFuncIRState]
          · intro e he
            obtain ⟨he1, he2⟩ := hvars e he
            refine ⟨.scalar x.ptr, ?_, ?_⟩
            · simp [MonoEnv.bind, he1]
            · rw [he2]
              simp [VarRep.Matches, initCursor, initFuncIRState, bindParallelVals,
                hparams]
          · rw [hjp]
            exact JpEnvRel.nil _ _ _
      | cons q' rest' => simp [hd, hp] at h


namespace InlineLift
open LeanSVM.Compiler.LowerInline
abbrev StateRel := StateRelWith abiK
abbrev NodeSimulation := NodeSimulationABI
abbrev RuleSound (check : LowerCtx → LowerNode → Bool) :=
  ∀ ctx n, check ctx n = true → NodeSimulation ctx n

theorem checkDirect_sound : RuleSound checkDirect := by
  intro ctx n h
  unfold checkDirect at h
  split at h
  next j dst v hmode hcode =>
    split at h
    next t r ht hr =>
      obtain ⟨hj, hloc, _, hdst⟩ := of_decide_eq_true h
      intro ks x ms ic cs hrel _
      obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hl,
        hmem, hen, hsp, hro, hv, hjp⟩ := hrel
      change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
      rw [hmode] at hk
      cases hk with
      | inline ht' hbody htjp hdepth hsave hrest =>
        cases Option.some.inj (ht.symm.trans ht')
        subst ms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          cases hstep with
          | retFrame hx =>
            refine ⟨j, (ctx.mem_succsOf_of_mem hj), t, ks, ic, cs, ht, .refl _, ?_⟩
            refine ⟨_, _, _, _, rfl, hbody.symm, (by simpa only [abiK, abiScopedK, hloc] using hrest), hdepth,
              hloc ▸ hf, hloc ▸ hb, hloc ▸ hl, hmem, hen, hsp, hro, ?_, ?_⟩
            · intro p hp
              by_cases he : p.1 = dst
              · obtain ⟨val, hval, hm⟩ := hv _ (lookup_mem hr)
                cases hval.symm.trans hx
                exact ⟨_, by simp [MonoEnv.bind, he], (hdst p hp he) ▸ hm⟩
              · obtain ⟨val, hval, hm⟩ := hsave p hp he
                exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm ic (.refl _)⟩
            · exact htjp ic (.refl _)
    next => contradiction
  next => contradiction

/-- Enter an inline body, obtaining its resume site from the callee continuation.
    Each body node, including the eventual return, is validated independently. -/
def checkInlineBodyWith (cap : LowerCtx → LowerNode → LowerNode → VarRep → Bool)
    (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode, n.succs with
  | .letBind dst (.app fn args) cont, [j] => Id.run do
    let some decl := findDecl ctx.source fn | return false
    let some s := ctx.cert.nodes[j]? | return false
    let .direct (some (jr, retDst)) := s.kont | return false
    let some t := ctx.cert.nodes[jr]? | return false
    return decide (
      s.srcCode = decl.body ∧ retDst = dst ∧ s.irLoc = n.irLoc ∧ s.jpMap = [] ∧
      s.callDepth? = n.callDepth? ∧ decl.params.Nodup ∧
      (∀ p ∈ s.varMap, p.1 ∈ decl.params) ∧ t.srcCode = cont ∧
      (t.jpMap = [] ∨ jpMapSavedTo ctx n t t.jpMap = true) ∧ Flow n t ∧
      (∀ p ∈ t.varMap, p.1 ≠ dst → p ∈ n.varMap ∧ cap ctx n t p.2 = true) ∧
      checkUnique s.varMap = true ∧ checkParams n.varMap s.varMap decl.params args = true ∧
      t.irLoc.helperLabel? = n.irLoc.helperLabel?)
  | _, _ => false

def checkInlineBody (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkInlineBodyWith LowerInline.savedTo ctx n

theorem checkInlineBody_sound : RuleSound checkInlineBody := by
  intro ctx n h
  unfold checkInlineBody checkInlineBodyWith at h
  split at h
  next dst fn args cont j hcode hsucc =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i decl hdecl
    split at h
    all_goals try contradiction
    rename_i s hs
    split at h
    all_goals try contradiction
    rename_i jr retDst hmode
    split at h
    all_goals try contradiction
    rename_i t ht
    obtain ⟨hbody, rfl, hloc, hsjp, hdep, hn, huns, hcont, htjp,
      hflow, hsave, hu, hp, hparent⟩ := of_decide_eq_true h
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hl,
      hmem, hen, hsp, hro, hv, hjp⟩ := hrel
    obtain ⟨xs, e', ha, hbind, hmatch⟩ := params_match hv hn hu hp huns
    have hcall := evalApp_call (ro := ctx.rodata) (mc := mc) hdecl ha hbind
    subst ms
    rw [hc, hcode]
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep
    · intro code' env' k' mc' hstep
      cases hstep with
      | letVal he => cases hcall.symm.trans he
      | letCall he =>
        cases hcall.symm.trans he
        refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, ic, cs, hs, .refl _, ?_⟩
        refine ⟨_, _, _, _, rfl, hbody.symm, ?_, ?_, hloc ▸ hf,
          hloc ▸ hb, hloc ▸ hl, hmem, hen, hsp, hro, hmatch, ?_⟩
        · change ABIFramesScoped ctx x _ _ s.irLoc.helperLabel? s.kont _ _ _
          rw [hmode]
          have htjp' : JpSavedTo ctx t.irLoc ic t.jpMap env.jps := by
            rcases htjp with hnil | hsaved
            · rw [hnil]
              exact JpSavedTo.nil ctx t.irLoc ic env.jps
            · obtain ⟨blk0, hblk0, hstmts0⟩ := hl
              exact jpMapSavedTo_sound hsaved hf hb hblk0 hstmts0 hjp
          refine .inline ht hcont htjp' (hflow.depth hd) ?_ ?_
          · intro p hp hpd
            obtain ⟨hp', hstable⟩ := hsave p hp hpd
            obtain ⟨v, hv, hm⟩ := hv p hp'
            exact ⟨v, hv, LowerInline.savedTo_sound hstable hm hf hb hl⟩
          · simpa only [abiK, abiScopedK, hloc, hparent, hflow.1] using hk
        · intro d hs
          exact hd d (hdep.symm.trans hs)
        · rw [hsjp]
          exact JpEnvRel.nil _ _ _
  next => contradiction

/-- The preheader consumes no source step. Its first value or join-point binder supplies that step. -/
def checkRecursiveHeader (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc && (OrdinaryLift.checkJumpSafe ctx n && n.rule == .inline &&
    match n.srcCode, n.succs with
  | .letBind dst _ _, [j] => Id.run do
    let some s := ctx.cert.nodes[j]? | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some blk := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let some hdr := findBlock? f.blocks.toList s.irLoc.blockId | return false
    let .jmp tgt irs := blk.term | return false
    let v := headerView n s dst
    return decide (n.jpMap = [] ∧ n.kont = .direct n.kont.site ∧ s.kont.site = n.kont.site ∧
      s.irLoc.helperLabel? = n.irLoc.helperLabel? ∧ n.irLoc.stmtIdx = blk.stmts.size ∧
      tgt = s.irLoc.blockId ∧ listNoDup hdr.params.toList = true ∧
      (n.varMap.map Prod.fst).Nodup ∧
      (∀ q ∈ v.varMap, q.1 ∈ n.varMap.map Prod.fst)) &&
      checkLoopParams n.varMap v.varMap (n.varMap.map Prod.fst)
        (n.varMap.map (fun q => MonoAtom.var q.1)) hdr.params.toList irs.toList &&
      (checkValueABI ctx v || ScalarLift.check ctx { v with rule := .scalar })
  | .jp jVar jps jb body, [j] => Id.run do
    let some s := ctx.cert.nodes[j]? | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some blk := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let some hdr := findBlock? f.blocks.toList s.irLoc.blockId | return false
    let .jmp tgt irs := blk.term | return false
    let v := jpHeaderView n s
    return decide (n.jpMap = [] ∧ n.kont = .direct n.kont.site ∧ s.kont.site = n.kont.site ∧
      s.irLoc.helperLabel? = n.irLoc.helperLabel? ∧ n.irLoc.stmtIdx = blk.stmts.size ∧
      tgt = s.irLoc.blockId ∧ listNoDup hdr.params.toList = true ∧
      (n.varMap.map Prod.fst).Nodup ∧
      (∀ q ∈ v.varMap, q.1 ∈ n.varMap.map Prod.fst)) &&
      checkLoopParams n.varMap v.varMap (n.varMap.map Prod.fst)
        (n.varMap.map (fun q => MonoAtom.var q.1)) hdr.params.toList irs.toList &&
      LowerControl.checkJp ctx v jVar jps jb body
  | _, _ => false)

theorem checkRecursiveHeader_sound : RuleSound checkRecursiveHeader := by
  intro ctx n h
  obtain ⟨hguard, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hprefix, h⟩ := Bool.and_eq_true_iff.mp h
  have hsafe := (Bool.and_eq_true_iff.mp hprefix).1
  split at h
  next dst rhs body j hcode hsucc =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i s hs
    split at h
    all_goals try contradiction
    rename_i f hf
    split at h
    all_goals try contradiction
    rename_i blk hb
    split at h
    all_goals try contradiction
    rename_i hdr hh
    split at h
    all_goals try contradiction
    rename_i tgt irs ht
    obtain ⟨hpre, hval⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hshape, hparams⟩ := Bool.and_eq_true_iff.mp hpre
    obtain ⟨hjp, hmode, hsite, hlabel, hidx, htarget, hn, hp, hkeys⟩ := of_decide_eq_true hshape
    intro ks x ms ic cs hr hinv
    obtain ⟨code, env, k, mc, he, hc, hk, hd, hfunc, hbid,
      ⟨blk0, hb0, hstmts⟩, hm, hen, hsp, hro, hv, hj⟩ := hr
    change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont k ks cs at hk
    have hff : ic.func = f := Option.some.inj (hfunc.symm.trans hf)
    have hbb : blk0 = blk := by
      apply Option.some.inj
      rw [hff, hbid] at hb0
      exact hb0.symm.trans hb
    subst blk0
    have hempty : ic.stmts = [] := by simp [hstmts, hidx]
    have hh' : findBlock? ic.func.blocks.toList tgt = some hdr := by
      rw [hff, htarget]
      exact hh
    have hlen := checkLoopParams_length hparams
    have hsize : hdr.params.size = irs.size := by simpa using hlen
    let out := { ic with
      bid := tgt
      stmts := hdr.stmts.toList
      st := LowerProofs.bindBlockParams hdr.params irs ic.st }
    have hstep : IRStep ctx.target ic out :=
      .jump hempty hb0 (by simp [ht, evalIRTerm]) hh' (by simpa using hsize.symm)
    have hjump := IRSegs.single hstep
    have hv' := header_values hv hparams hn hp hkeys
    have hr' : StateRel ctx (headerView n s dst) ks x ms out cs := by
      refine ⟨code, env, k, mc, he, hc, ?_, hd, ?_, ?_, ⟨hdr, hh', ?_⟩,
        ?_, hen, ?_, ?_, hv', ?_⟩
      · change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) out s.irLoc.helperLabel? s.kont k ks cs
        rw [hlabel]
        have hstable : stable (modeOf ctx n.irLoc.helperLabel?) ic.st out.st := by
          intro sg hsg
          have hh := hsafe
          simp only [OrdinaryLift.checkJumpSafe, hsg, hfunc] at hh
          have hn := of_decide_eq_true
            (List.all_eq_true.mp hh hdr (List.mem_of_find?_eq_some hh'))
          apply Eq.symm
          apply bindParallelVals_vregs_not_mem
          intro r v hr he
          exact hn (he ▸ (List.of_mem_zip hr).1)
        have hk' := ABIFramesScoped.transport hk
          (.single_checked hguard ⟨hfunc, hbid, blk, hb0, hstmts⟩ hstep) hstable
        rw [hmode] at hk'
        cases hsk : s.kont with
        | direct site =>
          have heq : site = n.kont.site := by simpa [hsk, KontMode.site] using hsite
          simpa [heq] using hk'
        | loop site ds =>
          have heq : site = n.kont.site := by simpa [hsk, KontMode.site] using hsite
          apply ABIFramesScoped.lift
          simpa [heq] using hk'
      · simpa [headerView, IRLoc.func?, hlabel] using hfunc
      · exact htarget
      · simp [headerView, out]
      · simpa [out, LowerProofs.bindBlockParams] using hm
      · simpa [out, LowerProofs.bindBlockParams] using hsp
      · simpa [out, LowerProofs.bindBlockParams] using hro
      · rw [show (headerView n s dst).jpMap = [] from hjp]
        exact JpEnvRel.nil _ _ _
    have ⟨ha, hb⟩ :=
      match Bool.or_eq_true_iff.mp hval with
      | Or.inl hv0 => checkValueABI_sound ctx _ hv0 ks x ms out cs hr' hinv
      | Or.inr hs0 => ScalarLift.check_sound ctx _ hs0 ks x ms out cs hr' hinv
    constructor
    · intro y hy
      obtain ⟨ic', z, hz, hret, hobs⟩ := ha y hy
      exact ⟨ic', z, hjump.trans hz, hret, hobs⟩
    · intro c e k m hm
      obtain ⟨j', hj', n', ks', ic', cs', hn', hseg, hrel⟩ := hb c e k m hm
      exact ⟨j', ctx.succsOf_of_plain hj' rfl rfl, n', ks', ic', cs', hn',
        (StackSegs.of_segs hjump cs).trans hseg, hrel⟩
  next jVar jps jb body j hcode hsucc =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i s hs
    split at h
    all_goals try contradiction
    rename_i f hf
    split at h
    all_goals try contradiction
    rename_i blk hb
    split at h
    all_goals try contradiction
    rename_i hdr hh
    split at h
    all_goals try contradiction
    rename_i tgt irs ht
    obtain ⟨hpre, hjpCheck⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hshape, hparams⟩ := Bool.and_eq_true_iff.mp hpre
    obtain ⟨hjp, hmode, hsite, hlabel, hidx, htarget, hn, hp, hkeys⟩ := of_decide_eq_true hshape
    intro ks x ms ic cs hr hinv
    obtain ⟨code, env, k, mc, he, hc, hk, hd, hfunc, hbid,
      ⟨blk0, hb0, hstmts⟩, hm, hen, hsp, hro, hv, hj⟩ := hr
    change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont k ks cs at hk
    have hff : ic.func = f := Option.some.inj (hfunc.symm.trans hf)
    have hbb : blk0 = blk := by
      apply Option.some.inj
      rw [hff, hbid] at hb0
      exact hb0.symm.trans hb
    subst blk0
    have hempty : ic.stmts = [] := by simp [hstmts, hidx]
    have hh' : findBlock? ic.func.blocks.toList tgt = some hdr := by
      rw [hff, htarget]
      exact hh
    have hlen := checkLoopParams_length hparams
    have hsize : hdr.params.size = irs.size := by simpa using hlen
    let out := { ic with
      bid := tgt
      stmts := hdr.stmts.toList
      st := LowerProofs.bindBlockParams hdr.params irs ic.st }
    have hstep : IRStep ctx.target ic out :=
      .jump hempty hb0 (by simp [ht, evalIRTerm]) hh' (by simpa using hsize.symm)
    have hjump := IRSegs.single hstep
    have hv' := header_values hv hparams hn hp hkeys
    have hr' : StateRel ctx (jpHeaderView n s) ks x ms out cs := by
      refine ⟨code, env, k, mc, he, hc, ?_, hd, ?_, ?_, ⟨hdr, hh', ?_⟩,
        ?_, hen, ?_, ?_, hv', ?_⟩
      · change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) out s.irLoc.helperLabel? s.kont k ks cs
        rw [hlabel]
        have hstable : stable (modeOf ctx n.irLoc.helperLabel?) ic.st out.st := by
          intro sg hsg
          have hh := hsafe
          simp only [OrdinaryLift.checkJumpSafe, hsg, hfunc] at hh
          have hn := of_decide_eq_true
            (List.all_eq_true.mp hh hdr (List.mem_of_find?_eq_some hh'))
          apply Eq.symm
          apply bindParallelVals_vregs_not_mem
          intro r v hr he
          exact hn (he ▸ (List.of_mem_zip hr).1)
        have hk' := ABIFramesScoped.transport hk
          (.single_checked hguard ⟨hfunc, hbid, blk, hb0, hstmts⟩ hstep) hstable
        rw [hmode] at hk'
        cases hsk : s.kont with
        | direct site =>
          have heq : site = n.kont.site := by simpa [hsk, KontMode.site] using hsite
          simpa [heq] using hk'
        | loop site ds =>
          have heq : site = n.kont.site := by simpa [hsk, KontMode.site] using hsite
          apply ABIFramesScoped.lift
          simpa [heq] using hk'
      · simpa [jpHeaderView, IRLoc.func?, hlabel] using hfunc
      · exact htarget
      · simp [jpHeaderView, out]
      · simpa [out, LowerProofs.bindBlockParams] using hm
      · simpa [out, LowerProofs.bindBlockParams] using hsp
      · simpa [out, LowerProofs.bindBlockParams] using hro
      · rw [show (jpHeaderView n s).jpMap = [] from hjp]
        exact JpEnvRel.nil _ _ _
    obtain ⟨ha, hb⟩ := ordinary_simulation
      (OrdinaryLift.Control.checkJp_sound
        (show (jpHeaderView n s).srcCode = .jp jVar jps jb body from hcode) hjpCheck)
      ks x ms out cs hr' hinv
    constructor
    · intro y hy
      obtain ⟨ic', z, hz, hret, hobs⟩ := ha y hy
      exact ⟨ic', z, hjump.trans hz, hret, hobs⟩
    · intro c e k m hm
      obtain ⟨j', hj', n', ks', ic', cs', hn', hseg, hrel⟩ := hb c e k m hm
      exact ⟨j', ctx.succsOf_of_plain hj' rfl rfl, n', ks', ic', cs', hn',
        (StackSegs.of_segs hjump cs).trans hseg, hrel⟩
  next => contradiction

def checkJumpValue (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc && (  n.rule == .inline && match n.srcCode with
  | .letBind _ _ _ => Id.run do
    let some f := n.irLoc.func? ctx.target | return false
    let some blk := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let .jmp tgt args := blk.term | return false
    let some hdr := findBlock? f.blocks.toList tgt | return false
    return decide (n.irLoc.stmtIdx = blk.stmts.size ∧ args = #[] ∧ hdr.params = #[]) &&
      checkValueABI ctx (jumpValueView n tgt)
  | _ => false)

theorem checkJumpValue_sound : RuleSound checkJumpValue := by
  intro ctx n h
  obtain ⟨hguard, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  split at h
  next dst rhs body hcode =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i f hf
    split at h
    all_goals try contradiction
    rename_i blk hb
    split at h
    all_goals try contradiction
    rename_i tgt args ht
    split at h
    all_goals try contradiction
    rename_i hdr hh
    obtain ⟨hshape, hval⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hidx, hargs, hparams⟩ := of_decide_eq_true hshape
    subst args
    intro ks x ms ic cs hr hinv
    obtain ⟨code, env, k, mc, he, hc, hk, hd, hfunc, hbid,
      ⟨blk0, hb0, hstmts⟩, hm, hen, hsp, hro, hv, hj⟩ := hr
    have hff : ic.func = f := Option.some.inj (hfunc.symm.trans hf)
    have hbb : blk0 = blk := by
      apply Option.some.inj
      rw [hff, hbid] at hb0
      exact hb0.symm.trans hb
    subst blk0
    have hempty : ic.stmts = [] := by simp [hstmts, hidx]
    have hh' : findBlock? ic.func.blocks.toList tgt = some hdr := by
      rw [hff]
      exact hh
    let out := { ic with bid := tgt, stmts := hdr.stmts.toList }
    have hjumpStep : IRStep ctx.target ic out := by
      have hs := IRStep.jump (p := ctx.target) (args := #[]) hempty hb0
        (by simp [ht, evalIRTerm]) hh' (by simp [hparams])
      simpa [hparams, bindBlockParams_empty, out] using hs
    have hjump := IRSegs.single hjumpStep
    have hr' : StateRel ctx (jumpValueView n tgt) ks x ms out cs := by
      refine ⟨code, env, k, mc, he, hc, ?_, hd, hfunc, rfl, ⟨hdr, hh', rfl⟩,
        hm, hen, hsp, hro, hv, hj⟩
      exact ABIFramesScoped.transport hk
        (.single_checked hguard ⟨hfunc, hbid, blk, hb0, hstmts⟩ hjumpStep) (fun _ _ => rfl)
    obtain ⟨ha, hb⟩ := checkValueABI_sound ctx _ hval ks x ms out cs hr' hinv
    constructor
    · intro y hy
      obtain ⟨ic', z, hz, hret, hobs⟩ := ha y hy
      exact ⟨ic', z, hjump.trans hz, hret, hobs⟩
    · intro c e k m hm
      obtain ⟨j', hj', n', ks', ic', cs', hn', hseg, hrel⟩ := hb c e k m hm
      exact ⟨j', ctx.succsOf_of_plain hj' rfl rfl, n', ks', ic', cs', hn',
        (StackSegs.of_segs hjump cs).trans hseg, hrel⟩
  next => contradiction

def checkInlineLoopEntryWith (cap : LowerCtx → LowerNode → LowerNode → VarRep → Bool)
    (ctx : LowerCtx) (n : LowerNode) : Bool :=
  OrdinaryLift.checkJumpSafe ctx n && n.rule == .inline && match n.srcCode, n.succs with
  | .letBind dst (.app fn args) cont, [j] => Id.run do
    let some decl := findDecl ctx.source fn | return false
    let some s := ctx.cert.nodes[j]? | return false
    let .loop (some (jr, retDst)) _ := s.kont | return false
    let some t := ctx.cert.nodes[jr]? | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some blk := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let some hdr := findBlock? f.blocks.toList s.irLoc.blockId | return false
    let .jmp tgt irArgs := blk.term | return false
    return decide (
      retDst = dst ∧ t.srcCode = cont ∧
      (t.jpMap = [] ∨ jpMapSavedTo ctx n t t.jpMap = true) ∧ Flow n t ∧
      (∀ p ∈ t.varMap, p.1 ≠ dst → p ∈ n.varMap ∧ cap ctx n t p.2 = true) ∧
      s.srcCode = decl.body ∧
      s.jpMap = [] ∧ s.callDepth? = n.callDepth? ∧ decl.params.Nodup ∧
      (∀ p ∈ s.varMap, p.1 ∈ decl.params) ∧
      s.irLoc.helperLabel? = n.irLoc.helperLabel? ∧
      n.irLoc.stmtIdx = blk.stmts.size ∧ s.irLoc.stmtIdx = 0 ∧ tgt = s.irLoc.blockId ∧
      irArgs.size = hdr.params.size ∧ listNoDup hdr.params.toList = true ∧
      checkUnique s.varMap = true ∧
      checkLoopParams n.varMap s.varMap decl.params args hdr.params.toList irArgs.toList = true)
  | _, _ => false

/-- Loop entry must guard the new frame as well as all of its parents. -/
def checkEntryPending (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.succs with
  | [j] => match ctx.cert.nodes[j]? with
    | some s => pendingNotAt ctx s.kont.site n.irLoc
    | none => false
  | _ => false

def checkInlineLoopEntry (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkInlineLoopEntryWith savedTo ctx n && checkEntryPending ctx n

theorem checkInlineLoopEntry_sound : RuleSound checkInlineLoopEntry := by
  intro ctx n h
  obtain ⟨h, hguard⟩ := Bool.and_eq_true_iff.mp h
  unfold checkInlineLoopEntryWith at h
  obtain ⟨hprefix, h⟩ := Bool.and_eq_true_iff.mp h
  have hsafe := (Bool.and_eq_true_iff.mp hprefix).1
  split at h
  next dst fn args cont j hcode hsucc =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i decl hdecl
    split at h
    all_goals try contradiction
    rename_i s hnodeS
    split at h
    all_goals try contradiction
    rename_i jr retDst ds hmode
    split at h
    all_goals try contradiction
    rename_i t ht
    split at h
    all_goals try contradiction
    rename_i f hfunc
    split at h
    all_goals try contradiction
    rename_i blk hblk
    split at h
    all_goals try contradiction
    rename_i hdrBlk hblk2
    split at h
    all_goals try contradiction
    rename_i tgt irArgs hterm
    obtain ⟨rfl, hcont, htjp, hflow, hsave, hsrc, hjpS, hdepthS, hnodupP, huns,
      hslabel, hstmtidx, hs0, htgt, hsize, hnodupHdr, huniqS, htailparams⟩ := of_decide_eq_true h
    have hguard : pendingNotAt ctx (some (jr, retDst)) n.irLoc = true := by
      simpa only [checkEntryPending, hsucc, hnodeS, hmode, KontMode.site] using hguard
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
      ⟨blk0, hblk0, hstmts⟩, hmem2, henv, hsp, hro, hv, hjp2⟩ := hrel
    change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
    subst ms
    rw [hc, hcode]
    have hfjk : ic.func = f := Option.some.inj (hf.symm.trans hfunc)
    have hblkf : findBlock? f.blocks.toList n.irLoc.blockId = some blk0 := by
      rw [← hfjk, ← hb]
      exact hblk0
    cases Option.some.inj (hblk.symm.trans hblkf)
    have hstmts0 : ic.stmts = [] := by
      rw [hstmts, hstmtidx]
      simp
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep
    · intro code' env' k' mc' hstep
      obtain ⟨xs, e', hatoms, hbind, hmatch⟩ := checkLoopParams_sound hv htailparams hnodupHdr
      have hcall := evalApp_call (ro := ctx.rodata) (mc := mc) hdecl hatoms hbind
      have hLenEq : hdrBlk.params.size = irArgs.size := hsize.symm
      have htarget : findBlock? ic.func.blocks.toList tgt = some hdrBlk := by
        rw [htgt, hfjk]
        exact hblk2
      cases hstep with
      | letVal heval => cases hcall.symm.trans heval
      | letCall heval =>
        cases hcall.symm.trans heval
        have hjump := IRStep.jump (p := ctx.target) (c := ic) (blk := blk) (tb := hdrBlk)
          (tgt := tgt) (args := irArgs) hstmts0 hblk0
          (by simp [hterm, evalIRTerm]) htarget (by simp [hsize])
        refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, _, cs, hnodeS,
          StackSegs.of_segs (IRSegs.single hjump) cs, ?_⟩
        refine ⟨_, _, _, _, rfl, hsrc.symm, ?_, ?_, ?_, ?_, ⟨hdrBlk, htarget, ?_⟩,
          ?_, henv, ?_, ?_, ?_, ?_⟩
        · change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont _ _ _
          rw [hmode, hslabel]
          apply ABIFramesWith.lift
          have hentry : ABIFramesScoped ctx x (modeOf ctx n.irLoc.helperLabel?) ic
              n.irLoc.helperLabel? (.direct (some (jr, retDst))) (.call retDst cont env :: k) ks cs := by
            have htjp' : JpSavedTo ctx t.irLoc ic t.jpMap env.jps := by
              rcases htjp with hnil | hsaved
              · rw [hnil]
                exact JpSavedTo.nil ctx t.irLoc ic env.jps
              · exact jpMapSavedTo_sound hsaved hf hb hblk0 hstmts hjp2
            refine .inline ht hcont htjp' (hflow.depth hd) ?_ ?_
            · intro p hp hpd
              obtain ⟨hp', hsave⟩ := hsave p hp hpd
              obtain ⟨v, he, hm⟩ := hv p hp'
              exact ⟨v, he, savedTo_sound hsave hm hf hb ⟨blk, hblk0, hstmts⟩⟩
            · rw [hflow.1]
              exact hk
          apply ABIFramesScoped.transport hentry
            (.single_checked (by simpa only [hmode, KontMode.site] using hguard) ⟨hf, hb, blk, hblk0, hstmts⟩ hjump)
          intro sg hsg
          have hs := hsafe
          simp only [OrdinaryLift.checkJumpSafe, hsg, hf] at hs
          have hn := of_decide_eq_true
            (List.all_eq_true.mp hs hdrBlk (List.mem_of_find?_eq_some htarget))
          apply Eq.symm
          apply bindParallelVals_vregs_not_mem
          intro r v hr he
          exact hn (he ▸ (List.of_mem_zip hr).1)
        · intro d hs
          exact hd d (hdepthS.symm.trans hs)
        · show s.irLoc.func? ctx.target = some ic.func
          unfold IRLoc.func?
          rw [hslabel]
          exact hf
        · exact htgt
        · rw [hs0, List.drop_zero]
        · have he := (ProgramRefinement.bindBlockParams_lookup ic.st hdrBlk.params irArgs
            hLenEq hnodupHdr).2.2.1
          change ProgramRefinement.MemAgreeOutside _ _
            (LowerProofs.bindBlockParams hdrBlk.params irArgs ic.st).mem
          rw [he]
          exact hmem2
        · have he := (ProgramRefinement.bindBlockParams_lookup ic.st hdrBlk.params irArgs
            hLenEq hnodupHdr).2.2.2.1
          change (LowerProofs.bindBlockParams hdrBlk.params irArgs ic.st).stackPtr = _
          rw [he]
          exact hsp
        · change (LowerProofs.bindBlockParams hdrBlk.params irArgs ic.st).rodataBytes = _
          simpa [LowerProofs.bindBlockParams] using hro
        · exact hmatch
        · rw [hjpS]
          exact JpEnvRel.nil _ _ _
  next => contradiction


/-- Recursive preheaders establish a local loop convention after the hardware call. -/
def checkInline (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (n.rule == .inline && checkInlineBody ctx n) ||
    (checkRecursiveHeader ctx n || checkInlineLoopEntry ctx n) || checkJumpValue ctx n

theorem checkInline_sound : RuleSound checkInline := by
  intro ctx n h
  obtain h | h := Bool.or_eq_true_iff.mp h
  · obtain h | h := Bool.or_eq_true_iff.mp h
    · exact checkInlineBody_sound ctx n (Bool.and_eq_true_iff.mp h).2
    · obtain h | h := Bool.or_eq_true_iff.mp h
      · exact checkRecursiveHeader_sound ctx n h
      · exact checkInlineLoopEntry_sound ctx n h
  · exact checkJumpValue_sound ctx n h

def checkTailCall (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc && (OrdinaryLift.checkJumpSafe ctx n && n.rule == .inline &&
    match n.srcCode, n.succs with
  | .letBind dst (.app fn args) cont, [j] => Id.run do
    let some decl := findDecl ctx.source fn | return false
    let some s := ctx.cert.nodes[j]? | return false
    let .loop i ds := s.kont | return false
    let kontOk := match n.kont with
      | .direct j => j == i
      | .loop j ds' => j == i && ds' == ds
    let some f := n.irLoc.func? ctx.target | return false
    let some blk := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let some hdr := findBlock? f.blocks.toList s.irLoc.blockId | return false
    let .jmp tgt irArgs := blk.term | return false
    return decide (
      kontOk = true ∧ cont = .ret dst ∧ dst ∈ ds ∧ s.srcCode = decl.body ∧
      s.jpMap = [] ∧ s.callDepth? = n.callDepth? ∧ decl.params.Nodup ∧
      (∀ p ∈ s.varMap, p.1 ∈ decl.params) ∧
      s.irLoc.helperLabel? = n.irLoc.helperLabel? ∧
      n.irLoc.stmtIdx = blk.stmts.size ∧ s.irLoc.stmtIdx = 0 ∧ tgt = s.irLoc.blockId ∧
      irArgs.size = hdr.params.size ∧ listNoDup hdr.params.toList = true ∧
      checkUnique s.varMap = true ∧
      checkLoopParams n.varMap s.varMap decl.params args hdr.params.toList irArgs.toList = true)
  | _, _ => false)

theorem checkTailCall_sound : RuleSound checkTailCall := by
  intro ctx n h
  obtain ⟨hguard, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hprefix, h⟩ := Bool.and_eq_true_iff.mp h
  have hsafe := (Bool.and_eq_true_iff.mp hprefix).1
  split at h
  next dst fn args cont j hcode hsucc =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i decl hdecl
    split at h
    all_goals try contradiction
    rename_i s hnodeS
    split at h
    all_goals try contradiction
    rename_i i ds hmode'
    split at h
    all_goals try contradiction
    rename_i f hfunc
    split at h
    all_goals try contradiction
    rename_i blk hblk
    split at h
    all_goals try contradiction
    rename_i hdrBlk hblk2
    split at h
    all_goals try contradiction
    rename_i tgt irArgs hterm
    obtain ⟨hkontOk, hcont, hdst, hsrc, hjpS, hdepthS, hnodupP, huns,
      hslabel, hstmtidx, hs0, htgt, hsize, hnodupHdr, huniqS, htailparams⟩ := of_decide_eq_true h
    subst cont
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
      ⟨blk0, hblk0, hstmts⟩, hmem2, henv, hsp, hro, hv, hjp2⟩ := hrel
    change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
    subst ms
    rw [hc, hcode]
    have hfjk : ic.func = f := Option.some.inj (hf.symm.trans hfunc)
    have hblkf : findBlock? f.blocks.toList n.irLoc.blockId = some blk0 := by
      rw [← hfjk, ← hb]
      exact hblk0
    cases Option.some.inj (hblk.symm.trans hblkf)
    have hstmts0 : ic.stmts = [] := by
      rw [hstmts, hstmtidx]
      simp
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep
    · intro code' env' k' mc' hstep
      obtain ⟨xs, e', hatoms, hbind, hmatch⟩ := checkLoopParams_sound hv htailparams hnodupHdr
      have hcall := evalApp_call (ro := ctx.rodata) (mc := mc) hdecl hatoms hbind
      have hLenEq : hdrBlk.params.size = irArgs.size := hsize.symm
      have htarget : findBlock? ic.func.blocks.toList tgt = some hdrBlk := by
        rw [htgt, hfjk]
        exact hblk2
      cases hstep with
      | letVal heval => cases hcall.symm.trans heval
      | letCall heval =>
        cases hcall.symm.trans heval
        have hjump := IRStep.jump (p := ctx.target) (c := ic) (blk := blk) (tb := hdrBlk)
          (tgt := tgt) (args := irArgs) hstmts0 hblk0
          (by simp [hterm, evalIRTerm]) htarget (by simp [hsize])
        refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, _, cs, hnodeS,
          StackSegs.of_segs (IRSegs.single hjump) cs, ?_⟩
        refine ⟨_, _, _, _, rfl, hsrc.symm, ?_, ?_, ?_, ?_, ⟨hdrBlk, htarget, ?_⟩,
          ?_, henv, ?_, ?_, ?_, ?_⟩
        · change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont _ _ _
          rw [hmode', hslabel]
          have htrans := ABIFramesScoped.transport hk
            (.single_checked hguard ⟨hf, hb, blk, hblk0, hstmts⟩ hjump) (by
              intro sg hsg
              have hs := hsafe
              simp only [OrdinaryLift.checkJumpSafe, hsg, hf] at hs
              have hn := of_decide_eq_true
                (List.all_eq_true.mp hs hdrBlk (List.mem_of_find?_eq_some htarget))
              apply Eq.symm
              apply bindParallelVals_vregs_not_mem
              intro r v hr he
              exact hn (he ▸ (List.of_mem_zip hr).1))
          cases hnk : n.kont with
          | direct j0 =>
            simp only [hnk, beq_iff_eq] at hkontOk
            subst hkontOk
            rw [hnk] at htrans
            exact ABIFramesScoped.tail hdst (ABIFramesScoped.lift htrans)
          | loop j0 ds' =>
            simp only [hnk, Bool.and_eq_true, beq_iff_eq] at hkontOk
            obtain ⟨rfl, rfl⟩ := hkontOk
            rw [hnk] at htrans
            exact ABIFramesScoped.tail hdst htrans
        · intro d hs
          exact hd d (hdepthS.symm.trans hs)
        · show s.irLoc.func? ctx.target = some ic.func
          unfold IRLoc.func?
          rw [hslabel]
          exact hf
        · exact htgt
        · rw [hs0, List.drop_zero]
        · have he := (ProgramRefinement.bindBlockParams_lookup ic.st hdrBlk.params irArgs
            hLenEq hnodupHdr).2.2.1
          change ProgramRefinement.MemAgreeOutside _ _
            (LowerProofs.bindBlockParams hdrBlk.params irArgs ic.st).mem
          rw [he]
          exact hmem2
        · have he := (ProgramRefinement.bindBlockParams_lookup ic.st hdrBlk.params irArgs
            hLenEq hnodupHdr).2.2.2.1
          change (LowerProofs.bindBlockParams hdrBlk.params irArgs ic.st).stackPtr = _
          rw [he]
          exact hsp
        · change (LowerProofs.bindBlockParams hdrBlk.params irArgs ic.st).rodataBytes = _
          simpa [LowerProofs.bindBlockParams] using hro
        · exact hmatch
        · rw [hjpS]
          exact JpEnvRel.nil _ _ _
  next => contradiction

theorem unwind_sound {ctx : LowerCtx} {n : LowerNode} {i : InlineSite} {ds : List MonoVar}
    (hm : n.kont = .loop i ds) (hu : checkUnwind ctx n ds = true)
    (base : NodeSimulation ctx {n with kont := .direct i}) : NodeSimulation ctx n := by
  intro ks x ms ic cs hr hp
  obtain ⟨code, env, k, mc, he, hc, hk, hd,
    hf, hb, hl, hmem, hen, hsp, hro, hv, hjp⟩ := hr
  change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
  rw [hm] at hk
  cases hk with
  | lift h =>
    obtain ⟨h1, h2⟩ := base ks x ms ic cs
      ⟨code, env, k, mc, he, hc, h, hd, hf, hb, hl, hmem, hen, hsp, hro, hv, hjp⟩ hp
    refine ⟨h1, fun c e k' m hm' => ?_⟩
    obtain ⟨j, hj, rest⟩ := h2 c e k' m hm'
    exact ⟨j, ctx.succsOf_mono hj rfl fun h => (LowerNode.anyNode_direct hm).symm.trans h, rest⟩
  | @tail _ _ _ _ _ dst e0 k _ _ hdmem h =>
    simp only [checkUnwind] at hu
    split at hu
    next v hvcode =>
      simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hu
      obtain ⟨j, hj, t, ht, hs, htmode, hloc, htdep, htjp, hav⟩ := hu dst hdmem
      have ht : ctx.cert.nodes[j]? = some t := by simpa using ht
      subst ms
      rw [hc, hvcode]
      refine ⟨?_, ?_⟩
      · intro y hstep
        cases hstep
      · intro code' env' k' mc' hstep
        cases hstep with
        | retFrame hx =>
          refine ⟨j, (ctx.mem_succsOf_of_mem hj), t, ks, ic, cs, ht, .refl _, ?_⟩
          refine ⟨_, _, _, _, rfl, hs.symm, ?_, ?_, ?_, ?_, ?_,
            hmem, hen, hsp, hro, ?_, ?_⟩
          · change ABIFramesScoped ctx x _ _ t.irLoc.helperLabel? t.kont _ _ _
            rw [htmode, hm, hloc]
            exact h
          · rw [htdep]
            exact hd
          · rw [hloc]
            exact hf
          · rw [hloc]
            exact hb
          · rw [hloc]
            exact hl
          · intro p hp
            obtain ⟨heq, hp'⟩ := hav p hp
            obtain ⟨y, hy, hmatch⟩ := hv _ hp'
            cases hy.symm.trans hx
            exact ⟨_, by simp [MonoEnv.bind, heq], hmatch⟩
          · rw [htjp]
            exact JpEnvRel.nil _ _ _
    next => contradiction


/-- A constructor return materializes its tag and joins the caller's two block parameters. -/
def checkJoinedStepReturnSyntax (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.kont, n.srcCode with
  | .direct (some (j, dst)), .ret v => Id.run do
    let some t := ctx.cert.nodes[j]? | return false
    let some (.ctorTag tag [.reg payload, .erased]) := n.varMap.lookup? v | return false
    let some rep := t.varMap.lookup? dst | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some b := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let [.constImm tr imm] := b.stmts.toList.drop n.irLoc.stmtIdx | return false
    let .jmp target args := b.term | return false
    let some tb := findBlock? f.blocks.toList target | return false
    let [tagReg, payloadReg] := tb.params.toList | return false
    return decide (j ∈ n.succs ∧ (tag = 0 ∨ tag = 1) ∧
      imm = (if tag = 0 then 0 else 1) ∧ tr ≠ payload ∧ tagReg ≠ payloadReg ∧
      args = #[tr, payload] ∧ tb.params = #[tagReg, payloadReg] ∧
      t.irLoc = ⟨n.irLoc.helperLabel?, target, 0⟩ ∧
      (rep = .joinedStep tagReg payloadReg ∨ rep = .ctorTag tag [.reg payloadReg, .erased]) ∧
      (∀ p ∈ t.varMap, p.1 = dst → p.2 = rep) ∧
      ∀ sg ∈ (modeOf ctx n.irLoc.helperLabel?).toList,
        sg.out ≠ tr ∧ sg.out ≠ tagReg ∧ sg.out ≠ payloadReg)
  | _, _ => false

/-- Joined returns guard both departures against the complete pending chain. -/
def checkJoinedStepReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkJoinedStepReturnSyntax ctx n && pendingNotAt ctx n.kont.site n.irLoc &&
    pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 }

def checkJoinedStepReturnSyntaxWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.kont, n.srcCode with
  | .direct (some (j, dst)), .ret v => Id.run do
    let some t := ctx.cert.nodes[j]? | return false
    let some (.ctorTag tag [.reg payload, .erased]) := n.varMap.lookup? v | return false
    let some rep := t.varMap.lookup? dst | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some b := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let [.constImm tr imm] := b.stmts.toList.drop n.irLoc.stmtIdx | return false
    let .jmp target args := b.term | return false
    let some tb := findBlock? f.blocks.toList target | return false
    let [tagReg, payloadReg] := tb.params.toList | return false
    return decide (j ∈ n.succs ∧ (tag = 0 ∨ tag = 1) ∧
      imm = (if tag = 0 then 0 else 1) ∧ tr ≠ payload ∧ tagReg ≠ payloadReg ∧
      args = #[tr, payload] ∧ tb.params = #[tagReg, payloadReg] ∧
      t.irLoc = ⟨n.irLoc.helperLabel?, target, 0⟩ ∧
      (rep = .joinedStep tagReg payloadReg ∨ rep = .ctorTag tag [.reg payloadReg, .erased]) ∧
      (∀ p ∈ t.varMap, p.1 = dst → p.2 = rep) ∧
      ∀ sg ∈ (tbl.modeOf n.irLoc.helperLabel?).toList,
        sg.out ≠ tr ∧ sg.out ≠ tagReg ∧ sg.out ≠ payloadReg)
  | _, _ => false

theorem checkJoinedStepReturnSyntaxWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkJoinedStepReturnSyntaxWith (buildABITables ctx) ctx n =
      checkJoinedStepReturnSyntax ctx n := by
  unfold checkJoinedStepReturnSyntaxWith checkJoinedStepReturnSyntax
  simp only [ABITables.modeOf_build]

def checkJoinedStepReturnWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkJoinedStepReturnSyntaxWith tbl ctx n && pendingNotAt ctx n.kont.site n.irLoc &&
    pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 }

theorem checkJoinedStepReturnWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkJoinedStepReturnWith (buildABITables ctx) ctx n = checkJoinedStepReturn ctx n := by
  simp only [checkJoinedStepReturnWith, checkJoinedStepReturn,
    checkJoinedStepReturnSyntaxWith_build]

theorem checkJoinedStepReturn_sound : RuleSound checkJoinedStepReturn := by
  intro ctx n h
  unfold checkJoinedStepReturn at h
  obtain ⟨hfirst, hguardMid⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hguard⟩ := Bool.and_eq_true_iff.mp hfirst
  unfold checkJoinedStepReturnSyntax at h
  split at h
  next j dst v hmode hcode =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i t ht
    split at h
    all_goals try contradiction
    rename_i tag payload hr
    split at h
    all_goals try contradiction
    rename_i rep hdstrep
    split at h
    all_goals try contradiction
    rename_i f hf0
    split at h
    all_goals try contradiction
    rename_i b hb0
    split at h
    all_goals try contradiction
    rename_i tr imm hss
    split at h
    all_goals try contradiction
    rename_i target args hterm
    split at h
    all_goals try contradiction
    rename_i tb htb
    split at h
    all_goals try contradiction
    rename_i tagReg payloadReg hps
    obtain ⟨hj, htag, rfl, hne, hregs, rfl, hparams, hloc, hrep, hdst, hsafe⟩ := of_decide_eq_true h
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
      hmem, hen, hsp, hro, hv, hjp⟩ := hrel
    have hff : ic.func = f := Option.some.inj (hf.symm.trans hf0)
    have hbb : blk = b := by
      apply Option.some.inj
      rw [hff, hb] at hblk
      exact hblk.symm.trans hb0
    subst blk
    have hstmts' : ic.stmts = [.constImm tr (if tag = 0 then 0 else 1)] := hstmts.trans hss
    let mid := { ic with stmts := [], st := ic.st.setVReg tr (if tag = 0 then 0 else 1) }
    have hfirst : IRStep ctx.target ic mid := by
      exact IRStep.plain hstmts' rfl rfl
    have hfind : findBlock? ic.func.blocks.toList target = some tb := by
      rw [hff]
      exact htb
    let out : IRCursor :=
      { mid with
        bid := target
        stmts := tb.stmts.toList
        st := LowerProofs.bindBlockParams tb.params #[tr, payload] mid.st }
    have hsecond : IRStep ctx.target mid out := by
      apply IRStep.jump (c := mid) (blk := b) (tb := tb) (args := #[tr, payload]) rfl hblk
        (by simp [hterm, evalIRTerm]) hfind
      simp [hparams]
    have hseg : IRSegs ctx.target ic out := (IRSegs.single hfirst).trans (IRSegs.single hsecond)
    have hguarded : GuardedFuture ctx n.kont.site ic out := by
      have hg := GuardedFuture.single_checked hguard ⟨hf, hb, b, hblk, hstmts⟩ hfirst
      apply hg.trans
      apply GuardedFuture.single_checked hguardMid ?_ hsecond
      refine ⟨hf, hb, b, hblk, ?_⟩
      change [] = b.stmts.toList.drop (n.irLoc.stmtIdx + 1)
      have hm : (b.stmts.toList.drop n.irLoc.stmtIdx).drop 1 = [] := by
        rw [hss]
        rfl
      simpa only [List.drop_drop] using hm.symm
    rw [hmode] at hguarded
    change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
    rw [hmode] at hk
    cases hk with
    | inline ht' hbody htjp hdepth hsave hrest =>
      cases Option.some.inj (ht.symm.trans ht')
      subst ms
      rw [hc, hcode]
      refine ⟨?_, ?_⟩
      · intro y hy
        cases hy
      · intro code' env' k' mc' hs
        cases hs with
        | retFrame hx =>
          refine ⟨j, (ctx.mem_succsOf_of_mem hj), t, ks, out, cs, ht, StackSegs.of_segs hseg cs, ?_⟩
          refine ⟨_, _, _, _, rfl, hbody.symm, ?_, hdepth, ?_, ?_, ⟨tb, hfind, ?_⟩,
            ?_, hen, ?_, ?_, ?_, ?_⟩
          · change ABIFramesScoped ctx x (modeOf ctx t.irLoc.helperLabel?) out t.irLoc.helperLabel? t.kont _ _ _
            rw [hloc]
            apply ABIFramesScoped.transport hrest (hguarded.pop ht)
            intro sg hsg
            obtain ⟨htr, htag, hpay⟩ := hsafe sg (by simp [hsg])
            simp [out, mid, LowerProofs.bindBlockParams, bindParallelVals, hparams, IRState.setVReg,
              htr, htag, hpay]
          · rw [hloc]
            exact hf
          · rw [hloc]
          · rw [hloc]
            rfl
          · simpa [out, mid, LowerProofs.bindBlockParams, bindParallelVals_mem, IRState.setVReg] using hmem
          · simpa [out, mid, LowerProofs.bindBlockParams,
              LowerProofs.bindParallelVals_stackPtr, IRState.setVReg] using hsp
          · simpa [out, mid, LowerProofs.bindBlockParams, bindParallelVals, IRState.setVReg, hparams] using hro
          · intro p hp
            by_cases he : p.1 = dst
            · obtain ⟨val, hval, hm⟩ := hv _ (lookup_mem hr)
              refine ⟨val, by simpa [MonoEnv.bind, he] using hx.symm.trans hval, ?_⟩
              rw [hdst p hp he]
              rcases hrep with rfl | rfl
              · simpa only [out, mid, hparams] using
                  joinedStep_match ic.st tag tr payload tagReg payloadReg htag hne hregs hm
              · simpa only [out, mid, hparams] using
                  joinedStep_const_match ic.st tag tr payload tagReg payloadReg hne hm
            · obtain ⟨val, hval, hm⟩ := hsave p hp he
              exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm out (hguarded.2 _ (.head ht))⟩
          · exact htjp out (hguarded.2 _ (.head ht))
  next => contradiction


/-- Check that `payRep` matches the scalar value already in `payload` under certified facts `fs`. -/
def payloadMatchesReg (fs : List RegFact) (payRep : VarRep) (payload : VReg) : Bool :=
  match payRep with
  | .reg r1 =>
    r1 == payload ||
      fs.any fun
        | .eqImm r' w => r' == r1 && decide (.eqImm payload w ∈ fs)
        | _ => false
  | .constScalar w => decide (.eqImm payload w ∈ fs)
  | _ => false

theorem payloadMatchesReg_sound {fs payRep payload st v}
    (h : payloadMatchesReg fs payRep payload = true) (hf : FactsHold fs st)
    (hm : payRep.Matches st v) : (VarRep.reg payload).Matches st v := by
  cases payRep with
  | reg r1 =>
    rcases Bool.or_eq_true_iff.mp h with heq | hsame
    · have heq : r1 = payload := eq_of_beq heq
      subst heq
      exact hm
    · obtain ⟨f, hfm, hfc⟩ := List.any_eq_true.mp hsame
      cases f with
      | eqImm r' w =>
        obtain ⟨hr1, hpay⟩ := Bool.and_eq_true_iff.mp hfc
        have hr1 : r' = r1 := eq_of_beq hr1
        subst hr1
        have hw1 : st.vregs r' = w := hf _ hfm
        have hw2 : st.vregs payload = w := hf _ (of_decide_eq_true hpay)
        cases v
        all_goals simp_all [VarRep.Matches]
      | _ => simp at hfc
  | constScalar w =>
    have hw : st.vregs payload = w := hf _ (of_decide_eq_true h)
    cases v
    all_goals simp_all [VarRep.Matches]
  | _ => simp [payloadMatchesReg] at h

/-- Check that `payRep` matches `.boolReg payload` under certified facts `fs`. -/
def payloadMatchesBoolReg (fs : List RegFact) (payRep : VarRep) (payload : VReg) : Bool :=
  match payRep with
  | .boolReg r1 => r1 == payload
  | .reg r1 => r1 == payload && hasMask fs payload 1
  | .ctorTag 0 [] => decide (.eqImm payload 0 ∈ fs)
  | .ctorTag 1 [] => decide (.eqImm payload 1 ∈ fs)
  | _ => false

theorem payloadMatchesBoolReg_sound {fs payRep payload st v}
    (h : payloadMatchesBoolReg fs payRep payload = true) (hf : FactsHold fs st)
    (hm : payRep.Matches st v) : (VarRep.boolReg payload).Matches st v := by
  cases payRep with
  | boolReg r1 =>
    have heq : r1 = payload := eq_of_beq h
    subst heq
    exact hm
  | reg r1 =>
    obtain ⟨heq, hmask⟩ := Bool.and_eq_true_iff.mp h
    have heq : r1 = payload := eq_of_beq heq
    subst r1
    have hm1 := hasMask_sound hf hmask
    have hbit : st.vregs payload = 0 ∨ st.vregs payload = 1 := by
      have hnat : (st.vregs payload &&& 1).toNat = (st.vregs payload).toNat :=
        congrArg UInt64.toNat hm1
      rw [UInt64.toNat_and] at hnat
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1] at hnat
      have hle1 : (st.vregs payload).toNat &&& 1 ≤ 1 := Nat.and_le_right
      by_cases h0 : (st.vregs payload).toNat = 0
      · exact Or.inl (UInt64.toNat_inj.mp h0)
      · exact Or.inr (UInt64.toNat_inj.mp (show (st.vregs payload).toNat = (1 : UInt64).toNat by omega))
    cases v
    all_goals simp_all [VarRep.Matches]
  | ctorTag t fs' =>
    cases t with
    | zero =>
      cases fs' with
      | nil =>
        have h0 : st.vregs payload = 0 := hf _ (of_decide_eq_true h)
        cases v with
        | ctor t' vs =>
          cases vs with
          | nil =>
            obtain ⟨rfl, _⟩ := hm
            exact ⟨rfl, Nat.zero_le 1, h0⟩
          | cons _ _ => simp [VarRep.Matches, VarRep.MatchesList] at hm
        | _ => simp [VarRep.Matches] at hm
      | cons _ _ => simp [payloadMatchesBoolReg] at h
    | succ t =>
      cases t with
      | zero =>
        cases fs' with
        | nil =>
          have h1 : st.vregs payload = 1 := hf _ (of_decide_eq_true h)
          cases v with
          | ctor t' vs =>
            cases vs with
            | nil =>
              obtain ⟨rfl, _⟩ := hm
              exact ⟨rfl, Nat.le_refl 1, h1⟩
            | cons _ _ => simp [VarRep.Matches, VarRep.MatchesList] at hm
          | _ => simp [VarRep.Matches] at hm
        | cons _ _ => simp [payloadMatchesBoolReg] at h
      | succ _ => simp [payloadMatchesBoolReg] at h
  | _ => simp [payloadMatchesBoolReg] at h

/-- Fact-aware joined-step return accepting constant-scalar, constant-equivalent, or
    `joinedStruct tagReg (.boolReg payloadReg) payloadReg` bool payloads. -/
def checkJoinedStepReturnFactsSyntax (fs : List RegFact) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.kont, n.srcCode with
  | .direct (some (j, dst)), .ret v => Id.run do
    let some t := ctx.cert.nodes[j]? | return false
    let some (.ctorTag tag [payRep, .erased]) := n.varMap.lookup? v | return false
    let some rep := t.varMap.lookup? dst | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some b := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let [.constImm tr imm] := b.stmts.toList.drop n.irLoc.stmtIdx | return false
    let .jmp target args := b.term | return false
    let [tagArg, payload] := args.toList | return false
    let some tb := findBlock? f.blocks.toList target | return false
    let [tagReg, payloadReg] := tb.params.toList | return false
    let isBoolStruct := rep == .joinedStruct tagReg (.boolReg payloadReg) payloadReg
    let payOk :=
      if isBoolStruct && tag == 0 then payloadMatchesBoolReg fs payRep payload
      else payloadMatchesReg fs payRep payload
    return payOk && decide (j ∈ n.succs ∧ (tag = 0 ∨ tag = 1) ∧
      imm = (if tag = 0 then 0 else 1) ∧ tagArg = tr ∧ tr ≠ payload ∧ tagReg ≠ payloadReg ∧
      args = #[tr, payload] ∧ tb.params = #[tagReg, payloadReg] ∧
      t.irLoc = ⟨n.irLoc.helperLabel?, target, 0⟩ ∧
      (rep = .joinedStep tagReg payloadReg ∨
        rep = .ctorTag tag [.reg payloadReg, .erased] ∨
        rep = .joinedStruct tagReg (.boolReg payloadReg) payloadReg) ∧
      (∀ p ∈ t.varMap, p.1 = dst → p.2 = rep) ∧
      ∀ sg ∈ (modeOf ctx n.irLoc.helperLabel?).toList,
        sg.out ≠ tr ∧ sg.out ≠ tagReg ∧ sg.out ≠ payloadReg)
  | _, _ => false

def checkJoinedStepReturnFacts (fs : List RegFact) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkJoinedStepReturnFactsSyntax fs ctx n && pendingNotAt ctx n.kont.site n.irLoc &&
    pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 }

def checkJoinedStepReturnFactsSyntaxWith (tbl : ABITables) (fs : List RegFact)
    (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.kont, n.srcCode with
  | .direct (some (j, dst)), .ret v => Id.run do
    let some t := ctx.cert.nodes[j]? | return false
    let some (.ctorTag tag [payRep, .erased]) := n.varMap.lookup? v | return false
    let some rep := t.varMap.lookup? dst | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some b := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let [.constImm tr imm] := b.stmts.toList.drop n.irLoc.stmtIdx | return false
    let .jmp target args := b.term | return false
    let [tagArg, payload] := args.toList | return false
    let some tb := findBlock? f.blocks.toList target | return false
    let [tagReg, payloadReg] := tb.params.toList | return false
    let isBoolStruct := rep == .joinedStruct tagReg (.boolReg payloadReg) payloadReg
    let payOk :=
      if isBoolStruct && tag == 0 then payloadMatchesBoolReg fs payRep payload
      else payloadMatchesReg fs payRep payload
    return payOk && decide (j ∈ n.succs ∧ (tag = 0 ∨ tag = 1) ∧
      imm = (if tag = 0 then 0 else 1) ∧ tagArg = tr ∧ tr ≠ payload ∧ tagReg ≠ payloadReg ∧
      args = #[tr, payload] ∧ tb.params = #[tagReg, payloadReg] ∧
      t.irLoc = ⟨n.irLoc.helperLabel?, target, 0⟩ ∧
      (rep = .joinedStep tagReg payloadReg ∨
        rep = .ctorTag tag [.reg payloadReg, .erased] ∨
        rep = .joinedStruct tagReg (.boolReg payloadReg) payloadReg) ∧
      (∀ p ∈ t.varMap, p.1 = dst → p.2 = rep) ∧
      ∀ sg ∈ (tbl.modeOf n.irLoc.helperLabel?).toList,
        sg.out ≠ tr ∧ sg.out ≠ tagReg ∧ sg.out ≠ payloadReg)
  | _, _ => false

theorem checkJoinedStepReturnFactsSyntaxWith_build (fs : List RegFact) (ctx : LowerCtx)
    (n : LowerNode) :
    checkJoinedStepReturnFactsSyntaxWith (buildABITables ctx) fs ctx n =
      checkJoinedStepReturnFactsSyntax fs ctx n := by
  unfold checkJoinedStepReturnFactsSyntaxWith checkJoinedStepReturnFactsSyntax
  simp only [ABITables.modeOf_build]

def checkJoinedStepReturnFactsWith (tbl : ABITables) (fs : List RegFact)
    (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkJoinedStepReturnFactsSyntaxWith tbl fs ctx n && pendingNotAt ctx n.kont.site n.irLoc &&
    pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 }

theorem checkJoinedStepReturnFactsWith_build (fs : List RegFact) (ctx : LowerCtx)
    (n : LowerNode) :
    checkJoinedStepReturnFactsWith (buildABITables ctx) fs ctx n =
      checkJoinedStepReturnFacts fs ctx n := by
  simp only [checkJoinedStepReturnFactsWith, checkJoinedStepReturnFacts,
    checkJoinedStepReturnFactsSyntaxWith_build]

theorem checkJoinedStepReturnFacts_step {fs ctx n ks x ms ic cs}
    (h : checkJoinedStepReturnFacts fs ctx n = true)
    (hrel : StateRelWith abiScopedK ctx n ks x ms ic cs) (hhere : FactsHold fs ic.st) :
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        ObsEq x y z) ∧
    (∀ code' env' k' mc', MonoStep ctx.source ctx.rodata ms (.running code' env' k' mc') →
      ∃ i ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[i]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRelWith abiScopedK ctx n' ks' x (.running code' env' k' mc') ic' cs') := by
  unfold checkJoinedStepReturnFacts at h
  obtain ⟨hfirst, hguardMid⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hguard⟩ := Bool.and_eq_true_iff.mp hfirst
  unfold checkJoinedStepReturnFactsSyntax at h
  split at h
  next j dst v hmode hcode =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i t ht
    split at h
    all_goals try contradiction
    rename_i tag payRep hr
    split at h
    all_goals try contradiction
    rename_i rep hdstrep
    split at h
    all_goals try contradiction
    rename_i f hf0
    split at h
    all_goals try contradiction
    rename_i b hb0
    split at h
    all_goals try contradiction
    rename_i tr imm hss
    split at h
    all_goals try contradiction
    rename_i target args hterm
    split at h
    all_goals try contradiction
    rename_i tagArg payload hargs
    split at h
    all_goals try contradiction
    rename_i tb htb
    split at h
    all_goals try contradiction
    rename_i tagReg payloadReg hps
    obtain ⟨hpay, hdec⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hj, htag, rfl, htagArg, hne, hregs, hargsEq, hparams, hloc, hrep, hdst, hsafe⟩ :=
      of_decide_eq_true hdec
    subst tagArg
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
      hmem, hen, hsp, hro, hv, hjp⟩ := hrel
    have hff : ic.func = f := Option.some.inj (hf.symm.trans hf0)
    have hbb : blk = b := by
      apply Option.some.inj
      rw [hff, hb] at hblk
      exact hblk.symm.trans hb0
    subst blk
    have hstmts' : ic.stmts = [.constImm tr (if tag = 0 then 0 else 1)] := hstmts.trans hss
    let mid := { ic with stmts := [], st := ic.st.setVReg tr (if tag = 0 then 0 else 1) }
    have hfirstStep : IRStep ctx.target ic mid := IRStep.plain hstmts' rfl rfl
    have hfind : findBlock? ic.func.blocks.toList target = some tb := by
      rw [hff]
      exact htb
    let out : IRCursor :=
      { mid with
        bid := target
        stmts := tb.stmts.toList
        st := LowerProofs.bindBlockParams tb.params #[tr, payload] mid.st }
    have hsecond : IRStep ctx.target mid out := by
      apply IRStep.jump (c := mid) (blk := b) (tb := tb) (args := #[tr, payload]) rfl hblk
        (by simp [hterm, hargsEq, evalIRTerm]) hfind
      simp [hparams]
    have hseg : IRSegs ctx.target ic out := (IRSegs.single hfirstStep).trans (IRSegs.single hsecond)
    have hguarded : GuardedFuture ctx n.kont.site ic out := by
      have hg := GuardedFuture.single_checked hguard ⟨hf, hb, b, hblk, hstmts⟩ hfirstStep
      apply hg.trans
      apply GuardedFuture.single_checked hguardMid ?_ hsecond
      refine ⟨hf, hb, b, hblk, ?_⟩
      change [] = b.stmts.toList.drop (n.irLoc.stmtIdx + 1)
      have hm : (b.stmts.toList.drop n.irLoc.stmtIdx).drop 1 = [] := by
        rw [hss]
        rfl
      simpa only [List.drop_drop] using hm.symm
    rw [hmode] at hguarded
    change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
    rw [hmode] at hk
    cases hk with
    | inline ht' hbody htjp hdepth hsave hrest =>
      cases Option.some.inj (ht.symm.trans ht')
      subst ms
      rw [hc, hcode]
      refine ⟨?_, ?_⟩
      · intro y hy
        cases hy
      · intro code' env' k' mc' hs
        cases hs with
        | retFrame hx =>
          refine ⟨j, (ctx.mem_succsOf_of_mem hj), t, ks, out, cs, ht, StackSegs.of_segs hseg cs, ?_⟩
          refine ⟨_, _, _, _, rfl, hbody.symm, ?_, hdepth, ?_, ?_, ⟨tb, hfind, ?_⟩,
            ?_, hen, ?_, ?_, ?_, ?_⟩
          · change ABIFramesScoped ctx x (modeOf ctx t.irLoc.helperLabel?) out t.irLoc.helperLabel?
              t.kont _ _ _
            rw [hloc]
            apply ABIFramesScoped.transport hrest (hguarded.pop ht)
            intro sg hsg
            obtain ⟨htr, htag', hpay'⟩ := hsafe sg (by simp [hsg])
            simp [out, mid, LowerProofs.bindBlockParams, bindParallelVals, hparams, IRState.setVReg,
              htr, htag', hpay']
          · rw [hloc]
            exact hf
          · rw [hloc]
          · rw [hloc]
            rfl
          · simpa [out, mid, LowerProofs.bindBlockParams, bindParallelVals_mem, IRState.setVReg]
              using hmem
          · simpa [out, mid, LowerProofs.bindBlockParams,
              LowerProofs.bindParallelVals_stackPtr, IRState.setVReg] using hsp
          · simpa [out, mid, LowerProofs.bindBlockParams, bindParallelVals, IRState.setVReg,
              hparams] using hro
          · intro p hp
            by_cases he : p.1 = dst
            · obtain ⟨val, hval, hm⟩ := hv _ (lookup_mem hr)
              refine ⟨val, by simpa [MonoEnv.bind, he] using hx.symm.trans hval, ?_⟩
              rw [hdst p hp he]
              rcases hrep with rfl | rfl | rfl
              · have hpayReg : payloadMatchesReg fs payRep payload = true := by
                  simpa [show (VarRep.joinedStep tagReg payloadReg ==
                    VarRep.joinedStruct tagReg (.boolReg payloadReg) payloadReg) = false by
                      rfl] using hpay
                have hmReg : (VarRep.ctorTag tag [.reg payload, .erased]).Matches ic.st val := by
                  cases val with
                  | ctor t' vs =>
                    cases vs with
                    | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
                    | cons v0 vs1 =>
                      cases vs1 with
                      | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
                      | cons v1 vs2 =>
                        cases vs2 with
                        | cons _ _ => simp [VarRep.Matches, VarRep.MatchesList] at hm
                        | nil =>
                          obtain ⟨rfl, hm0, hm1, _⟩ := hm
                          exact ⟨rfl, payloadMatchesReg_sound hpayReg hhere hm0, hm1, trivial⟩
                  | _ => simp [VarRep.Matches] at hm
                simpa only [out, mid, hparams] using
                  joinedStep_match ic.st tag tr payload tagReg payloadReg htag hne hregs hmReg
              · have hpayReg : payloadMatchesReg fs payRep payload = true := by
                  simpa [show (VarRep.ctorTag tag [.reg payloadReg, .erased] ==
                    VarRep.joinedStruct tagReg (.boolReg payloadReg) payloadReg) = false by
                      rfl] using hpay
                have hmReg : (VarRep.ctorTag tag [.reg payload, .erased]).Matches ic.st val := by
                  cases val with
                  | ctor t' vs =>
                    cases vs with
                    | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
                    | cons v0 vs1 =>
                      cases vs1 with
                      | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
                      | cons v1 vs2 =>
                        cases vs2 with
                        | cons _ _ => simp [VarRep.Matches, VarRep.MatchesList] at hm
                        | nil =>
                          obtain ⟨rfl, hm0, hm1, _⟩ := hm
                          exact ⟨rfl, payloadMatchesReg_sound hpayReg hhere hm0, hm1, trivial⟩
                  | _ => simp [VarRep.Matches] at hm
                simpa only [out, mid, hparams] using
                  joinedStep_const_match ic.st tag tr payload tagReg payloadReg hne hmReg
              · rcases htag with rfl | rfl
                · have hpayBool : payloadMatchesBoolReg fs payRep payload = true := by
                    simpa using hpay
                  cases val with
                  | ctor t' vs =>
                    cases vs with
                    | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
                    | cons v0 vs1 =>
                      cases vs1 with
                      | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
                      | cons v1 vs2 =>
                        cases vs2 with
                        | cons _ _ => simp [VarRep.Matches, VarRep.MatchesList] at hm
                        | nil =>
                          obtain ⟨rfl, hm0, hm1, _⟩ := hm
                          have hv1 : v1 = .erased := by
                            cases v1
                            all_goals simp_all [VarRep.Matches]
                          subst hv1
                          have hbm := payloadMatchesBoolReg_sound hpayBool hhere hm0
                          have htagOut : out.st.vregs tagReg = 0 := by
                            simp [out, mid, LowerProofs.bindBlockParams, bindParallelVals, hparams,
                              IRState.setVReg, hregs]
                          have hpayOut : out.st.vregs payloadReg = ic.st.vregs payload := by
                            simp [out, mid, LowerProofs.bindBlockParams, bindParallelVals, hparams,
                              IRState.setVReg, hne.symm]
                          simp only [VarRep.Matches, htagOut, ↓reduceIte]
                          refine ⟨v0, rfl, ?_⟩
                          cases v0
                          all_goals simp_all [VarRep.Matches]
                  | _ => simp [VarRep.Matches] at hm
                · have hpayReg : payloadMatchesReg fs payRep payload = true := by
                    simpa using hpay
                  cases val with
                  | ctor t' vs =>
                    cases vs with
                    | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
                    | cons v0 vs1 =>
                      cases vs1 with
                      | nil => simp [VarRep.Matches, VarRep.MatchesList] at hm
                      | cons v1 vs2 =>
                        cases vs2 with
                        | cons _ _ => simp [VarRep.Matches, VarRep.MatchesList] at hm
                        | nil =>
                          obtain ⟨rfl, hm0, hm1, _⟩ := hm
                          have hv1 : v1 = .erased := by
                            cases v1
                            all_goals simp_all [VarRep.Matches]
                          subst hv1
                          have hrm := payloadMatchesReg_sound hpayReg hhere hm0
                          have htagOut : out.st.vregs tagReg = 1 := by
                            simp [out, mid, LowerProofs.bindBlockParams, bindParallelVals, hparams,
                              IRState.setVReg, hregs]
                          have hpayOut : out.st.vregs payloadReg = ic.st.vregs payload := by
                            simp [out, mid, LowerProofs.bindBlockParams, bindParallelVals, hparams,
                              IRState.setVReg, hne.symm]
                          have htagNz : out.st.vregs tagReg ≠ 0 := by
                            rw [htagOut]
                            decide
                          cases v0 with
                          | scalar w =>
                            simp only [VarRep.Matches] at hrm
                            simp only [VarRep.Matches, htagNz, ↓reduceIte, hpayOut, hrm]
                          | _ => simp [VarRep.Matches] at hrm
                  | _ => simp [VarRep.Matches] at hm
            · obtain ⟨val, hval, hm⟩ := hsave p hp he
              exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm out (hguarded.2 _ (.head ht))⟩
          · exact htjp out (hguarded.2 _ (.head ht))
  next => contradiction

/-- A constructor return materializes its tag and joins the caller's two block parameters. -/
def checkBoolJoinedStepReturnSyntax (ctx : LowerCtx) (n : LowerNode)
    (facts : List RegFact := []) : Bool :=
  match n.kont, n.srcCode with
  | .direct (some (j, dst)), .ret v => Id.run do
    let some t := ctx.cert.nodes[j]? | return false
    let some (.ctorTag tag [payRep, .erased]) := n.varMap.lookup? v | return false
    let some rep := t.varMap.lookup? dst | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some b := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let [.constImm tr imm] := b.stmts.toList.drop n.irLoc.stmtIdx | return false
    let .jmp target args := b.term | return false
    let [tagArg, payload] := args.toList | return false
    let some tb := findBlock? f.blocks.toList target | return false
    let [tagReg, payloadReg] := tb.params.toList | return false
    return checkPayloadReturn true facts payRep payload && decide (j ∈ n.succs ∧ (tag = 0 ∨ tag = 1) ∧
      imm = (if tag = 0 then 0 else 1) ∧ tagArg = tr ∧ tr ≠ payload ∧ tagReg ≠ payloadReg ∧
      args = #[tr, payload] ∧ tb.params = #[tagReg, payloadReg] ∧
      t.irLoc = ⟨n.irLoc.helperLabel?, target, 0⟩ ∧
      rep = .ctorTag tag [.boolReg payloadReg, .erased] ∧
      (∀ p ∈ t.varMap, p.1 = dst → p.2 = rep) ∧
      ∀ sg ∈ (modeOf ctx n.irLoc.helperLabel?).toList,
        sg.out ≠ tr ∧ sg.out ≠ tagReg ∧ sg.out ≠ payloadReg)
  | _, _ => false

/-- Joined returns guard both departures against the complete pending chain. -/
def checkBoolJoinedStepReturn (ctx : LowerCtx) (n : LowerNode)
    (facts : List RegFact := []) : Bool :=
  checkBoolJoinedStepReturnSyntax ctx n facts && pendingNotAt ctx n.kont.site n.irLoc &&
    pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 }

def checkBoolJoinedStepReturnSyntaxWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode)
    (facts : List RegFact := []) : Bool :=
  match n.kont, n.srcCode with
  | .direct (some (j, dst)), .ret v => Id.run do
    let some t := ctx.cert.nodes[j]? | return false
    let some (.ctorTag tag [payRep, .erased]) := n.varMap.lookup? v | return false
    let some rep := t.varMap.lookup? dst | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some b := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let [.constImm tr imm] := b.stmts.toList.drop n.irLoc.stmtIdx | return false
    let .jmp target args := b.term | return false
    let [tagArg, payload] := args.toList | return false
    let some tb := findBlock? f.blocks.toList target | return false
    let [tagReg, payloadReg] := tb.params.toList | return false
    return checkPayloadReturn true facts payRep payload &&
      decide (j ∈ n.succs ∧ (tag = 0 ∨ tag = 1) ∧
        imm = (if tag = 0 then 0 else 1) ∧ tagArg = tr ∧ tr ≠ payload ∧ tagReg ≠ payloadReg ∧
        args = #[tr, payload] ∧ tb.params = #[tagReg, payloadReg] ∧
        t.irLoc = ⟨n.irLoc.helperLabel?, target, 0⟩ ∧
        rep = .ctorTag tag [.boolReg payloadReg, .erased] ∧
        (∀ p ∈ t.varMap, p.1 = dst → p.2 = rep) ∧
        ∀ sg ∈ (tbl.modeOf n.irLoc.helperLabel?).toList,
          sg.out ≠ tr ∧ sg.out ≠ tagReg ∧ sg.out ≠ payloadReg)
  | _, _ => false

theorem checkBoolJoinedStepReturnSyntaxWith_build (ctx : LowerCtx) (n : LowerNode)
    (facts : List RegFact := []) :
    checkBoolJoinedStepReturnSyntaxWith (buildABITables ctx) ctx n facts =
      checkBoolJoinedStepReturnSyntax ctx n facts := by
  unfold checkBoolJoinedStepReturnSyntaxWith checkBoolJoinedStepReturnSyntax
  simp only [ABITables.modeOf_build]

def checkBoolJoinedStepReturnWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode)
    (facts : List RegFact := []) : Bool :=
  checkBoolJoinedStepReturnSyntaxWith tbl ctx n facts && pendingNotAt ctx n.kont.site n.irLoc &&
    pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 }

theorem checkBoolJoinedStepReturnWith_build (ctx : LowerCtx) (n : LowerNode)
    (facts : List RegFact := []) :
    checkBoolJoinedStepReturnWith (buildABITables ctx) ctx n facts =
      checkBoolJoinedStepReturn ctx n facts := by
  simp only [checkBoolJoinedStepReturnWith, checkBoolJoinedStepReturn,
    checkBoolJoinedStepReturnSyntaxWith_build]

theorem boolJoinedReturn_simulation (ctx : LowerCtx) (n : LowerNode) (facts : List RegFact)
    (h : checkBoolJoinedStepReturn ctx n facts = true)
    (ks : List CallFrameRel) (x : Input) (ms : MonoState) (ic : IRCursor) (cs : List IRCursor)
    (hrel : StateRelWith abiK ctx n ks x ms ic cs) (_hInv : ABIInvariant ctx x ms)
    (hfacts : FactsHold facts ic.st) :
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧ ObsEq x y z) ∧
    (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
      ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRelWith abiK ctx n' ks' x (.running code env k mc) ic' cs') := by
  unfold checkBoolJoinedStepReturn at h
  obtain ⟨hfirst, hguardMid⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hguard⟩ := Bool.and_eq_true_iff.mp hfirst
  unfold checkBoolJoinedStepReturnSyntax at h
  split at h
  next j dst v hmode hcode =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i t ht
    split at h
    all_goals try contradiction
    rename_i tag payRep hr
    split at h
    all_goals try contradiction
    rename_i rep hdstrep
    split at h
    all_goals try contradiction
    rename_i f hf0
    split at h
    all_goals try contradiction
    rename_i b hb0
    split at h
    all_goals try contradiction
    rename_i tr imm hss
    split at h
    all_goals try contradiction
    rename_i target args hterm
    split at h
    all_goals try contradiction
    rename_i tagArg payload hargs
    split at h
    all_goals try contradiction
    rename_i tb htb
    split at h
    all_goals try contradiction
    rename_i tagReg payloadReg hps
    obtain ⟨hpay, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hj, _htag, rfl, _htagArg, hne, hregs, rfl, hparams, hloc, hrep, hdst, hsafe⟩ :=
      of_decide_eq_true h
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
      hmem, hen, hsp, hro, hv, hjp⟩ := hrel
    have hff : ic.func = f := Option.some.inj (hf.symm.trans hf0)
    have hbb : blk = b := by
      apply Option.some.inj
      rw [hff, hb] at hblk
      exact hblk.symm.trans hb0
    subst blk
    have hstmts' : ic.stmts = [.constImm tr (if tag = 0 then 0 else 1)] := hstmts.trans hss
    let mid := { ic with stmts := [], st := ic.st.setVReg tr (if tag = 0 then 0 else 1) }
    have hfirst : IRStep ctx.target ic mid := by
      exact IRStep.plain hstmts' rfl rfl
    have hfind : findBlock? ic.func.blocks.toList target = some tb := by
      rw [hff]
      exact htb
    let out : IRCursor :=
      { mid with
        bid := target
        stmts := tb.stmts.toList
        st := LowerProofs.bindBlockParams tb.params #[tr, payload] mid.st }
    have hsecond : IRStep ctx.target mid out := by
      apply IRStep.jump (c := mid) (blk := b) (tb := tb) (args := #[tr, payload]) rfl hblk
        (by simp [hterm, evalIRTerm]) hfind
      simp [hparams]
    have hseg : IRSegs ctx.target ic out := (IRSegs.single hfirst).trans (IRSegs.single hsecond)
    have hguarded : GuardedFuture ctx n.kont.site ic out := by
      have hg := GuardedFuture.single_checked hguard ⟨hf, hb, b, hblk, hstmts⟩ hfirst
      apply hg.trans
      apply GuardedFuture.single_checked hguardMid ?_ hsecond
      refine ⟨hf, hb, b, hblk, ?_⟩
      change [] = b.stmts.toList.drop (n.irLoc.stmtIdx + 1)
      have hm : (b.stmts.toList.drop n.irLoc.stmtIdx).drop 1 = [] := by
        rw [hss]
        rfl
      simpa only [List.drop_drop] using hm.symm
    rw [hmode] at hguarded
    change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
    rw [hmode] at hk
    cases hk with
    | inline ht' hbody htjp hdepth hsave hrest =>
      cases Option.some.inj (ht.symm.trans ht')
      subst ms
      rw [hc, hcode]
      refine ⟨?_, ?_⟩
      · intro y hy
        cases hy
      · intro code' env' k' mc' hs
        cases hs with
        | retFrame hx =>
          refine ⟨j, (ctx.mem_succsOf_of_mem hj), t, ks, out, cs, ht, StackSegs.of_segs hseg cs, ?_⟩
          refine ⟨_, _, _, _, rfl, hbody.symm, ?_, hdepth, ?_, ?_, ⟨tb, hfind, ?_⟩,
            ?_, hen, ?_, ?_, ?_, ?_⟩
          · change ABIFramesScoped ctx x (modeOf ctx t.irLoc.helperLabel?) out t.irLoc.helperLabel? t.kont _ _ _
            rw [hloc]
            apply ABIFramesScoped.transport hrest (hguarded.pop ht)
            intro sg hsg
            obtain ⟨htr, htag, hpay⟩ := hsafe sg (by simp [hsg])
            simp [out, mid, LowerProofs.bindBlockParams, bindParallelVals, hparams, IRState.setVReg,
              htr, htag, hpay]
          · rw [hloc]
            exact hf
          · rw [hloc]
          · rw [hloc]
            rfl
          · simpa [out, mid, LowerProofs.bindBlockParams, bindParallelVals_mem, IRState.setVReg] using hmem
          · simpa [out, mid, LowerProofs.bindBlockParams,
              LowerProofs.bindParallelVals_stackPtr, IRState.setVReg] using hsp
          · simpa [out, mid, LowerProofs.bindBlockParams, bindParallelVals, IRState.setVReg, hparams] using hro
          · intro p hp
            by_cases he : p.1 = dst
            · obtain ⟨val, hval, hm⟩ := hv _ (lookup_mem hr)
              refine ⟨val, by simpa [MonoEnv.bind, he] using hx.symm.trans hval, ?_⟩
              rw [hdst p hp he]
              rw [hrep]
              simpa only [out, mid, hparams] using
                LowerFoldedBoolArm.joined_bool_ctor_transport hne hregs hpay hfacts hm
            · obtain ⟨val, hval, hm⟩ := hsave p hp he
              exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm out (hguarded.2 _ (.head ht))⟩
          · exact htjp out (hguarded.2 _ (.head ht))
  next => contradiction


theorem checkBoolJoinedStepReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkBoolJoinedStepReturn ctx n = true) : NodeSimulationABI ctx n := by
  intro ks x ms ic cs hr hp
  exact boolJoinedReturn_simulation ctx n [] h ks x ms ic cs hr hp (by simp [FactsHold])

theorem checkBoolJoinedStepReturnFacts_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkBoolJoinedStepReturn ctx n (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) = true) :
    NodeSimulationWith (withFacts abiK) (ABIInvariant ctx) ctx n := by
  intro ks x ms ic cs hr hp
  obtain ⟨hr, hfacts⟩ := withFacts_rel.mp hr
  have hhere : FactsHold (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ic.st := by
    obtain ⟨_, _, _, _, _, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _⟩ := hr
    exact cursor_atLoc (hfacts ic List.mem_cons_self) hf hb hblk hstmts
  obtain ⟨ht, hn⟩ := boolJoinedReturn_simulation ctx n _ h ks x ms ic cs hr hp hhere
  refine ⟨ht, ?_⟩
  intro code env k mc hs
  obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hn code env k mc hs
  exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
    withFacts_rel.mpr ⟨hr', StackSegs_preserves_facts (compute_checked ctx.target) hseg hfacts⟩⟩


def checkBase (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkScalarizedOkReturn ctx n ||
    (checkJoinedStepReturn ctx n || LowerPairJoinReturn.checkPairJoinReturn ctx n ||
      LowerStructJoinReturn.checkStructJoinReturn ctx n || checkDirect ctx n) ||
    (n.anyNode && (checkScalarReturnLift ctx {n with rule := .helperRet} ||
      checkFallibleReturnLift ctx {n with rule := .fallibleRet})) ||
    (checkBaseABI ctx n &&
      (LowerReturn.checkReturn ctx {n with rule := .ret} ||
        (n.anyNode && (checkHelperReturnABI ctx {n with rule := .helperRet} ||
          checkFallibleReturn ctx {n with rule := .fallibleRet}))))

theorem checkBase_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true) (h : checkBase ctx n = true) :
    NodeSimulation ctx n := by
  obtain h0 | hb := Bool.or_eq_true_iff.mp h
  · obtain hnew | hsl := Bool.or_eq_true_iff.mp h0
    · obtain hok | hd := Bool.or_eq_true_iff.mp hnew
      · exact checkScalarizedOkReturn_sound ctx n hok
      · obtain hjp | hd := Bool.or_eq_true_iff.mp hd
        · obtain hjp0 | hsj := Bool.or_eq_true_iff.mp hjp
          · obtain hj | hp := Bool.or_eq_true_iff.mp hjp0
            · exact checkJoinedStepReturn_sound ctx n hj
            · exact LowerPairJoinReturn.checkPairJoinReturn_sound ctx n hp
          · exact LowerStructJoinReturn.checkStructJoinReturn_sound ctx n hsj
        · exact checkDirect_sound ctx n hd
    · obtain ⟨hany, hsl⟩ := Bool.and_eq_true_iff.mp hsl
      obtain hsl | hfl := Bool.or_eq_true_iff.mp hsl
      · exact NodeSimulationWith.of_rule (checkScalarReturnLift_sound ctx {n with rule := .helperRet} hkind hsl)
          (fun _ => hany) fun _ _ _ _ _ h => h
      · exact NodeSimulationWith.of_rule (checkFallibleReturnLift_sound ctx {n with rule := .fallibleRet} hfl)
          (fun _ => hany) fun _ _ _ _ _ h => h
  · obtain ⟨hg, hb⟩ := Bool.and_eq_true_iff.mp hb
    apply base_simulation hg
    rcases Bool.or_eq_true_iff.mp hb with ha | hb
    · exact NodeSimulationWith.of_rule (checkReturnABI_sound ctx {n with rule := .ret} ha) (ha := fun h => by
        rw [LowerNode.anyNode_of_rule_false (n := { n with rule := .ret }) (by rfl)] at h
        contradiction) (hrel := fun _ _ _ _ _ h => h)
    · obtain ⟨hany, hb⟩ := Bool.and_eq_true_iff.mp hb
      obtain hb | hf := Bool.or_eq_true_iff.mp hb
      · exact NodeSimulationWith.of_rule (checkHelperReturnABI_sound ctx {n with rule := .helperRet} hkind hb)
          (fun _ => hany) fun _ _ _ _ _ h => h
      · exact NodeSimulationWith.of_rule
          (scratch_simulation (checkFallibleReturn_sound ctx {n with rule := .fallibleRet} hf))
          (fun _ => hany) fun _ _ _ _ _ h => h

def checkInlineRet (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .inline && match n.kont with
  | .direct _ => checkJoinedStepReturn ctx n || checkDirect ctx n
  | .loop i ds => checkUnwind ctx n ds && checkBase ctx {n with kont := .direct i}

def checkBaseWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkScalarizedOkReturnWith tbl ctx n ||
    (checkJoinedStepReturnWith tbl ctx n || LowerPairJoinReturn.checkPairJoinReturn ctx n ||
      LowerStructJoinReturn.checkStructJoinReturn ctx n || checkDirect ctx n) ||
    (n.anyNode && (checkScalarReturnLiftWith tbl ctx {n with rule := .helperRet} ||
      checkFallibleReturnLiftWith tbl ctx {n with rule := .fallibleRet})) ||
    (checkBaseABIWith tbl ctx n &&
      (LowerReturn.checkReturn ctx {n with rule := .ret} ||
        (n.anyNode && (checkHelperReturnABIWith tbl ctx {n with rule := .helperRet} ||
          checkFallibleReturnWith tbl.modes ctx {n with rule := .fallibleRet}))))

theorem checkBaseWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkBaseWith (buildABITables ctx) ctx n = checkBase ctx n := by
  unfold checkBaseWith checkBase
  have hmodes : (buildABITables ctx).modes = buildModeTable ctx := rfl
  simp only [hmodes, checkScalarizedOkReturnWith_build, checkJoinedStepReturnWith_build,
    checkScalarReturnLiftWith_build, checkFallibleReturnLiftWith_build,
    checkBaseABIWith_build, checkHelperReturnABIWith_build,
    checkFallibleReturnWith_buildModeTable]

def checkInlineRetWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .inline && match n.kont with
  | .direct _ => checkJoinedStepReturnWith tbl ctx n || checkDirect ctx n
  | .loop i ds => checkUnwind ctx n ds && checkBaseWith tbl ctx {n with kont := .direct i}

theorem checkInlineRetWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkInlineRetWith (buildABITables ctx) ctx n = checkInlineRet ctx n := by
  unfold checkInlineRetWith checkInlineRet
  simp only [checkJoinedStepReturnWith_build, checkBaseWith_build]

theorem checkInlineRet_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true) (h : checkInlineRet ctx n = true) :
    NodeSimulation ctx n := by
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  split at h
  · obtain h | h := Bool.or_eq_true_iff.mp h
    · exact checkJoinedStepReturn_sound _ _ h
    · exact checkDirect_sound _ _ h
  next i ds he =>
    obtain ⟨hu, hb⟩ := Bool.and_eq_true_iff.mp h
    exact unwind_sound he hu (checkBase_sound _ _ hkind hb)

/-- Recursive back edges keep the suspended inline site and hardware stack. -/
theorem checkInlineLoopBackEdge_sound : RuleSound checkTailCall := checkTailCall_sound

/-- Loop exits retain the ABI function-kind gate. -/
theorem checkInlineLoopExit_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true) (h : checkInlineRet ctx n = true) :
    NodeSimulation ctx n := checkInlineRet_sound ctx n hkind h

/-- ABI transport retains saved captures along the entire recursive execution. -/
theorem inlineLoop_preserves_suspended_caller {ctx x m a b label km k ks cs}
    (h : ABIFrames ctx x m a label km k ks cs) (hr : InlineFuture ctx.target a b)
    (hs : LowerHelperABI.stable m a.st b.st) : ABIFrames ctx x m b label km k ks cs :=
  h.transport hr hs

end InlineLift

namespace ScopedInlineLift
open LeanSVM.Compiler.LowerInline
abbrev NodeSimulation (ctx : LowerCtx) (n : LowerNode) :=
  NodeSimulationWith abiScopedK (ABIInvariant ctx) ctx n
abbrev RuleSound (check : LowerCtx → LowerNode → Bool) :=
  ∀ ctx n, check ctx n = true → NodeSimulation ctx n

/-- Scoped body entry uses the capture check factored from the legacy ABI entry. -/
def checkInlineBody (ctx : LowerCtx) (n : LowerNode) : Bool :=
  InlineLift.checkInlineBodyWith savedTo ctx n

theorem checkInlineBody_sound : RuleSound checkInlineBody := by
  intro ctx n h
  unfold checkInlineBody InlineLift.checkInlineBodyWith at h
  split at h
  next dst fn args cont j hcode hsucc =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i decl hdecl
    split at h
    all_goals try contradiction
    rename_i s hs
    split at h
    all_goals try contradiction
    rename_i jr retDst hmode
    split at h
    all_goals try contradiction
    rename_i t ht
    obtain ⟨hbody, rfl, hloc, hsjp, hdep, hn, huns, hcont, htjp,
      hflow, hsave, hu, hp, hparent⟩ := of_decide_eq_true h
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hl,
      hmem, hen, hsp, hro, hv, hjp⟩ := hrel
    obtain ⟨xs, e', ha, hbind, hmatch⟩ := params_match hv hn hu hp huns
    have hcall := evalApp_call (ro := ctx.rodata) (mc := mc) hdecl ha hbind
    subst ms
    rw [hc, hcode]
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep
    · intro code' env' k' mc' hstep
      cases hstep with
      | letVal he => cases hcall.symm.trans he
      | letCall he =>
        cases hcall.symm.trans he
        refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, ic, cs, hs, .refl _, ?_⟩
        refine ⟨_, _, _, _, rfl, hbody.symm, ?_, ?_, hloc ▸ hf,
          hloc ▸ hb, hloc ▸ hl, hmem, hen, hsp, hro, hmatch, ?_⟩
        · change ABIFramesScoped ctx x _ _ s.irLoc.helperLabel? s.kont _ _ _
          rw [hmode]
          have htjp' : JpSavedTo ctx t.irLoc ic t.jpMap env.jps := by
            rcases htjp with hnil | hsaved
            · rw [hnil]
              exact JpSavedTo.nil ctx t.irLoc ic env.jps
            · obtain ⟨blk0, hblk0, hstmts0⟩ := hl
              exact jpMapSavedTo_sound hsaved hf hb hblk0 hstmts0 hjp
          refine .inline ht hcont htjp' (hflow.depth hd) ?_ ?_
          · intro p hp hpd
            obtain ⟨hp', hstable⟩ := hsave p hp hpd
            obtain ⟨v, hv, hm⟩ := hv p hp'
            exact ⟨v, hv, LowerInline.savedTo_sound hstable hm hf hb hl⟩
          · simpa only [abiScopedK, hloc, hparent, hflow.1] using hk
        · intro d hs
          exact hd d (hdep.symm.trans hs)
        · rw [hsjp]
          exact JpEnvRel.nil _ _ _
  next => contradiction

/-- Loop entry must guard the new frame as well as all of its parents. -/
def checkEntryPending (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.succs with
  | [j] => match ctx.cert.nodes[j]? with
    | some s => pendingNotAt ctx s.kont.site n.irLoc
    | none => false
  | _ => false

def checkInlineLoopEntry (ctx : LowerCtx) (n : LowerNode) : Bool :=
  InlineLift.checkInlineLoopEntryWith savedTo ctx n && checkEntryPending ctx n

theorem checkInlineLoopEntry_sound : RuleSound checkInlineLoopEntry := by
  intro ctx n h
  obtain ⟨h, hguard⟩ := Bool.and_eq_true_iff.mp h
  unfold InlineLift.checkInlineLoopEntryWith at h
  obtain ⟨hprefix, h⟩ := Bool.and_eq_true_iff.mp h
  have hsafe := (Bool.and_eq_true_iff.mp hprefix).1
  split at h
  next dst fn args cont j hcode hsucc =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i decl hdecl
    split at h
    all_goals try contradiction
    rename_i s hnodeS
    split at h
    all_goals try contradiction
    rename_i jr retDst ds hmode
    split at h
    all_goals try contradiction
    rename_i t ht
    split at h
    all_goals try contradiction
    rename_i f hfunc
    split at h
    all_goals try contradiction
    rename_i blk hblk
    split at h
    all_goals try contradiction
    rename_i hdrBlk hblk2
    split at h
    all_goals try contradiction
    rename_i tgt irArgs hterm
    obtain ⟨rfl, hcont, htjp, hflow, hsave, hsrc, hjpS, hdepthS, hnodupP, huns,
      hslabel, hstmtidx, hs0, htgt, hsize, hnodupHdr, huniqS, htailparams⟩ := of_decide_eq_true h
    have hguard : pendingNotAt ctx (some (jr, retDst)) n.irLoc = true := by
      simpa only [checkEntryPending, hsucc, hnodeS, hmode, KontMode.site] using hguard
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
      ⟨blk0, hblk0, hstmts⟩, hmem2, henv, hsp, hro, hv, hjp2⟩ := hrel
    change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
    subst ms
    rw [hc, hcode]
    have hfjk : ic.func = f := Option.some.inj (hf.symm.trans hfunc)
    have hblkf : findBlock? f.blocks.toList n.irLoc.blockId = some blk0 := by
      rw [← hfjk, ← hb]
      exact hblk0
    cases Option.some.inj (hblk.symm.trans hblkf)
    have hstmts0 : ic.stmts = [] := by
      rw [hstmts, hstmtidx]
      simp
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep
    · intro code' env' k' mc' hstep
      obtain ⟨xs, e', hatoms, hbind, hmatch⟩ := checkLoopParams_sound hv htailparams hnodupHdr
      have hcall := evalApp_call (ro := ctx.rodata) (mc := mc) hdecl hatoms hbind
      have hLenEq : hdrBlk.params.size = irArgs.size := hsize.symm
      have htarget : findBlock? ic.func.blocks.toList tgt = some hdrBlk := by
        rw [htgt, hfjk]
        exact hblk2
      cases hstep with
      | letVal heval => cases hcall.symm.trans heval
      | letCall heval =>
        cases hcall.symm.trans heval
        have hjump := IRStep.jump (p := ctx.target) (c := ic) (blk := blk) (tb := hdrBlk)
          (tgt := tgt) (args := irArgs) hstmts0 hblk0
          (by simp [hterm, evalIRTerm]) htarget (by simp [hsize])
        refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, _, cs, hnodeS,
          StackSegs.of_segs (IRSegs.single hjump) cs, ?_⟩
        refine ⟨_, _, _, _, rfl, hsrc.symm, ?_, ?_, ?_, ?_, ⟨hdrBlk, htarget, ?_⟩,
          ?_, henv, ?_, ?_, ?_, ?_⟩
        · change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont _ _ _
          rw [hmode, hslabel]
          apply ABIFramesWith.lift
          have hentry : ABIFramesScoped ctx x (modeOf ctx n.irLoc.helperLabel?) ic
              n.irLoc.helperLabel? (.direct (some (jr, retDst))) (.call retDst cont env :: k) ks cs := by
            have htjp' : JpSavedTo ctx t.irLoc ic t.jpMap env.jps := by
              rcases htjp with hnil | hsaved
              · rw [hnil]
                exact JpSavedTo.nil ctx t.irLoc ic env.jps
              · exact jpMapSavedTo_sound hsaved hf hb hblk0 hstmts hjp2
            refine .inline ht hcont htjp' (hflow.depth hd) ?_ ?_
            · intro p hp hpd
              obtain ⟨hp', hsave⟩ := hsave p hp hpd
              obtain ⟨v, he, hm⟩ := hv p hp'
              exact ⟨v, he, savedTo_sound hsave hm hf hb ⟨blk, hblk0, hstmts⟩⟩
            · rw [hflow.1]
              exact hk
          apply ABIFramesScoped.transport hentry
            (.single_checked (by simpa only [hmode, KontMode.site] using hguard) ⟨hf, hb, blk, hblk0, hstmts⟩ hjump)
          intro sg hsg
          have hs := hsafe
          simp only [OrdinaryLift.checkJumpSafe, hsg, hf] at hs
          have hn := of_decide_eq_true
            (List.all_eq_true.mp hs hdrBlk (List.mem_of_find?_eq_some htarget))
          apply Eq.symm
          apply bindParallelVals_vregs_not_mem
          intro r v hr he
          exact hn (he ▸ (List.of_mem_zip hr).1)
        · intro d hs
          exact hd d (hdepthS.symm.trans hs)
        · show s.irLoc.func? ctx.target = some ic.func
          unfold IRLoc.func?
          rw [hslabel]
          exact hf
        · exact htgt
        · rw [hs0, List.drop_zero]
        · have he := (ProgramRefinement.bindBlockParams_lookup ic.st hdrBlk.params irArgs
            hLenEq hnodupHdr).2.2.1
          change ProgramRefinement.MemAgreeOutside _ _
            (LowerProofs.bindBlockParams hdrBlk.params irArgs ic.st).mem
          rw [he]
          exact hmem2
        · have he := (ProgramRefinement.bindBlockParams_lookup ic.st hdrBlk.params irArgs
            hLenEq hnodupHdr).2.2.2.1
          change (LowerProofs.bindBlockParams hdrBlk.params irArgs ic.st).stackPtr = _
          rw [he]
          exact hsp
        · change (LowerProofs.bindBlockParams hdrBlk.params irArgs ic.st).rodataBytes = _
          simpa [LowerProofs.bindBlockParams] using hro
        · exact hmatch
        · rw [hjpS]
          exact JpEnvRel.nil _ _ _
  next => contradiction


theorem checkDirect_sound : RuleSound checkDirect := by
  intro ctx n h
  unfold checkDirect at h
  split at h
  next j dst v hmode hcode =>
    split at h
    next t r ht hr =>
      obtain ⟨hj, hloc, _, hdst⟩ := of_decide_eq_true h
      intro ks x ms ic cs hrel _
      obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hl,
        hmem, hen, hsp, hro, hv, hjp⟩ := hrel
      change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
      rw [hmode] at hk
      cases hk with
      | inline ht' hbody htjp hdepth hsave hrest =>
        cases Option.some.inj (ht.symm.trans ht')
        subst ms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          cases hstep with
          | retFrame hx =>
            refine ⟨j, (ctx.mem_succsOf_of_mem hj), t, ks, ic, cs, ht, .refl _, ?_⟩
            refine ⟨_, _, _, _, rfl, hbody.symm, (by simpa only [abiScopedK, hloc] using hrest), hdepth,
              hloc ▸ hf, hloc ▸ hb, hloc ▸ hl, hmem, hen, hsp, hro, ?_, ?_⟩
            · intro p hp
              by_cases he : p.1 = dst
              · obtain ⟨val, hval, hm⟩ := hv _ (lookup_mem hr)
                cases hval.symm.trans hx
                exact ⟨_, by simp [MonoEnv.bind, he], (hdst p hp he) ▸ hm⟩
              · obtain ⟨val, hval, hm⟩ := hsave p hp he
                exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm ic (.refl _)⟩
            · exact htjp ic (.refl _)
    next => contradiction
  next => contradiction

abbrev checkJoinedStepReturn := InlineLift.checkJoinedStepReturn
abbrev checkJoinedStepReturn_sound := InlineLift.checkJoinedStepReturn_sound

end ScopedInlineLift


end LeanSVM.Compiler.LowerABIEndToEnd
