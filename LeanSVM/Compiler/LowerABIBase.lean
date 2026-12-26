import LeanSVM.Compiler.LowerABIFrames
import LeanSVM.Compiler.LowerStructJoinReturn

/-!
ABI whole-program composition with explicit reachable scratch ownership.
The ABI path currently supports value actions, layouts, scalar operations, observable memory,
scalar helper calls and returns, packed calls, fallible calls, tagged returns, entry returns,
control flow, zero folds, arithmetic diamonds, immutable rodata, memset, and log64.
Inline source frames retain the surrounding hardware ABI stack and its hidden output pointer.
Programs accepted by the legacy validator retain that complete validation path.
This module is a verified partial implementation of roadmap Steps 58–65.
-/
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


theorem scratch_simulation {ctx n} (h : ABISim ctx n) : CoreSimulationABI ctx n :=
  fun ks x ms ic cs hr hp => h ks x ms ic cs hr hp.1

theorem action_guarded {ctx : LowerCtx} {n s : LowerNode} {act : Action}
    (hguard : s.irLoc = n.irLoc ∨ pendingNotAt ctx n.kont.site n.irLoc = true)
    (ha : action? ctx n s = some act) (ic : IRCursor) (blk : Block)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hs : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) :
    s.irLoc.func? ctx.target = some ic.func ∧ ic.bid = s.irLoc.blockId ∧
    GuardedFuture ctx n.kont.site ic
      { ic with stmts := blk.stmts.toList.drop s.irLoc.stmtIdx, st := act.apply ic.st } := by
  unfold action? at ha
  by_cases he : s.irLoc = n.irLoc
  · simp [he] at ha
    subst act
    exact ⟨he ▸ hf, he ▸ hb, by simpa [he, Action.apply, ← hs] using GuardedFuture.refl ic⟩
  · have hguard := hguard.resolve_left he
    have hg : s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 } := by
      by_cases hn : s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 }
      · exact hn
      · simp [he, hn] at ha
    rw [ite_eq_right he, ite_eq_right (not_not_intro hg)] at ha
    simp only [hf] at ha
    dsimp only [Bind.bind, Option.bind] at ha
    rw [← hb, hblk] at ha
    dsimp only [Bind.bind, Option.bind] at ha
    cases hd : blk.stmts.toList.drop n.irLoc.stmtIdx with
    | nil => simp [hd] at ha
    | cons stmt rest =>
      cases stmt
      all_goals simp only [hd] at ha
      all_goals try contradiction
      all_goals injection ha with heq
      all_goals subst act
      all_goals refine ⟨?_, ?_, ?_⟩
      all_goals try simpa [hg, IRLoc.func?] using hf
      all_goals try simpa [hg] using hb
      all_goals
        have hrest : blk.stmts.toList.drop s.irLoc.stmtIdx = rest := by
          simp [hg, List.drop_add_one_eq_tail_drop, hd]
        rw [hrest]
        exact GuardedFuture.single_checked hguard ⟨hf, hb, blk, hblk, hs⟩
          (IRStep.plain (hs.trans hd) rfl rfl)


/-- A value action must preserve the hidden output pointer and the helper identity. -/
def checkActionABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.succs.all (fun j => match ctx.cert.nodes[j]? with
      | none => false
      | some s => decide (s.irLoc.helperLabel? = n.irLoc.helperLabel?) &&
        (match action? ctx n s, modeOf ctx n.irLoc.helperLabel? with
        | some act, some sg => decide (act.write ≠ some sg.out)
        | some _, none => true
        | none, _ => false) &&
        (decide (s.irLoc = n.irLoc) || pendingNotAt ctx n.kont.site n.irLoc))

theorem action_guard_check {ctx n s} (h : checkActionABI ctx n = true)
    (j : Nat) (hj : j ∈ n.succs) (hn : ctx.cert.nodes[j]? = some s) :
    s.irLoc = n.irLoc ∨ pendingNotAt ctx n.kont.site n.irLoc = true := by
  have hg := List.all_eq_true.mp h j hj
  rw [hn] at hg
  obtain ha | hg := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).2
  · exact Or.inl (of_decide_eq_true ha)
  · exact Or.inr hg

def checkValueABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  LowerValue.checkValue ctx n && checkActionABI ctx n

/-- Value-action check using precomputed `ABITables`. -/
def checkActionABIWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.succs.all (fun j => match ctx.cert.nodes[j]? with
      | none => false
      | some s => decide (s.irLoc.helperLabel? = n.irLoc.helperLabel?) &&
        (match action? ctx n s, tbl.modeOf n.irLoc.helperLabel? with
        | some act, some sg => decide (act.write ≠ some sg.out)
        | some _, none => true
        | none, _ => false) &&
        (decide (s.irLoc = n.irLoc) || pendingNotAt ctx n.kont.site n.irLoc))

theorem checkActionABIWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkActionABIWith (buildABITables ctx) ctx n = checkActionABI ctx n := by
  unfold checkActionABIWith checkActionABI
  simp only [ABITables.modeOf_build]

def checkValueABIWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  LowerValue.checkValue ctx n && checkActionABIWith tbl ctx n

theorem checkValueABIWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkValueABIWith (buildABITables ctx) ctx n = checkValueABI ctx n := by
  simp only [checkValueABIWith, checkValueABI, checkActionABIWith_build]

private theorem value_frames {ctx n s x ic k ks cs act rest}
    (h : checkActionABI ctx n = true) (j : Nat) (hj : j ∈ n.succs)
    (hn : ctx.cert.nodes[j]? = some s) (ha : action? ctx n s = some act)
    (hflow : Flow n s) (hk : abiK ctx n x ic k ks cs)
    (hfuture : GuardedFuture ctx n.kont.site ic { ic with stmts := rest, st := act.apply ic.st }) :
    ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?)
      { ic with stmts := rest, st := act.apply ic.st } s.irLoc.helperLabel? s.kont k ks cs := by
  have hg := List.all_eq_true.mp h j hj
  rw [hn] at hg
  obtain ⟨hl, hw⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).1
  rw [of_decide_eq_true hl, hflow.1]
  apply ABIFramesScoped.transport hk hfuture
  intro sg hm
  rw [ha, hm] at hw
  have hw' := of_decide_eq_true hw
  cases act with
  | zero => rfl
  | imm r v =>
    have hr : sg.out ≠ r := fun he => hw' (by simp [Action.write, he])
    simp [Action.apply, IRState.setVReg, hr]
  | mov r t =>
    have hr : sg.out ≠ r := fun he => hw' (by simp [Action.write, he])
    simp [Action.apply, IRState.setVReg, hr]

theorem checkValueABI_sound (ctx : LowerCtx) (n : LowerNode)
    (hABI : checkValueABI ctx n = true) : NodeSimulationABI ctx n := by
  have h := (Bool.and_eq_true_iff.mp hABI).1
  simp only [checkValue, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst atom body j hcode hsucc =>
    split at h
    next => contradiction
    next s hn =>
      split at h
      next => contradiction
      next act ha =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨_, hbody⟩, hdepth⟩, hjps⟩, hwrite⟩, hvars⟩ := h
        intro ks x ms ic cs hrel _
        obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
          hm, hh, hsp, hro, hv, hj⟩ := hrel
        subst ms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          cases hstep with
          | letVal heval =>
            rename_i val
            have hatom : evalAtom env atom = some val := by
              cases he : evalAtom env atom with
              | none => simp [evalRhs, he] at heval
              | some v =>
                simp only [evalRhs, he, RhsOut.val.injEq] at heval
                obtain ⟨rfl, rfl⟩ := heval
                rfl
            have hmc : mc' = mc := by
              simpa [evalRhs, hatom] using heval.symm
            subst mc'
            obtain ⟨hf', hb', hseg⟩ := action_run ha ic blk hf hb hblk hstmts
            refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
            refine ⟨body, env.bind dst val, k, mc, rfl, hbody.symm,
              (value_frames (Bool.and_eq_true_iff.mp hABI).2 j (by simp [hsucc]) hn ha hdepth hk
                (action_guarded (action_guard_check (Bool.and_eq_true_iff.mp hABI).2 j (by simp [hsucc]) hn)
                  ha ic blk hf hb hblk hstmts).2.2),
              hdepth.depth hd, hf', hb',
              ⟨blk, hblk, rfl⟩, ?_, hh, ?_, ?_, ?_, ?_⟩
            · cases act
              all_goals exact hm
            · cases act
              all_goals exact hsp
            · cases act
              all_goals exact hro
            · intro p hp
              have hpv := hvars p hp
              by_cases he : p.1 = dst
              · simp only [he, ↓reduceIte] at hpv
                refine ⟨val, by simp [MonoEnv.bind, he], ?_⟩
                cases hw : act.write with
                | none =>
                  rw [hw] at hpv
                  obtain ⟨v, hev, hmatch⟩ := value_sound hv (of_decide_eq_true hpv)
                  have heq := Option.some.inj (hev.symm.trans hatom)
                  subst v
                  cases act
                  all_goals simp_all [Action.write, Action.apply]
                | some r =>
                  rw [hw] at hpv
                  have hpreg : p.2 = .reg r := of_decide_eq_true hpv
                  rw [hpreg]
                  rw [hw] at hwrite
                  obtain ⟨hinput, _⟩ := Bool.and_eq_true_iff.mp hwrite
                  obtain ⟨v, hev, hmatch⟩ := value_sound hv (of_decide_eq_true hinput)
                  have heq := Option.some.inj (hev.symm.trans hatom)
                  subst v
                  exact action_matches act ic.st r val hw hmatch
              · simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpv
                obtain ⟨v, hev, hmatch⟩ := hv p hpv.1
                refine ⟨v, by simpa [MonoEnv.bind, he] using hev, ?_⟩
                apply action_preserves act ic.st p.2 v ?_ hmatch
                cases hw : act.write
                · trivial
                · simpa [hw] using hpv.2
            · have hj' := jp_subset hjps hj
              cases act with
              | zero => exact hj'
              | imm r v =>
                simp only [Action.write, Bool.and_eq_true, decide_eq_true_eq] at hwrite
                exact jp_write hwrite.2 hj' v
              | mov r t =>
                simp only [Action.write, Bool.and_eq_true, decide_eq_true_eq] at hwrite
                exact jp_write hwrite.2 hj' (ic.st.vregs t)
          | letCall heval =>
            cases he : evalAtom env atom
            all_goals simp [evalRhs, he] at heval
  next => contradiction

theorem scalarReturn_run {ctx : LowerCtx} {n : LowerNode} {v : MonoVar} {r : VReg} {a : Action}
    (h : returnSite? ctx n v = some (r, a)) (ic : IRCursor) (blk : Block)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hst : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx)
    {env : MonoEnv} (hv : ∀ p ∈ n.varMap, ∃ val, env.vars p.1 = some val ∧ p.2.Matches ic.st val) :
    ∃ ce rv, env.vars v = some (.scalar rv) ∧ IRSegs ctx.target ic ce ∧
      ce.Ret rv ic.st.mem ic.env := by
  simp only [returnSite?, hf, Bind.bind, Option.bind, ← hb, hblk] at h
  split at h
  next rt hterm =>
    split at h
    next hnil =>
      split at h
      next hmem =>
        cases h
        obtain ⟨val, hval, hm⟩ := hv (v, .reg r) hmem
        cases val
        all_goals try contradiction
        next w =>
          exact ⟨ic, w, hval, .refl _, hst.trans hnil, blk, hblk, by
              simpa only [hterm, evalIRTerm, IRTermResult.ret.injEq, VarRep.Matches] using hm,
            rfl, rfl⟩
      next => contradiction
    next d c htail =>
      split at h
      next hc =>
        cases h
        obtain ⟨val, hval, hm⟩ := hv (v, .constScalar c) hc.2
        cases val
        all_goals try contradiction
        next w =>
          have hw : c = w := hm
          subst w
          refine ⟨{ ic with stmts := [], st := ic.st.setVReg d c }, c, hval,
            IRSegs.single (.plain (hst.trans htail) rfl rfl), rfl, blk, hblk, ?_, rfl, rfl⟩
          simp [hterm, evalIRTerm, hc.1, IRState.setVReg]
      next => contradiction
    next => contradiction
  next => contradiction

/-- At hardware depth zero the ABI stack is empty, so entry returns reuse the legacy proof. -/
theorem checkReturnABI_sound (ctx : LowerCtx) (n : LowerNode)
    (h : LowerReturn.checkReturn ctx n = true) : CoreSimulationABI ctx n := by
  intro ks x ms ic cs hr _
  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hblk,
    hm, hh, hsp, hro, hv, hj⟩ := hr
  have hdepth : n.callDepth? = some 0 := by
    have ht := h
    simp only [LowerReturn.checkReturn, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.1.2
  have hzero : ks = [] := List.length_eq_zero_iff.mp (hd 0 hdepth)
  subst ks
  have hknil : k = [] := List.length_eq_zero_iff.mp (Frames.length hk)
  subst k
  have hcs := (LowerHelperABI.abi_empty hk).2
  subst cs
  have hkont : n.kont = .direct none := by
    have ht := h
    simp only [LowerReturn.checkReturn, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.1.1.2
  have hp : StateRel ctx n [] x ms ic [] :=
    ⟨code, env, [], mc, hms, hc, hkont ▸ KontRel.nil, hd, hf, hb, hblk,
      hm, hh, hsp, hro, hv, hj⟩
  have hs := LowerReturn.checkReturn_sound ctx n h [] x ms ic [] hp
  refine ⟨hs.1, ?_⟩
  intro code' env' k' mc' hstep
  rw [hms, hc] at hstep
  have hcRet : ∃ v, n.srcCode = .ret v := by
    cases he : n.srcCode with
    | ret v => exact ⟨v, rfl⟩
    | _ => simp [LowerReturn.checkReturn, he] at h
  obtain ⟨v, he⟩ := hcRet
  rw [he] at hstep
  cases hstep



namespace BoolCtorLift

open LowerBoolMaterialize

theorem checkBoolCtorMaterialize_sound (ctx : LowerCtx) (n : LowerNode)
    (hABI : checkBoolCtorMaterialize ctx n = true ∧ checkActionABI ctx n = true) :
    NodeSimulationABI ctx n := by
  have h := hABI.1
  simp only [checkBoolCtorMaterialize, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst tag body j hcode hsucc =>
    obtain ⟨htag, h⟩ := Bool.and_eq_true_iff.mp h
    have htag := of_decide_eq_true htag
    split at h
    next s hn =>
      split at h
      next r w ha =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨rfl, hbody, hflow⟩, hjps⟩, hwrite⟩, _⟩, hvars⟩ := h
        intro ks x ms ic cs hrel _
        obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
          hm, hh, hsp, hro, hv, hj⟩ := hrel
        subst ms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          cases hstep with
          | letVal heval =>
            simp only [evalRhs, evalAtoms] at heval
            cases heval
            obtain ⟨hf', hb', hseg⟩ := action_run ha ic blk hf hb hblk hstmts
            refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
            refine ⟨body, env.bind dst (.ctor tag []), k, mc, rfl, hbody.symm,
              (value_frames hABI.2 j (by simp [hsucc]) hn ha hflow hk
                (action_guarded (action_guard_check hABI.2 j (by simp [hsucc]) hn) ha ic blk hf hb hblk hstmts).2.2),
              hflow.depth hd, hf', hb', ⟨blk, hblk, rfl⟩, hm, hh, hsp, hro, ?_, ?_⟩
            · intro p hp
              have hpv := hvars p hp
              by_cases he : p.1 = dst
              · simp only [he, ↓reduceIte, decide_eq_true_eq] at hpv
                rw [hpv]
                exact ⟨.ctor tag [], by simp [MonoEnv.bind, he],
                  bool_materialize_matches r tag ic.st htag⟩
              · simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpv
                obtain ⟨v, hev, hmatch⟩ := hv p hpv.1
                exact ⟨v, by simpa [MonoEnv.bind, he] using hev,
                  (bool_constImm_step r tag ic.st htag p.2 v hpv.2 hmatch).2.2⟩
            · exact jp_write hwrite (jp_subset hjps hj) _
          | letCall heval => simp [evalRhs, evalAtoms] at heval
      next => contradiction
    next => contradiction
  next => contradiction

end BoolCtorLift

namespace LayoutLift

private def isLayout : MonoRhs → Bool
  | .ctor .. | .proj .. => true
  | _ => false

def checkLayoutLocal (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .layout && match n.srcCode, n.succs with
  | .letBind dst rhs body, [j] =>
    isLayout rhs && match ctx.cert.nodes[j]? with
    | none => false
    | some s =>
      match action? ctx n s with
      | none => false
      | some act =>
        decide (∃ p ∈ s.varMap, p.1 = dst) && decide (s.srcCode = body) &&
        decide (Flow n s) &&
        decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
        (match act.write with
        | none => true
        | some r => decide (jpProtected ctx r s.jpMap)) &&
        VarMap.allMem n.varMap s.varMap (fun p kept =>
          if p.1 = dst then
            match act.write with
            | none => checkResult n.varMap rhs p.2
            | some r => (decide (p.2 = .reg r) && checkResult n.varMap rhs act.input) ||
                (checkResult n.varMap rhs p.2 && avoids r p.2)
          else kept &&
            match act.write with
            | none => true
            | some r => avoids r p.2)
  | _, _ => false

theorem fields_sound {m : VarMap} {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {args fs} (h : checkFields m args fs = true) :
    ∃ vs, evalAtoms env args = some vs ∧ VarRep.MatchesList st fs vs := by
  induction args generalizing fs with
  | nil =>
    cases fs
    · exact ⟨[], rfl, True.intro⟩
    · simp [checkFields] at h
  | cons a args ih =>
    cases fs with
    | nil => simp [checkFields] at h
    | cons r fs =>
      obtain ⟨ha, hs⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨v, hv, hr⟩ := value_sound hm (of_decide_eq_true ha)
      obtain ⟨vs, hvs, hrs⟩ := ih hs
      exact ⟨v :: vs, by simp [evalAtoms, hv, hvs], hr, hrs⟩

private theorem field_sound {st : IRState} {fs vs : List _} {idx : Nat} {rep : VarRep}
    (hm : VarRep.MatchesList st fs vs) (hi : fs[idx]? = some rep) :
    ∃ v, vs[idx]? = some v ∧ rep.Matches st v := by
  induction fs generalizing vs idx with
  | nil => simp at hi
  | cons r fs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst rep
        exact ⟨v, rfl, hm.1⟩
      | succ idx => exact ih (vs := vs) hm.2 hi

private theorem result_sound {m : VarMap} {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {rhs rep} (h : checkResult m rhs rep = true) (ctx : LowerCtx) (mc : MonoMach) :
    ∃ v, evalRhs ctx.source ctx.rodata env mc rhs = .val v mc ∧ rep.Matches st v := by
  cases rhs with
  | ctor tag args =>
    cases rep
    all_goals try contradiction
    next t fs =>
      obtain ⟨ht, hf⟩ := Bool.and_eq_true_iff.mp h
      have ht' : tag = t := by simpa using ht
      subst t
      obtain ⟨vs, hv, hvs⟩ := fields_sound hm hf
      exact ⟨.ctor tag vs, by simp [evalRhs, hv], rfl, hvs⟩
  | proj idx src =>
    simp only [checkResult] at h
    split at h
    next tag fs he =>
      have hmem : (src, .ctorTag tag fs) ∈ m := by
        unfold VarMap.lookup? at he
        obtain ⟨p, hp, heq⟩ := Option.map_eq_some_iff.mp he
        have hp' := List.mem_of_find?_eq_some hp
        have hx := List.find?_some hp
        have hx' : p.1 = src := by simpa using hx
        have heq' : p = (src, .ctorTag tag fs) := Prod.ext hx' heq
        exact heq' ▸ hp'
      obtain ⟨v, hv, hmatch⟩ := hm _ hmem
      cases v
      all_goals try contradiction
      next t vs =>
        obtain ⟨w, hw, hr⟩ := field_sound hmatch.2 (of_decide_eq_true h)
        exact ⟨w, by simp [evalRhs, hv, hw], hr⟩
    next => contradiction
  | atom => contradiction
  | app => contradiction
  | externCall => contradiction

private theorem layout_pure {rhs : MonoRhs} (h : isLayout rhs = true)
    (ctx : LowerCtx) (env : MonoEnv) (mc : MonoMach) :
    (∀ v mc', evalRhs ctx.source ctx.rodata env mc rhs = .val v mc' → mc' = mc) ∧
    (∀ cb e', evalRhs ctx.source ctx.rodata env mc rhs ≠ .call cb e') := by
  cases rhs
  all_goals simp only [isLayout] at h
  all_goals try contradiction
  all_goals simp only [evalRhs]
  all_goals split
  all_goals try split
  all_goals simp

/-- Accepted layout bindings simulate a source step and preserve the live environment. -/
theorem sound (ctx : LowerCtx) (n : LowerNode)
    (hABI : checkLayoutLocal ctx n = true ∧ checkActionABI ctx n = true) :
    NodeSimulationABI ctx n := by
  have h := hABI.1
  simp only [checkLayoutLocal, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst rhs body j hcode hsucc =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hkind, h⟩ := h
    split at h
    next => contradiction
    next s hn =>
      split at h
      next => contradiction
      next act ha =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨_, hbody⟩, hdepth⟩, hjps⟩, hwrite⟩, hvars⟩ := h
        intro ks x ms ic cs hrel _
        obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
          hm, hh, hsp, hro, hv, hj⟩ := hrel
        subst ms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          cases hstep with
          | letVal heval =>
            rename_i val
            have hmc : mc' = mc := (layout_pure hkind ctx env mc).1 _ _ heval
            subst mc'
            obtain ⟨hf', hb', hseg⟩ := action_run ha ic blk hf hb hblk hstmts
            refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
            refine ⟨body, env.bind dst val, k, mc, rfl, hbody.symm,
              (value_frames hABI.2 j (by simp [hsucc]) hn ha hdepth hk
                (action_guarded (action_guard_check hABI.2 j (by simp [hsucc]) hn) ha ic blk hf hb hblk hstmts).2.2),
              hdepth.depth hd, hf', hb',
              ⟨blk, hblk, rfl⟩, ?_, hh, ?_, ?_, ?_, ?_⟩
            · cases act
              all_goals exact hm
            · cases act
              all_goals exact hsp
            · cases act
              all_goals exact hro
            · intro p hp
              have hpv := hvars p hp
              by_cases he : p.1 = dst
              · simp only [he, ↓reduceIte] at hpv
                refine ⟨val, by simp [MonoEnv.bind, he], ?_⟩
                cases hw : act.write with
                | none =>
                  rw [hw] at hpv
                  obtain ⟨v, hev, hmatch⟩ := result_sound hv hpv ctx mc
                  have heq := RhsOut.val.inj (hev.symm.trans heval)
                  obtain ⟨rfl, _⟩ := heq
                  cases act
                  all_goals simp_all [Action.write, Action.apply]
                | some r =>
                  rw [hw] at hpv
                  obtain hreg | hstatic := Bool.or_eq_true_iff.mp hpv
                  · obtain ⟨hpreg, hinput⟩ := Bool.and_eq_true_iff.mp hreg
                    rw [of_decide_eq_true hpreg]
                    obtain ⟨v, hev, hmatch⟩ := result_sound hv hinput ctx mc
                    have heq := RhsOut.val.inj (hev.symm.trans heval)
                    obtain ⟨rfl, _⟩ := heq
                    exact action_matches act ic.st r _ hw hmatch
                  · obtain ⟨hresult, hav⟩ := Bool.and_eq_true_iff.mp hstatic
                    obtain ⟨v, hev, hmatch⟩ := result_sound hv hresult ctx mc
                    have heq := RhsOut.val.inj (hev.symm.trans heval)
                    obtain ⟨rfl, _⟩ := heq
                    apply action_preserves act ic.st p.2 _ ?_ hmatch
                    rw [hw]
                    exact hav
              · simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpv
                obtain ⟨v, hev, hmatch⟩ := hv p hpv.1
                refine ⟨v, by simpa [MonoEnv.bind, he] using hev, ?_⟩
                apply action_preserves act ic.st p.2 v ?_ hmatch
                cases hw : act.write
                · trivial
                · simpa [hw] using hpv.2
            · have hj' := jp_subset hjps hj
              cases act with
              | zero => exact hj'
              | imm r v =>
                simp only [Action.write, decide_eq_true_eq] at hwrite
                exact jp_write hwrite hj' v
              | mov r t =>
                simp only [Action.write, decide_eq_true_eq] at hwrite
                exact jp_write hwrite hj' (ic.st.vregs t)
          | letCall heval => exact False.elim ((layout_pure hkind ctx env mc).2 _ _ heval)
  next => contradiction


end LayoutLift

/-- Check every statement departure in a straight-line slice. -/
def checkSliceGuard (ctx : LowerCtx) (site : Option (Nat × MonoVar)) (loc : IRLoc) (len : Nat) : Bool :=
  (List.range len).all fun i => pendingNotAt ctx site { loc with stmtIdx := loc.stmtIdx + i }

theorem guarded_eval {ctx : LowerCtx} {site : Option (Nat × MonoVar)} :
    ∀ (l : List Stmt) (c : IRCursor) (rest : List Stmt) (st' : IRState) (loc : IRLoc),
    c.stmts = l ++ rest → (∀ s ∈ l, LowerScalar.isAlu s = true) →
    evalIRStmts l c.st = some st' → loc.AtCursor ctx.target c →
    checkSliceGuard ctx site loc l.length = true →
    GuardedFuture ctx site c { c with stmts := rest, st := st' }
  | [], c, rest, st', loc, hc, _, he, _, _ => by
    simp only [evalIRStmts, Option.some.injEq] at he
    subst st'
    simp only [List.nil_append] at hc
    simpa [← hc] using GuardedFuture.refl (ctx := ctx) (site := site) c
  | stmt :: tail, c, rest, st', loc, hc, halu, he, hloc, hg => by
    obtain ⟨d, v, _, hev⟩ := LowerScalar.eval_alu stmt (halu stmt (by simp)) c.st
    simp only [evalIRStmts, hev] at he
    have hs := IRStep.plain (p := ctx.target) hc
      (LowerScalar.isAlu_plain stmt (halu stmt (by simp))) hev
    have hguards := List.all_eq_true.mp hg
    have hzero : pendingNotAt ctx site loc = true := by
      simpa using hguards 0 (by simp)
    apply (GuardedFuture.single_checked hzero hloc hs).trans
    apply guarded_eval tail _ rest st' { loc with stmtIdx := loc.stmtIdx + 1 } rfl
      (fun x hx => halu x (by simp [hx])) he
    · obtain ⟨hf, hb, blk, hblk, hstmts⟩ := hloc
      refine ⟨hf, hb, blk, hblk, ?_⟩
      have ht := congrArg (List.drop 1) (hstmts.symm.trans hc)
      simpa [List.drop_drop] using ht.symm
    · apply List.all_eq_true.mpr
      intro i hi
      have hit : i < tail.length := List.mem_range.mp hi
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using
        hguards (i + 1) (List.mem_range.mpr (by simp [hit]))

theorem slice_guard {ctx site loc len i}
    (hg : checkSliceGuard ctx site loc len = true) (hi : i < len) :
    pendingNotAt ctx site { loc with stmtIdx := loc.stmtIdx + i } = true :=
  List.all_eq_true.mp hg i (List.mem_range.mpr hi)

theorem advance_loc {p : Program} {loc : IRLoc} {c d : IRCursor} {count : Nat}
    (h : loc.AtCursor p c) (hf : d.func = c.func) (hb : d.bid = c.bid)
    (hs : d.stmts = c.stmts.drop count) :
    ({ loc with stmtIdx := loc.stmtIdx + count } : IRLoc).AtCursor p d := by
  obtain ⟨hfunc, hbid, blk, hblk, hstmts⟩ := h
  refine ⟨by simpa only [IRLoc.func?, hf] using hfunc, hb.trans hbid, blk, ?_, ?_⟩
  · simpa only [hf, hb] using hblk
  · simpa only [hstmts, List.drop_drop] using hs

abbrev ScopedSegs (ctx : LowerCtx) (site : Option (Nat × MonoVar)) (a b : IRCursor) :=
  IRSegs ctx.target a b ∧ GuardedFuture ctx site a b

theorem ScopedSegs.refl {ctx site} (a : IRCursor) : ScopedSegs ctx site a a :=
  ⟨.refl a, .refl a⟩

theorem ScopedSegs.single_checked {ctx site loc a b}
    (hg : pendingNotAt ctx site loc = true) (hl : loc.AtCursor ctx.target a)
    (hs : IRStep ctx.target a b) : ScopedSegs ctx site a b :=
  ⟨.single hs, .single_checked hg hl hs⟩

theorem ScopedSegs.trans {ctx site a b c} (h : ScopedSegs ctx site a b)
    (h' : ScopedSegs ctx site b c) : ScopedSegs ctx site a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

namespace ScalarLift

open LeanSVM.Compiler.LowerScalar

def checkWith (production : Bool) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .scalar && match n.srcCode, n.succs with
  | .letBind dst (.app fn args) body, [j] =>
    match ctx.cert.nodes[j]?, n.irLoc.func? ctx.target, plan production n.varMap fn args with
    | some s, some f, some (sh, a, b) =>
      match findBlock? f.blocks.toList n.irLoc.blockId with
      | some blk => sliceOk ctx n s dst fn body sh a b blk &&
          decide (∀ sg, modeOf ctx n.irLoc.helperLabel? = some sg →
            sg.out ∉ sh.writes (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 0)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 1)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 2)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 3)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) (sh.len - 1))) &&
          checkSliceGuard ctx n.kont.site n.irLoc sh.len
      | none => false
    | _, _, _ => false
  | _, _ => false

theorem sound (production : Bool) (ctx : LowerCtx) (n : LowerNode)
    (h : checkWith production ctx n = true) : NodeSimulationABI ctx n := by
  simp only [checkWith, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn args body j hcode hsucc =>
    split at h
    next s f sh a b hn hfc hplan =>
      split at h
      next blk hblkc =>
        obtain ⟨h, hguard⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨h, hprotect⟩ := Bool.and_eq_true_iff.mp h
        have hout := of_decide_eq_true hprotect
        simp only [sliceOk, Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdecl, hsafe⟩, hslice⟩, hloc⟩, hnd⟩, ha⟩, hb⟩, hbody⟩, hdepth⟩, hjps⟩,
          hjp⟩, hvars⟩ := h
        intro ks x ms ic cs hrel _
        obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb', ⟨blk', hblk', hstmts⟩,
          hm, hh, hsp, hro, hv, hj⟩ := hrel
        subst ms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          obtain ⟨xs, hxs, hprim⟩ := plan_sound hv hplan
          have hdecl' : findDecl ctx.source fn = none := Option.isNone_iff_eq_none.mp hdecl
          cases hstep with
          | letCall heval => simp [evalRhs, hxs, hdecl', hprim] at heval
          | letVal heval =>
            rename_i val
            simp only [evalRhs, hxs, hdecl', hprim, RhsOut.val.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            have hff : f = ic.func := Option.some.inj (hfc.symm.trans hf)
            subst hff
            rw [← hb'] at hblkc
            have hbb : blk = blk' := Option.some.inj (hblkc.symm.trans hblk')
            subst hbb
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) (sh.len - 1) = rd
              at hslice hnd ha hb hjp hvars hout
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 0 = w1
              at hslice hnd ha hb hjp hvars hout
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 1 = w2
              at hslice hnd ha hb hjp hvars hout
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 2 = w3
              at hslice hnd ha hb hjp hvars hout
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 3 = w4
              at hslice hnd ha hb hjp hvars hout
            have hlen := List.take_append_drop sh.len (blk.stmts.toList.drop n.irLoc.stmtIdx)
            rw [hslice] at hlen
            have hrest : ic.stmts = sh.stmts a b w1 w2 w3 w4 rd ++
                blk.stmts.toList.drop s.irLoc.stmtIdx := by
              rw [hstmts, ← hlen, hloc]
              simp [List.drop_drop]
            have halu := Shape.alu sh hsafe a b w1 w2 w3 w4 rd
            obtain ⟨st', hev⟩ := eval_exists (sh.stmts a b w1 w2 w3 w4 rd) ic.st halu
            have hseg := segs_of_eval ctx.target _ ic _ st' hrest halu hev
            have hch := chain_of_eval _ _ _ halu hev
            rw [Shape.writes_eq] at hch
            have hval := Shape.val sh hsafe a b w1 w2 w3 w4 rd ic.st st' hnd ha hb hev
            obtain ⟨hmem, hsptr, hrod⟩ := hch.fields
            refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
            refine ⟨body, env.bind dst (.scalar (sh.out (ic.st.vregs a) (ic.st.vregs b))), k, mc, rfl,
              hbody.symm, ?_, hdepth.depth hd, ?_, ?_,
              ⟨blk, hblkc, rfl⟩, ?_, hh, ?_, ?_, ?_, ?_⟩
            · change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont k ks cs
              have hlabel : s.irLoc.helperLabel? = n.irLoc.helperLabel? := by simp [hloc]
              rw [hlabel, hdepth.1]
              apply ABIFramesScoped.transport hk
                (guarded_eval _ ic _ st' n.irLoc hrest halu hev ⟨hf, hb', blk, hblkc, hstmts⟩
                    (by simpa only [Shape.stmts_length] using hguard))
              intro sg hsg
              have hav : ∀ w ∈ sh.writes w1 w2 w3 w4 rd, avoids w (.reg sg.out) = true := by
                intro w hw
                have hn : w ≠ sg.out := fun he => hout sg hsg (he ▸ hw)
                simpa [avoids] using hn
              exact (hch.matches (.reg sg.out) (.scalar (ic.st.vregs sg.out)) hav rfl).symm
            · simpa [hloc, IRLoc.func?] using hf
            · simpa [hloc] using hb'
            · simpa [hmem] using hm
            · simpa [hsptr] using hsp
            · simpa [hrod] using hro
            · intro p hp
              have hpv := hvars p hp
              by_cases he : p.1 = dst
              · simp only [he, ↓reduceIte, decide_eq_true_eq] at hpv
                refine ⟨.scalar (sh.out (ic.st.vregs a) (ic.st.vregs b)), by simp [MonoEnv.bind, he], ?_⟩
                rw [hpv]
                exact hval
              · simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true] at hpv
                obtain ⟨v, hev', hmatch⟩ := hv p hpv.1
                exact ⟨v, by simpa [MonoEnv.bind, he] using hev',
                  hch.matches p.2 v (fun w hw => (avK_eq w p.2).symm.trans (hpv.2 w hw)) hmatch⟩
            · exact hch.jp hjp (jp_subset hjps hj)
      next => contradiction
    next => contradiction
  next => contradiction


def check (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkWith false ctx n || checkWith true ctx n

theorem check_sound (ctx : LowerCtx) (n : LowerNode) (h : check ctx n = true) :
    NodeSimulationABI ctx n := by
  obtain h | h := Bool.or_eq_true_iff.mp h
  · exact sound false ctx n h
  · exact sound true ctx n h

def checkFactsWithFactList (fs : List RegFact) (production : Bool) (ctx : LowerCtx)
    (n : LowerNode) : Bool :=
  n.rule == .scalar && match n.srcCode, n.succs with
  | .letBind dst (.app fn args) body, [j] =>
    match ctx.cert.nodes[j]?, n.irLoc.func? ctx.target with
    | some s, some f =>
      match findBlock? f.blocks.toList n.irLoc.blockId with
      | some blk =>
        (planWithFacts production fs
          n.varMap fn args).any fun (sh, a, b) =>
          sliceOk ctx n s dst fn body sh a b blk &&
          decide (∀ sg, modeOf ctx n.irLoc.helperLabel? = some sg →
            sg.out ∉ sh.writes (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 0)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 1)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 2)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 3)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) (sh.len - 1))) &&
          checkSliceGuard ctx n.kont.site n.irLoc sh.len
      | none => false
    | _, _ => false
  | _, _ => false

def checkFactsWithCert (rf : RegFactsCert) (production : Bool) (ctx : LowerCtx)
    (n : LowerNode) : Bool :=
  checkFactsWithFactList (atLoc ctx.target rf n.irLoc) production ctx n

def checkFactsWith (production : Bool) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkFactsWithCert (computeRegFacts ctx.target) production ctx n

theorem facts_step_abi {fs : List RegFact} {production : Bool} {ctx : LowerCtx} {n : LowerNode}
    {ks x ms ic cs}
    (h : checkFactsWithFactList fs production ctx n = true)
    (hrel : StateRelWith abiK ctx n ks x ms ic cs)
    (hhere : FactsHold fs ic.st) :
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        ObsEq x y z) ∧
    (∀ code' env' k' mc', MonoStep ctx.source ctx.rodata ms (.running code' env' k' mc') →
      ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRelWith abiK ctx n' ks' x (.running code' env' k' mc') ic' cs') := by
  simp only [checkFactsWithFactList, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn args body j hcode hsucc =>
    split at h
    next s f hn hfc =>
      split at h
      next blk hblkc =>
        obtain ⟨⟨sh, a, b⟩, hplan, h⟩ := List.any_eq_true.mp h
        obtain ⟨h, hguard⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨h, hprotect⟩ := Bool.and_eq_true_iff.mp h
        have hout := of_decide_eq_true hprotect
        simp only [sliceOk, Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdecl, hsafe⟩, hslice⟩, hloc⟩, hnd⟩, ha⟩, hb⟩, hbody⟩, hdepth⟩, hjps⟩,
          hjp⟩, hvars⟩ := h
        obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb', ⟨blk', hblk', hstmts⟩,
          hm, hh, hsp, hro, hv, hj⟩ := hrel
        subst ms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          obtain ⟨xs, hxs, hprim⟩ := planWithFacts_sound hhere hv hplan
          have hdecl' : findDecl ctx.source fn = none := Option.isNone_iff_eq_none.mp hdecl
          cases hstep with
          | letCall heval => simp [evalRhs, hxs, hdecl', hprim] at heval
          | letVal heval =>
            rename_i val
            simp only [evalRhs, hxs, hdecl', hprim, RhsOut.val.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            have hff : f = ic.func := Option.some.inj (hfc.symm.trans hf)
            subst hff
            rw [← hb'] at hblkc
            have hbb : blk = blk' := Option.some.inj (hblkc.symm.trans hblk')
            subst hbb
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) (sh.len - 1) = rd
              at hslice hnd ha hb hjp hvars hout
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 0 = w1
              at hslice hnd ha hb hjp hvars hout
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 1 = w2
              at hslice hnd ha hb hjp hvars hout
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 2 = w3
              at hslice hnd ha hb hjp hvars hout
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 3 = w4
              at hslice hnd ha hb hjp hvars hout
            have hlen := List.take_append_drop sh.len (blk.stmts.toList.drop n.irLoc.stmtIdx)
            rw [hslice] at hlen
            have hrest : ic.stmts = sh.stmts a b w1 w2 w3 w4 rd ++
                blk.stmts.toList.drop s.irLoc.stmtIdx := by
              rw [hstmts, ← hlen, hloc]
              simp [List.drop_drop]
            have halu := Shape.alu sh hsafe a b w1 w2 w3 w4 rd
            obtain ⟨st', hev⟩ := eval_exists (sh.stmts a b w1 w2 w3 w4 rd) ic.st halu
            have hseg := segs_of_eval ctx.target _ ic _ st' hrest halu hev
            have hch := chain_of_eval _ _ _ halu hev
            rw [Shape.writes_eq] at hch
            have hval := Shape.val sh hsafe a b w1 w2 w3 w4 rd ic.st st' hnd ha hb hev
            obtain ⟨hmem, hsptr, hrod⟩ := hch.fields
            refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
            refine ⟨body, env.bind dst (.scalar (sh.out (ic.st.vregs a) (ic.st.vregs b))), k, mc, rfl,
              hbody.symm, ?_, hdepth.depth hd, ?_, ?_,
              ⟨blk, hblkc, rfl⟩, ?_, hh, ?_, ?_, ?_, ?_⟩
            · change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont k ks cs
              have hlabel : s.irLoc.helperLabel? = n.irLoc.helperLabel? := by simp [hloc]
              rw [hlabel, hdepth.1]
              apply ABIFramesScoped.transport hk
                (guarded_eval _ ic _ st' n.irLoc hrest halu hev ⟨hf, hb', blk, hblkc, hstmts⟩
                  (by simpa only [Shape.stmts_length] using hguard))
              intro sg hsg
              have hav : ∀ w ∈ sh.writes w1 w2 w3 w4 rd, avoids w (.reg sg.out) = true := by
                intro w hw
                have hn : w ≠ sg.out := fun he => hout sg hsg (he ▸ hw)
                simpa [avoids] using hn
              exact (hch.matches (.reg sg.out) (.scalar (ic.st.vregs sg.out)) hav rfl).symm
            · simpa [hloc, IRLoc.func?] using hf
            · simpa [hloc] using hb'
            · simpa [hmem] using hm
            · simpa [hsptr] using hsp
            · simpa [hrod] using hro
            · intro p hp
              have hpv := hvars p hp
              by_cases he : p.1 = dst
              · simp only [he, ↓reduceIte, decide_eq_true_eq] at hpv
                refine ⟨.scalar (sh.out (ic.st.vregs a) (ic.st.vregs b)), by simp [MonoEnv.bind, he], ?_⟩
                rw [hpv]
                exact hval
              · simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true] at hpv
                obtain ⟨v, hev', hmatch⟩ := hv p hpv.1
                exact ⟨v, by simpa [MonoEnv.bind, he] using hev',
                  hch.matches p.2 v (fun w hw => (avK_eq w p.2).symm.trans (hpv.2 w hw)) hmatch⟩
            · exact hch.jp hjp (jp_subset hjps hj)
      next => contradiction
    next => contradiction
  next => contradiction

theorem facts_sound (production : Bool) (ctx : LowerCtx) (n : LowerNode)
    (h : checkFactsWith production ctx n = true) : NodeSimulationWith (withFacts abiK) (ABIInvariant ctx) ctx n := by
  intro ks x ms ic cs hrel _
  obtain ⟨hr, hfacts⟩ := withFacts_rel.mp hrel
  have hr0 := hr
  obtain ⟨_, _, _, _, _, _, _, _, hf, hb', ⟨blk', hblk', hstmts⟩, _⟩ := hr0
  have hhere := cursor_atLoc (hfacts ic List.mem_cons_self) hf hb' hblk' hstmts
  obtain ⟨ht, hn⟩ := facts_step_abi h hr hhere
  refine ⟨ht, ?_⟩
  intro code' env' k' mc' hstep
  obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hn code' env' k' mc' hstep
  exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
    withFacts_rel.mpr ⟨hr', StackSegs_preserves_facts (compute_checked ctx.target) hseg hfacts⟩⟩


theorem checkWidenZeroStep_sound_abi {ctx n}
    (h : LowerWidenZeroStep.checkWidenZeroStep ctx n = true) :
    NodeSimulationWith (withFacts abiK) (ABIInvariant ctx) ctx n := by
  apply LowerWidenZeroStep.checkWidenZeroStep_sound_with (fun hloc hkont hk => ?_) h
  simpa only [abiK, abiScopedK, hloc, hkont] using hk

def checkFactsCert (rf : RegFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  LowerWidenZeroStep.checkWidenZeroStepCert rf ctx n ||
    (checkFactsWithCert rf false ctx n || checkFactsWithCert rf true ctx n)

def checkWithTbl (tbl : ABITables) (production : Bool) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .scalar && match n.srcCode, n.succs with
  | .letBind dst (.app fn args) body, [j] =>
    match ctx.cert.nodes[j]?, n.irLoc.func? ctx.target, plan production n.varMap fn args with
    | some s, some f, some (sh, a, b) =>
      match findBlock? f.blocks.toList n.irLoc.blockId with
      | some blk => sliceOk ctx n s dst fn body sh a b blk &&
          decide (∀ sg, tbl.modeOf n.irLoc.helperLabel? = some sg →
            sg.out ∉ sh.writes (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 0)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 1)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 2)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 3)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) (sh.len - 1))) &&
          checkSliceGuard ctx n.kont.site n.irLoc sh.len
      | none => false
    | _, _, _ => false
  | _, _ => false

theorem checkWithTbl_build (production : Bool) (ctx : LowerCtx) (n : LowerNode) :
    checkWithTbl (buildABITables ctx) production ctx n = checkWith production ctx n := by
  unfold checkWithTbl checkWith
  simp only [ABITables.modeOf_build]

def checkTbl (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkWithTbl tbl false ctx n || checkWithTbl tbl true ctx n

theorem checkTbl_build (ctx : LowerCtx) (n : LowerNode) :
    checkTbl (buildABITables ctx) ctx n = check ctx n := by
  simp only [checkTbl, check, checkWithTbl_build]

def checkFactsWithFactListTbl (tbl : ABITables) (fs : List RegFact) (production : Bool)
    (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .scalar && match n.srcCode, n.succs with
  | .letBind dst (.app fn args) body, [j] =>
    match ctx.cert.nodes[j]?, n.irLoc.func? ctx.target with
    | some s, some f =>
      match findBlock? f.blocks.toList n.irLoc.blockId with
      | some blk =>
        (planWithFacts production fs
          n.varMap fn args).any fun (sh, a, b) =>
          sliceOk ctx n s dst fn body sh a b blk &&
          decide (∀ sg, tbl.modeOf n.irLoc.helperLabel? = some sg →
            sg.out ∉ sh.writes (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 0)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 1)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 2)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 3)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) (sh.len - 1))) &&
          checkSliceGuard ctx n.kont.site n.irLoc sh.len
      | none => false
    | _, _ => false
  | _, _ => false

theorem checkFactsWithFactListTbl_build (fs : List RegFact) (production : Bool)
    (ctx : LowerCtx) (n : LowerNode) :
    checkFactsWithFactListTbl (buildABITables ctx) fs production ctx n =
      checkFactsWithFactList fs production ctx n := by
  unfold checkFactsWithFactListTbl checkFactsWithFactList
  simp only [ABITables.modeOf_build]

def checkFactsWithCertTbl (tbl : ABITables) (rf : RegFactsCert) (production : Bool)
    (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkFactsWithFactListTbl tbl (atLoc ctx.target rf n.irLoc) production ctx n

theorem checkFactsWithCertTbl_build (rf : RegFactsCert) (production : Bool)
    (ctx : LowerCtx) (n : LowerNode) :
    checkFactsWithCertTbl (buildABITables ctx) rf production ctx n =
      checkFactsWithCert rf production ctx n := by
  simp only [checkFactsWithCertTbl, checkFactsWithCert, checkFactsWithFactListTbl_build]

def checkFactsCertTbl (tbl : ABITables) (rf : RegFactsCert) (ctx : LowerCtx)
    (n : LowerNode) : Bool :=
  LowerWidenZeroStep.checkWidenZeroStepCert rf ctx n ||
    (checkFactsWithCertTbl tbl rf false ctx n || checkFactsWithCertTbl tbl rf true ctx n)

theorem checkFactsCertTbl_build (rf : RegFactsCert) (ctx : LowerCtx) (n : LowerNode) :
    checkFactsCertTbl (buildABITables ctx) rf ctx n = checkFactsCert rf ctx n := by
  simp only [checkFactsCertTbl, checkFactsCert, checkFactsWithCertTbl_build]

def checkFacts (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkFactsCert (computeRegFacts ctx.target) ctx n

theorem checkFacts_sound (ctx : LowerCtx) (n : LowerNode) (h : checkFacts ctx n = true) :
    NodeSimulationWith (withFacts abiK) (ABIInvariant ctx) ctx n := by
  unfold checkFacts checkFactsCert at h
  obtain hz | h := Bool.or_eq_true_iff.mp h
  · exact checkWidenZeroStep_sound_abi hz
  obtain h | h := Bool.or_eq_true_iff.mp h
  · exact facts_sound false ctx n h
  · exact facts_sound true ctx n h

end ScalarLift


private def returnProtected (m : Mode) (rd : Option VReg) : Bool :=
  match m, rd with
  | some sg, some r => decide (sg.out ≠ r)
  | _, _ => true

private theorem returnProtected_sound {m rd} (h : returnProtected m rd = true) :
    ∀ sg r, m = some sg → rd = some r → sg.out ≠ r := by
  intro sg r hm hr
  subst m
  subst rd
  exact of_decide_eq_true h

/-- Scalar helper calls independently check the maximal zero-store prefix. -/
def checkScalarHelperPrefix (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .helperCall && match n.srcCode, n.succs with
  | .letBind dst (.app fn args) _, [jc, jr] => Id.run do
    let some decl := findDecl ctx.source fn | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some b := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let .call rd lbl regs :: _ := b.stmts.toList.drop n.irLoc.stmtIdx | return false
    let some hf := findHelper? ctx.target.helpers.toList lbl | return false
    let some cb := findBlock? hf.blocks.toList 0 | return false
    let some zeros := zeroPrefix? hf cb.stmts.toList | return false
    let some c := ctx.cert.nodes[jc]? | return false
    let some s := ctx.cert.nodes[jr]? | return false
    let some rs := argumentReps n.varMap args regs.toList | return false
    let some sm := bindReps [] decl.params rs | return false
    let some im := bindReps [] hf.params.toList (regs.toList.map VarRep.reg) | return false
    return ctx.cert.helpers.toList.any (fun hb =>
      decide (hb.declName = fn ∧ hb.helperLabel = lbl ∧ hb.entryNode = jc)) &&
      decide (hf.isEntry = false ∧ decl.params.length = args.length ∧ regs.size = hf.params.size ∧
      c.srcCode = decl.body ∧ c.irLoc = ⟨some lbl, 0, zeros.length⟩ ∧
      (c.callDepth? = none ∨ c.callDepth? = n.callDepth?.map (· + 1)) ∧
      c.jpMap = [] ∧ c.kont.site = none ∧ Flow n s ∧ resumeSafe ctx n s dst rd ∧
      (∀ p ∈ decl.params, ∃ e ∈ c.varMap, e.1 = p) ∧
      (∀ p ∈ n.varMap, p.1 ≠ dst → p ∈ s.varMap) ∧ n.jpMap = s.jpMap) &&
      c.varMap.all (fun p => match sm.lookup? p.1 with
        | some sr => repMatchesMap im p.2 sr
        | none => false)
  | _, _ => false

/-- Scalar calls protect a fallible parent's output register from their return destination. -/
def checkScalarHelperCallABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkScalarHelperPrefix ctx n &&
    match n.succs, n.irLoc.func? ctx.target with
    | jc :: _, some f =>
      match ctx.cert.nodes[jc]?, findBlock? f.blocks.toList n.irLoc.blockId with
      | some c, some blk =>
        decide (modeOf ctx c.irLoc.helperLabel? = none) &&
        (match blk.stmts.toList.drop n.irLoc.stmtIdx with
        | .call rd _ _ :: _ => returnProtected (modeOf ctx n.irLoc.helperLabel?) rd
        | _ => false)
      | _, _ => false
    | _, _ => false

def checkScalarHelperCallABIWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkScalarHelperPrefix ctx n &&
    match n.succs, n.irLoc.func? ctx.target with
    | jc :: _, some f =>
      match ctx.cert.nodes[jc]?, findBlock? f.blocks.toList n.irLoc.blockId with
      | some c, some blk =>
        decide (tbl.modeOf c.irLoc.helperLabel? = none) &&
        (match blk.stmts.toList.drop n.irLoc.stmtIdx with
        | .call rd _ _ :: _ => returnProtected (tbl.modeOf n.irLoc.helperLabel?) rd
        | _ => false)
      | _, _ => false
    | _, _ => false

theorem checkScalarHelperCallABIWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkScalarHelperCallABIWith (buildABITables ctx) ctx n =
      checkScalarHelperCallABI ctx n := by
  unfold checkScalarHelperCallABIWith checkScalarHelperCallABI
  simp only [ABITables.modeOf_build]

theorem checkScalarHelperCallABI_sound (ctx : LowerCtx) (n : LowerNode)
    (hn : n ∈ ctx.cert.nodes.toList)
    (hABI : checkScalarHelperCallABI ctx n = true) : CoreSimulationABI ctx n := by
  obtain ⟨h, hextra⟩ := Bool.and_eq_true_iff.mp hABI
  simp only [checkScalarHelperPrefix, Bool.and_eq_true] at h
  obtain ⟨hrule, h⟩ := h
  split at h
  all_goals try contradiction
  next dst fn args body jc jr hcode hsucc =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i decl hdecl
    split at h
    all_goals try contradiction
    rename_i f hf
    split at h
    all_goals try contradiction
    rename_i b hblk
    split at h
    all_goals try contradiction
    rename_i rd lbl regs rest hcall
    split at h
    all_goals try contradiction
    rename_i callee hhelper
    split at h
    all_goals try contradiction
    rename_i cb hcb
    split at h
    all_goals try contradiction
    rename_i zeros hzeros
    split at h
    all_goals try contradiction
    rename_i c hc
    split at h
    all_goals try contradiction
    rename_i s hs
    split at h
    all_goals try contradiction
    rename_i rs hrs
    split at h
    all_goals try contradiction
    rename_i sm hsm
    split at h
    all_goals try contradiction
    rename_i im him
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨_, _, harity, hsize, hbody, hloc, hdepth, hj, hcsite, hflow, hresume, _⟩, hv⟩ := h
    have hextra' : modeOf ctx c.irLoc.helperLabel? = none ∧
        (∀ sg r, modeOf ctx n.irLoc.helperLabel? = some sg → rd = some r → sg.out ≠ r) := by
      have he : modeOf ctx c.irLoc.helperLabel? = none ∧
          returnProtected (modeOf ctx n.irLoc.helperLabel?) rd = true := by
        simpa [hsucc, hf, hblk, hc, hcall, Bool.and_eq_true] using hextra
      exact ⟨he.1, returnProtected_sound he.2⟩
    intro ks x ms ic cs hrel hscratch
    obtain ⟨code, env, k, mc, hms, he, hk, hd, hfunc, hb,
      ⟨blk, hblock, hstmts⟩, hm, hh, hsp, hro, hvars, hjps⟩ := hrel
    have hff : f = ic.func := Option.some.inj (hf.symm.trans hfunc)
    subst f
    rw [← hb, hblock] at hblk
    have heq : b = blk := (Option.some.inj hblk).symm
    subst b
    have hcall' := hstmts.trans hcall
    obtain ⟨vs, heval, hvs⟩ := arguments_sound_ex hvars hrs
    obtain ⟨e', hbind, he'⟩ := bind_source_ex ic.st (e := MonoEnv.empty)
      (fun _ _ hnil => by simp [VarMap.lookup?] at hnil) hvs hsm
    have happ : evalRhs ctx.source ctx.rodata env mc (.app fn args) =
        .call decl.body e' := by
      simp only [evalRhs, heval, hdecl, hbind]
    have hrest : rest = blk.stmts.toList.drop s.irLoc.stmtIdx := by
      rw [hresume.2.1]
      simp [List.drop_add_one_eq_tail_drop, hcall]
    have hresumeDepth : ∀ d, s.callDepth? = some d → ks.length = d := by
      intro d heq
      rcases hresume.2.2.1 with hz | hz
      · simp [hz] at heq
      · exact hd d (hz ▸ heq)
    have hwait : Wait ctx x (.call dst body env) ⟨jr, rd⟩ ic ks.length
        n.irLoc.helperLabel? none := by
      refine ⟨?_, hfunc, hextra'.2⟩
      refine ⟨lbl, regs, rest, s, hcall', hs, ?_, ?_, ?_, ⟨blk, hblock, hrest⟩,
        hsp, hro, ?_, ?_, hresumeDepth, ?_, ?_⟩
      · simpa [resumeSafe, hcode] using hresume.1
      · simpa [hresume.2.1, IRLoc.func?] using hfunc
      · simpa [hresume.2.1] using hb.symm
      · intro p hp heq
        have hvp := hresume.2.2.2.2.2.1 p hp
        simp only [heq, ↓reduceIte] at hvp
        exact hvars p hvp
      · exact jp_subset hresume.2.2.2.1 hjps
      · intro p hp heq
        simpa only [heq, ↓reduceIte] using hresume.2.2.2.2.2.1 p hp
      · intro r hr
        have hr' : rd = some r := hr
        exact hresume.2.2.2.2.2.2 r (by simp [hr'])
    let call : CallSyntax := ⟨rd, lbl, regs, none, zeroReservations ctx lbl⟩
    have hsyntax : callSyntax? ctx n = some call := by
      simp [callSyntax?, hfunc, ← hb, hblock, hcall, call]
    have hsite : siteMode? ctx n = some none := by
      have hrule' : n.rule = .helperCall := by simpa using hrule
      simp [siteMode?, hsyntax, hsucc, hrule']
    have hprivate := scratch_at_node (n := n) (by simpa only [hms, he] using hscratch.1)
      hn hd (Nat.le_of_eq (Frames.length hk).symm) hsp hsyntax hsite
      (by simp [bufferSafe, hfunc, call])
    have hzpriv := scratch_zero_words hhelper hcb hzeros (show call.zeros = zeroReservations ctx call.label from rfl)
      hprivate
    let ci := calleeInit ic callee cb regs
    let ce := zeroCursor ci zeros
    have hzrun : IRSegs ctx.target ci ce := zeroPrefix_run _ _ _ (by
      simpa [ci, calleeInit] using hzeros)
    have hzmem : MemAgreeOutside x.privateRegion mc.mem ce.st.mem :=
      zeroPrefix_preserves_outside_private (st := ci.st)
        (by simpa [ci, calleeInit, initFuncIRState] using hm) zeros (by
          simpa [ci, calleeInit, initFuncIRState] using hzpriv)
    have hk' : LowerHelperABI.abiK ctx c x ce (.call dst body env :: k)
        (⟨jr, rd⟩ :: ks) (ic :: cs) := by
      change Frames ctx x (modeOf ctx c.irLoc.helperLabel?) _ _ _ _
      rw [hextra'.1]
      exact Frames.cons hwait (fun sg heq => by cases heq) hk
    subst ms
    rw [he, hcode]
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep
    · intro code' env' k' mc' hstep
      cases hstep with
      | letVal heq => cases happ.symm.trans heq
      | letCall heq =>
        cases happ.symm.trans heq
        refine ⟨jc, by simp [LowerCtx.succsOf, hsucc], c, ⟨jr, rd⟩ :: ks,
          ce, ic :: cs, hc,
          .step (.push hcall' hhelper (by simpa using hsize) hcb) (StackSegs.of_segs hzrun _), ?_⟩
        refine ⟨_, _, _, _, rfl, hbody.symm, hk', ?_, ?_, ?_,
          ⟨cb, hcb, ?_⟩, ?_, hh, ?_, ?_, ?_, ?_⟩
        · intro d heq
          rcases hdepth with hz | hz
          · simp [hz] at heq
          · cases hn : n.callDepth? with
            | none => simp [hz, hn] at heq
            | some depth =>
              simp only [hn, Option.map_some] at hz
              have hdd := Option.some.inj (hz.symm.trans heq)
              simp [List.length_cons, hd depth hn, hdd]
        · simpa [hloc, IRLoc.func?, ce, zeroCursor, ci, calleeInit] using hhelper
        · simp [hloc, ce, zeroCursor, ci, calleeInit]
        · simp [hloc, ce, zeroCursor, ci, calleeInit]
        · exact hzmem
        · simpa [ce, zeroCursor, ci, List.length_cons] using calleeInit_depth ic callee cb regs x ks.length hsp
        · simpa [ce, zeroCursor, zeroState, ci, calleeInit, initFuncIRState] using hro
        · intro p hp
          have hvp := hv p hp
          cases hsm' : sm.lookup? p.1 with
          | none => simp [hsm'] at hvp
          | some sr =>
            simp only [hsm'] at hvp
            obtain ⟨v, hvv, hmv⟩ := he' p.1 sr hsm'
            refine ⟨v, hvv, ?_⟩
            apply repMatchesMap_transport (im := im) ?_ p.2 sr v hvp hmv
            intro r s hrs'
            have hi := bind_regs ic.st
              { vregs := fun _ => 0, mem := ic.st.mem,
                stackPtr := ic.st.stackPtr + 4096,
                rodataBase := ic.st.rodataBase, rodataBytes := ic.st.rodataBytes }
              (m := []) (ps := callee.params.toList)
              (rs := regs.toList.map VarRep.reg) (by
                intro reg
                rfl) him r
            simpa [ce, zeroCursor, zeroState, ci, calleeInit, initFuncIRState,
              List.map_map, Function.comp_def, hrs', word] using hi
        · rw [hj]
          exact JpEnvRel.nil _ _ _



/-- A scalar hardware call suspends the caller's complete local continuation.
    Callees with private initialization remain on the legacy scratch-aware path. -/
def checkSuspendedCall (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc && (  checkScalarHelperCallABI ctx n &&
    match n.succs, n.irLoc.func? ctx.target with
    | [jc, jr], some f =>
      match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]?, findBlock? f.blocks.toList n.irLoc.blockId with
      | some c, some s, some blk =>
        match blk.stmts.toList.drop n.irLoc.stmtIdx with
        | .call _ lbl _ :: _ => decide (
            suspendedLabel ctx c.irLoc.helperLabel? = true ∧
            c.kont = .direct none ∧ s.kont = n.kont ∧ zeroReservations ctx lbl = [] ∧
            scalarizedOkLabel ctx c.irLoc.helperLabel? = false)
        | _ => false
      | _, _, _ => false
    | _, _ => false)

def checkSuspendedCallWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc && (checkScalarHelperCallABIWith tbl ctx n &&
    match n.succs, n.irLoc.func? ctx.target with
    | [jc, jr], some f =>
      match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]?, findBlock? f.blocks.toList n.irLoc.blockId with
      | some c, some s, some blk =>
        match blk.stmts.toList.drop n.irLoc.stmtIdx with
        | .call _ lbl _ :: _ => decide (
            tbl.suspendedLabel c.irLoc.helperLabel? = true ∧
            c.kont = .direct none ∧ s.kont = n.kont ∧ zeroReservations ctx lbl = [] ∧
            tbl.scalarizedOkLabel c.irLoc.helperLabel? = false)
        | _ => false
      | _, _, _ => false
    | _, _ => false)

theorem checkSuspendedCallWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkSuspendedCallWith (buildABITables ctx) ctx n = checkSuspendedCall ctx n := by
  unfold checkSuspendedCallWith checkSuspendedCall
  simp only [checkScalarHelperCallABIWith_build, ABITables.suspendedLabel_build,
    ABITables.scalarizedOkLabel_build]

theorem checkSuspendedCall_sound (ctx : LowerCtx) (n : LowerNode)
    (hABI : checkSuspendedCall ctx n = true) : NodeSimulationABI ctx n := by
  obtain ⟨hguard, hABI⟩ := Bool.and_eq_true_iff.mp hABI
  obtain ⟨hABI, hgate⟩ := Bool.and_eq_true_iff.mp hABI
  obtain ⟨h, hextra⟩ := Bool.and_eq_true_iff.mp hABI
  simp only [checkScalarHelperPrefix, Bool.and_eq_true] at h
  obtain ⟨hrule, h⟩ := h
  split at h
  all_goals try contradiction
  next dst fn args body jc jr hcode hsucc =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i decl hdecl
    split at h
    all_goals try contradiction
    rename_i f hf
    split at h
    all_goals try contradiction
    rename_i b hblk
    split at h
    all_goals try contradiction
    rename_i rd lbl regs rest hcall
    split at h
    all_goals try contradiction
    rename_i callee hhelper
    split at h
    all_goals try contradiction
    rename_i cb hcb
    split at h
    all_goals try contradiction
    rename_i zeros hzeros
    split at h
    all_goals try contradiction
    rename_i c hc
    split at h
    all_goals try contradiction
    rename_i s hs
    split at h
    all_goals try contradiction
    rename_i rs hrs
    split at h
    all_goals try contradiction
    rename_i sm hsm
    split at h
    all_goals try contradiction
    rename_i im him
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨_, _, harity, hsize, hbody, hloc, hdepth, hj, hcsite, hflow, hresume, _⟩, hv⟩ := h
    have hextra' : modeOf ctx c.irLoc.helperLabel? = none ∧
        (∀ sg r, modeOf ctx n.irLoc.helperLabel? = some sg → rd = some r → sg.out ≠ r) := by
      have he : modeOf ctx c.irLoc.helperLabel? = none ∧
          returnProtected (modeOf ctx n.irLoc.helperLabel?) rd = true := by
        simpa [hsucc, hf, hblk, hc, hcall, Bool.and_eq_true] using hextra
      exact ⟨he.1, returnProtected_sound he.2⟩
    have hg : suspendedLabel ctx c.irLoc.helperLabel? = true ∧
        c.kont = .direct none ∧ s.kont = n.kont ∧
        zeroReservations ctx lbl = [] ∧ scalarizedOkLabel ctx c.irLoc.helperLabel? = false := by
      simpa [hsucc, hc, hs, hf, hblk, hcall, decide_eq_true_eq] using hgate
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, he, hk, hd, hfunc, hb,
      ⟨blk, hblock, hstmts⟩, hm, hh, hsp, hro, hvars, hjps⟩ := hrel
    have hff : f = ic.func := Option.some.inj (hf.symm.trans hfunc)
    subst f
    rw [← hb, hblock] at hblk
    have heq : b = blk := (Option.some.inj hblk).symm
    subst b
    have hcall' := hstmts.trans hcall
    obtain ⟨vs, heval, hvs⟩ := arguments_sound_ex hvars hrs
    obtain ⟨e', hbind, he'⟩ := bind_source_ex ic.st (e := MonoEnv.empty)
      (fun _ _ hnil => by simp [VarMap.lookup?] at hnil) hvs hsm
    have happ : evalRhs ctx.source ctx.rodata env mc (.app fn args) =
        .call decl.body e' := by
      simp only [evalRhs, heval, hdecl, hbind]
    have hrest : rest = blk.stmts.toList.drop s.irLoc.stmtIdx := by
      rw [hresume.2.1]
      simp [List.drop_add_one_eq_tail_drop, hcall]
    have hresumeDepth : ∀ d, s.callDepth? = some d → ks.length = d := by
      intro d heq
      rcases hresume.2.2.1 with hz | hz
      · simp [hz] at heq
      · exact hd d (hz ▸ heq)
    have hwait : Wait ctx x (.call dst body env) ⟨jr, rd⟩ ic ks.length
        n.irLoc.helperLabel? none := by
      refine ⟨?_, hfunc, hextra'.2⟩
      refine ⟨lbl, regs, rest, s, hcall', hs, ?_, ?_, ?_, ⟨blk, hblock, hrest⟩,
        hsp, hro, ?_, ?_, hresumeDepth, ?_, ?_⟩
      · simpa [resumeSafe, hcode] using hresume.1
      · simpa [hresume.2.1, IRLoc.func?] using hfunc
      · simpa [hresume.2.1] using hb.symm
      · intro p hp heq
        have hvp := hresume.2.2.2.2.2.1 p hp
        simp only [heq, ↓reduceIte] at hvp
        exact hvars p hvp
      · exact jp_subset hresume.2.2.2.1 hjps
      · intro p hp heq
        simpa only [heq, ↓reduceIte] using hresume.2.2.2.2.2.1 p hp
      · intro r hr
        have hr' : rd = some r := hr
        exact hresume.2.2.2.2.2.2 r (by simp [hr'])
    have hz : zeros = [] := by
      have hz' := hg.2.2.2.1
      simpa [zeroReservations, hhelper, hcb, hzeros] using hz'
    let ci := calleeInit ic callee cb regs
    let ce := zeroCursor ci zeros
    have hzrun : IRSegs ctx.target ci ce := zeroPrefix_run _ _ _ (by
      simpa [ci, calleeInit] using hzeros)
    have hzmem : MemAgreeOutside x.privateRegion mc.mem ce.st.mem :=
      by simpa [ce, hz, zeroCursor, zeroState, ci, calleeInit, initFuncIRState, packMemory] using hm
    have hk' : abiK ctx c x ce (.call dst body env :: k)
        (⟨jr, rd⟩ :: ks) (ic :: cs) := by
      change ABIFramesScoped ctx x (modeOf ctx c.irLoc.helperLabel?) _ c.irLoc.helperLabel? c.kont _ _ _
      rw [hextra'.1, hg.2.1]
      refine .scalarCall rfl hg.1 hg.2.2.2.2 hwait.1 hs ?_ ?_ ?_
      · rw [hg.2.2.1]
        exact pendingNotAt_sound hguard ⟨hfunc, hb, blk, hblock, hstmts⟩
      · simpa [hresume.2.1] using hwait.2.2
      · simpa [abiK, abiScopedK, hresume.2.1, hg.2.2.1] using hk
    subst ms
    rw [he, hcode]
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep
    · intro code' env' k' mc' hstep
      cases hstep with
      | letVal heq => cases happ.symm.trans heq
      | letCall heq =>
        cases happ.symm.trans heq
        refine ⟨jc, by simp [LowerCtx.succsOf, hsucc], c, ⟨jr, rd⟩ :: ks,
          ce, ic :: cs, hc,
          .step (.push hcall' hhelper (by simpa using hsize) hcb) (StackSegs.of_segs hzrun _), ?_⟩
        refine ⟨_, _, _, _, rfl, hbody.symm, hk', ?_, ?_, ?_,
          ⟨cb, hcb, ?_⟩, ?_, hh, ?_, ?_, ?_, ?_⟩
        · intro d heq
          rcases hdepth with hz | hz
          · simp [hz] at heq
          · cases hn : n.callDepth? with
            | none => simp [hz, hn] at heq
            | some depth =>
              simp only [hn, Option.map_some] at hz
              have hdd := Option.some.inj (hz.symm.trans heq)
              simp [List.length_cons, hd depth hn, hdd]
        · simpa [hloc, IRLoc.func?, ce, zeroCursor, ci, calleeInit] using hhelper
        · simp [hloc, ce, zeroCursor, ci, calleeInit]
        · simp [hloc, ce, zeroCursor, ci, calleeInit]
        · exact hzmem
        · simpa [ce, zeroCursor, ci, List.length_cons] using calleeInit_depth ic callee cb regs x ks.length hsp
        · simpa [ce, zeroCursor, zeroState, ci, calleeInit, initFuncIRState] using hro
        · intro p hp
          have hvp := hv p hp
          cases hsm' : sm.lookup? p.1 with
          | none => simp [hsm'] at hvp
          | some sr =>
            simp only [hsm'] at hvp
            obtain ⟨v, hvv, hmv⟩ := he' p.1 sr hsm'
            refine ⟨v, hvv, ?_⟩
            apply repMatchesMap_transport (im := im) ?_ p.2 sr v hvp hmv
            intro r s hrs'
            have hi := bind_regs ic.st
              { vregs := fun _ => 0, mem := ic.st.mem,
                stackPtr := ic.st.stackPtr + 4096,
                rodataBase := ic.st.rodataBase, rodataBytes := ic.st.rodataBytes }
              (m := []) (ps := callee.params.toList)
              (rs := regs.toList.map VarRep.reg) (by
                intro reg
                rfl) him r
            simpa [ce, zeroCursor, zeroState, ci, calleeInit, initFuncIRState,
              List.map_map, Function.comp_def, hrs', word] using hi
        · rw [hj]
          exact JpEnvRel.nil _ _ _



private theorem allPendingNotAt_get {ctx site loc} :
    ∀ {m k : Nat}, LowerStructJoinReturn.allPendingNotAt ctx site loc m = true → k < m →
      pendingNotAt ctx site { loc with stmtIdx := loc.stmtIdx + k } = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, k, h, hk => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : k = m
    · exact he ▸ h1
    · exact allPendingNotAt_get h2 (by omega)

private theorem packStores_guardedFuture {ctx : LowerCtx} {n : LowerNode} {f : Func} {blk : Block}
    (hf : n.irLoc.func? ctx.target = some f)
    (hblk : findBlock? f.blocks.toList n.irLoc.blockId = some blk) :
    ∀ (stores : List (Int16 × VReg)) (off : Nat) (ic : IRCursor) (tail : List Stmt),
      ic.func = f → ic.bid = n.irLoc.blockId →
      ic.stmts = blk.stmts.toList.drop off →
      ic.stmts = stores.map (fun w => .storeStack .b8 w.1 w.2) ++ tail →
      (∀ i, i < stores.length →
        pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, n.irLoc.blockId, off + i⟩ = true) →
      GuardedFuture ctx n.kont.site ic
        { ic with stmts := tail
                  st := ic.st.setMem (packMemory ic.st.mem ic.st.stackPtr
                    (stores.map (fun w => (w.1, ic.st.vregs w.2)))) } := by
  intro stores
  induction stores with
  | nil =>
    intro off ic tail _ _ _ hpre _
    simp only [List.map_nil, List.nil_append, packMemory] at hpre ⊢
    have heq : ({ ic with stmts := tail, st := ic.st.setMem ic.st.mem } : IRCursor) = ic := by
      cases ic with
      | mk fn bid stmts st env =>
        simp only at hpre
        subst hpre
        cases st
        rfl
    rw [heq]
    exact .refl ic
  | cons w rest ih =>
    intro off ic tail hfi hbi hdrop hpre hpend
    let next : IRCursor :=
      { ic with stmts := rest.map (fun u : Int16 × VReg => .storeStack .b8 u.1 u.2) ++ tail
                st := ic.st.setMem (storeBytes ic.st.mem (ic.st.stackPtr + signExt16 w.1) .b8
                  (ic.st.vregs w.2)) }
    have hstep : IRStep ctx.target ic next := .plain hpre rfl rfl
    have hg0 : GuardedFuture ctx n.kont.site ic next :=
      GuardedFuture.single_checked (hpend 0 (by simp))
        ⟨hfi.symm ▸ hf, hbi, blk, by simpa [hfi, hbi] using hblk, hdrop⟩ hstep
    have hdrop' : next.stmts = blk.stmts.toList.drop (off + 1) := by
      have hm : (blk.stmts.toList.drop off).drop 1 = next.stmts := by
        rw [← hdrop, hpre]
        rfl
      simpa only [List.drop_drop] using hm.symm
    have hrest := ih (off + 1) next tail hfi hbi hdrop' rfl (fun i hi => by
      have hp := hpend (i + 1) (by simp [hi])
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hp)
    have hfin : { next with stmts := tail
                            st := next.st.setMem (packMemory next.st.mem next.st.stackPtr
                              (rest.map (fun u : Int16 × VReg => (u.1, next.st.vregs u.2)))) } =
        { ic with stmts := tail
                  st := ic.st.setMem (packMemory ic.st.mem ic.st.stackPtr
                    ((w :: rest).map (fun u : Int16 × VReg => (u.1, ic.st.vregs u.2)))) } := by
      cases ic with
      | mk fn bid stmts st env =>
        cases st
        rfl
    exact hg0.trans (hfin ▸ hrest)

private theorem pack_guardedFuture {ctx : LowerCtx} {n : LowerNode} {blk : Block}
    {ic : IRCursor} {call : CallSyntax} {pack : Pack} {rest : List Stmt}
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hdrop : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx)
    (hpre : ic.stmts = .stackAddr pack.ptr pack.base ::
      pack.stores.map (fun w => .storeStack .b8 w.1 w.2) ++
      .call call.dst call.label call.args :: rest)
    (hstoreptr : ∀ w ∈ pack.stores, w.2 ≠ pack.ptr)
    (hpend : LowerStructJoinReturn.allPendingNotAt ctx n.kont.site n.irLoc
      (pack.stores.length + 1) = true) :
    GuardedFuture ctx n.kont.site ic
      { ic with
        stmts := .call call.dst call.label call.args :: rest
        st := (ic.st.setVReg pack.ptr (ic.st.stackPtr + signExt16 pack.base)).setMem
          (packMemory ic.st.mem ic.st.stackPtr
            (pack.stores.map (fun w => (w.1, ic.st.vregs w.2)))) } := by
  let mid : IRCursor :=
    { ic with stmts := pack.stores.map (fun w => .storeStack .b8 w.1 w.2) ++
                .call call.dst call.label call.args :: rest
              st := ic.st.setVReg pack.ptr (ic.st.stackPtr + signExt16 pack.base) }
  have hstep0 : IRStep ctx.target ic mid := .plain hpre rfl rfl
  have hg0 : GuardedFuture ctx n.kont.site ic mid :=
    GuardedFuture.single_checked (allPendingNotAt_get hpend (k := 0) (by omega))
      ⟨hf, hb, blk, hblk, by simpa using hdrop⟩ hstep0
  have hdrop1 : mid.stmts = blk.stmts.toList.drop (n.irLoc.stmtIdx + 1) := by
    have hm : (blk.stmts.toList.drop n.irLoc.stmtIdx).drop 1 = mid.stmts := by
      rw [← hdrop, hpre]
      rfl
    simpa only [List.drop_drop] using hm.symm
  have hrest := packStores_guardedFuture hf (hb ▸ hblk) pack.stores (n.irLoc.stmtIdx + 1) mid
    (.call call.dst call.label call.args :: rest) rfl hb hdrop1 rfl (fun i hi => by
      have hp := allPendingNotAt_get hpend (k := i + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hp)
  have hmap : pack.stores.map (fun w => (w.1, mid.st.vregs w.2)) =
      pack.stores.map (fun w => (w.1, ic.st.vregs w.2)) := by
    apply List.map_congr_left
    intro w hw
    simp [mid, IRState.setVReg, hstoreptr w hw]
  simpa [mid, hmap] using hg0.trans hrest

/-- A packed scalar call suspends the caller's complete local continuation. -/
def checkSuspendedArgPackScalar (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .argPack && (checkedCall? ctx n).isSome &&
    match callSyntax? ctx n, siteMode? ctx n, n.succs with
    | some call, some none, [jc, jr] =>
      match call.pack, ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]? with
      | some pack, some c, some s =>
        LowerStructJoinReturn.allPendingNotAt ctx n.kont.site n.irLoc (pack.stores.length + 2) &&
        decide (suspendedLabel ctx c.irLoc.helperLabel? = true ∧
          c.kont = .direct none ∧ s.kont = n.kont ∧
          s.irLoc.helperLabel? = n.irLoc.helperLabel? ∧
          scalarizedOkLabel ctx c.irLoc.helperLabel? = false)
      | _, _, _ => false
    | _, _, _ => false

def checkSuspendedArgPackScalarWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .argPack && (checkedCallWith? tbl.modes ctx n).isSome &&
    match callSyntax? ctx n, siteMode? ctx n, n.succs with
    | some call, some none, [jc, jr] =>
      match call.pack, ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]? with
      | some pack, some c, some s =>
        LowerStructJoinReturn.allPendingNotAt ctx n.kont.site n.irLoc (pack.stores.length + 2) &&
        decide (tbl.suspendedLabel c.irLoc.helperLabel? = true ∧
          c.kont = .direct none ∧ s.kont = n.kont ∧
          s.irLoc.helperLabel? = n.irLoc.helperLabel? ∧
          tbl.scalarizedOkLabel c.irLoc.helperLabel? = false)
      | _, _, _ => false
    | _, _, _ => false

theorem checkSuspendedArgPackScalarWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkSuspendedArgPackScalarWith (buildABITables ctx) ctx n =
      checkSuspendedArgPackScalar ctx n := by
  unfold checkSuspendedArgPackScalarWith checkSuspendedArgPackScalar
  simp only [buildABITables, checkedCallWith?_buildModeTable]
  change (n.rule == .argPack && (checkedCall? ctx n).isSome &&
      match callSyntax? ctx n, siteMode? ctx n, n.succs with
      | some call, some none, [jc, jr] =>
        match call.pack, ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]? with
        | some pack, some c, some s =>
          LowerStructJoinReturn.allPendingNotAt ctx n.kont.site n.irLoc (pack.stores.length + 2) &&
          decide ((buildABITables ctx).suspendedLabel c.irLoc.helperLabel? = true ∧
            c.kont = .direct none ∧ s.kont = n.kont ∧
            s.irLoc.helperLabel? = n.irLoc.helperLabel? ∧
            (buildABITables ctx).scalarizedOkLabel c.irLoc.helperLabel? = false)
        | _, _, _ => false
      | _, _, _ => false) = _
  simp only [ABITables.suspendedLabel_build, ABITables.scalarizedOkLabel_build]

theorem checkSuspendedArgPackScalar_sound (ctx : LowerCtx) (n : LowerNode)
    (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkSuspendedArgPackScalar ctx n = true) : NodeSimulationABI ctx n := by
  unfold checkSuspendedArgPackScalar at h
  obtain ⟨hpre, hgate⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_, hchk⟩ := Bool.and_eq_true_iff.mp hpre
  obtain ⟨parsed, hparsed⟩ := Option.isSome_iff_exists.mp hchk
  have hsim : NodeSimulationWith abiK (ABIScratch ctx) ctx n := by
    apply checkedCall_sound_with (K := abiK) ctx n hn parsed hparsed
      (fun hk => ABIFramesScoped.length_le hk)
    intro x dst body env k ks cs ic caller ce jc jr tail c s call pack mode blk rest
      hcall hpack hmode hsucc hc hs hcmode hfunc hb hblk hstmts hprefix hstoreptr
      hcaller hstable hwait _ hk
    cases mode with
    | some _ => simp [hcall, hmode] at hgate
    | none =>
      cases tail with
      | cons _ _ => simp [hcall, hmode, hsucc] at hgate
      | nil =>
        simp only [hcall, hmode, hsucc, hpack, hc, hs, Bool.and_eq_true, decide_eq_true_eq] at hgate
        obtain ⟨hpendAll, hsusp, hckont, hskont, hslbl, hnotOk⟩ := hgate
        have hpendPack : LowerStructJoinReturn.allPendingNotAt ctx n.kont.site n.irLoc
            (pack.stores.length + 1) = true := (Bool.and_eq_true_iff.mp hpendAll).2
        have hfut : GuardedFuture ctx n.kont.site ic caller := by
          rw [hcaller]
          exact pack_guardedFuture hfunc hb hblk hstmts hprefix hstoreptr hpendPack
        have hcallerK : abiK ctx n x caller k ks cs :=
          ABIFramesScoped.transport hk hfut hstable
        have hguardCaller : ∀ l, Pending ctx s.kont.site l → ¬ l.AtCursor ctx.target caller := by
          rw [hskont]
          have hpc := allPendingNotAt_get hpendAll (k := pack.stores.length + 1) (by omega)
          apply pendingNotAt_sound hpc
          refine ⟨by simpa [IRLoc.func?, hcaller] using hfunc, by simpa [hcaller] using hb, blk,
            by simpa [hcaller] using hblk, ?_⟩
          have hd : (blk.stmts.toList.drop n.irLoc.stmtIdx).drop (pack.stores.length + 1) =
              .call call.dst call.label call.args :: rest := by
            rw [← hstmts, hprefix]
            simp
          simpa [hcaller, List.drop_drop] using hd.symm
        change ABIFramesScoped ctx x (modeOf ctx c.irLoc.helperLabel?) ce c.irLoc.helperLabel? c.kont _ _ _
        rw [hcmode, hckont]
        refine .scalarCall rfl hsusp hnotOk hwait.1 hs hguardCaller ?_ ?_
        · simpa [hslbl] using hwait.2.2
        · simpa [abiK, abiScopedK, hslbl, hskont] using hcallerK
  intro ks x ms ic cs hr hp
  exact hsim ks x ms ic cs hr hp.1

/-- A fallible hardware call (plain or argument-packed) suspends the caller's complete local continuation. -/
def checkFallibleCallLift (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (n.rule == .helperCall || n.rule == .argPack) && (checkedCall? ctx n).isSome &&
    match callSyntax? ctx n, siteMode? ctx n, n.succs with
    | some call, some (some _), [jc, jr, je] =>
      match call.pack, ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]?, ctx.cert.nodes[je]? with
      | some pack, some c, some ok, some err =>
        LowerStructJoinReturn.allPendingNotAt ctx n.kont.site n.irLoc (pack.stores.length + 3) &&
        pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, ok.irLoc.blockId, 0⟩ &&
        pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, err.irLoc.blockId, 0⟩ &&
        decide (suspendedLabel ctx c.irLoc.helperLabel? = true ∧
          c.kont = .direct none ∧ ok.kont = n.kont ∧ err.kont = n.kont ∧
          scalarizedOkLabel ctx c.irLoc.helperLabel? = false)
      | _, _, _, _ => false
    | _, _, _ => false

def checkFallibleCallLiftWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (n.rule == .helperCall || n.rule == .argPack) && (checkedCallWith? tbl.modes ctx n).isSome &&
    match callSyntax? ctx n, siteMode? ctx n, n.succs with
    | some call, some (some _), [jc, jr, je] =>
      match call.pack, ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]?, ctx.cert.nodes[je]? with
      | some pack, some c, some ok, some err =>
        LowerStructJoinReturn.allPendingNotAt ctx n.kont.site n.irLoc (pack.stores.length + 3) &&
        pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, ok.irLoc.blockId, 0⟩ &&
        pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, err.irLoc.blockId, 0⟩ &&
        decide (tbl.suspendedLabel c.irLoc.helperLabel? = true ∧
          c.kont = .direct none ∧ ok.kont = n.kont ∧ err.kont = n.kont ∧
          tbl.scalarizedOkLabel c.irLoc.helperLabel? = false)
      | _, _, _, _ => false
    | _, _, _ => false

theorem checkFallibleCallLiftWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkFallibleCallLiftWith (buildABITables ctx) ctx n = checkFallibleCallLift ctx n := by
  unfold checkFallibleCallLiftWith checkFallibleCallLift
  have hmodes : (buildABITables ctx).modes = buildModeTable ctx := rfl
  simp only [hmodes, checkedCallWith?_buildModeTable, ABITables.suspendedLabel_build,
    ABITables.scalarizedOkLabel_build]

theorem checkFallibleCallLift_sound (ctx : LowerCtx) (n : LowerNode)
    (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkFallibleCallLift ctx n = true) : NodeSimulationABI ctx n := by
  unfold checkFallibleCallLift at h
  obtain ⟨hpre, hgate⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_, hchk⟩ := Bool.and_eq_true_iff.mp hpre
  obtain ⟨parsed, hparsed⟩ := Option.isSome_iff_exists.mp hchk
  have hsim : NodeSimulationWith abiK (ABIScratch ctx) ctx n := by
    apply checkedCall_sound_with (K := abiK) ctx n hn parsed hparsed
      (fun hk => ABIFramesScoped.length_le hk)
    intro x dst body env k ks cs ic caller ce jc jr tail c s call pack mode blk rest
      hcall hpack hmode hsucc hc hs hcmode hfunc hb hblk hstmts hprefix hstoreptr
      hcaller hstable hwait houtPtr hk
    cases mode with
    | none => simp [hcall, hmode] at hgate
    | some sg =>
      obtain ⟨je, err, rfl, herr, hwf⟩ := hwait
      simp only [hcall, hmode, hsucc, hpack, hc, hs, herr, Bool.and_eq_true,
        decide_eq_true_eq] at hgate
      obtain ⟨⟨⟨hpendAll, hpendOk⟩, hpendErr⟩, hsusp, hckont, hokKont, herrKont, hnotOk⟩ := hgate
      have hpendPack : LowerStructJoinReturn.allPendingNotAt ctx n.kont.site n.irLoc
          (pack.stores.length + 1) = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hpendAll).2).2
      have hfut : GuardedFuture ctx n.kont.site ic caller := by
        rw [hcaller]
        exact pack_guardedFuture hfunc hb hblk hstmts hprefix hstoreptr hpendPack
      have hcallerK : abiK ctx n x caller k ks cs :=
        ABIFramesScoped.transport hk hfut hstable
      have hguardCaller : ∀ l, Pending ctx n.kont.site l → ¬ l.AtCursor ctx.target caller := by
        have hpc := allPendingNotAt_get hpendAll (k := pack.stores.length + 1) (by omega)
        apply pendingNotAt_sound hpc
        refine ⟨by simpa [IRLoc.func?, hcaller] using hfunc, by simpa [hcaller] using hb, blk,
          by simpa [hcaller] using hblk, ?_⟩
        have hd : (blk.stmts.toList.drop n.irLoc.stmtIdx).drop (pack.stores.length + 1) =
            .call call.dst call.label call.args :: rest := by
          rw [← hstmts, hprefix]
          simp
        simpa [hcaller, List.drop_drop] using hd.symm
      have hrestNil : rest = [] := by
        obtain ⟨_, _, rest', _, _, _, _, _, _, _, _, _, _, hcs, _, _, _, _, _, _, _, _, _, _,
          hrest', _⟩ := hwf
        rw [hcaller] at hcs
        exact (List.cons.inj hcs).2.trans hrest'
      have hguardCr : ∀ l, Pending ctx n.kont.site l →
          ∀ u : IRCursor, u.func = caller.func → u.bid = caller.bid → u.stmts = [] →
            ¬ l.AtCursor ctx.target u := by
        intro l hl u huf hub hus
        have hpc := allPendingNotAt_get hpendAll (k := pack.stores.length + 2) (by omega)
        apply pendingNotAt_sound hpc _ l hl
        refine ⟨by simpa [IRLoc.func?, huf, hcaller] using hfunc, by simpa [hub, hcaller] using hb, blk,
          by simpa [huf, hub, hcaller] using hblk, ?_⟩
        have hd : (blk.stmts.toList.drop n.irLoc.stmtIdx).drop (pack.stores.length + 2) = [] := by
          rw [← hstmts, hprefix, hrestNil]
          simp
        simpa [hus, List.drop_drop] using hd.symm
      have hguardOk : ∀ l, Pending ctx n.kont.site l →
          ∀ (b : Block) (u : IRCursor), u.func = caller.func → u.bid = s.irLoc.blockId →
            findBlock? caller.func.blocks.toList s.irLoc.blockId = some b →
            u.stmts = b.stmts.toList → ¬ l.AtCursor ctx.target u := by
        intro l hl b u huf hub hfind hus
        apply pendingNotAt_sound hpendOk _ l hl
        exact ⟨by simpa [IRLoc.func?, huf, hcaller] using hfunc, hub, b,
          by simpa [huf, hub] using hfind, by simpa using hus⟩
      have hguardErr : ∀ l, Pending ctx n.kont.site l →
          ∀ (b : Block) (u : IRCursor), u.func = caller.func → u.bid = err.irLoc.blockId →
            findBlock? caller.func.blocks.toList err.irLoc.blockId = some b →
            u.stmts = b.stmts.toList → ¬ l.AtCursor ctx.target u := by
        intro l hl b u huf hub hfind hus
        apply pendingNotAt_sound hpendErr _ l hl
        exact ⟨by simpa [IRLoc.func?, huf, hcaller] using hfunc, hub, b,
          by simpa [huf, hub] using hfind, by simpa using hus⟩
      change ABIFramesScoped ctx x (modeOf ctx c.irLoc.helperLabel?) ce c.irLoc.helperLabel? c.kont _ _ _
      rw [hcmode, hckont]
      exact .fallibleCall rfl hsusp hnotOk hwf (houtPtr sg rfl) hokKont herrKont
        hguardCaller hguardCr hguardOk hguardErr hcallerK
  intro ks x ms ic cs hr hp
  exact hsim ks x ms ic cs hr hp.1

def checkScalarizedOkPrefix (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .helperCall && match n.srcCode, n.succs with
  | .letBind dst (.app fn args) _, [jc, jr] => Id.run do
    let some decl := findDecl ctx.source fn | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some b := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let .call rd lbl regs :: _ := b.stmts.toList.drop n.irLoc.stmtIdx | return false
    let some hf := findHelper? ctx.target.helpers.toList lbl | return false
    let some cb := findBlock? hf.blocks.toList 0 | return false
    let some zeros := zeroPrefix? hf cb.stmts.toList | return false
    let some c := ctx.cert.nodes[jc]? | return false
    let some s := ctx.cert.nodes[jr]? | return false
    let some rs := argumentReps n.varMap args regs.toList | return false
    let some sm := bindReps [] decl.params rs | return false
    let some im := bindReps [] hf.params.toList (regs.toList.map VarRep.reg) | return false
    return ctx.cert.helpers.toList.any (fun hb =>
      decide (hb.declName = fn ∧ hb.helperLabel = lbl ∧ hb.entryNode = jc)) &&
      decide (hf.isEntry = false ∧ decl.params.length = args.length ∧ regs.size = hf.params.size ∧
      c.srcCode = decl.body ∧ c.irLoc = ⟨some lbl, 0, zeros.length⟩ ∧
      (c.callDepth? = none ∨ c.callDepth? = n.callDepth?.map (· + 1)) ∧
      c.jpMap = [] ∧ c.kont.site = none ∧ Flow n s ∧
      scalarizedOkResumeSafe ctx n s dst rd
        (scalarizedOkBoolLabel ctx c.irLoc.helperLabel?)
        (scalarizedOkErasedLabel ctx c.irLoc.helperLabel?)
        (scalarizedOkUnitLabel ctx c.irLoc.helperLabel?)
        (scalarizedOkUnitAnyLabel ctx c.irLoc.helperLabel?) ∧
      (∀ p ∈ decl.params, ∃ e ∈ c.varMap, e.1 = p) ∧
      (∀ p ∈ n.varMap, p.1 ≠ dst → p ∈ s.varMap) ∧ n.jpMap = s.jpMap) &&
      c.varMap.all (fun p => match sm.lookup? p.1 with
        | some sr => repMatchesMap im p.2 sr
        | none => false)
  | _, _ => false

def checkScalarizedOkCallABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkScalarizedOkPrefix ctx n &&
    match n.succs, n.irLoc.func? ctx.target with
    | jc :: _, some f =>
      match ctx.cert.nodes[jc]?, findBlock? f.blocks.toList n.irLoc.blockId with
      | some c, some blk =>
        decide (modeOf ctx c.irLoc.helperLabel? = none) &&
        (match blk.stmts.toList.drop n.irLoc.stmtIdx with
        | .call rd _ _ :: _ => returnProtected (modeOf ctx n.irLoc.helperLabel?) rd
        | _ => false)
      | _, _ => false
    | _, _ => false

def checkScalarizedOkResume (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc && (  checkScalarizedOkCallABI ctx n &&
    match n.succs, n.irLoc.func? ctx.target with
    | [jc, jr], some f =>
      match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]?, findBlock? f.blocks.toList n.irLoc.blockId with
      | some c, some s, some blk =>
        match blk.stmts.toList.drop n.irLoc.stmtIdx with
        | .call _ lbl _ :: _ => decide (
            scalarizedOkLabel ctx c.irLoc.helperLabel? = true ∧
            c.kont = .direct none ∧ s.kont = n.kont ∧ zeroReservations ctx lbl = [])
        | _ => false
      | _, _, _ => false
    | _, _ => false)

def checkScalarizedOkPrefixWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .helperCall && match n.srcCode, n.succs with
  | .letBind dst (.app fn args) _, [jc, jr] => Id.run do
    let some decl := findDecl ctx.source fn | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some b := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let .call rd lbl regs :: _ := b.stmts.toList.drop n.irLoc.stmtIdx | return false
    let some hf := findHelper? ctx.target.helpers.toList lbl | return false
    let some cb := findBlock? hf.blocks.toList 0 | return false
    let some zeros := zeroPrefix? hf cb.stmts.toList | return false
    let some c := ctx.cert.nodes[jc]? | return false
    let some s := ctx.cert.nodes[jr]? | return false
    let some rs := argumentReps n.varMap args regs.toList | return false
    let some sm := bindReps [] decl.params rs | return false
    let some im := bindReps [] hf.params.toList (regs.toList.map VarRep.reg) | return false
    return ctx.cert.helpers.toList.any (fun hb =>
      decide (hb.declName = fn ∧ hb.helperLabel = lbl ∧ hb.entryNode = jc)) &&
      decide (hf.isEntry = false ∧ decl.params.length = args.length ∧ regs.size = hf.params.size ∧
      c.srcCode = decl.body ∧ c.irLoc = ⟨some lbl, 0, zeros.length⟩ ∧
      (c.callDepth? = none ∨ c.callDepth? = n.callDepth?.map (· + 1)) ∧
      c.jpMap = [] ∧ c.kont.site = none ∧ Flow n s ∧
      scalarizedOkResumeSafe ctx n s dst rd
        (tbl.scalarizedOkBoolLabel c.irLoc.helperLabel?)
        (tbl.scalarizedOkErasedLabel c.irLoc.helperLabel?)
        (tbl.scalarizedOkUnitLabel c.irLoc.helperLabel?)
        (tbl.scalarizedOkUnitAnyLabel c.irLoc.helperLabel?) ∧
      (∀ p ∈ decl.params, ∃ e ∈ c.varMap, e.1 = p) ∧
      (∀ p ∈ n.varMap, p.1 ≠ dst → p ∈ s.varMap) ∧ n.jpMap = s.jpMap) &&
      c.varMap.all (fun p => match sm.lookup? p.1 with
        | some sr => repMatchesMap im p.2 sr
        | none => false)
  | _, _ => false

theorem checkScalarizedOkPrefixWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkScalarizedOkPrefixWith (buildABITables ctx) ctx n =
      checkScalarizedOkPrefix ctx n := by
  unfold checkScalarizedOkPrefixWith checkScalarizedOkPrefix
  simp only [ABITables.scalarizedOkBoolLabel_build, ABITables.scalarizedOkErasedLabel_build,
    ABITables.scalarizedOkUnitLabel_build, ABITables.scalarizedOkUnitAnyLabel_build]

def checkScalarizedOkCallABIWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkScalarizedOkPrefixWith tbl ctx n &&
    match n.succs, n.irLoc.func? ctx.target with
    | jc :: _, some f =>
      match ctx.cert.nodes[jc]?, findBlock? f.blocks.toList n.irLoc.blockId with
      | some c, some blk =>
        decide (tbl.modeOf c.irLoc.helperLabel? = none) &&
        (match blk.stmts.toList.drop n.irLoc.stmtIdx with
        | .call rd _ _ :: _ => returnProtected (tbl.modeOf n.irLoc.helperLabel?) rd
        | _ => false)
      | _, _ => false
    | _, _ => false

theorem checkScalarizedOkCallABIWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkScalarizedOkCallABIWith (buildABITables ctx) ctx n =
      checkScalarizedOkCallABI ctx n := by
  unfold checkScalarizedOkCallABIWith checkScalarizedOkCallABI
  simp only [checkScalarizedOkPrefixWith_build, ABITables.modeOf_build]

def checkScalarizedOkResumeWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc && (checkScalarizedOkCallABIWith tbl ctx n &&
    match n.succs, n.irLoc.func? ctx.target with
    | [jc, jr], some f =>
      match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]?, findBlock? f.blocks.toList n.irLoc.blockId with
      | some c, some s, some blk =>
        match blk.stmts.toList.drop n.irLoc.stmtIdx with
        | .call _ lbl _ :: _ => decide (
            tbl.scalarizedOkLabel c.irLoc.helperLabel? = true ∧
            c.kont = .direct none ∧ s.kont = n.kont ∧ zeroReservations ctx lbl = [])
        | _ => false
      | _, _, _ => false
    | _, _ => false)

theorem checkScalarizedOkResumeWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkScalarizedOkResumeWith (buildABITables ctx) ctx n =
      checkScalarizedOkResume ctx n := by
  unfold checkScalarizedOkResumeWith checkScalarizedOkResume
  simp only [checkScalarizedOkCallABIWith_build, ABITables.scalarizedOkLabel_build]

theorem checkScalarizedOkResume_sound (ctx : LowerCtx) (n : LowerNode)
    (hABI : checkScalarizedOkResume ctx n = true) : NodeSimulationABI ctx n := by
  obtain ⟨hguard, hABI⟩ := Bool.and_eq_true_iff.mp hABI
  obtain ⟨hABI, hgate⟩ := Bool.and_eq_true_iff.mp hABI
  obtain ⟨h, hextra⟩ := Bool.and_eq_true_iff.mp hABI
  simp only [checkScalarizedOkPrefix, Bool.and_eq_true] at h
  obtain ⟨hrule, h⟩ := h
  split at h
  all_goals try contradiction
  next dst fn args body jc jr hcode hsucc =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i decl hdecl
    split at h
    all_goals try contradiction
    rename_i f hf
    split at h
    all_goals try contradiction
    rename_i b hblk
    split at h
    all_goals try contradiction
    rename_i rd lbl regs rest hcall
    split at h
    all_goals try contradiction
    rename_i callee hhelper
    split at h
    all_goals try contradiction
    rename_i cb hcb
    split at h
    all_goals try contradiction
    rename_i zeros hzeros
    split at h
    all_goals try contradiction
    rename_i c hc
    split at h
    all_goals try contradiction
    rename_i s hs
    split at h
    all_goals try contradiction
    rename_i rs hrs
    split at h
    all_goals try contradiction
    rename_i sm hsm
    split at h
    all_goals try contradiction
    rename_i im him
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨_, _, harity, hsize, hbody, hloc, hdepth, hj, hcsite, hflow, hresume, _⟩, hv⟩ := h
    have hextra' : modeOf ctx c.irLoc.helperLabel? = none ∧
        (∀ sg r, modeOf ctx n.irLoc.helperLabel? = some sg → rd = some r → sg.out ≠ r) := by
      have he : modeOf ctx c.irLoc.helperLabel? = none ∧
          returnProtected (modeOf ctx n.irLoc.helperLabel?) rd = true := by
        simpa [hsucc, hf, hblk, hc, hcall, Bool.and_eq_true] using hextra
      exact ⟨he.1, returnProtected_sound he.2⟩
    have hg : scalarizedOkLabel ctx c.irLoc.helperLabel? = true ∧
        c.kont = .direct none ∧ s.kont = n.kont ∧
        zeroReservations ctx lbl = [] := by
      simpa [hsucc, hc, hs, hf, hblk, hcall, decide_eq_true_eq] using hgate
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, he, hk, hd, hfunc, hb,
      ⟨blk, hblock, hstmts⟩, hm, hh, hsp, hro, hvars, hjps⟩ := hrel
    have hff : f = ic.func := Option.some.inj (hf.symm.trans hfunc)
    subst f
    rw [← hb, hblock] at hblk
    have heq : b = blk := (Option.some.inj hblk).symm
    subst b
    have hcall' := hstmts.trans hcall
    obtain ⟨vs, heval, hvs⟩ := arguments_sound_ex hvars hrs
    obtain ⟨e', hbind, he'⟩ := bind_source_ex ic.st (e := MonoEnv.empty)
      (fun _ _ hnil => by simp [VarMap.lookup?] at hnil) hvs hsm
    have happ : evalRhs ctx.source ctx.rodata env mc (.app fn args) =
        .call decl.body e' := by
      simp only [evalRhs, heval, hdecl, hbind]
    have hrest : rest = blk.stmts.toList.drop s.irLoc.stmtIdx := by
      rw [hresume.2.1]
      simp [List.drop_add_one_eq_tail_drop, hcall]
    have hresumeDepth : ∀ d, s.callDepth? = some d → ks.length = d := by
      intro d heq
      rcases hresume.2.2.1 with hz | hz
      · simp [hz] at heq
      · exact hd d (hz ▸ heq)
    have hwait : ScalarizedOkWait ctx x dst body env ⟨jr, rd⟩ ic ks.length
        (scalarizedOkBoolLabel ctx c.irLoc.helperLabel?)
        (scalarizedOkErasedLabel ctx c.irLoc.helperLabel?)
        (scalarizedOkUnitLabel ctx c.irLoc.helperLabel?)
        (scalarizedOkUnitAnyLabel ctx c.irLoc.helperLabel?) := by
      refine ⟨lbl, regs, rest, s, hcall', hs, ?_, ?_, ?_, ⟨blk, hblock, hrest⟩,
        hsp, hro, ?_, ?_, hresumeDepth, ?_, ?_⟩
      · simpa [scalarizedOkResumeSafe, hcode] using hresume.1
      · simpa [hresume.2.1, IRLoc.func?] using hfunc
      · simpa [hresume.2.1] using hb.symm
      · intro p hp heq
        have hvp := hresume.2.2.2.2.2.1 p hp
        simp only [heq, ↓reduceIte] at hvp
        exact hvars p hvp
      · exact jp_subset hresume.2.2.2.1 hjps
      · intro p hp heq
        simpa only [heq, ↓reduceIte] using hresume.2.2.2.2.2.1 p hp
      · intro r hr
        have hr' : rd = some r := hr
        exact hresume.2.2.2.2.2.2 r (by simp [hr'])
    have hz : zeros = [] := by
      have hz' := hg.2.2.2
      simpa [zeroReservations, hhelper, hcb, hzeros] using hz'
    let ci := calleeInit ic callee cb regs
    let ce := zeroCursor ci zeros
    have hzrun : IRSegs ctx.target ci ce := zeroPrefix_run _ _ _ (by
      simpa [ci, calleeInit] using hzeros)
    have hzmem : MemAgreeOutside x.privateRegion mc.mem ce.st.mem :=
      by simpa [ce, hz, zeroCursor, zeroState, ci, calleeInit, initFuncIRState, packMemory] using hm
    have hk' : abiK ctx c x ce (.call dst body env :: k)
        (⟨jr, rd⟩ :: ks) (ic :: cs) := by
      change ABIFramesScoped ctx x (modeOf ctx c.irLoc.helperLabel?) _ c.irLoc.helperLabel? c.kont _ _ _
      rw [hextra'.1, hg.2.1]
      refine .okCall rfl hg.1 hwait hs ?_ ?_ ?_
      · rw [hg.2.2.1]
        exact pendingNotAt_sound hguard ⟨hfunc, hb, blk, hblock, hstmts⟩
      · simpa [hresume.2.1] using hextra'.2
      · simpa [abiK, abiScopedK, hresume.2.1, hg.2.2.1] using hk
    subst ms
    rw [he, hcode]
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep
    · intro code' env' k' mc' hstep
      cases hstep with
      | letVal heq => cases happ.symm.trans heq
      | letCall heq =>
        cases happ.symm.trans heq
        refine ⟨jc, by simp [LowerCtx.succsOf, hsucc], c, ⟨jr, rd⟩ :: ks,
          ce, ic :: cs, hc,
          .step (.push hcall' hhelper (by simpa using hsize) hcb) (StackSegs.of_segs hzrun _), ?_⟩
        refine ⟨_, _, _, _, rfl, hbody.symm, hk', ?_, ?_, ?_,
          ⟨cb, hcb, ?_⟩, ?_, hh, ?_, ?_, ?_, ?_⟩
        · intro d heq
          rcases hdepth with hz | hz
          · simp [hz] at heq
          · cases hn : n.callDepth? with
            | none => simp [hz, hn] at heq
            | some depth =>
              simp only [hn, Option.map_some] at hz
              have hdd := Option.some.inj (hz.symm.trans heq)
              simp [List.length_cons, hd depth hn, hdd]
        · simpa [hloc, IRLoc.func?, ce, zeroCursor, ci, calleeInit] using hhelper
        · simp [hloc, ce, zeroCursor, ci, calleeInit]
        · simp [hloc, ce, zeroCursor, ci, calleeInit]
        · exact hzmem
        · simpa [ce, zeroCursor, ci, List.length_cons] using calleeInit_depth ic callee cb regs x ks.length hsp
        · simpa [ce, zeroCursor, zeroState, ci, calleeInit, initFuncIRState] using hro
        · intro p hp
          have hvp := hv p hp
          cases hsm' : sm.lookup? p.1 with
          | none => simp [hsm'] at hvp
          | some sr =>
            simp only [hsm'] at hvp
            obtain ⟨v, hvv, hmv⟩ := he' p.1 sr hsm'
            refine ⟨v, hvv, ?_⟩
            apply repMatchesMap_transport (im := im) ?_ p.2 sr v hvp hmv
            intro r s hrs'
            have hi := bind_regs ic.st
              { vregs := fun _ => 0, mem := ic.st.mem,
                stackPtr := ic.st.stackPtr + 4096,
                rodataBase := ic.st.rodataBase, rodataBytes := ic.st.rodataBytes }
              (m := []) (ps := callee.params.toList)
              (rs := regs.toList.map VarRep.reg) (by
                intro reg
                rfl) him r
            simpa [ce, zeroCursor, zeroState, ci, calleeInit, initFuncIRState,
              List.map_map, Function.comp_def, hrs', word] using hi
        · rw [hj]
          exact JpEnvRel.nil _ _ _




end LeanSVM.Compiler.LowerABIEndToEnd
