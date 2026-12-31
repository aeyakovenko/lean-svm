/-
  LeanSVM.Compiler.LowerControl
  The control-flow rule
  checker `checkControl` with `RuleSound` proof. It validates four lowering forms:
  dynamic `cases` on a register scrutinee (`Term.br` / `Term.brCmpImm`), static constructor
  selection on a `ctorTag` representation (zero IR steps), join-point declaration `jp`, and
  join-point jump `jmp` (parallel block-parameter binding).
-/
import LeanSVM.Compiler.LowerBoolMaterialize
import LeanSVM.Compiler.LowerEdgeFast
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerControl

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerHelpers

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-! ## 1. Pure helper lemmas -/

theorem lookup_mem {m : VarMap} {x : MonoVar} {r : VarRep} (h : m.lookup? x = some r) :
    (x, r) ∈ m := by
  unfold VarMap.lookup? at h
  obtain ⟨p, hp, heq⟩ := Option.map_eq_some_iff.mp h
  have hp' := List.mem_of_find?_eq_some hp
  have hx : p.1 = x := by simpa using List.find?_some hp
  have hpe : p = (x, r) := Prod.ext hx heq
  exact hpe ▸ hp'

theorem notMem_of_contains {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α}
    (h : l.contains a = false) : a ∉ l := by
  intro hm
  have := List.contains_iff_mem.mpr hm
  rw [h] at this
  cases this

/-- Reading a block parameter after the parallel binding yields the matching argument value. -/
theorem bpv_zip (f : VReg → UInt64) : ∀ (bp ar : List VReg) (st : IRState),
    listNoDup bp = true → ∀ b a, (b, a) ∈ bp.zip ar →
    (bindParallelVals st (bp.zip (ar.map f))).vregs b = f a := by
  intro bp
  induction bp with
  | nil =>
    intro ar st _ b a hm
    simp at hm
  | cons p bp ih =>
    intro ar st hnd b a hm
    cases ar with
    | nil => simp at hm
    | cons a0 ar =>
      simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
      obtain ⟨hNotIn, hRest⟩ := hnd
      simp only [List.map_cons, List.zip_cons_cons, bindParallelVals]
      rcases List.mem_cons.mp (List.zip_cons_cons ▸ hm) with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have hNot : ∀ p' u', (p', u') ∈ bp.zip (ar.map f) → p' ≠ b := by
          intro p' u' hmem heq
          subst heq
          exact notMem_of_contains hNotIn (List.of_mem_zip hmem).1
        rw [bindParallelVals_vregs_not_mem _ _ _ hNot, IRState.setVReg_same]
      · exact ih ar _ hRest b a h

theorem matches_bpv (rep : VarRep) (v : MonoVal) : ∀ (bs : List (VReg × UInt64)) (st : IRState),
    (∀ q ∈ bs, avoids q.1 rep = true) → rep.Matches st v →
    rep.Matches (bindParallelVals st bs) v := by
  intro bs
  induction bs with
  | nil =>
    intro st _ hm
    exact hm
  | cons q bs ih =>
    intro st hav hm
    have h1 := action_preserves (.imm q.1 q.2) st rep v (hav q (List.mem_cons_self ..)) hm
    exact ih _ (fun q' hq' => hav q' (List.mem_cons_of_mem _ hq')) h1

theorem matches_bbp {rep : VarRep} {v : MonoVal} (params args : Array VReg) (st : IRState)
    (h : ∀ pr ∈ params.toList, avoids pr rep = true) (hm : rep.Matches st v) :
    rep.Matches (bindBlockParams params args st) v :=
  matches_bpv rep v _ st (fun q hq => h q.1 (List.of_mem_zip hq).1) hm

theorem jp_bpv {ctx : LowerCtx} {roots : List (MonoVar × Nat)} {jps : List (MonoVar × MonoJp)} :
    ∀ (bs : List (VReg × UInt64)) (st : IRState), (∀ q ∈ bs, jpProtected ctx q.1 roots) →
    JpEnvRel ctx roots jps st → JpEnvRel ctx roots jps (bindParallelVals st bs) := by
  intro bs
  induction bs with
  | nil =>
    intro st _ h
    exact h
  | cons q bs ih =>
    intro st hp h
    exact ih _ (fun q' hq' => hp q' (List.mem_cons_of_mem _ hq'))
      (jp_write (hp q (List.mem_cons_self ..)) h q.2)

theorem jp_bbp {ctx : LowerCtx} {roots : List (MonoVar × Nat)} {jps : List (MonoVar × MonoJp)}
    {st : IRState} (params args : Array VReg) (hp : ∀ pr ∈ params.toList, jpProtected ctx pr roots)
    (h : JpEnvRel ctx roots jps st) : JpEnvRel ctx roots jps (bindBlockParams params args st) :=
  jp_bpv _ st (fun q hq => hp q.1 (List.of_mem_zip hq).1) h

theorem bindAll_not_mem {x : MonoVar} : ∀ (ps : List MonoVar) (xs : List MonoVal) (e e' : MonoEnv),
    bindAll e ps xs = some e' → x ∉ ps → e'.vars x = e.vars x := by
  intro ps
  induction ps with
  | nil =>
    intro xs e e' h _
    cases xs with
    | nil =>
      simp only [bindAll, Option.some.injEq] at h
      subst h
      rfl
    | cons _ _ => simp [bindAll] at h
  | cons p ps ih =>
    intro xs e e' h hnm
    cases xs with
    | nil => simp [bindAll] at h
    | cons y xs =>
      have h' : bindAll (e.bind p y) ps xs = some e' := h
      have hxp : x ≠ p := fun he => hnm (he ▸ List.mem_cons_self ..)
      have hxs : x ∉ ps := fun he => hnm (List.mem_cons_of_mem _ he)
      rw [ih xs _ e' h' hxs]
      simp [MonoEnv.bind, hxp]

theorem bindAll_length : ∀ (ps : List MonoVar) (xs : List MonoVal) (e e' : MonoEnv),
    bindAll e ps xs = some e' → ps.length = xs.length := by
  intro ps
  induction ps with
  | nil =>
    intro xs e e' h
    cases xs with
    | nil => rfl
    | cons _ _ => simp [bindAll] at h
  | cons p ps ih =>
    intro xs e e' h
    cases xs with
    | nil => simp [bindAll] at h
    | cons y xs => exact congrArg Nat.succ (ih xs _ e' h)

/-- Binder entries `(ps[i], fields[i])` of a static fold are matched by the bound fields. -/
theorem bindAll_zip_matches {st : IRState} : ∀ (ps : List MonoVar) (fs : List VarRep)
    (vs : List MonoVal) (e e' : MonoEnv), bindAll e ps vs = some e' → listNoDup ps = true →
    VarRep.MatchesList st fs vs → ∀ x r, (x, r) ∈ ps.zip fs →
    ∃ v, e'.vars x = some v ∧ r.Matches st v := by
  intro ps
  induction ps with
  | nil =>
    intro fs vs e e' _ _ _ x r hm
    simp at hm
  | cons p ps ih =>
    intro fs vs e e' h hnd hml x r hm
    cases fs with
    | nil => simp at hm
    | cons f fs =>
      cases vs with
      | nil => simp [VarRep.MatchesList] at hml
      | cons y vs =>
        have h' : bindAll (e.bind p y) ps vs = some e' := h
        simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
        rcases List.mem_cons.mp (List.zip_cons_cons ▸ hm) with hh | hh
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
          refine ⟨y, ?_, hml.1⟩
          rw [bindAll_not_mem ps vs _ e' h' (notMem_of_contains hnd.1)]
          simp [MonoEnv.bind]
        · exact ih fs vs _ e' h' hnd.2 hml.2 x r hh

/-- Parallel block-parameter binding and join-point parameter binding agree index-wise. -/
theorem bind_regs (f : VReg → UInt64) : ∀ (ps : List MonoVar) (bp ar : List VReg) (st : IRState)
    (e e' : MonoEnv), bindAll e ps ((ar.map f).map MonoVal.scalar) = some e' →
    listNoDup ps = true → listNoDup bp = true → ∀ x b, (x, b) ∈ ps.zip bp →
    ∃ w, e'.vars x = some (.scalar w) ∧ (bindParallelVals st (bp.zip (ar.map f))).vregs b = w := by
  intro ps
  induction ps with
  | nil =>
    intro bp ar st e e' _ _ _ x b hm
    simp at hm
  | cons p ps ih =>
    intro bp ar st e e' h hnp hnb x b hm
    cases bp with
    | nil => simp at hm
    | cons b0 bp =>
      cases ar with
      | nil => simp [bindAll] at h
      | cons a0 ar =>
        have h' : bindAll (e.bind p (.scalar (f a0))) ps ((ar.map f).map MonoVal.scalar) =
            some e' := h
        simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hnp hnb
        simp only [List.map_cons, List.zip_cons_cons, bindParallelVals]
        rcases List.mem_cons.mp (List.zip_cons_cons ▸ hm) with hh | hh
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
          refine ⟨f a0, ?_, ?_⟩
          · rw [bindAll_not_mem ps _ _ e' h' (notMem_of_contains hnp.1)]
            simp [MonoEnv.bind]
          · have hNot : ∀ p' u', (p', u') ∈ bp.zip (ar.map f) → p' ≠ b := by
              intro p' u' hmem heq
              subst heq
              exact notMem_of_contains hnb.1 (List.of_mem_zip hmem).1
            rw [bindParallelVals_vregs_not_mem _ _ _ hNot, IRState.setVReg_same]
        · exact ih bp ar _ _ e' h' hnp.2 hnb.2 x b hh

theorem matchesList_regs {st : IRState} : ∀ (ar : List VReg) (vs : List MonoVal),
    VarRep.MatchesList st (ar.map VarRep.reg) vs → vs = (ar.map st.vregs).map MonoVal.scalar := by
  intro ar
  induction ar with
  | nil =>
    intro vs h
    cases vs with
    | nil => rfl
    | cons _ _ => simp [VarRep.MatchesList] at h
  | cons a ar ih =>
    intro vs h
    cases vs with
    | nil => simp [VarRep.MatchesList] at h
    | cons y vs =>
      obtain ⟨h1, h2⟩ := h
      cases y with
      | scalar w =>
        have hw : st.vregs a = w := h1
        simp [hw, ih vs h2]
      | nat _ => exact absurd h1 (by simp [VarRep.Matches])
      | ctor _ _ => exact absurd h1 (by simp [VarRep.Matches])
      | erased => exact absurd h1 (by simp [VarRep.Matches])

theorem matchesList_length {st : IRState} : ∀ (fs : List VarRep) (vs : List MonoVal),
    VarRep.MatchesList st fs vs → fs.length = vs.length := by
  intro fs
  induction fs with
  | nil =>
    intro vs h
    cases vs with
    | nil => rfl
    | cons _ _ => simp [VarRep.MatchesList] at h
  | cons f fs ih =>
    intro vs h
    cases vs with
    | nil => simp [VarRep.MatchesList] at h
    | cons y vs => exact congrArg Nat.succ (ih vs h.2)

theorem checkFields_length (m : VarMap) : ∀ (args : List MonoAtom) (fs : List VarRep),
    checkFields m args fs = true → args.length = fs.length := by
  intro args
  induction args with
  | nil =>
    intro fs h
    cases fs with
    | nil => rfl
    | cons _ _ => simp [checkFields] at h
  | cons a args ih =>
    intro fs h
    cases fs with
    | nil => simp [checkFields] at h
    | cons r fs => exact congrArg Nat.succ (ih fs (Bool.and_eq_true_iff.mp h).2)

/-- Field validation (as in `LowerLayout`) yields the evaluated atoms. -/
theorem fields_sound' {m : VarMap} {env : MonoEnv} {st : IRState}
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

theorem zip_fst_snd {α β : Type} : ∀ (l : List (α × β)), (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  intro l
  induction l with
  | nil => rfl
  | cons p l ih => simp [ih]

theorem noRet_noHalt {m : MonoProgram} {ro : MonoRodata} {code : MonoCode} {env : MonoEnv}
    {k : MonoKont} {mc : MonoMach} {y : Output} (h : ∀ v, code ≠ .ret v) :
    ¬ MonoStep m ro (.running code env k mc) (.halted y) := by
  intro hs
  cases hs
  exact h _ rfl

/-! ## 2. IR jump edges -/

/-- Block `tgt` of the function designated by `n.irLoc`. -/
def blockAt (ctx : LowerCtx) (n : LowerNode) (tgt : BlockId) : Option Block :=
  match n.irLoc.func? ctx.target with
  | none => none
  | some f => findBlock? f.blocks.toList tgt

/-- Runtime form of `blockAt`: scans `f.blocks` directly without allocating `f.blocks.toList`. -/
def blockAtFast (ctx : LowerCtx) (n : LowerNode) (tgt : BlockId) : Option Block :=
  match n.irLoc.func? ctx.target with
  | none => none
  | some f => LowerEdgeFast.findBlockArr f.blocks tgt

@[csimp] theorem blockAt_eq_fast : @blockAt = @blockAtFast := by
  funext ctx n tgt
  unfold blockAt blockAtFast
  simp only [LowerEdgeFast.findBlockArr_eq]

/-- Terminator of the block of `n`, provided `n` sits at the end of its statements. -/
def termAt (ctx : LowerCtx) (n : LowerNode) : Option Term :=
  match n.irLoc.func? ctx.target with
  | none => none
  | some f =>
    match findBlock? f.blocks.toList n.irLoc.blockId with
    | none => none
    | some blk => if blk.stmts.size ≤ n.irLoc.stmtIdx then some blk.term else none

/-- Runtime form of `termAt`: scans `f.blocks` directly without allocating `f.blocks.toList`. -/
def termAtFast (ctx : LowerCtx) (n : LowerNode) : Option Term :=
  match n.irLoc.func? ctx.target with
  | none => none
  | some f =>
    match LowerEdgeFast.findBlockArr f.blocks n.irLoc.blockId with
    | none => none
    | some blk => if blk.stmts.size ≤ n.irLoc.stmtIdx then some blk.term else none

@[csimp] theorem termAt_eq_fast : @termAt = @termAtFast := by
  funext ctx n
  unfold termAt termAtFast
  simp only [LowerEdgeFast.findBlockArr_eq]

/-- Structural check of one IR jump `n ⟶ s` to block `tgt` with arguments `args`: the successor
    sits at statement `0` of the target block of the same function, the argument count matches,
    the block parameters are pairwise distinct, and every captured join point of `s` is protected
    against all parameter writes. -/
def edgeCheck (ctx : LowerCtx) (n s : LowerNode) (tgt : BlockId) (args : Array VReg) : Bool :=
  decide (s.irLoc = ⟨n.irLoc.helperLabel?, tgt, 0⟩) &&
  decide (Flow n s) &&
  match blockAt ctx n tgt with
  | none => false
  | some tb =>
    args.size == tb.params.size && listNoDup tb.params.toList &&
      jpProtectedEach ctx tb.params.toList s.jpMap

/-- Runtime form of `edgeCheck` (`lean-svm#91`): the join-point closure of `s.jpMap`
    is computed once and walked once for all block parameters instead of once per parameter. -/
def edgeCheckFast (ctx : LowerCtx) (n s : LowerNode) (tgt : BlockId) (args : Array VReg) : Bool :=
  decide (s.irLoc = ⟨n.irLoc.helperLabel?, tgt, 0⟩) &&
  decide (Flow n s) &&
  match blockAt ctx n tgt with
  | none => false
  | some tb =>
    args.size == tb.params.size && listNoDup tb.params.toList &&
      LowerEdgeFast.jpProtectedAllBool ctx tb.params.toList s.jpMap

/-- Compiled code runs the one-pass form. `edgeCheck` itself and every theorem about it are
    unchanged. -/
@[csimp] theorem edgeCheck_eq_fast : @edgeCheck = @edgeCheckFast := by
  funext ctx n s tgt args
  unfold edgeCheck edgeCheckFast
  cases blockAt ctx n tgt with
  | none => rfl
  | some tb =>
    simp only [LowerEdgeFast.jpProtectedAllBool_eq, LowerCertificate.jpProtectedEach_eq]

/-- Cursor after the IR jump into block `tb` with parallel parameter binding. -/
def jumpCursor (ic : IRCursor) (tb : Block) (tgt : BlockId) (args : Array VReg) : IRCursor :=
  { ic with bid := tgt, stmts := tb.stmts.toList, st := LowerProofs.bindBlockParams tb.params args ic.st }

theorem edge_run {ctx : LowerCtx} {n s : LowerNode} {t : Term} {tgt : BlockId} {args : Array VReg}
    {ic : IRCursor} {blk : Block}
    (hT : termAt ctx n = some t) (hE : evalIRTerm t ic.st = .jump tgt args)
    (hC : edgeCheck ctx n s tgt args = true)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hst : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) :
    ∃ tb, blockAt ctx n tgt = some tb ∧ findBlock? ic.func.blocks.toList tgt = some tb ∧
      args.size = tb.params.size ∧
      listNoDup tb.params.toList = true ∧ (∀ pr ∈ tb.params.toList, jpProtected ctx pr s.jpMap) ∧
      s.irLoc = ⟨n.irLoc.helperLabel?, tgt, 0⟩ ∧
      (Flow n s) ∧
      IRStep ctx.target ic (jumpCursor ic tb tgt args) := by
  unfold edgeCheck at hC
  simp only [LowerCertificate.jpProtectedEach_eq] at hC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨hloc, hdep⟩, hm⟩ := hC
  cases hbt : blockAt ctx n tgt with
  | none => simp [hbt] at hm
  | some tb =>
    simp only [hbt, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨hsz, hnd⟩, hjp⟩ := hm
    have hfind : findBlock? ic.func.blocks.toList tgt = some tb := by
      unfold blockAt at hbt
      simpa [hf] using hbt
    unfold termAt at hT
    simp only [hf] at hT
    rw [← hb, hblk] at hT
    dsimp only at hT
    by_cases hle : blk.stmts.size ≤ n.irLoc.stmtIdx
    · simp only [hle, ↓reduceIte, Option.some.injEq] at hT
      subst hT
      have hnil : ic.stmts = [] := by
        rw [hst]
        exact List.drop_eq_nil_of_le (by simpa using hle)
      exact ⟨tb, rfl, hfind, hsz, hnd, hjp, hloc, hdep, IRStep.jump hnil hblk hE hfind (by simpa using hsz)⟩
    · simp [hle] at hT

/-- The relation after one IR jump: all structural components are transported, the remaining
    obligations are the variable and join-point matching under the rebound IR state. -/
theorem jump_rel {ctx : LowerCtx} {n s : LowerNode} {ks : List CallFrameRel} {x : Input}
    {env env' : MonoEnv} {k : MonoKont} {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor}
    {tb : Block} {tgt : BlockId} {args : Array VReg} {code' : MonoCode}
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hfind : findBlock? ic.func.blocks.toList tgt = some tb)
    (hloc : s.irLoc = ⟨n.irLoc.helperLabel?, tgt, 0⟩)
    (hdep : Flow n s)
    (hcode : code' = s.srcCode)
    (hv : ∀ p ∈ s.varMap, ∃ val, env'.vars p.1 = some val ∧
      p.2.Matches (jumpCursor ic tb tgt args).st val)
    (hj : JpEnvRel ctx s.jpMap env'.jps (jumpCursor ic tb tgt args).st)
    (hr : IRSegs ctx.target ic (jumpCursor ic tb tgt args) := by
      apply IRSegs.single
      assumption) :
    StateRel ctx s ks x (.running code' env' k mc) (jumpCursor ic tb tgt args) cs := by
  obtain ⟨code, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
    _, _⟩ := hrel
  cases hms
  unfold jumpCursor
  refine ⟨code', env', k, mc, rfl, hcode, hdep.move hk, hdep.depth hd, ?_, ?_, ⟨tb, hfind, ?_⟩, ?_, hh, ?_, ?_, hv, hj⟩
  · rw [hloc]
    exact hf
  · rw [hloc]
  · rw [hloc]
    rfl
  · simpa [LowerProofs.bindBlockParams, LowerProofs.bindParallelVals_mem] using hm
  · simpa [LowerProofs.bindBlockParams, LowerProofs.bindParallelVals_stackPtr] using hsp
  · simpa [LowerProofs.bindBlockParams] using hro

/-- Zero-IR-step relation transport: the successor sits at the same IR location. -/
theorem same_rel {ctx : LowerCtx} {n s : LowerNode} {ks : List CallFrameRel} {x : Input}
    {env env' : MonoEnv} {k : MonoKont} {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor}
    {code' : MonoCode}
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hloc : s.irLoc = n.irLoc) (hdep : Flow n s)
    (hcode : code' = s.srcCode)
    (hv : ∀ p ∈ s.varMap, ∃ val, env'.vars p.1 = some val ∧ p.2.Matches ic.st val)
    (hj : JpEnvRel ctx s.jpMap env'.jps ic.st) :
    StateRel ctx s ks x (.running code' env' k mc) ic cs := by
  obtain ⟨code, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
    _, _⟩ := hrel
  cases hms
  refine ⟨code', env', k, mc, rfl, hcode, hdep.move hk, hdep.depth hd, (hloc ▸ hf), (hloc ▸ hb),
    ⟨blk, hblk, hloc ▸ hstmts⟩, hm, hh, hsp, hro, hv, hj⟩

/-! ## 3. Dynamic branches -/

/-- One arm `n ⟶ s` of a dynamic branch: an IR jump whose successor keeps every live variable
    (outside the block parameters) or receives it through a block parameter fed by its register. -/
def armCheck (ctx : LowerCtx) (n s : LowerNode) (tgt : BlockId) (args : Array VReg) : Bool :=
  edgeCheck ctx n s tgt args && decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
  match blockAt ctx n tgt with
  | none => false
  | some tb => VarMap.allMem n.varMap s.varMap (fun p kept =>
      (kept && tb.params.toList.all (fun pr => avoids pr p.2)) ||
      (tb.params.toList.zip args.toList).any (fun q =>
        decide (p.2 = .reg q.1) && decide ((p.1, VarRep.reg q.2) ∈ n.varMap)))

/-- Runtime form of `armCheck`: linear-time `jpMap`/`varMap` membership and parameter avoidance. -/
def armCheckFast (ctx : LowerCtx) (n s : LowerNode) (tgt : BlockId) (args : Array VReg) : Bool :=
  edgeCheck ctx n s tgt args && LowerEdgeFast.jpMapSubsetFast s.jpMap n.jpMap &&
  match blockAt ctx n tgt with
  | none => false
  | some tb => LowerEdgeFast.armVarsFast tb.params.toList args.toList s.varMap n.varMap

@[csimp] theorem armCheck_eq_fast : @armCheck = @armCheckFast := by
  funext ctx n s tgt args
  unfold armCheck armCheckFast
  simp only [VarMap.allMem_eq, LowerEdgeFast.jpMapSubsetFast_eq, LowerEdgeFast.armVarsFast_eq]

/-- Some successor whose source code is `body` is reached through the jump `(tgt, args)`. -/
def armTo (ctx : LowerCtx) (n : LowerNode) (body : MonoCode) (tgt : BlockId)
    (args : Array VReg) : Bool :=
  n.succs.any (fun i =>
    match ctx.cert.nodes[i]? with
    | none => false
    | some s => decide (s.srcCode = body) && armCheck ctx n s tgt args)

theorem arm_sound {ctx : LowerCtx} {n : LowerNode} {body : MonoCode} {tgt : BlockId}
    {args : Array VReg} {ks : List CallFrameRel} {x : Input} {env : MonoEnv} {k : MonoKont}
    {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor} {t : Term}
    (hA : armTo ctx n body tgt args = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hT : termAt ctx n = some t) (hE : evalIRTerm t ic.st = .jump tgt args) :
    ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env k mc) ic' cs' := by
  unfold armTo at hA
  simp only [List.any_eq_true] at hA
  obtain ⟨i, hi, hA⟩ := hA
  cases hn : ctx.cert.nodes[i]? with
  | none => simp [hn] at hA
  | some s =>
    simp only [hn, Bool.and_eq_true, decide_eq_true_eq] at hA
    obtain ⟨hbody, hArm⟩ := hA
    unfold armCheck at hArm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hArm
    obtain ⟨⟨hEdge, hjpsub⟩, hvm⟩ := hArm
    have hrel0 := hrel
    obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
      hv, hj⟩ := hrel0
    cases hms
    obtain ⟨tb, hbt, hfind, _, hnd, hprot, hloc, hdep, hstep⟩ :=
      edge_run hT hE hEdge hf hb hblk hstmts
    simp only [hbt, VarMap.allMem_eq, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true] at hvm
    refine ⟨i, (ctx.mem_succsOf_of_mem hi), s, ks, _, cs, hn, StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
    refine jump_rel hrel hfind hloc hdep hbody.symm ?_ ?_
    · intro p hp
      rcases hvm p hp with ⟨hpn, hav⟩ | ⟨q, hq, hq1, hq2⟩
      · obtain ⟨val, hval, hmt⟩ := hv p hpn
        exact ⟨val, hval, matches_bbp tb.params args ic.st (fun pr hpr => by simpa using hav pr hpr) hmt⟩
      · obtain ⟨val, hval, hmt⟩ := hv _ hq2
        cases val with
        | scalar w =>
          have hw : ic.st.vregs q.2 = w := hmt
          refine ⟨.scalar w, hval, ?_⟩
          rw [hq1]
          have hz := bpv_zip ic.st.vregs tb.params.toList args.toList ic.st hnd q.1 q.2 hq
          exact hz.trans hw
        | nat _ => exact absurd hmt (by simp [VarRep.Matches])
        | ctor _ _ => exact absurd hmt (by simp [VarRep.Matches])
        | erased => exact absurd hmt (by simp [VarRep.Matches])
    · exact jp_bbp tb.params args hprot (jp_subset hjpsub hj)

/-- Two-way dispatch shapes: `(register, then-body, else-body, then-edge, else-edge)`. The
    `then` side must cover every non-trapping scalar the `else` side does not. -/
def branchShape (alts : List (Nat × List MonoVar × MonoCode)) (dflt : Option MonoCode) (t : Term) :
    Option (VReg × MonoCode × MonoCode × (BlockId × Array VReg) × (BlockId × Array VReg)) :=
  match t, alts, dflt with
  | .br c tB tA eB eA, [(0, [], f), (1, [], b)], none => some (c, b, f, (tB, tA), (eB, eA))
  | .br c tB tA eB eA, [(0, [], f)], some b => some (c, b, f, (tB, tA), (eB, eA))
  | .brCmpImm .eq l imm tB tA eB eA, [(k, [], b)], some d =>
    if (signExt32 imm).toNat = k then some (l, b, d, (tB, tA), (eB, eA)) else none
  | .brCmpImm .eq l imm tB tA eB eA, [(k, [], b), (k2, [], d)], none =>
    if k ≠ k2 ∧ (signExt32 imm).toNat = k then some (l, b, d, (tB, tA), (eB, eA)) else none
  | .brCmpImm .ne l imm tB tA eB eA, [(k, [], b)], some d =>
    if (signExt32 imm).toNat = k then some (l, b, d, (eB, eA), (tB, tA)) else none
  | .brCmpImm .ne l imm tB tA eB eA, [(k, [], b), (k2, [], d)], none =>
    if k ≠ k2 ∧ (signExt32 imm).toNat = k then some (l, b, d, (eB, eA), (tB, tA)) else none
  | _, _, _ => none

theorem branchShape_sound {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    {t : Term} {r : VReg} {bT bF : MonoCode} {T E : BlockId × Array VReg}
    (h : branchShape alts dflt t = some (r, bT, bF, T, E)) (env : MonoEnv) (v : UInt64)
    (e' : MonoEnv) (b' : MonoCode) (hsel : selectAlt env alts dflt (.scalar v) = some (e', b'))
    (st : IRState) (hv : st.vregs r = v) :
    e' = env ∧ ((evalIRTerm t st = .jump T.1 T.2 ∧ b' = bT) ∨
      (evalIRTerm t st = .jump E.1 E.2 ∧ b' = bF)) := by
  unfold branchShape at h
  split at h
  next c tB tA eB eA f b =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    by_cases hz : v = 0
    · subst hz
      simp [selectAlt, bindAll] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      simp [evalIRTerm, hv]
    · have hz' : v.toNat ≠ 0 := fun he => hz (UInt64.toNat_inj.mp (by simpa using he))
      by_cases h1 : v.toNat = 1
      · simp [selectAlt, bindAll, h1] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        simp [evalIRTerm, hv, hz]
      · simp [selectAlt, Ne.symm hz', Ne.symm h1] at hsel
  next c tB tA eB eA f b =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    by_cases hz : v = 0
    · subst hz
      simp [selectAlt, bindAll] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      simp [evalIRTerm, hv]
    · have hz' : v.toNat ≠ 0 := fun he => hz (UInt64.toNat_inj.mp (by simpa using he))
      simp [selectAlt, Ne.symm hz'] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      simp [evalIRTerm, hv, hz]
  next l imm tB tA eB eA k b d =>
    by_cases hk : (signExt32 imm).toNat = k
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      by_cases hve : v = signExt32 imm
      · subst hve
        simp [selectAlt, bindAll, hk] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        simp [evalIRTerm, hv, CmpOp.evalU64]
      · have hne : v.toNat ≠ k := fun he => hve (UInt64.toNat_inj.mp (he.trans hk.symm))
        simp [selectAlt, Ne.symm hne] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        simp [evalIRTerm, hv, CmpOp.evalU64, hve]
    · simp [hk] at h
  next l imm tB tA eB eA k b k2 d =>
    split at h
    next hk =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      by_cases hve : v = signExt32 imm
      · subst hve
        simp [selectAlt, bindAll, hk.2] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        simp [evalIRTerm, hv, CmpOp.evalU64]
      · have hne : v.toNat ≠ k := fun he => hve (UInt64.toNat_inj.mp (he.trans hk.2.symm))
        by_cases h2 : v.toNat = k2
        · simp [selectAlt, bindAll, h2, hk.1] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          simp [evalIRTerm, hv, CmpOp.evalU64, hve]
        · simp [selectAlt, Ne.symm hne, Ne.symm h2] at hsel
    next => simp at h
  next l imm tB tA eB eA k b d =>
    by_cases hk : (signExt32 imm).toNat = k
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      by_cases hve : v = signExt32 imm
      · subst hve
        simp [selectAlt, bindAll, hk] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        simp [evalIRTerm, hv, CmpOp.evalU64]
      · have hne : v.toNat ≠ k := fun he => hve (UInt64.toNat_inj.mp (he.trans hk.symm))
        simp [selectAlt, Ne.symm hne] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        simp [evalIRTerm, hv, CmpOp.evalU64, hve]
    · simp [hk] at h
  next l imm tB tA eB eA k b k2 d =>
    split at h
    next hk =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      by_cases hve : v = signExt32 imm
      · subst hve
        simp [selectAlt, bindAll, hk.2] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        simp [evalIRTerm, hv, CmpOp.evalU64]
      · have hne : v.toNat ≠ k := fun he => hve (UInt64.toNat_inj.mp (he.trans hk.2.symm))
        by_cases h2 : v.toNat = k2
        · simp [selectAlt, bindAll, h2, hk.1] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          simp [evalIRTerm, hv, CmpOp.evalU64, hve]
        · simp [selectAlt, Ne.symm hne, Ne.symm h2] at hsel
    next => simp at h
  next => simp at h

/-- Decode scalar dispatch in source order. Only empty comparison blocks may extend a chain. -/
def switchChain? (f : Func) (r : VReg) :
    List (Nat × List MonoVar × MonoCode) → Option MonoCode → Term → Option (List (MonoCode × BlockId))
  | [], _, _ => none
  | (k, ps, body) :: rest, dflt, t =>
    match branchShape ((k, ps, body) :: rest) dflt t with
    | some (r', yes, no, T, E) =>
      if r = r' ∧ T.2 = #[] ∧ E.2 = #[] then some [(yes, T.1), (no, E.1)] else none
    | none =>
      match ps, t with
      | [], .brCmpImm .eq r' imm hit ys next ns =>
        if r = r' ∧ (signExt32 imm).toNat = k ∧ ys = #[] ∧ ns = #[] then
          match findBlock? f.blocks.toList next with
          | some nb =>
            if nb.params = #[] ∧ nb.stmts = #[] then
              (switchChain? f r rest dflt nb.term).map ((body, hit) :: ·)
            else none
          | none => none
        else none
      | _, _ => none

/-- An accepted decoder path executes only real IR jumps, with no source transitions. -/
theorem switchChain?_sound {f : Func} {r : VReg} {alts : List (Nat × List MonoVar × MonoCode)}
    {dflt : Option MonoCode} {t : Term} {arms : List (MonoCode × BlockId)}
    (h : switchChain? f r alts dflt t = some arms) {p : Program} {ic : IRCursor} {blk : Block}
    (hf : ic.func = f) (hb : findBlock? f.blocks.toList ic.bid = some blk)
    (ht : blk.term = t) (hnil : ic.stmts = [])
    (ha : ∀ a ∈ arms, ∃ tb, findBlock? f.blocks.toList a.2 = some tb ∧ tb.params = #[])
    (env : MonoEnv) (v : UInt64) (env' : MonoEnv) (body : MonoCode)
    (hs : selectAlt env alts dflt (.scalar v) = some (env', body)) (hv : ic.st.vregs r = v) :
    env' = env ∧ ∃ tgt tb, (body, tgt) ∈ arms ∧
      findBlock? f.blocks.toList tgt = some tb ∧ tb.params = #[] ∧
      IRSegs p ic { ic with bid := tgt, stmts := tb.stmts.toList } := by
  induction alts generalizing t arms ic blk with
  | nil => simp [switchChain?] at h
  | cons a rest ih =>
    obtain ⟨k, ps, b⟩ := a
    simp only [switchChain?] at h
    cases hshape : branchShape ((k, ps, b) :: rest) dflt t with
    | some sh =>
      obtain ⟨r', yes, no, T, E⟩ := sh
      simp only [hshape] at h
      split at h
      next hok =>
        obtain ⟨rfl, hT, hE⟩ := hok
        cases h
        obtain ⟨henv, hor⟩ := branchShape_sound hshape env v env' body hs ic.st hv
        refine ⟨henv, ?_⟩
        rcases hor with ⟨heval, rfl⟩ | ⟨heval, rfl⟩
        · obtain ⟨tb, htb, hp⟩ := ha (body, T.1) (by simp)
          refine ⟨T.1, tb, by simp, htb, hp, ?_⟩
          have hj : IRStep p ic (jumpCursor ic tb T.1 #[]) :=
            .jump hnil (hf ▸ hb) (by simpa [ht, hT] using heval) (hf ▸ htb) (by simp [hp])
          simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using IRSegs.single hj
        · obtain ⟨tb, htb, hp⟩ := ha (body, E.1) (by simp)
          refine ⟨E.1, tb, by simp, htb, hp, ?_⟩
          have hj : IRStep p ic (jumpCursor ic tb E.1 #[]) :=
            .jump hnil (hf ▸ hb) (by simpa [ht, hE] using heval) (hf ▸ htb) (by simp [hp])
          simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using IRSegs.single hj
      next => simp at h
    | none =>
      simp only [hshape] at h
      split at h
      next r' imm hit ys next ns =>
        split at h
        next hok =>
          obtain ⟨rfl, himm, rfl, rfl⟩ := hok
          cases hnb : findBlock? f.blocks.toList next with
          | none => simp [hnb] at h
          | some nb =>
            simp only [hnb] at h
            split at h
            next hempty =>
              obtain ⟨hp, hstmts⟩ := hempty
              obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.mp h
              by_cases heq : v = signExt32 imm
              · have htag : k = v.toNat := by simpa [heq] using himm.symm
                simp [selectAlt, htag, bindAll] at hs
                obtain ⟨rfl, rfl⟩ := hs
                obtain ⟨tb, htb, hparams⟩ := ha (b, hit) (by simp)
                refine ⟨rfl, hit, tb, by simp, htb, hparams, ?_⟩
                have hj : IRStep p ic (jumpCursor ic tb hit #[]) :=
                  .jump hnil (hf ▸ hb) (by simp [ht, evalIRTerm, hv, heq, CmpOp.evalU64])
                    (hf ▸ htb) (by simp [hparams])
                simpa [jumpCursor, hparams, LowerProofs.bindBlockParams, bindParallelVals] using IRSegs.single hj
              · have htag : k ≠ v.toNat := by
                  intro he
                  exact heq (UInt64.toNat_inj.mp (he.symm.trans himm.symm))
                have hsel : selectAlt env rest dflt (.scalar v) = some (env', body) := by
                  simpa [selectAlt, htag] using hs
                let ci : IRCursor := { ic with bid := next, stmts := [] }
                have hj : IRStep p ic ci := by
                  have hj0 : IRStep p ic (jumpCursor ic nb next #[]) :=
                    .jump hnil (hf ▸ hb) (by simp [ht, evalIRTerm, hv, heq, CmpOp.evalU64])
                      (hf ▸ hnb) (by simp [hp])
                  simpa [jumpCursor, ci, hp, hstmts, LowerProofs.bindBlockParams, bindParallelVals] using hj0
                obtain ⟨henv, tgt, tb, hm, htb, hparams, hrun⟩ :=
                  ih htail (ic := ci) hf hnb rfl rfl
                    (fun a ha' => ha a (List.mem_cons_of_mem _ ha')) hsel hv
                refine ⟨henv, tgt, tb, List.mem_cons_of_mem _ hm, htb, hparams, ?_⟩
                exact (IRSegs.single hj).trans hrun
            next => simp at h
        next => simp at h
      next => simp at h

theorem sim_intro {ctx : LowerCtx} {n : LowerNode} (hnr : ∀ v, n.srcCode ≠ .ret v)
    (h : ∀ (ks : List CallFrameRel) (x : Input) (env : MonoEnv) (k : MonoKont) (mc : MonoMach)
      (ic : IRCursor) (cs : List IRCursor),
      StateRel ctx n ks x (.running n.srcCode env k mc) ic cs →
      ∀ code' env' k' mc', MonoStep ctx.source ctx.rodata (.running n.srcCode env k mc)
        (.running code' env' k' mc') →
      ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRel ctx n' ks' x (.running code' env' k' mc') ic' cs') :
    NodeSimulation ctx n := by
  intro ks x ms ic cs hrel
  have hrel0 := hrel
  obtain ⟨code, env, k, mc, hms, hcode, _⟩ := hrel0
  subst hms
  subst hcode
  exact ⟨fun y hy => (noRet_noHalt hnr hy).elim, fun code' env' k' mc' hs =>
    h ks x env k mc ic cs hrel code' env' k' mc' hs⟩

theorem mem_zip_map {α β γ : Type} (f : β → γ) : ∀ (ps : List α) (bp : List β) (x : α) (r : γ),
    (x, r) ∈ ps.zip (bp.map f) → ∃ b, r = f b ∧ (x, b) ∈ ps.zip bp := by
  intro ps
  induction ps with
  | nil =>
    intro bp x r hm
    simp at hm
  | cons p ps ih =>
    intro bp x r hm
    cases bp with
    | nil => simp at hm
    | cons b0 bp =>
      rcases List.mem_cons.mp (List.zip_cons_cons ▸ hm) with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨b0, rfl, List.mem_cons_self ..⟩
      · obtain ⟨b, hb, hm'⟩ := ih bp x r h
        exact ⟨b, hb, List.mem_cons_of_mem _ hm'⟩

/-- Bool representations select the same alternative as their certified register word. -/
theorem selectAlt_boolReg {st : IRState} {r : VReg} {v : MonoVal}
    (hm : (VarRep.boolReg r).Matches st v) (env : MonoEnv)
    (alts : List (Nat × List MonoVar × MonoCode)) (dflt : Option MonoCode) :
    ∃ w, st.vregs r = w ∧ selectAlt env alts dflt v = selectAlt env alts dflt (.scalar w) := by
  cases v with
  | scalar w => exact ⟨w, hm.1, rfl⟩
  | ctor t fs =>
    obtain ⟨rfl, ht, hr⟩ := hm
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    all_goals exact ⟨_, hr, by simp [selectAlt]⟩
  | nat _ => simp [VarRep.Matches] at hm
  | erased => simp [VarRep.Matches] at hm

/-- The scrutinee register of a dynamic branch is dispatched through `Term.br` / `brCmpImm`. -/
def checkBranch (ctx : LowerCtx) (n : LowerNode) (d : MonoVar)
    (alts : List (Nat × List MonoVar × MonoCode)) (dflt : Option MonoCode) : Bool :=
  match n.varMap.lookup? d, termAt ctx n with
  | some (.reg r), some t | some (.boolReg r), some t =>
    match branchShape alts dflt t with
    | some (r', bT, bF, T, E) => r == r' && armTo ctx n bT T.1 T.2 && armTo ctx n bF E.1 E.2
    | none => false
  | _, _ => false

theorem checkBranch_sound {ctx : LowerCtx} {n : LowerNode} {d : MonoVar}
    {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    (hc : n.srcCode = .cases d alts dflt) (h : checkBranch ctx n d alts dflt = true) :
    NodeSimulation ctx n := by
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | casesTake hJ =>
    unfold checkBranch at h
    cases hl : n.varMap.lookup? d with
    | none => simp [hl] at h
    | some rep =>
      cases rep with
      | reg r =>
        cases hT : termAt ctx n with
        | none => simp [hl, hT] at h
        | some t =>
          simp only [hl, hT] at h
          cases hs : branchShape alts dflt t with
          | none => simp [hs] at h
          | some sh =>
            obtain ⟨r', bT, bF, T, E⟩ := sh
            simp only [hs, Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨hr, hTo⟩, hFo⟩ := h
            subst hr
            obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
              hv, hj⟩ := (id hrel)
            cases hms
            obtain ⟨val, hval, hmt⟩ := hv _ (lookup_mem hl)
            unfold casesTarget at hJ
            rw [hval] at hJ
            cases val with
            | scalar w =>
              have hw : ic.st.vregs r = w := hmt
              obtain ⟨rfl, hor⟩ := branchShape_sound hs env w _ _ hJ ic.st hw
              rcases hor with ⟨hE, rfl⟩ | ⟨hE, rfl⟩
              · exact arm_sound hTo hrel hT hE
              · exact arm_sound hFo hrel hT hE
            | nat _ => exact absurd hmt (by simp [VarRep.Matches])
            | ctor _ _ => exact absurd hmt (by simp [VarRep.Matches])
            | erased => exact absurd hmt (by simp [VarRep.Matches])
      | boolReg r =>
        cases hT : termAt ctx n with
        | none => simp [hl, hT] at h
        | some t =>
          simp only [hl, hT] at h
          cases hs : branchShape alts dflt t with
          | none => simp [hs] at h
          | some sh =>
            obtain ⟨r', bT, bF, T, E⟩ := sh
            simp only [hs, Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨hr, hTo⟩, hFo⟩ := h
            subst hr
            obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
              hv, hj⟩ := (id hrel)
            cases hms
            obtain ⟨val, hval, hmt⟩ := hv _ (lookup_mem hl)
            unfold casesTarget at hJ
            rw [hval] at hJ
            obtain ⟨w, hw, hsel⟩ := selectAlt_boolReg hmt env alts dflt
            dsimp only at hJ
            rw [hsel] at hJ
            obtain ⟨rfl, hor⟩ := branchShape_sound hs env w _ _ hJ ic.st hw
            rcases hor with ⟨hE, rfl⟩ | ⟨hE, rfl⟩
            · exact arm_sound hTo hrel hT hE
            · exact arm_sound hFo hrel hT hE
      | constScalar _ => simp [hl] at h
      | constNat _ => simp [hl] at h
      | erased => simp [hl] at h
      | unitAny => simp [hl] at h
      | joinedStep _ _ => simp [hl] at h
      | joinedPair _ _ _ => simp [hl] at h
      | joinedStruct _ _ _ => simp [hl] at h
      | ctorTag _ _ => simp [hl] at h

/-- A checked arm of a scalar chain has no parallel parameter writes. -/
def switchArm (ctx : LowerCtx) (n : LowerNode) (a : MonoCode × BlockId) : Bool :=
  armTo ctx n a.1 a.2 #[] &&
    match blockAt ctx n a.2 with
    | some tb => decide (tb.params = #[])
    | none => false

/-- Certify a complete scalar switch as one source control step. -/
def checkSwitchChain (ctx : LowerCtx) (n : LowerNode) (d : MonoVar)
    (alts : List (Nat × List MonoVar × MonoCode)) (dflt : Option MonoCode) : Bool :=
  match n.varMap.lookup? d, n.irLoc.func? ctx.target, termAt ctx n with
  | some (.reg r), some f, some t =>
    match switchChain? f r alts dflt t with
    | some arms => arms.all (switchArm ctx n)
    | none => false
  | _, _, _ => false

theorem switchArm_sound {ctx : LowerCtx} {n : LowerNode} {body : MonoCode} {tgt : BlockId}
    {ks : List CallFrameRel} {x : Input} {env : MonoEnv} {k : MonoKont} {mc : MonoMach}
    {ic : IRCursor} {cs : List IRCursor} {tb : Block}
    (hA : armTo ctx n body tgt #[] = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hfind : findBlock? ic.func.blocks.toList tgt = some tb) (hp : tb.params = #[])
    (hrun : IRSegs ctx.target ic (jumpCursor ic tb tgt #[])) :
    ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env k mc) ic' cs' := by
  unfold armTo at hA
  obtain ⟨i, hi, hA⟩ := List.any_eq_true.mp hA
  cases hn : ctx.cert.nodes[i]? with
  | none => simp [hn] at hA
  | some s =>
    simp only [hn, Bool.and_eq_true, decide_eq_true_eq] at hA
    obtain ⟨hbody, hArm⟩ := hA
    obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, hblk, hm, hh, hsp, hro, hv, hj⟩ := id hrel
    cases hms
    have hbt : blockAt ctx n tgt = some tb := by
      simpa [blockAt, hf] using hfind
    simp only [armCheck, edgeCheck, LowerCertificate.jpProtectedEach_eq, hbt, hp, Bool.and_eq_true, decide_eq_true_eq,
      VarMap.allMem_eq, List.all_eq_true] at hArm
    obtain ⟨⟨⟨⟨hloc, hdep⟩, _⟩, hjpsub⟩, hvm⟩ := hArm
    refine ⟨i, (ctx.mem_succsOf_of_mem hi), s, ks, _, cs, hn, StackSegs.of_segs hrun cs, ?_⟩
    refine jump_rel hrel hfind hloc hdep hbody.symm ?_ ?_ hrun
    · intro p hmem
      have hpn : p ∈ n.varMap := by simpa using hvm p hmem
      obtain ⟨val, hval, hmt⟩ := hv p hpn
      exact ⟨val, hval, by simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using hmt⟩
    · simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using jp_subset hjpsub hj

theorem checkSwitchChain_sound {ctx : LowerCtx} {n : LowerNode} {d : MonoVar}
    {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    (hc : n.srcCode = .cases d alts dflt) (h : checkSwitchChain ctx n d alts dflt = true) :
    NodeSimulation ctx n := by
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | casesTake hJ =>
    unfold checkSwitchChain at h
    split at h
    next r f t hl hf hT =>
      cases hs : switchChain? f r alts dflt t with
      | none => simp [hs] at h
      | some arms =>
        simp only [hs, List.all_eq_true] at h
        obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hfunc, hb, ⟨blk, hblk, hstmts⟩,
          hm, hh, hsp, hro, hv, hj⟩ := id hrel
        cases hms
        have hff : ic.func = f := Option.some.inj (hfunc.symm.trans hf)
        have hterm := hT
        unfold termAt at hterm
        simp only [hfunc] at hterm
        rw [← hb, hblk] at hterm
        dsimp only at hterm
        split at hterm
        next hle =>
          have ht : blk.term = t := Option.some.inj hterm
          have hnil : ic.stmts = [] := by
            rw [hstmts]
            exact List.drop_eq_nil_of_le (by simpa using hle)
          have ha : ∀ a ∈ arms, ∃ tb, findBlock? f.blocks.toList a.2 = some tb ∧ tb.params = #[] := by
            intro a ha
            have hcheck := (Bool.and_eq_true_iff.mp (h a ha)).2
            cases hbt : blockAt ctx n a.2 with
            | none => simp [hbt] at hcheck
            | some tb =>
              refine ⟨tb, ?_, ?_⟩
              · simpa [blockAt, hf] using hbt
              · simpa [hbt] using hcheck
          obtain ⟨val, hval, hmt⟩ := hv _ (lookup_mem hl)
          unfold casesTarget at hJ
          rw [hval] at hJ
          cases val with
          | scalar w =>
            obtain ⟨rfl, tgt, tb, hmem, hfind, hp, hrun⟩ :=
              switchChain?_sound hs hff (hff ▸ hblk) ht hnil ha env w env' code' hJ hmt
            have hA := (Bool.and_eq_true_iff.mp (h (code', tgt) hmem)).1
            apply switchArm_sound hA hrel (hff ▸ hfind) hp
            simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using hrun
          | nat _ => exact absurd hmt (by simp [VarRep.Matches])
          | ctor _ _ => exact absurd hmt (by simp [VarRep.Matches])
          | erased => exact absurd hmt (by simp [VarRep.Matches])
        next => simp_all
    next => simp at h

/-! ## 4. Static constructor selection -/

/-- `cases` on a statically known constructor: zero IR steps, the single successor is the matching
    alternative (or the default), binders are bound to the statically known fields. -/
def checkFold (ctx : LowerCtx) (n : LowerNode) (d : MonoVar)
    (alts : List (Nat × List MonoVar × MonoCode)) (dflt : Option MonoCode) : Bool :=
  match n.varMap.lookup? d, n.succs with
  | some (.ctorTag tag fields), [i] =>
    match ctx.cert.nodes[i]? with
    | none => false
    | some s =>
      decide (s.irLoc = n.irLoc) && decide (Flow n s) &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
      match alts.find? (fun a => a.1 == tag) with
      | some (_, ps, b) =>
        decide (s.srcCode = b) && listNoDup ps && ps.length == fields.length &&
          VarMap.allMem n.varMap s.varMap (fun p kept =>
            if p.1 ∈ ps then decide (p ∈ ps.zip fields) else kept)
      | none =>
        match dflt with
        | some b => decide (s.srcCode = b) && VarMap.allMem n.varMap s.varMap (fun _ kept => kept)
        | none => false
  | _, _ => false

/-- Runtime form of `checkFold`: linear-time `jpMap` and `varMap` preservation checks. -/
def checkFoldFast (ctx : LowerCtx) (n : LowerNode) (d : MonoVar)
    (alts : List (Nat × List MonoVar × MonoCode)) (dflt : Option MonoCode) : Bool :=
  match n.varMap.lookup? d, n.succs with
  | some (.ctorTag tag fields), [i] =>
    match ctx.cert.nodes[i]? with
    | none => false
    | some s =>
      decide (s.irLoc = n.irLoc) && decide (Flow n s) &&
      LowerEdgeFast.jpMapSubsetFast s.jpMap n.jpMap &&
      match alts.find? (fun a => a.1 == tag) with
      | some (_, ps, b) =>
        decide (s.srcCode = b) && listNoDup ps && ps.length == fields.length &&
          LowerEdgeFast.varMapBindOrMemFast ps fields s.varMap n.varMap
      | none =>
        match dflt with
        | some b => decide (s.srcCode = b) && LowerEdgeFast.varMapSubsetFast s.varMap n.varMap
        | none => false
  | _, _ => false

@[csimp] theorem checkFold_eq_fast : @checkFold = @checkFoldFast := by
  funext ctx n d alts dflt
  unfold checkFold checkFoldFast
  have hsub : ∀ xs ys : VarMap, LowerEdgeFast.varMapSubsetFast xs ys =
      xs.all (fun p => decide (p ∈ ys)) := fun xs ys => by
    rw [LowerEdgeFast.varMapSubsetFast_eq, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, List.all_eq_true]
  simp only [VarMap.allMem_eq, LowerEdgeFast.jpMapSubsetFast_eq, LowerEdgeFast.varMapBindOrMemFast_eq,
    hsub]

theorem checkFold_sound {ctx : LowerCtx} {n : LowerNode} {d : MonoVar}
    {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    (hc : n.srcCode = .cases d alts dflt) (h : checkFold ctx n d alts dflt = true) :
    NodeSimulation ctx n := by
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | casesTake hJ =>
    unfold checkFold at h
    cases hl : n.varMap.lookup? d with
    | none => simp [hl] at h
    | some rep =>
      cases rep with
      | ctorTag tag fields =>
        cases hsu : n.succs with
        | nil => simp [hl, hsu] at h
        | cons i rest =>
          cases rest with
          | cons _ _ => simp [hl, hsu] at h
          | nil =>
            cases hn : ctx.cert.nodes[i]? with
            | none => simp [hl, hsu, hn] at h
            | some s =>
              simp only [hl, hsu, hn, Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨⟨⟨hloc, hdep⟩, hjpsub⟩, hsel⟩ := h
              obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
                hv, hj⟩ := (id hrel)
              cases hms
              obtain ⟨val, hval, hmt⟩ := hv _ (lookup_mem hl)
              unfold casesTarget at hJ
              rw [hval] at hJ
              cases val with
              | ctor t vs =>
                obtain ⟨rfl, hml⟩ := hmt
                simp only [selectAlt] at hJ
                refine ⟨i, ctx.mem_succsOf_of_mem (hsu ▸ List.mem_singleton_self i), s, ks, ic, cs, hn, .refl _, ?_⟩
                cases hf1 : alts.find? (fun a => a.1 == tag) with
                | none =>
                  rw [hf1] at hJ hsel
                  cases hd1 : dflt with
                  | none =>
                    rw [hd1] at hsel
                    simp at hsel
                  | some b0 =>
                    rw [hd1] at hJ hsel
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hJ
                    obtain ⟨rfl, rfl⟩ := hJ
                    simp only [Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq,
                      List.all_eq_true] at hsel
                    exact same_rel hrel hloc hdep hsel.1.symm
                      (fun p hp => hv p (hsel.2 p hp)) (jp_subset hjpsub hj)
                | some alt =>
                  obtain ⟨a0, ps, b⟩ := alt
                  rw [hf1] at hJ hsel
                  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hJ
                  obtain ⟨e1, hbind, rfl, rfl⟩ := hJ
                  simp only [Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true] at hsel
                  obtain ⟨⟨⟨hsb, hnd⟩, _⟩, hall⟩ := hsel
                  refine same_rel hrel hloc hdep hsb.symm ?_ ?_
                  · intro p hp
                    have hp' := hall p hp
                    by_cases hpp : p.1 ∈ ps
                    · simp only [hpp, ↓reduceIte, decide_eq_true_eq] at hp'
                      exact bindAll_zip_matches ps fields vs env _ hbind hnd hml p.1 p.2 hp'
                    · simp only [hpp, ↓reduceIte, decide_eq_true_eq] at hp'
                      obtain ⟨v0, hv0, hm0⟩ := hv p hp'
                      exact ⟨v0, (bindAll_not_mem ps vs env _ hbind hpp).trans hv0, hm0⟩
                  · rw [bindAll_jps env ps vs _ hbind]
                    exact jp_subset hjpsub hj
              | scalar _ => exact absurd hmt (by simp [VarRep.Matches])
              | nat _ => exact absurd hmt (by simp [VarRep.Matches])
              | erased => exact absurd hmt (by simp [VarRep.Matches])
      | reg _ => simp [hl] at h
      | boolReg _ => simp [hl] at h
      | constScalar _ => simp [hl] at h
      | constNat _ => simp [hl] at h
      | erased => simp [hl] at h
      | unitAny => simp [hl] at h
      | joinedStep _ _ => simp [hl] at h
      | joinedPair _ _ _ => simp [hl] at h
      | joinedStruct _ _ _ => simp [hl] at h

/-! ## 5. Join-point declaration -/

mutual
/-- One join parameter: the registers it takes from the block's parameters `bp`, each replaced by the jump's
    argument `ar` in the same place. Returns what is left of both. -/
def joinField : VarRep → List VReg → List VReg → Option (VarRep × List VReg × List VReg)
  | .erased, bp, ar => some (.erased, bp, ar)
  | .ctorTag t fs, bp, ar => (joinFieldList fs bp ar).map fun o => (.ctorTag t o.1, o.2)
  | .reg r, b :: bp, a :: ar => if r = b then some (.reg a, bp, ar) else none
  | .boolReg r, b :: bp, a :: ar => if r = b then some (.boolReg a, bp, ar) else none
  | .joinedStep t p, bt :: bp :: bps, at' :: ap :: ars =>
    if t = bt ∧ p = bp then some (.joinedStep at' ap, bps, ars) else none
  | .joinedStruct t .unitAny p, bt :: bp :: bps, at' :: ap :: ars =>
    if t = bt ∧ p = bp then some (.joinedStruct at' .unitAny ap, bps, ars) else none
  | _, _, _ => none

/-- `joinField` over parameters, or over the fields of a record. -/
def joinFieldList : List VarRep → List VReg → List VReg → Option (List VarRep × List VReg × List VReg)
  | [], bp, ar => some ([], bp, ar)
  | f :: fs, bp, ar =>
    (joinField f bp ar).bind fun o =>
      (joinFieldList fs o.2.1 o.2.2).map fun os => (o.1 :: os.1, os.2)
end

/-- Expand flattened IR arguments in source binder order. Only registers consume an IR slot, and none may be
    left over. -/
def joinFields (fs : List VarRep) (bp ar : List VReg) : Option (List VarRep) :=
  match joinFieldList fs bp ar with
  | some (out, [], []) => some out
  | _ => none

/-- `cb` and `ca` are the registers taken: as many of each, `width` in all, and writing `ca` to `cb` carries a
    match of the arguments' representation over to the parameters'. -/
private def Taken (bp ar bp' ar' : List VReg) (width : Nat) (moved : IRState → IRState → Prop) : Prop :=
  ∃ cb ca : List VReg, bp = cb ++ bp' ∧ ar = ca ++ ar' ∧ cb.length = ca.length ∧ width = cb.length ∧
    ∀ st post : IRState, (∀ b a, (b, a) ∈ cb.zip ca → post.vregs b = st.vregs a) → moved st post

mutual
private theorem joinField_taken : ∀ (f : VarRep) (bp ar : List VReg) (out : VarRep) (bp' ar' : List VReg),
    joinField f bp ar = some (out, bp', ar') →
    Taken bp ar bp' ar' f.slotWidth
      (fun st post => ∀ v, VarRep.Matches st out v → VarRep.Matches post f v)
  | .erased, bp, ar, out, bp', ar', h => by
    simp only [joinField, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨[], [], rfl, rfl, rfl, by simp [VarRep.slotWidth], fun st post _ v hv => ?_⟩
    cases v
    all_goals simp_all only [VarRep.Matches]
  | .ctorTag t fs, bp, ar, out, bp', ar', h => by
    simp only [joinField, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨os, b', a'⟩, hr, rfl, hrest⟩ := h
    simp only [Prod.mk.injEq] at hrest
    obtain ⟨rfl, rfl⟩ := hrest
    obtain ⟨cb, ca, h1, h2, h3, h4, h5⟩ := joinFieldList_taken fs bp ar os b' a' hr
    refine ⟨cb, ca, h1, h2, h3, by simpa only [VarRep.slotWidth] using h4, fun st post hz v hv => ?_⟩
    cases v with
    | ctor t' vs =>
      simp only [VarRep.Matches] at hv ⊢
      exact ⟨hv.1, h5 st post hz vs hv.2⟩
    | _ => simp [VarRep.Matches] at hv
  | .reg r, bp, ar, out, bp', ar', h => by
    match bp, ar, h with
    | b :: bp, a :: ar, h =>
      simp only [joinField] at h
      split at h
      next he =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        subst he
        refine ⟨[r], [a], rfl, rfl, rfl, by simp [VarRep.slotWidth], fun st post hz v hv => ?_⟩
        have hr := hz r a (by simp)
        cases v
        all_goals simp_all only [VarRep.Matches]
      next => simp at h
    | [], _, h => simp [joinField] at h
    | _ :: _, [], h => simp [joinField] at h
  | .boolReg r, bp, ar, out, bp', ar', h => by
    match bp, ar, h with
    | b :: bp, a :: ar, h =>
      simp only [joinField] at h
      split at h
      next he =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        subst he
        refine ⟨[r], [a], rfl, rfl, rfl, by simp [VarRep.slotWidth], fun st post hz v hv => ?_⟩
        have hr := hz r a (by simp)
        cases v
        all_goals simp_all only [VarRep.Matches, and_self]
      next => simp at h
    | [], _, h => simp [joinField] at h
    | _ :: _, [], h => simp [joinField] at h
  | .joinedStep t p, bp, ar, out, bp', ar', h => by
    match bp, ar, h with
    | bt :: bq :: bp, at' :: ap :: ar, h =>
      simp only [joinField] at h
      split at h
      next he =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨[t, p], [at', ap], rfl, rfl, rfl, by simp [VarRep.slotWidth], fun st post hz v hv => ?_⟩
        have h1 := hz t at' (by simp)
        have h2 := hz p ap (by simp)
        simpa only [VarRep.Matches, h1, h2] using hv
      next => simp at h
    | [], _, h => simp [joinField] at h
    | [_], _, h => simp [joinField] at h
    | _ :: _ :: _, [], h => simp [joinField] at h
    | _ :: _ :: _, [_], h => simp [joinField] at h
  | .joinedPair _ _ _, _, _, _, _, _, h => by simp [joinField] at h
  | .joinedStruct t ok p, bp, ar, out, bp', ar', h => by
    cases ok
    case unitAny =>
      rcases bp with _ | ⟨bt, _ | ⟨bq, bp⟩⟩
      · simp [joinField] at h
      · simp [joinField] at h
      rcases ar with _ | ⟨at', _ | ⟨ap, ar⟩⟩
      · simp [joinField] at h
      · simp [joinField] at h
      simp only [joinField] at h
      split at h
      next he =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨[t, p], [at', ap], rfl, rfl, rfl, by simp [VarRep.slotWidth], fun st post hz v hv => ?_⟩
        have h1 := hz t at' (by simp)
        have h2 := hz p ap (by simp)
        simpa only [VarRep.Matches, h1, h2] using hv
      next => simp at h
    all_goals simp [joinField] at h
  | .constScalar _, _, _, _, _, _, h => by simp [joinField] at h
  | .constNat _, _, _, _, _, _, h => by simp [joinField] at h
  | .unitAny, _, _, _, _, _, h => by simp [joinField] at h

private theorem joinFieldList_taken : ∀ (fs : List VarRep) (bp ar : List VReg) (out : List VarRep)
    (bp' ar' : List VReg), joinFieldList fs bp ar = some (out, bp', ar') →
    Taken bp ar bp' ar' (VarRep.slotWidths fs)
      (fun st post => ∀ vs, VarRep.MatchesList st out vs → VarRep.MatchesList post fs vs)
  | [], bp, ar, out, bp', ar', h => by
    simp only [joinFieldList, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨[], [], rfl, rfl, rfl, by simp [VarRep.slotWidths], fun st post _ vs hv => ?_⟩
    cases vs
    all_goals simp_all only [VarRep.MatchesList]
  | f :: fs, bp, ar, out, bp', ar', h => by
    simp only [joinFieldList, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨o, b1, a1⟩, hf, ⟨os, b2, a2⟩, hfs, rfl, hrest⟩ := h
    simp only [Prod.mk.injEq] at hrest
    obtain ⟨rfl, rfl⟩ := hrest
    obtain ⟨cb, ca, h1, h2, h3, h4, h5⟩ := joinField_taken f bp ar o b1 a1 hf
    obtain ⟨db, da, k1, k2, k3, k4, k5⟩ := joinFieldList_taken fs b1 a1 os b2 a2 hfs
    refine ⟨cb ++ db, ca ++ da, by rw [List.append_assoc, ← k1, ← h1], by rw [List.append_assoc, ← k2, ← h2],
      by simp [h3, k3], by simp [VarRep.slotWidths, h4, k4], fun st post hz vs hv => ?_⟩
    rw [List.zip_append h3] at hz
    cases vs with
    | nil => simp [VarRep.MatchesList] at hv
    | cons v vs =>
      simp only [VarRep.MatchesList] at hv ⊢
      exact ⟨h5 st post (fun b a hm => hz b a (List.mem_append_left _ hm)) v hv.1,
        k5 st post (fun b a hm => hz b a (List.mem_append_right _ hm)) vs hv.2⟩
end

/-- Expanded fields match the entry layout after the corresponding parallel register writes. -/
theorem joinFields_matches {st post : IRState} (fs : List VarRep) (bp ar : List VReg)
    (fields : List VarRep) (vs : List MonoVal) (h : joinFields fs bp ar = some fields)
    (hz : ∀ b a, (b, a) ∈ bp.zip ar → post.vregs b = st.vregs a)
    (hm : VarRep.MatchesList st fields vs) : VarRep.MatchesList post fs vs := by
  unfold joinFields at h
  split at h
  next out hr =>
    cases h
    obtain ⟨cb, ca, h1, h2, _, _, h5⟩ := joinFieldList_taken fs bp ar _ [] [] hr
    simp only [List.append_nil] at h1 h2
    subst h1 h2
    exact h5 st post hz vs hm
  next => cases h

private theorem slotWidths_eq_sum (fs : List VarRep) : VarRep.slotWidths fs = (fs.map VarRep.slotWidth).sum := by
  induction fs with
  | nil => simp [VarRep.slotWidths]
  | cons f fs ih => simp [VarRep.slotWidths, ih]

theorem joinFields_live_count (fs : List VarRep) (bp ar : List VReg) (out : List VarRep)
    (h : joinFields fs bp ar = some out) : (fs.map VarRep.slotWidth).sum = bp.length := by
  unfold joinFields at h
  split at h
  next o hr =>
    obtain ⟨cb, ca, h1, _, _, h4, _⟩ := joinFieldList_taken fs bp ar _ [] [] hr
    rw [← slotWidths_eq_sum, h4, h1, List.append_nil]
  next => cases h

/-- The join entry node `i` is the body `jb`, sits at statement `0` of an existing block whose
    parameters are the join parameters (in order), and captures only live variables of `n`. -/
def jpEntryOK (ctx : LowerCtx) (n : LowerNode) (ps : List MonoVar) (jb : MonoCode)
    (i : Nat) : Bool :=
  match ctx.cert.nodes[i]? with
  | none => false
  | some e =>
    decide (e.srcCode = jb) && decide (∀ q ∈ e.jpMap, q ∈ n.jpMap) && listNoDup ps &&
    decide ((e.varMap.take ps.length).map Prod.fst = ps) &&
    VarMap.allMem n.varMap e.varMap (fun p kept => decide (p.1 ∈ ps) || kept) &&
    decide (e.irLoc = ⟨n.irLoc.helperLabel?, e.irLoc.blockId, 0⟩) &&
    match blockAt ctx n e.irLoc.blockId with
    | none => false
    | some jbk => decide (joinFields ((e.varMap.take ps.length).map Prod.snd)
      jbk.params.toList jbk.params.toList = some ((e.varMap.take ps.length).map Prod.snd))

/-- Runtime form of `jpEntryOK`: linear-time `jpMap`/`varMap` membership and single `take`. -/
def jpEntryOKFast (ctx : LowerCtx) (n : LowerNode) (ps : List MonoVar) (jb : MonoCode)
    (i : Nat) : Bool :=
  match ctx.cert.nodes[i]? with
  | none => false
  | some e =>
    let taken := e.varMap.take ps.length
    decide (e.srcCode = jb) && LowerEdgeFast.jpMapSubsetFast e.jpMap n.jpMap && listNoDup ps &&
    decide (taken.map Prod.fst = ps) &&
    LowerEdgeFast.varMapMemOrPsFast ps e.varMap n.varMap &&
    decide (e.irLoc = ⟨n.irLoc.helperLabel?, e.irLoc.blockId, 0⟩) &&
    match blockAt ctx n e.irLoc.blockId with
    | none => false
    | some jbk =>
      let reps := taken.map Prod.snd
      decide (joinFields reps jbk.params.toList jbk.params.toList = some reps)

@[csimp] theorem jpEntryOK_eq_fast : @jpEntryOK = @jpEntryOKFast := by
  funext ctx n ps jb i
  unfold jpEntryOK jpEntryOKFast
  simp only [VarMap.allMem_eq]
  cases ctx.cert.nodes[i]? with
  | none => rfl
  | some e =>
    dsimp only
    rw [LowerEdgeFast.jpMapSubsetFast_eq, LowerEdgeFast.varMapMemOrPsFast_eq]

/-- `jp j ps jb body`: zero IR steps, the continuation node binds `j` to a valid entry node. -/
def checkJp (ctx : LowerCtx) (n : LowerNode) (j : MonoVar) (ps : List MonoVar)
    (jb body : MonoCode) : Bool :=
  match n.succs with
  | [i] =>
    match ctx.cert.nodes[i]? with
    | none => false
    | some s =>
      decide (s.srcCode = body) && decide (s.irLoc = n.irLoc) &&
      decide (Flow n s) &&
      decide (∀ p ∈ s.varMap, p ∈ n.varMap) && decide (∃ q ∈ s.jpMap, q.1 = j) &&
      s.jpMap.all (fun q => if q.1 = j then jpEntryOK ctx n ps jb q.2 else decide (q ∈ n.jpMap))
  | _ => false

/-- Runtime form of `checkJp`: linear-time `varMap` subset with identity fast path and prebuilt
    `n.jpMap` membership set. -/
def checkJpFast (ctx : LowerCtx) (n : LowerNode) (j : MonoVar) (ps : List MonoVar)
    (jb body : MonoCode) : Bool :=
  match n.succs with
  | [i] =>
    match ctx.cert.nodes[i]? with
    | none => false
    | some s =>
      let jpSet? := LowerEdgeFast.mkJpMapSet? n.jpMap
      decide (s.srcCode = body) && decide (s.irLoc = n.irLoc) &&
      decide (Flow n s) &&
      LowerEdgeFast.varMapSubsetFast s.varMap n.varMap &&
      s.jpMap.any (fun q => q.1 == j) &&
      s.jpMap.all (fun q =>
        if q.1 = j then jpEntryOK ctx n ps jb q.2 else LowerEdgeFast.jpMapContains n.jpMap jpSet? q)
  | _ => false

@[csimp] theorem checkJp_eq_fast : @checkJp = @checkJpFast := by
  funext ctx n j ps jb body
  unfold checkJp checkJpFast
  have hany : ∀ l : List (MonoVar × Nat), l.any (fun q => q.1 == j) = decide (∃ q ∈ l, q.1 = j) :=
    fun l => by
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
  have hmem : ∀ q, LowerEdgeFast.jpMapContains n.jpMap (LowerEdgeFast.mkJpMapSet? n.jpMap) q =
      decide (q ∈ n.jpMap) := fun q => by
    rw [Bool.eq_iff_iff, LowerEdgeFast.jpMapContains_iff, decide_eq_true_eq]
  simp only [LowerEdgeFast.varMapSubsetFast_eq, hany, hmem]

theorem findJpIn_head (j : MonoVar) (jp : MonoJp) (jps : List (MonoVar × MonoJp)) :
    findJpIn ((j, jp) :: jps) j = some jp := by
  simp [findJpIn]

theorem findJpIn_tail (j q : MonoVar) (jp : MonoJp) (jps : List (MonoVar × MonoJp)) (h : q ≠ j) :
    findJpIn ((j, jp) :: jps) q = findJpIn jps q := by
  simp [findJpIn, Ne.symm h]

theorem checkJp_sound {ctx : LowerCtx} {n : LowerNode} {j : MonoVar} {ps : List MonoVar}
    {jb body : MonoCode} (hc : n.srcCode = .jp j ps jb body)
    (h : checkJp ctx n j ps jb body = true) : NodeSimulation ctx n := by
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | jpDef =>
    unfold checkJp at h
    cases hsu : n.succs with
    | nil => simp [hsu] at h
    | cons i rest =>
      cases rest with
      | cons _ _ => simp [hsu] at h
      | nil =>
        cases hn : ctx.cert.nodes[i]? with
        | none => simp [hsu, hn] at h
        | some s =>
          simp only [hsu, hn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
          obtain ⟨⟨⟨⟨⟨hbody, hloc⟩, hdep⟩, hvars⟩, _⟩, hjps⟩ := h
          obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
            hv, hj⟩ := (id hrel)
          cases hms
          refine ⟨i, ctx.mem_succsOf_of_mem (hsu ▸ List.mem_singleton_self i), s, ks, ic, cs, hn, .refl _, ?_⟩
          refine same_rel hrel hloc hdep hbody.symm
            (fun p hp => hv p (hvars p hp)) ?_
          cases hj with
          | mk h1 h2 =>
            refine .mk ?_ ?_
            · intro q hq
              by_cases hqj : q.1 = j
              · have he := hjps q hq
                simp only [hqj, ↓reduceIte] at he
                unfold jpEntryOK at he
                cases hq2 : ctx.cert.nodes[q.2]? with
                | none => simp [hq2] at he
                | some e =>
                  simp only [hq2, Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true,
                    Bool.or_eq_true] at he
                  obtain ⟨⟨⟨⟨⟨⟨hes, _⟩, _⟩, hfst⟩, hall⟩, hlocE⟩, hjbk⟩ := he
                  refine ⟨⟨ps, jb, env.vars, env.jps⟩, e, ?_, rfl, hes, hfst, ?_, ?_⟩
                  · rw [hqj]
                    exact findJpIn_head j _ _
                  · intro f0 blk0 hf0 hb0
                    have hhl : e.irLoc.helperLabel? = n.irLoc.helperLabel? := by
                      have h1 := congrArg IRLoc.helperLabel? hlocE
                      exact h1
                    have hfn : n.irLoc.func? ctx.target = some f0 := by
                      unfold IRLoc.func? at hf0 ⊢
                      rwa [← hhl]
                    have hba : blockAt ctx n e.irLoc.blockId = some blk0 := by
                      simp [blockAt, hfn, hb0]
                    rw [hba] at hjbk
                    have hlen := joinFields_live_count _ _ _ _ (of_decide_eq_true hjbk)
                    have hmap : ((e.varMap.take ps.length).map (fun p => p.2.slotWidth)).sum =
                        (((e.varMap.take ps.length).map Prod.snd).map VarRep.slotWidth).sum := by
                      rw [List.map_map]
                      rfl
                    rw [hmap]
                    simpa only [Array.length_toList] using hlen
                  · intro p hp hpn
                    rcases hall p hp with hpp | hpp
                    · exact absurd hpp (by simpa using hpn)
                    · exact hv p hpp
              · have hqn : q ∈ n.jpMap := by
                  have he := hjps q hq
                  simpa [hqj] using he
                obtain ⟨jp, n', hfi, hn', hb', hpar, hlive, hcap⟩ := h1 q hqn
                exact ⟨jp, n', (findJpIn_tail j q.1 _ _ hqj).trans hfi, hn', hb', hpar, hlive, hcap⟩
            · intro q hq jp n' hfi hn'
              by_cases hqj : q.1 = j
              · have he := hjps q hq
                simp only [hqj, ↓reduceIte] at he
                unfold jpEntryOK at he
                cases hq2 : ctx.cert.nodes[q.2]? with
                | none => simp [hq2] at he
                | some e =>
                  simp only [hq2, Bool.and_eq_true, decide_eq_true_eq] at he
                  obtain ⟨⟨⟨⟨⟨⟨_, hsub⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := he
                  have hfi' : findJpIn ((j, (⟨ps, jb, env.vars, env.jps⟩ : MonoJp)) :: env.jps)
                      q.1 = some jp := hfi
                  rw [hqj, findJpIn_head] at hfi'
                  have hjp : (⟨ps, jb, env.vars, env.jps⟩ : MonoJp) = jp := Option.some.inj hfi'
                  have hne : e = n' := Option.some.inj (hq2.symm.trans hn')
                  subst hjp
                  subst hne
                  exact jp_subset hsub (.mk h1 h2)
              · have hqn : q ∈ n.jpMap := by
                  have he := hjps q hq
                  simpa [hqj] using he
                exact h2 q hqn jp n' ((findJpIn_tail j q.1 _ _ hqj).symm.trans hfi) hn'

/-! ## 6. Join-point jump -/

/-- `jmp j args`: the IR terminator is `Term.jmp` to the block of `j`'s entry node, the arguments
    are registers holding `args`, the block parameters are pairwise distinct and are exactly the
    leading entries of the join node's `varMap`, and every other entry avoids all parameters. -/
def checkJmp (ctx : LowerCtx) (n : LowerNode) (j : MonoVar) (args : List MonoAtom) : Bool :=
  match termAt ctx n, n.jpMap.find? (fun q => q.1 == j) with
  | some (.jmp tgt irArgs), some q =>
    n.succs.contains q.2 &&
    match ctx.cert.nodes[q.2]?, blockAt ctx n tgt with
    | some s, some tb =>
      match joinFields ((s.varMap.take args.length).map Prod.snd) tb.params.toList irArgs.toList with
      | none => false
      | some fields =>
        edgeCheck ctx n s tgt irArgs && checkFields n.varMap args fields &&
        decide (fields.length = args.length) &&
        listNoDup ((s.varMap.take args.length).map Prod.fst) &&
        (s.varMap.drop args.length).all (fun p =>
          decide (p.1 ∉ (s.varMap.take args.length).map Prod.fst) &&
          tb.params.toList.all (fun pr => avoids pr p.2))
    | _, _ => false
  | _, _ => false

/-- Runtime form of `checkJmp`: hoists `takeNames` and `tb.params` into set predicates once
    outside the scan over `s.varMap.drop args.length`. -/
def checkJmpFast (ctx : LowerCtx) (n : LowerNode) (j : MonoVar) (args : List MonoAtom) : Bool :=
  match termAt ctx n, n.jpMap.find? (fun q => q.1 == j) with
  | some (.jmp tgt irArgs), some q =>
    n.succs.contains q.2 &&
    match ctx.cert.nodes[q.2]?, blockAt ctx n tgt with
    | some s, some tb =>
      let take := s.varMap.take args.length
      match joinFields (take.map Prod.snd) tb.params.toList irArgs.toList with
      | none => false
      | some fields =>
        let takeNames := take.map Prod.fst
        edgeCheck ctx n s tgt irArgs && checkFields n.varMap args fields &&
        decide (fields.length = args.length) &&
        listNoDup takeNames &&
        LowerEdgeFast.dropAvoidsFast takeNames tb.params.toList (s.varMap.drop args.length)
    | _, _ => false
  | _, _ => false

@[csimp] theorem checkJmp_eq_fast : @checkJmp = @checkJmpFast := by
  funext ctx n j args
  unfold checkJmp checkJmpFast
  simp only [LowerEdgeFast.dropAvoidsFast_eq]

theorem checkJmp_sound {ctx : LowerCtx} {n : LowerNode} {j : MonoVar} {args : List MonoAtom}
    (hc : n.srcCode = .jmp j args) (h : checkJmp ctx n j args = true) :
    NodeSimulation ctx n := by
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | jmp hJ =>
    have hJ0 := hJ
    unfold checkJmp at h
    cases hT : termAt ctx n with
    | none => simp [hT] at h
    | some t =>
      cases t with
      | jmp tgt irArgs =>
        cases hq : n.jpMap.find? (fun q => q.1 == j) with
        | none => simp [hT, hq] at h
        | some q =>
          cases hs : ctx.cert.nodes[q.2]? with
          | none => simp [hT, hq, hs] at h
          | some s =>
            cases hbt : blockAt ctx n tgt with
            | none => simp [hT, hq, hs, hbt] at h
            | some tb =>
              cases hfields : joinFields ((s.varMap.take args.length).map Prod.snd)
                  tb.params.toList irArgs.toList with
              | none => simp only [hT, hq, hs, hbt, hfields, Bool.and_false, Bool.false_eq_true] at h
              | some fields =>
                simp only [hT, hq, hs, hbt, hfields, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  List.contains_iff_mem] at h
                obtain ⟨hsucc, ⟨⟨⟨hEdge, hflds⟩, hsnd⟩, hnd⟩, hdrop⟩ := h
                have hqm : q ∈ n.jpMap := List.mem_of_find?_eq_some hq
                have hqj : q.1 = j := by simpa using List.find?_some hq
                obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp,
                  hro, hv, hj⟩ := (id hrel)
                cases hms
                have hj0 := hj
                obtain ⟨tb', hbt', hfind, _, hndp, hprot, hloc, hdep, hstep⟩ :=
                  edge_run hT rfl hEdge hf hb hblk hstmts
                have htb : tb' = tb := Option.some.inj (hbt'.symm.trans hbt)
                subst htb
                refine ⟨q.2, (ctx.mem_succsOf_of_mem hsucc), s, ks, _, cs, hs,
                  StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
                unfold jmpTarget at hJ
                cases hfj : env.findJp j with
                | none => simp [hfj] at hJ
                | some jp =>
                  cases hev : evalAtoms env args with
                  | none => simp [hfj, hev] at hJ
                  | some xs =>
                    simp only [hfj, hev, Option.map_eq_some_iff, Prod.mk.injEq] at hJ
                    obtain ⟨e1, hbind, rfl, rfl⟩ := hJ
                    cases hj0 with
                    | mk h1 h2 =>
                      obtain ⟨jp0, s0, hfi, hn0, hb0, hpar, _, hcap⟩ := h1 q hqm
                      have hfi' : findJpIn env.jps j = some jp0 := hqj ▸ hfi
                      have hjp : jp0 = jp := Option.some.inj (hfi'.symm.trans hfj)
                      have hs0 : s0 = s := Option.some.inj (hn0.symm.trans hs)
                      subst hjp
                      subst hs0
                      obtain ⟨vs, hevs, hml⟩ := fields_sound' hv hflds
                      have hvs : vs = xs := Option.some.inj (hevs.symm.trans hev)
                      subst hvs
                      have hlen : jp0.params.length = args.length :=
                        (bindAll_length _ _ _ _ hbind).trans
                          ((matchesList_length _ _ hml).symm.trans
                            (checkFields_length _ _ _ hflds).symm)
                      rw [hlen] at hpar
                      have hndps : listNoDup jp0.params = true := hpar ▸ hnd
                      have htake : s0.varMap.take args.length =
                          jp0.params.zip ((s0.varMap.take args.length).map Prod.snd) := by
                        rw [← hpar]
                        exact (zip_fst_snd _).symm
                      have hpost := joinFields_matches _ _ _ _ _ hfields
                        (bpv_zip ic.st.vregs tb'.params.toList irArgs.toList ic.st hndp) hml
                      refine jump_rel hrel hfind hloc hdep hb0.symm ?_ ?_
                      · intro p hp
                        have hsplit : p ∈ s0.varMap.take args.length ∨ p ∈ s0.varMap.drop args.length := by
                          rw [← List.mem_append, List.take_append_drop]
                          exact hp
                        rcases hsplit with ht | hdr
                        · rw [htake] at ht
                          exact bindAll_zip_matches jp0.params _ vs _ e1 hbind hndps hpost p.1 p.2 ht
                        · have hdp := hdrop p hdr
                          have hpn : p.1 ∉ jp0.params := hpar ▸ hdp.1
                          obtain ⟨val, hjv, hmt⟩ := hcap p (List.mem_of_mem_drop hdr) hpn
                          exact ⟨val, (bindAll_not_mem jp0.params vs _ e1 hbind hpn).trans hjv,
                            matches_bbp tb'.params irArgs ic.st hdp.2 hmt⟩
                      · have hjr := JpEnvRel.jmp hj hqm (by simpa only [hqj] using hJ0) hs
                        exact jp_bbp tb'.params irArgs hprot hjr
      | _ => simp [hT] at h

/-- Zero-step join-point jump when already positioned at the target block with matching arguments. -/
def checkJmpZero (ctx : LowerCtx) (n : LowerNode) (j : MonoVar) (args : List MonoAtom) : Bool :=
  match n.jpMap.find? (fun q => q.1 == j) with
  | some q =>
    match ctx.cert.nodes[q.2]? with
    | some s =>
      n.succs.contains q.2 && decide (s.irLoc = n.irLoc) && decide (Flow n s) &&
      checkFields n.varMap args ((s.varMap.take args.length).map Prod.snd) &&
      listNoDup ((s.varMap.take args.length).map Prod.fst) &&
      (s.varMap.drop args.length).all (fun p =>
        decide (p.1 ∉ (s.varMap.take args.length).map Prod.fst))
    | none => false
  | none => false

/-- Runtime form of `checkJmpZero`: hoists `takeNames` outside the scan over `s.varMap.drop`. -/
def checkJmpZeroFast (ctx : LowerCtx) (n : LowerNode) (j : MonoVar)
    (args : List MonoAtom) : Bool :=
  match n.jpMap.find? (fun q => q.1 == j) with
  | some q =>
    match ctx.cert.nodes[q.2]? with
    | some s =>
      let take := s.varMap.take args.length
      let takeNames := take.map Prod.fst
      n.succs.contains q.2 && decide (s.irLoc = n.irLoc) && decide (Flow n s) &&
      checkFields n.varMap args (take.map Prod.snd) &&
      listNoDup takeNames &&
      LowerEdgeFast.dropNotInFast takeNames (s.varMap.drop args.length)
    | none => false
  | none => false

@[csimp] theorem checkJmpZero_eq_fast : @checkJmpZero = @checkJmpZeroFast := by
  funext ctx n j args
  unfold checkJmpZero checkJmpZeroFast
  simp only [LowerEdgeFast.dropNotInFast_eq]

theorem checkJmpZero_sound {ctx : LowerCtx} {n : LowerNode} {j : MonoVar} {args : List MonoAtom}
    (hc : n.srcCode = .jmp j args) (h : checkJmpZero ctx n j args = true) :
    NodeSimulation ctx n := by
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | jmp hJ =>
    have hJ0 := hJ
    unfold checkJmpZero at h
    cases hq : n.jpMap.find? (fun q => q.1 == j) with
    | none => simp [hq] at h
    | some q =>
      cases hs : ctx.cert.nodes[q.2]? with
      | none => simp [hq, hs] at h
      | some s =>
        simp only [hq, hs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨⟨hsucc, hloc⟩, hflow⟩, hflds⟩, hnd⟩, hdrop⟩ := h
        have hqm : q ∈ n.jpMap := List.mem_of_find?_eq_some hq
        have hqj : q.1 = j := by simpa using List.find?_some hq
        obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp,
          hro, hv, hj⟩ := (id hrel)
        cases hms
        have hj0 := hj
        refine ⟨q.2, (ctx.mem_succsOf_of_mem hsucc), s, ks, ic, cs, hs, .refl _, ?_⟩
        unfold jmpTarget at hJ
        cases hfj : env.findJp j with
        | none => simp [hfj] at hJ
        | some jp =>
          cases hev : evalAtoms env args with
          | none => simp [hfj, hev] at hJ
          | some xs =>
            simp only [hfj, hev, Option.map_eq_some_iff, Prod.mk.injEq] at hJ
            obtain ⟨e1, hbind, rfl, rfl⟩ := hJ
            cases hj0 with
            | mk h1 h2 =>
              obtain ⟨jp0, s0, hfi, hn0, hb0, hpar, _, hcap⟩ := h1 q hqm
              have hfi' : findJpIn env.jps j = some jp0 := hqj ▸ hfi
              have hjp : jp0 = jp := Option.some.inj (hfi'.symm.trans hfj)
              have hs0 : s0 = s := Option.some.inj (hn0.symm.trans hs)
              subst hjp
              subst hs0
              obtain ⟨vs, hevs, hml⟩ := fields_sound' hv hflds
              have hvs : vs = xs := Option.some.inj (hevs.symm.trans hev)
              subst hvs
              have hlen : jp0.params.length = args.length :=
                (bindAll_length _ _ _ _ hbind).trans
                  ((matchesList_length _ _ hml).symm.trans
                    (checkFields_length _ _ _ hflds).symm)
              rw [hlen] at hpar
              have hndps : listNoDup jp0.params = true := hpar ▸ hnd
              have htake : s0.varMap.take args.length =
                  jp0.params.zip ((s0.varMap.take args.length).map Prod.snd) := by
                rw [← hpar]
                exact (zip_fst_snd _).symm
              refine same_rel hrel hloc hflow hb0.symm ?_ ?_
              · intro p hp
                have hsplit : p ∈ s0.varMap.take args.length ∨ p ∈ s0.varMap.drop args.length := by
                  rw [← List.mem_append, List.take_append_drop]
                  exact hp
                rcases hsplit with ht | hdr
                · rw [htake] at ht
                  exact bindAll_zip_matches jp0.params _ vs _ e1 hbind hndps hml p.1 p.2 ht
                · have hpn : p.1 ∉ jp0.params := hpar ▸ hdrop p hdr
                  obtain ⟨val, hjv, hmt⟩ := hcap p (List.mem_of_mem_drop hdr) hpn
                  exact ⟨val, (bindAll_not_mem jp0.params vs _ e1 hbind hpn).trans hjv, hmt⟩
              · exact JpEnvRel.jmp hj hqm (by simpa only [hqj] using hJ0) hs

def joinedArmWith (boolMode : Bool) (ctx : LowerCtx) (n : LowerNode) (payload : VReg)
    (ps : List MonoVar) (body : MonoCode) (tgt : BlockId) : Bool :=
  listNoDup ps && decide (ps.length = 2) && n.succs.any fun i =>
    match ctx.cert.nodes[i]?, blockAt ctx n tgt with
    | some s, some tb =>
      decide (s.srcCode = body ∧ tb.params = #[]) && edgeCheck ctx n s tgt #[] &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) && VarMap.allMem n.varMap s.varMap (fun p kept =>
        if p.1 ∈ ps then decide (p ∈ ps.zip [okResultRep boolMode payload, .erased])
        else kept)
    | _, _ => false

/-- Runtime form of `joinedArmWith`: linear-time `jpMap`/`varMap` checks. -/
def joinedArmWithFast (boolMode : Bool) (ctx : LowerCtx) (n : LowerNode) (payload : VReg)
    (ps : List MonoVar) (body : MonoCode) (tgt : BlockId) : Bool :=
  listNoDup ps && decide (ps.length = 2) && n.succs.any fun i =>
    match ctx.cert.nodes[i]?, blockAt ctx n tgt with
    | some s, some tb =>
      decide (s.srcCode = body ∧ tb.params = #[]) && edgeCheck ctx n s tgt #[] &&
      LowerEdgeFast.jpMapSubsetFast s.jpMap n.jpMap &&
      LowerEdgeFast.varMapBindOrMemFast ps [okResultRep boolMode payload, .erased] s.varMap n.varMap
    | _, _ => false

@[csimp] theorem joinedArmWith_eq_fast : @joinedArmWith = @joinedArmWithFast := by
  funext boolMode ctx n payload ps body tgt
  unfold joinedArmWith joinedArmWithFast
  simp only [VarMap.allMem_eq, LowerEdgeFast.jpMapSubsetFast_eq, LowerEdgeFast.varMapBindOrMemFast_eq]

theorem joinedArmWith_sound {boolMode : Bool} {ctx : LowerCtx} {n : LowerNode}
    {payload : VReg} {ps : List MonoVar} {body : MonoCode} {tgt : BlockId}
    {ks : List CallFrameRel} {x : Input} {env env' : MonoEnv} {k : MonoKont}
    {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor} {t : Term} {v : MonoVal}
    (hA : joinedArmWith boolMode ctx n payload ps body tgt = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hval : (okResultRep boolMode payload).Matches ic.st v)
    (hbind : bindAll env ps [v, .erased] = some env')
    (hT : termAt ctx n = some t) (hE : evalIRTerm t ic.st = .jump tgt #[]) :
    ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env' k mc) ic' cs' := by
  simp only [joinedArmWith, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hA
  obtain ⟨⟨hnd, _⟩, i, hi, ha⟩ := hA
  split at ha
  next s tb hn htb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true] at ha
    obtain ⟨⟨⟨⟨hbody, hparams⟩, hedge⟩, hjpsub⟩, hvars⟩ := ha
    have hrel0 := hrel
    obtain ⟨_, _, _, _, hms, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _, _, _, _, hv, hj⟩ := hrel0
    cases hms
    obtain ⟨tb', htb', hfind, _, _, hprot, hloc, hflow, hstep⟩ :=
      edge_run hT hE hedge hf hb hblk hstmts
    cases Option.some.inj (htb.symm.trans htb')
    have hst : (jumpCursor ic tb tgt #[]).st = ic.st := by
      simp [jumpCursor, hparams, bindBlockParams_empty]
    refine ⟨i, (ctx.mem_succsOf_of_mem hi), s, ks, _, cs, hn, StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
    refine jump_rel hrel hfind hloc hflow hbody.symm ?_ ?_
    · intro p hp
      rw [hst]
      by_cases hmem : p.1 ∈ ps
      · have hzip := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hzip
        exact bindAll_zip_matches ps [okResultRep boolMode payload, .erased] _ env env' hbind hnd
          (by simp [VarRep.MatchesList, VarRep.Matches, hval]) p.1 p.2 hzip
      · have hmem' := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hmem'
        obtain ⟨v0, he, hm⟩ := hv p hmem'
        exact ⟨v0, (bindAll_not_mem ps _ env env' hbind hmem).trans he, hm⟩
    · rw [hst, bindAll_jps env ps _ env' hbind]
      exact LeanSVM.Compiler.LowerValue.jp_subset hjpsub hj
  next => contradiction


/-- One joined-result arm binds the payload and the erased state field. -/
def joinedArm (ctx : LowerCtx) (n : LowerNode) (payload : VReg)
    (ps : List MonoVar) (body : MonoCode) (tgt : BlockId) : Bool :=
  listNoDup ps && decide (ps.length = 2) && n.succs.any fun i =>
    match ctx.cert.nodes[i]?, blockAt ctx n tgt with
    | some s, some tb =>
      decide (s.srcCode = body ∧ tb.params = #[]) && edgeCheck ctx n s tgt #[] &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) && VarMap.allMem n.varMap s.varMap (fun p kept =>
        if p.1 ∈ ps then decide (p ∈ ps.zip [.reg payload, .erased]) else kept)
    | _, _ => false

/-- Runtime form of `joinedArm`: linear-time `jpMap`/`varMap` checks. -/
def joinedArmFast (ctx : LowerCtx) (n : LowerNode) (payload : VReg)
    (ps : List MonoVar) (body : MonoCode) (tgt : BlockId) : Bool :=
  listNoDup ps && decide (ps.length = 2) && n.succs.any fun i =>
    match ctx.cert.nodes[i]?, blockAt ctx n tgt with
    | some s, some tb =>
      decide (s.srcCode = body ∧ tb.params = #[]) && edgeCheck ctx n s tgt #[] &&
      LowerEdgeFast.jpMapSubsetFast s.jpMap n.jpMap &&
      LowerEdgeFast.varMapBindOrMemFast ps [.reg payload, .erased] s.varMap n.varMap
    | _, _ => false

@[csimp] theorem joinedArm_eq_fast : @joinedArm = @joinedArmFast := by
  funext ctx n payload ps body tgt
  unfold joinedArm joinedArmFast
  simp only [VarMap.allMem_eq, LowerEdgeFast.jpMapSubsetFast_eq, LowerEdgeFast.varMapBindOrMemFast_eq]

/-- One joined-result error arm binds `[.reg payload, .erased]` and may also narrow the
    scrutinee `d` to `.ctorTag 1 [.reg payload, .erased]` when not shadowed by `ps`. -/
def joinedErrArm (ctx : LowerCtx) (n : LowerNode) (d : MonoVar) (payload : VReg)
    (ps : List MonoVar) (body : MonoCode) (tgt : BlockId) : Bool :=
  listNoDup ps && decide (ps.length = 2) && n.succs.any fun i =>
    match ctx.cert.nodes[i]?, blockAt ctx n tgt with
    | some s, some tb =>
      decide (s.srcCode = body ∧ tb.params = #[]) && edgeCheck ctx n s tgt #[] &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) && s.varMap.all (fun p =>
        if p.1 ∈ ps then decide (p ∈ ps.zip [.reg payload, .erased])
        else decide (p ∈ n.varMap ∨ p = (d, .ctorTag 1 [.reg payload, .erased])))
    | _, _ => false

/-- Runtime form of `joinedErrArm`: linear-time `jpMap`/`varMap` checks. -/
def joinedErrArmFast (ctx : LowerCtx) (n : LowerNode) (d : MonoVar) (payload : VReg)
    (ps : List MonoVar) (body : MonoCode) (tgt : BlockId) : Bool :=
  listNoDup ps && decide (ps.length = 2) && n.succs.any fun i =>
    match ctx.cert.nodes[i]?, blockAt ctx n tgt with
    | some s, some tb =>
      decide (s.srcCode = body ∧ tb.params = #[]) && edgeCheck ctx n s tgt #[] &&
      LowerEdgeFast.jpMapSubsetFast s.jpMap n.jpMap &&
      LowerEdgeFast.varMapBindOrMemExtraFast ps [.reg payload, .erased]
        (d, .ctorTag 1 [.reg payload, .erased]) s.varMap n.varMap
    | _, _ => false

@[csimp] theorem joinedErrArm_eq_fast : @joinedErrArm = @joinedErrArmFast := by
  funext ctx n d payload ps body tgt
  unfold joinedErrArm joinedErrArmFast
  simp only [LowerEdgeFast.jpMapSubsetFast_eq, LowerEdgeFast.varMapBindOrMemExtraFast_eq]

/-- Dispatch a dynamic SvmStep using the actual zero-tag branch. -/
def checkJoinedStepCases (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode with
  | .cases d [(0, ps, okBody), (1, qs, errBody)] none =>
    match n.varMap.lookup? d, termAt ctx n with
    | some (.joinedStep tag payload), some (.brCmpImm .eq r imm ok ys err ns) =>
      decide (tag = r ∧ imm = 0 ∧ ys = #[] ∧ ns = #[]) &&
        joinedArm ctx n payload ps okBody ok && joinedErrArm ctx n d payload qs errBody err
    | _, _ => false
  | _ => false

theorem joinedErrArm_sound {ctx : LowerCtx} {n : LowerNode} {d : MonoVar} {payload : VReg}
    {ps : List MonoVar} {body : MonoCode} {tgt : BlockId}
    {ks : List CallFrameRel} {x : Input} {env env' : MonoEnv} {k : MonoKont}
    {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor} {t : Term}
    (hA : joinedErrArm ctx n d payload ps body tgt = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hd : env.vars d = some (.ctor 1 [.scalar (ic.st.vregs payload), .erased]))
    (hbind : bindAll env ps [.scalar (ic.st.vregs payload), .erased] = some env')
    (hT : termAt ctx n = some t) (hE : evalIRTerm t ic.st = .jump tgt #[]) :
    ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env' k mc) ic' cs' := by
  simp only [joinedErrArm, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hA
  obtain ⟨⟨hnd, _⟩, i, hi, ha⟩ := hA
  split at ha
  next s tb hn htb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha
    obtain ⟨⟨⟨⟨hbody, hparams⟩, hedge⟩, hjpsub⟩, hvars⟩ := ha
    have hrel0 := hrel
    obtain ⟨_, _, _, _, hms, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _, _, _, _, hv, hj⟩ := hrel0
    cases hms
    obtain ⟨tb', htb', hfind, _, _, hprot, hloc, hflow, hstep⟩ :=
      edge_run hT hE hedge hf hb hblk hstmts
    cases Option.some.inj (htb.symm.trans htb')
    have hst : (jumpCursor ic tb tgt #[]).st = ic.st := by
      simp [jumpCursor, hparams, bindBlockParams_empty]
    refine ⟨i, (ctx.mem_succsOf_of_mem hi), s, ks, _, cs, hn, StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
    refine jump_rel hrel hfind hloc hflow hbody.symm ?_ ?_
    · intro p hp
      rw [hst]
      by_cases hmem : p.1 ∈ ps
      · have hzip := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hzip
        exact bindAll_zip_matches ps [.reg payload, .erased] _ env env' hbind hnd
          (by simp [VarRep.MatchesList, VarRep.Matches]) p.1 p.2 hzip
      · have hmem' := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hmem'
        rcases hmem' with hin | heq
        · obtain ⟨v, he, hm⟩ := hv p hin
          exact ⟨v, (bindAll_not_mem ps _ env env' hbind hmem).trans he, hm⟩
        · subst heq
          exact ⟨_, (bindAll_not_mem ps _ env env' hbind hmem).trans hd,
            by simp [VarRep.Matches, VarRep.MatchesList]⟩
    · rw [hst, bindAll_jps env ps _ env' hbind]
      exact jp_subset hjpsub hj
  next => contradiction

theorem joinedArm_sound {ctx : LowerCtx} {n : LowerNode} {payload : VReg}
    {ps : List MonoVar} {body : MonoCode} {tgt : BlockId}
    {ks : List CallFrameRel} {x : Input} {env env' : MonoEnv} {k : MonoKont}
    {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor} {t : Term}
    (hA : joinedArm ctx n payload ps body tgt = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hbind : bindAll env ps [.scalar (ic.st.vregs payload), .erased] = some env')
    (hT : termAt ctx n = some t) (hE : evalIRTerm t ic.st = .jump tgt #[]) :
    ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env' k mc) ic' cs' := by
  simp only [joinedArm, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hA
  obtain ⟨⟨hnd, _⟩, i, hi, ha⟩ := hA
  split at ha
  next s tb hn htb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true] at ha
    obtain ⟨⟨⟨⟨hbody, hparams⟩, hedge⟩, hjpsub⟩, hvars⟩ := ha
    have hrel0 := hrel
    obtain ⟨_, _, _, _, hms, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _, _, _, _, hv, hj⟩ := hrel0
    cases hms
    obtain ⟨tb', htb', hfind, _, _, hprot, hloc, hflow, hstep⟩ :=
      edge_run hT hE hedge hf hb hblk hstmts
    cases Option.some.inj (htb.symm.trans htb')
    have hst : (jumpCursor ic tb tgt #[]).st = ic.st := by
      simp [jumpCursor, hparams, bindBlockParams_empty]
    refine ⟨i, (ctx.mem_succsOf_of_mem hi), s, ks, _, cs, hn, StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
    refine jump_rel hrel hfind hloc hflow hbody.symm ?_ ?_
    · intro p hp
      rw [hst]
      by_cases hmem : p.1 ∈ ps
      · have hzip := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hzip
        exact bindAll_zip_matches ps [.reg payload, .erased] _ env env' hbind hnd
          (by simp [VarRep.MatchesList, VarRep.Matches]) p.1 p.2 hzip
      · have hmem' := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hmem'
        obtain ⟨v, he, hm⟩ := hv p hmem'
        exact ⟨v, (bindAll_not_mem ps _ env env' hbind hmem).trans he, hm⟩
    · rw [hst, bindAll_jps env ps _ env' hbind]
      exact jp_subset hjpsub hj
  next => contradiction

theorem checkJoinedStepCases_sound {ctx : LowerCtx} {n : LowerNode}
    (h : checkJoinedStepCases ctx n = true) : NodeSimulation ctx n := by
  unfold checkJoinedStepCases at h
  split at h
  next d ps okBody qs errBody hc =>
    split at h
    next tag payload r imm ok ys err ns hl ht =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl, rfl, rfl⟩, hok⟩, herr⟩ := h
      refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
      intro ks x env k mc ic cs hr code' env' k' mc' hs
      have hr0 := hr
      obtain ⟨_, _, _, _, hms, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr0
      cases hms
      obtain ⟨v, he, hm⟩ := hv _ (lookup_mem hl)
      change v = .ctor (if ic.st.vregs tag = 0 then 0 else 1)
        [.scalar (ic.st.vregs payload), .erased] at hm
      subst v
      rw [hc] at hs
      cases hs with
      | casesTake htake =>
        have hzext : signExt32 0 = 0 := rfl
        by_cases hz : ic.st.vregs tag = 0
        · simp [casesTarget, he, hz, selectAlt] at htake
          obtain ⟨e, hb, rfl, rfl⟩ := htake
          exact joinedArm_sound hok hr hb ht (by simp [evalIRTerm, CmpOp.evalU64, hzext, hz])
        · simp [casesTarget, he, hz, selectAlt] at htake
          obtain ⟨e, hb, rfl, rfl⟩ := htake
          have he' : env.vars d = some (.ctor 1 [.scalar (ic.st.vregs payload), .erased]) := by
            simpa [hz] using he
          exact joinedErrArm_sound herr hr he' hb ht (by simp [evalIRTerm, CmpOp.evalU64, hzext, hz])
    next => contradiction
  next => contradiction

/-- Match the ok arm of a dynamic 3-register pair join: binds `[pair(v1, v2), erased]`. -/
def joinedPairOkArm (ctx : LowerCtx) (n : LowerNode) (v1 v2 : VReg) (ps : List MonoVar)
    (body : MonoCode) (tgt : BlockId) : Bool :=
  listNoDup ps && decide (ps.length = 2) && n.succs.any fun i =>
    match ctx.cert.nodes[i]?, blockAt ctx n tgt with
    | some s, some tb =>
      decide (s.srcCode = body ∧ tb.params = #[]) && edgeCheck ctx n s tgt #[] &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) && VarMap.allMem n.varMap s.varMap (fun p kept =>
        if p.1 ∈ ps then
          decide (p ∈ ps.zip [.ctorTag LowerSource.pairTag [.reg v1, .reg v2], .erased])
        else kept)
    | _, _ => false

/-- Runtime form of `joinedPairOkArm`: linear-time `jpMap`/`varMap` checks. -/
def joinedPairOkArmFast (ctx : LowerCtx) (n : LowerNode) (v1 v2 : VReg) (ps : List MonoVar)
    (body : MonoCode) (tgt : BlockId) : Bool :=
  listNoDup ps && decide (ps.length = 2) && n.succs.any fun i =>
    match ctx.cert.nodes[i]?, blockAt ctx n tgt with
    | some s, some tb =>
      decide (s.srcCode = body ∧ tb.params = #[]) && edgeCheck ctx n s tgt #[] &&
      LowerEdgeFast.jpMapSubsetFast s.jpMap n.jpMap &&
      LowerEdgeFast.varMapBindOrMemFast ps
        [.ctorTag LowerSource.pairTag [.reg v1, .reg v2], .erased] s.varMap n.varMap
    | _, _ => false

@[csimp] theorem joinedPairOkArm_eq_fast : @joinedPairOkArm = @joinedPairOkArmFast := by
  funext ctx n v1 v2 ps body tgt
  unfold joinedPairOkArm joinedPairOkArmFast
  simp only [VarMap.allMem_eq, LowerEdgeFast.jpMapSubsetFast_eq, LowerEdgeFast.varMapBindOrMemFast_eq]

/-- Dispatch a dynamic pair-valued SvmStep using the actual zero-tag branch. -/
def checkJoinedPairCases (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode with
  | .cases d [(0, ps, okBody), (1, qs, errBody)] none =>
    match n.varMap.lookup? d, termAt ctx n with
    | some (.joinedPair tag v1 v2), some (.brCmpImm .eq r imm ok ys err ns) =>
      decide (tag = r ∧ imm = 0 ∧ ys = #[] ∧ ns = #[]) &&
        joinedPairOkArm ctx n v1 v2 ps okBody ok && joinedErrArm ctx n d v1 qs errBody err
    | _, _ => false
  | _ => false

theorem joinedPairOkArm_sound {ctx : LowerCtx} {n : LowerNode} {v1 v2 : VReg}
    {ps : List MonoVar} {body : MonoCode} {tgt : BlockId}
    {ks : List CallFrameRel} {x : Input} {env env' : MonoEnv} {k : MonoKont}
    {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor} {t : Term}
    (hA : joinedPairOkArm ctx n v1 v2 ps body tgt = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hbind : bindAll env ps
      [.ctor LowerSource.pairTag [.scalar (ic.st.vregs v1), .scalar (ic.st.vregs v2)], .erased] =
      some env')
    (hT : termAt ctx n = some t) (hE : evalIRTerm t ic.st = .jump tgt #[]) :
    ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env' k mc) ic' cs' := by
  simp only [joinedPairOkArm, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hA
  obtain ⟨⟨hnd, _⟩, i, hi, ha⟩ := hA
  split at ha
  next s tb hn htb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true] at ha
    obtain ⟨⟨⟨⟨hbody, hparams⟩, hedge⟩, hjpsub⟩, hvars⟩ := ha
    have hrel0 := hrel
    obtain ⟨_, _, _, _, hms, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _, _, _, _, hv, hj⟩ := hrel0
    cases hms
    obtain ⟨tb', htb', hfind, _, _, hprot, hloc, hflow, hstep⟩ :=
      edge_run hT hE hedge hf hb hblk hstmts
    cases Option.some.inj (htb.symm.trans htb')
    have hst : (jumpCursor ic tb tgt #[]).st = ic.st := by
      simp [jumpCursor, hparams, bindBlockParams_empty]
    refine ⟨i, (ctx.mem_succsOf_of_mem hi), s, ks, _, cs, hn, StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
    refine jump_rel hrel hfind hloc hflow hbody.symm ?_ ?_
    · intro p hp
      rw [hst]
      by_cases hmem : p.1 ∈ ps
      · have hzip := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hzip
        exact bindAll_zip_matches ps [.ctorTag LowerSource.pairTag [.reg v1, .reg v2], .erased] _
          env env' hbind hnd (by simp [VarRep.MatchesList, VarRep.Matches]) p.1 p.2 hzip
      · have hmem' := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hmem'
        obtain ⟨v, he, hm⟩ := hv p hmem'
        exact ⟨v, (bindAll_not_mem ps _ env env' hbind hmem).trans he, hm⟩
    · rw [hst, bindAll_jps env ps _ env' hbind]
      exact jp_subset hjpsub hj
  next => contradiction

theorem checkJoinedPairCases_sound {ctx : LowerCtx} {n : LowerNode}
    (h : checkJoinedPairCases ctx n = true) : NodeSimulation ctx n := by
  unfold checkJoinedPairCases at h
  split at h
  next d ps okBody qs errBody hc =>
    split at h
    next tag v1 v2 r imm ok ys err ns hl ht =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl, rfl, rfl⟩, hok⟩, herr⟩ := h
      refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
      intro ks x env k mc ic cs hr code' env' k' mc' hs
      have hr0 := hr
      obtain ⟨_, _, _, _, hms, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr0
      cases hms
      obtain ⟨v, he, hm⟩ := hv _ (lookup_mem hl)
      rw [hc] at hs
      cases hs with
      | casesTake htake =>
        have hzext : signExt32 0 = 0 := rfl
        by_cases hz : ic.st.vregs tag = 0
        · simp only [VarRep.Matches, hz, ↓reduceIte] at hm
          subst v
          simp [casesTarget, he, selectAlt] at htake
          obtain ⟨e, hb, rfl, rfl⟩ := htake
          exact joinedPairOkArm_sound hok hr hb ht (by simp [evalIRTerm, CmpOp.evalU64, hzext, hz])
        · simp only [VarRep.Matches, hz, ↓reduceIte] at hm
          subst v
          simp [casesTarget, he, selectAlt] at htake
          obtain ⟨e, hb, rfl, rfl⟩ := htake
          exact joinedErrArm_sound herr hr he hb ht (by simp [evalIRTerm, CmpOp.evalU64, hzext, hz])
    next => contradiction
  next => contradiction

/-- Match the ok arm of a dynamic structured join: binds `[okRep, erased]`. -/
def joinedStructOkArm (ctx : LowerCtx) (n : LowerNode) (okRep : VarRep) (ps : List MonoVar)
    (body : MonoCode) (tgt : BlockId) : Bool :=
  listNoDup ps && decide (ps.length = 2) && n.succs.any fun i =>
    match ctx.cert.nodes[i]?, blockAt ctx n tgt with
    | some s, some tb =>
      decide (s.srcCode = body ∧ tb.params = #[]) && edgeCheck ctx n s tgt #[] &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) && VarMap.allMem n.varMap s.varMap (fun p kept =>
        if p.1 ∈ ps then
          decide (p ∈ ps.zip [okRep, .erased])
        else kept)
    | _, _ => false

/-- Runtime form of `joinedStructOkArm`: linear-time `jpMap`/`varMap` checks. -/
def joinedStructOkArmFast (ctx : LowerCtx) (n : LowerNode) (okRep : VarRep) (ps : List MonoVar)
    (body : MonoCode) (tgt : BlockId) : Bool :=
  listNoDup ps && decide (ps.length = 2) && n.succs.any fun i =>
    match ctx.cert.nodes[i]?, blockAt ctx n tgt with
    | some s, some tb =>
      decide (s.srcCode = body ∧ tb.params = #[]) && edgeCheck ctx n s tgt #[] &&
      LowerEdgeFast.jpMapSubsetFast s.jpMap n.jpMap &&
      LowerEdgeFast.varMapBindOrMemFast ps [okRep, .erased] s.varMap n.varMap
    | _, _ => false

@[csimp] theorem joinedStructOkArm_eq_fast : @joinedStructOkArm = @joinedStructOkArmFast := by
  funext ctx n okRep ps body tgt
  unfold joinedStructOkArm joinedStructOkArmFast
  simp only [VarMap.allMem_eq, LowerEdgeFast.jpMapSubsetFast_eq, LowerEdgeFast.varMapBindOrMemFast_eq]

/-- Dispatch a dynamic structured-payload SvmStep using the actual zero-tag branch. -/
def checkJoinedStructCases (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode with
  | .cases d [(0, ps, okBody), (1, qs, errBody)] none =>
    match n.varMap.lookup? d, termAt ctx n with
    | some (.joinedStruct tag okRep errReg), some (.brCmpImm .eq r imm ok ys err ns) =>
      decide (tag = r ∧ imm = 0 ∧ ys = #[] ∧ ns = #[]) &&
        joinedStructOkArm ctx n okRep ps okBody ok && joinedErrArm ctx n d errReg qs errBody err
    | _, _ => false
  | _ => false

theorem joinedStructOkArm_sound {ctx : LowerCtx} {n : LowerNode} {okRep : VarRep}
    {payload : MonoVal} {ps : List MonoVar} {body : MonoCode} {tgt : BlockId}
    {ks : List CallFrameRel} {x : Input} {env env' : MonoEnv} {k : MonoKont}
    {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor} {t : Term}
    (hA : joinedStructOkArm ctx n okRep ps body tgt = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hokm : okRep.Matches ic.st payload)
    (hbind : bindAll env ps [payload, .erased] = some env')
    (hT : termAt ctx n = some t) (hE : evalIRTerm t ic.st = .jump tgt #[]) :
    ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env' k mc) ic' cs' := by
  simp only [joinedStructOkArm, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hA
  obtain ⟨⟨hnd, _⟩, i, hi, ha⟩ := hA
  split at ha
  next s tb hn htb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true] at ha
    obtain ⟨⟨⟨⟨hbody, hparams⟩, hedge⟩, hjpsub⟩, hvars⟩ := ha
    have hrel0 := hrel
    obtain ⟨_, _, _, _, hms, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _, _, _, _, hv, hj⟩ := hrel0
    cases hms
    obtain ⟨tb', htb', hfind, _, _, hprot, hloc, hflow, hstep⟩ :=
      edge_run hT hE hedge hf hb hblk hstmts
    cases Option.some.inj (htb.symm.trans htb')
    have hst : (jumpCursor ic tb tgt #[]).st = ic.st := by
      simp [jumpCursor, hparams, bindBlockParams_empty]
    refine ⟨i, (ctx.mem_succsOf_of_mem hi), s, ks, _, cs, hn, StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
    refine jump_rel hrel hfind hloc hflow hbody.symm ?_ ?_
    · intro p hp
      rw [hst]
      by_cases hmem : p.1 ∈ ps
      · have hzip := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hzip
        exact bindAll_zip_matches ps [okRep, .erased] [payload, .erased]
          env env' hbind hnd ⟨hokm, True.intro, True.intro⟩ p.1 p.2 hzip
      · have hmem' := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hmem'
        obtain ⟨v, he, hm⟩ := hv p hmem'
        exact ⟨v, (bindAll_not_mem ps _ env env' hbind hmem).trans he, hm⟩
    · rw [hst, bindAll_jps env ps _ env' hbind]
      exact jp_subset hjpsub hj
  next => contradiction

theorem checkJoinedStructCases_sound {ctx : LowerCtx} {n : LowerNode}
    (h : checkJoinedStructCases ctx n = true) : NodeSimulation ctx n := by
  unfold checkJoinedStructCases at h
  split at h
  next d ps okBody qs errBody hc =>
    split at h
    next tag okRep errReg r imm ok ys err ns hl ht =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl, rfl, rfl⟩, hok⟩, herr⟩ := h
      refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
      intro ks x env k mc ic cs hr code' env' k' mc' hs
      have hr0 := hr
      obtain ⟨_, _, _, _, hms, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr0
      cases hms
      obtain ⟨v, he, hm⟩ := hv _ (lookup_mem hl)
      rw [hc] at hs
      cases hs with
      | casesTake htake =>
        have hzext : signExt32 0 = 0 := rfl
        by_cases hz : ic.st.vregs tag = 0
        · simp only [VarRep.Matches, hz, ↓reduceIte] at hm
          obtain ⟨payload, rfl, hokm⟩ := hm
          simp [casesTarget, he, selectAlt] at htake
          obtain ⟨e, hb, rfl, rfl⟩ := htake
          exact joinedStructOkArm_sound hok hr hokm hb ht
            (by simp [evalIRTerm, CmpOp.evalU64, hzext, hz])
        · simp only [VarRep.Matches, hz, ↓reduceIte] at hm
          subst v
          simp [casesTarget, he, selectAlt] at htake
          obtain ⟨e, hb, rfl, rfl⟩ := htake
          exact joinedErrArm_sound herr hr he hb ht (by simp [evalIRTerm, CmpOp.evalU64, hzext, hz])
    next => contradiction
  next => contradiction

theorem ctor_pair_match {st : IRState} {tag : Nat} {rep : VarRep} {v : MonoVal}
    (hm : (VarRep.ctorTag tag [rep, .erased]).Matches st v) :
    ∃ a, v = .ctor tag [a, .erased] ∧ rep.Matches st a := by
  cases v
  all_goals try contradiction
  next t fs =>
    obtain ⟨rfl, hm⟩ := hm
    cases fs with
    | nil => contradiction
    | cons a fs =>
      cases fs with
      | nil => simp [VarRep.MatchesList] at hm
      | cons b fs =>
        cases fs with
        | cons _ _ => simp [VarRep.MatchesList] at hm
        | nil =>
          obtain ⟨ha, hb, _⟩ := hm
          cases b
          all_goals try contradiction
          next => exact ⟨a, rfl, ha⟩

/-- A folded two-parameter SvmStep join jumps directly to its statically selected arm. -/
def checkFoldedJoinedStepCases (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode with
  | .cases d alts _ =>
    match n.varMap.lookup? d, blockAt ctx n n.irLoc.blockId, termAt ctx n with
    | some (.ctorTag tag [.reg payload, .erased]), some b, some (.jmp tgt args) =>
      decide (args = #[] ∧ b.params.size = 2 ∧ b.stmts = #[] ∧ n.irLoc.stmtIdx = 0) &&
        match alts.find? (fun a => a.1 == tag) with
        | some (_, ps, body) => joinedArm ctx n payload ps body tgt
        | none => false
    | _, _, _ => false
  | _ => false

/-- Static constructor fields, without interpreting a dynamic joined tag. -/
theorem ctor_payload_match {st : IRState} {tag : Nat} {payload : VReg} {v : MonoVal}
    (hm : (VarRep.ctorTag tag [.reg payload, .erased]).Matches st v) :
    v = .ctor tag [.scalar (st.vregs payload), .erased] := by
  cases v
  all_goals try contradiction
  next t fs =>
    obtain ⟨rfl, hm⟩ := hm
    cases fs with
    | nil => contradiction
    | cons a fs =>
      cases fs with
      | nil => simp [VarRep.MatchesList] at hm
      | cons b fs =>
        cases fs with
        | cons _ _ => simp [VarRep.MatchesList] at hm
        | nil =>
          obtain ⟨ha, hb, _⟩ := hm
          cases a
          all_goals try contradiction
          next w =>
            cases b
            all_goals try contradiction
            next =>
              change st.vregs payload = w at ha
              subst w
              rfl

theorem checkFoldedJoinedStepCases_sound {ctx : LowerCtx} {n : LowerNode}
    (h : checkFoldedJoinedStepCases ctx n = true) : NodeSimulation ctx n := by
  unfold checkFoldedJoinedStepCases at h
  split at h
  next d alts dflt hc =>
    split at h
    next tag payload b tgt args hl hb ht =>
      obtain ⟨hshape, hArm⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨rfl, _⟩ := of_decide_eq_true hshape
      split at hArm
      next armTag ps body hfind =>
        refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
        intro ks x env k mc ic cs hr code' env' k' mc' hs
        have hr0 := hr
        obtain ⟨_, _, _, _, hms, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr0
        cases hms
        obtain ⟨v, he, hm⟩ := hv _ (lookup_mem hl)
        have hm := ctor_payload_match hm
        subst v
        rw [hc] at hs
        cases hs with
        | casesTake htake =>
          simp [casesTarget, he, selectAlt, hfind] at htake
          obtain ⟨e, hbind, rfl, rfl⟩ := htake
          exact joinedArm_sound hArm hr hbind ht rfl
      next => contradiction
    next => contradiction
  next => contradiction

def checkFoldedBoolJoinedStepCases (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode with
  | .cases d alts _ =>
    match n.varMap.lookup? d, blockAt ctx n n.irLoc.blockId, termAt ctx n with
    | some (.ctorTag tag [.boolReg payload, .erased]), some b, some (.jmp tgt args) =>
      decide (args = #[] ∧ b.params.size = 2 ∧ b.stmts = #[] ∧ n.irLoc.stmtIdx = 0) &&
        match alts.find? (fun a => a.1 == tag) with
        | some (_, ps, body) => joinedArmWith true ctx n payload ps body tgt
        | none => false
    | _, _, _ => false
  | _ => false

theorem checkFoldedBoolJoinedStepCases_sound {ctx : LowerCtx} {n : LowerNode}
    (h : checkFoldedBoolJoinedStepCases ctx n = true) : NodeSimulation ctx n := by
  unfold checkFoldedBoolJoinedStepCases at h
  split at h
  next d alts dflt hc =>
    split at h
    next tag payload b tgt args hl hb ht =>
      obtain ⟨hshape, hArm⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨rfl, _⟩ := of_decide_eq_true hshape
      split at hArm
      next armTag ps body hfind =>
        refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
        intro ks x env k mc ic cs hr code' env' k' mc' hs
        have hr0 := hr
        obtain ⟨_, _, _, _, hms, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr0
        cases hms
        obtain ⟨v, he, hm⟩ := hv _ (lookup_mem hl)
        obtain ⟨a, rfl, hval⟩ := ctor_pair_match hm
        rw [hc] at hs
        cases hs with
        | casesTake htake =>
          simp [casesTarget, he, selectAlt, hfind] at htake
          obtain ⟨e, hbind, rfl, rfl⟩ := htake
          exact joinedArmWith_sound hArm hr hval hbind ht rfl
      next => contradiction
    next => contradiction
  next => contradiction

/-- A folded two-parameter SvmStep join with a static (erased or unit-ctor) payload. -/
def checkFoldedStaticJoinedStepCases (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode with
  | .cases d alts _ =>
    match n.varMap.lookup? d, blockAt ctx n n.irLoc.blockId, termAt ctx n with
    | some (.ctorTag tag [pay, .erased]), some b, some (.jmp tgt args) =>
      decide ((pay = .erased ∨ pay = .ctorTag 0 []) ∧
        args = #[] ∧ b.params.size = 2 ∧ b.stmts = #[] ∧ n.irLoc.stmtIdx = 0) &&
        match alts.find? (fun a => a.1 == tag) with
        | some (_, ps, body) => joinedStructOkArm ctx n pay ps body tgt
        | none => false
    | _, _, _ => false
  | _ => false

theorem checkFoldedStaticJoinedStepCases_sound {ctx : LowerCtx} {n : LowerNode}
    (h : checkFoldedStaticJoinedStepCases ctx n = true) : NodeSimulation ctx n := by
  unfold checkFoldedStaticJoinedStepCases at h
  split at h
  next d alts dflt hc =>
    split at h
    next tag pay b tgt args hl hb ht =>
      obtain ⟨hshape, hArm⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨_, rfl, _⟩ := of_decide_eq_true hshape
      split at hArm
      next armTag ps body hfind =>
        refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
        intro ks x env k mc ic cs hr code' env' k' mc' hs
        have hr0 := hr
        obtain ⟨_, _, _, _, hms, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr0
        cases hms
        obtain ⟨v, he, hm⟩ := hv _ (lookup_mem hl)
        obtain ⟨a, rfl, hval⟩ := ctor_pair_match hm
        rw [hc] at hs
        cases hs with
        | casesTake htake =>
          simp [casesTarget, he, selectAlt, hfind] at htake
          obtain ⟨e, hbind, rfl, rfl⟩ := htake
          exact joinedStructOkArm_sound hArm hr hval hbind ht rfl
      next => contradiction
    next => contradiction
  next => contradiction

/-! ## 7. The control rule -/

/-- Control-flow lowering: static fold / dynamic branch, join-point declaration, join-point jump. -/
def checkControl (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .control &&
  match n.srcCode with
  | .cases d alts dflt =>
    (checkFoldedBoolJoinedStepCases ctx n || checkFoldedStaticJoinedStepCases ctx n) ||
      (checkFoldedJoinedStepCases ctx n || checkJoinedStepCases ctx n ||
        checkJoinedPairCases ctx n || checkJoinedStructCases ctx n) ||
      (checkFold ctx n d alts dflt || checkBranch ctx n d alts dflt || checkSwitchChain ctx n d alts dflt)
  | .jp j ps jb body => checkJp ctx n j ps jb body
  | .jmp j args => checkJmp ctx n j args || checkJmpZero ctx n j args
  | _ => false

theorem checkControl_sound : RuleSound checkControl := by
  intro ctx n h
  unfold checkControl at h
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  cases hc : n.srcCode with
  | cases d alts dflt =>
    simp only [hc, Bool.or_eq_true] at h
    rcases h with ((h | h) | (((h | h) | h) | h)) | (h | h) | h
    · exact checkFoldedBoolJoinedStepCases_sound h
    · exact checkFoldedStaticJoinedStepCases_sound h
    · exact checkFoldedJoinedStepCases_sound h
    · exact checkJoinedStepCases_sound h
    · exact checkJoinedPairCases_sound h
    · exact checkJoinedStructCases_sound h
    · exact checkFold_sound hc h
    · exact checkBranch_sound hc h
    · exact checkSwitchChain_sound hc h
  | jp j ps jb body =>
    simp only [hc] at h
    exact checkJp_sound hc h
  | jmp j args =>
    simp only [hc, Bool.or_eq_true] at h
    rcases h with h | h
    · exact checkJmp_sound hc h
    · exact checkJmpZero_sound hc h
  | letBind _ _ _ => simp [hc] at h
  | ret _ => simp [hc] at h
  | unreach => simp [hc] at h

/-! ## 8. Kernel-checked witnesses -/

/-- Minimal context: source `mkProg code`, one entry function with the given blocks. -/
def mkCtx (code : MonoCode) (nodes : Array LowerNode) (blocks : Array Block) : LowerCtx :=
  { source := mkProg code, rodata := []
    target := { entry := { name := "control", params := #[0], blocks := blocks }
                rodata := ByteArray.empty }
    cert := { nodes := nodes, entry := 0, helpers := #[] } }

/-- Certificate node at `(block, stmt)` of the entry function, call depth `0`. -/
def mkNode (id : Nat) (code : MonoCode) (bid stmt : Nat) (vars : VarMap)
    (jps : List (MonoVar × Nat)) (succs : List Nat) (rule : LowerRule) : LowerNode :=
  { id := id, srcCode := code, irLoc := ⟨none, bid, stmt⟩, varMap := vars, jpMap := jps
    callDepth? := some 0, rule := rule, succs := succs }

/-! ### Diamond: a dynamic branch whose arms join with `10` and `20` -/

def armElse : MonoCode := .letBind 1 (.atom (.lit (.uint64 10))) (.jmp 5 [.var 1])
def armThen : MonoCode := .letBind 2 (.atom (.lit (.uint64 20))) (.jmp 5 [.var 2])
def diamondCases : MonoCode := .cases 0 [(0, [], armElse), (1, [], armThen)] none
def diamondCode : MonoCode := .jp 5 [3] (.ret 3) diamondCases

def diamondBlocks : Array Block := #[
  { id := 0, stmts := #[], term := .br 0 2 #[] 1 #[] },
  { id := 1, stmts := #[.constImm 1 10], term := .jmp 3 #[1] },
  { id := 2, stmts := #[.constImm 2 20], term := .jmp 3 #[2] },
  { id := 3, params := #[3], stmts := #[], term := .ret 3 }]

def dn0 : LowerNode := mkNode 0 diamondCode 0 0 [(0, .reg 0)] [] [1] .control
def dn1 : LowerNode := mkNode 1 diamondCases 0 0 [(0, .reg 0)] [(5, 6)] [2, 3] .control
def dn2 : LowerNode := mkNode 2 armThen 2 0 [(0, .reg 0)] [(5, 6)] [4] .val
def dn3 : LowerNode := mkNode 3 armElse 1 0 [(0, .reg 0)] [(5, 6)] [5] .val
def dn4 : LowerNode :=
  mkNode 4 (.jmp 5 [.var 2]) 2 1 [(2, .reg 2), (0, .reg 0)] [(5, 6)] [6] .control
def dn5 : LowerNode :=
  mkNode 5 (.jmp 5 [.var 1]) 1 1 [(1, .reg 1), (0, .reg 0)] [(5, 6)] [6] .control
def dn6 : LowerNode := mkNode 6 (.ret 3) 3 0 [(3, .reg 3)] [] [] .ret

def diamondNodes : Array LowerNode := #[dn0, dn1, dn2, dn3, dn4, dn5, dn6]
def diamondCtx : LowerCtx := mkCtx diamondCode diamondNodes diamondBlocks

/-- The join declaration, the dynamic branch and both `jmp` edges are accepted. -/
theorem diamond_ok :
    checkControl diamondCtx dn0 = true ∧ checkControl diamondCtx dn1 = true ∧
    checkControl diamondCtx dn4 = true ∧ checkControl diamondCtx dn5 = true := by decide

/-- The two incoming values are the distinct constants `10` and `20` (the arms materialize them
    into registers `1` and `2`, then jump to the join block with parameter `3`). -/
theorem diamond_values :
    (diamondBlocks[1]?.map (·.stmts)) = some #[.constImm 1 10] ∧
    (diamondBlocks[2]?.map (·.stmts)) = some #[.constImm 2 20] := ⟨rfl, rfl⟩

theorem diamond_simulation :
    NodeSimulation diamondCtx dn0 ∧ NodeSimulation diamondCtx dn1 ∧
    NodeSimulation diamondCtx dn4 ∧ NodeSimulation diamondCtx dn5 :=
  ⟨checkControl_sound _ _ diamond_ok.1, checkControl_sound _ _ diamond_ok.2.1,
    checkControl_sound _ _ diamond_ok.2.2.1, checkControl_sound _ _ diamond_ok.2.2.2⟩

/-- Production lowering compares tag zero with two explicit alternatives and no default. -/
def productionDiamondBlocks : Array Block :=
  diamondBlocks.set! 0 { id := 0, stmts := #[], term := .brCmpImm .eq 0 0 1 #[] 2 #[] }

def productionDiamondCtx : LowerCtx := mkCtx diamondCode diamondNodes productionDiamondBlocks

theorem production_diamond_ok :
    checkControl productionDiamondCtx dn0 = true ∧ checkControl productionDiamondCtx dn1 = true ∧
    checkControl productionDiamondCtx dn4 = true ∧ checkControl productionDiamondCtx dn5 = true := by
  decide

theorem production_diamond_simulation : NodeSimulation productionDiamondCtx dn1 :=
  checkControl_sound _ _ production_diamond_ok.2.1

/-! ### Two-register swap through `jmp` -/

def swapBody : MonoCode := .jmp 5 [.var 2, .var 1]
def swapJoin : MonoCode := .jp 5 [3, 4] (.ret 3) swapBody
def swapCode : MonoCode :=
  .letBind 1 (.atom (.lit (.uint64 10)))
    (.letBind 2 (.atom (.lit (.uint64 20))) swapJoin)

def swapBlocks : Array Block := #[
  { id := 0, stmts := #[.constImm 1 10, .constImm 2 20], term := .jmp 1 #[2, 1] },
  { id := 1, params := #[1, 2], stmts := #[], term := .ret 1 }]

def swapVars : VarMap := [(1, .reg 1), (2, .reg 2)]
def sn0 : LowerNode := mkNode 0 swapJoin 0 2 swapVars [] [1] .control
def sn1 : LowerNode := mkNode 1 swapBody 0 2 swapVars [(5, 2)] [2] .control
def sn2 : LowerNode := mkNode 2 (.ret 3) 1 0 [(3, .reg 1), (4, .reg 2)] [] [] .ret
def swapNodes : Array LowerNode := #[sn0, sn1, sn2,
  mkNode 3 swapCode 0 0 [(0, .reg 0)] [] [4] .val,
  mkNode 4 (.letBind 2 (.atom (.lit (.uint64 20))) swapJoin) 0 1
    [(1, .reg 1), (0, .reg 0)] [] [0] .val]
def swapCtx : LowerCtx :=
  { mkCtx swapCode swapNodes swapBlocks with cert := { nodes := swapNodes, entry := 3, helpers := #[] } }

/-- Both literal bindings connect the initialized entry to the checked join declaration. -/
theorem swap_prefix_ok :
    checkValue swapCtx swapNodes[3] = true ∧ checkValue swapCtx swapNodes[4] = true := by
  simp [checkValue, swapCtx, swapNodes, sn0, swapVars, mkCtx, mkNode, swapCode, swapJoin, swapBody,
    action?, IRLoc.func?, findBlock?, swapBlocks, Action.write, Action.input, avoids, jpProtected,
    jpClosure]
  decide

theorem swap_well_formed : checkMonoProgram swapCtx.source = true := by decide

theorem swap_halts (x : Input) : MonoHalts swapCtx.source [] x ⟨20, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step .jpDef ?_
  refine .step (.jmp rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem swap_ir_halts (x : Input) : IRHalts swapCtx.target x ⟨20, x.initMem, x.hostState⟩ := by
  refine ⟨2, ?_⟩
  unfold IRHaltsWithFuel evalIRProg
  simp [swapCtx, mkCtx, swapBlocks, evalIRProgBlocks, evalIRProgBlocks.evalIRProgStmts,
    evalIRStmt, evalIRTerm, initFuncIRState, findBlock?, LowerProofs.bindBlockParams, bindParallelVals,
    IRState.setVReg]

theorem swap_ok : checkControl swapCtx sn0 = true ∧ checkControl swapCtx sn1 = true := by decide

theorem swap_simulation : NodeSimulation swapCtx sn0 ∧ NodeSimulation swapCtx sn1 :=
  ⟨checkControl_sound _ _ swap_ok.1, checkControl_sound _ _ swap_ok.2⟩

/-- The accepted parallel binding of `#[1, 2]` from `#[2, 1]` really exchanges the registers. -/
theorem swap_exchanges (st : IRState) :
    (bindBlockParams #[1, 2] #[2, 1] st).vregs 1 = st.vregs 2 ∧
    (bindBlockParams #[1, 2] #[2, 1] st).vregs 2 = st.vregs 1 :=
  ⟨bpv_zip st.vregs [1, 2] [2, 1] st (by decide) 1 2 (by decide),
    bpv_zip st.vregs [1, 2] [2, 1] st (by decide) 2 1 (by decide)⟩

/-! ### Static constructor selection -/

def foldCases : MonoCode := .cases 1 [(0, [], .ret 0), (1, [7], .ret 7)] none
def foldCode : MonoCode := .letBind 1 (.ctor 1 [.lit (.uint64 9)]) foldCases
def foldRep : VarRep := .ctorTag 1 [.constScalar 9]
def fn0 : LowerNode := mkNode 0 foldCases 0 0 [(1, foldRep)] [] [1] .control
def fn1 : LowerNode := mkNode 1 (.ret 7) 0 0 [(7, .constScalar 9), (1, foldRep)] [] [] .ret
def foldBlocks : Array Block := #[{ id := 0, stmts := #[.constImm 0 9], term := .ret 0 }]
def foldNodes : Array LowerNode :=
  #[fn0, fn1, mkNode 2 foldCode 0 0 [(0, .reg 0)] [] [0] .layout]
def foldCtx : LowerCtx :=
  { mkCtx foldCode foldNodes foldBlocks with cert := { nodes := foldNodes, entry := 2, helpers := #[] } }

/-- Constructor construction connects the initialized entry to the checked static fold. -/
theorem fold_prefix_ok : checkLayout foldCtx foldNodes[2] = true := by decide

theorem fold_well_formed : checkMonoProgram foldCtx.source = true := by decide

theorem fold_halts (x : Input) : MonoHalts foldCtx.source [] x ⟨9, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem fold_ir_halts (x : Input) : IRHalts foldCtx.target x ⟨9, x.initMem, x.hostState⟩ := by
  refine ⟨1, ?_⟩
  unfold IRHaltsWithFuel evalIRProg
  simp [foldCtx, mkCtx, foldBlocks, evalIRProgBlocks, evalIRProgBlocks.evalIRProgStmts,
    evalIRStmt, evalIRTerm, initFuncIRState, findBlock?, bindParallelVals, IRState.setVReg]

theorem fold_ok : checkControl foldCtx fn0 = true := by decide

theorem fold_simulation : NodeSimulation foldCtx fn0 := checkControl_sound _ _ fold_ok

/-- The bound field must be the statically known one. -/
theorem fold_wrong_field_rejected :
    checkControl (mkCtx foldCode #[fn0, { fn1 with varMap := [(7, .constScalar 8), (1, foldRep)] }]
      foldBlocks) fn0 = false := by decide

/-- A missing constructor field is rejected even when the successor drops every binder. -/
theorem fold_too_many_binders_rejected :
    checkControl (mkCtx foldCode #[fn0, { fn1 with varMap := [] }] foldBlocks)
      { fn0 with varMap := [(1, .ctorTag 1 [])] } = false := by decide

/-- An extra constructor field is rejected even when the successor drops every binder. -/
theorem fold_too_few_binders_rejected :
    checkControl (mkCtx foldCode #[fn0, { fn1 with varMap := [] }] foldBlocks)
      { fn0 with varMap := [(1, .ctorTag 1 [.constScalar 9, .constScalar 10])] } = false := by decide

/-! ### Rejections -/

/-- `jmp` to the wrong target block is rejected. -/
theorem jmp_wrong_target_rejected :
    checkControl (mkCtx diamondCode diamondNodes #[
      { id := 0, stmts := #[], term := .br 0 2 #[] 1 #[] },
      { id := 1, stmts := #[.constImm 1 10], term := .jmp 2 #[1] },
      { id := 2, stmts := #[.constImm 2 20], term := .jmp 3 #[2] },
      { id := 3, params := #[3], stmts := #[], term := .ret 3 }]) dn5 = false := by decide

/-- Duplicate block parameters make the parallel binding ill-defined and are rejected. -/
theorem jmp_duplicate_params_rejected :
    checkControl (mkCtx swapCode
      #[sn0, sn1, { sn2 with varMap := [(3, .reg 1), (4, .reg 1)] }] #[
      { id := 0, stmts := #[.constImm 1 10, .constImm 2 20], term := .jmp 1 #[2, 1] },
      { id := 1, params := #[1, 1], stmts := #[], term := .ret 1 }]) sn1 = false := by decide

/-- The join node must receive the arguments in the block-parameter order. -/
theorem jmp_swapped_param_order_rejected :
    checkControl (mkCtx swapCode
      #[sn0, sn1, { sn2 with varMap := [(3, .reg 2), (4, .reg 1)] }] swapBlocks) sn1 = false := by
  decide

/-- Exchanged alternatives do not match the branch edges. -/
theorem branch_swapped_arms_rejected :
    checkControl diamondCtx
      { dn1 with srcCode := .cases 0 [(0, [], armThen), (1, [], armElse)] none } = false := by
  decide

/-! ### Fact-aware join-point jumps (reusing constant-equivalent registers) -/

open LowerRegFacts in
/-- Check each join argument via exact `ValueRel` or certified constant-register reuse. -/
def checkFieldsFacts (fs : List RegFact) (m : VarMap) : List MonoAtom → List VarRep → Bool
  | [], [] => true
  | a :: args, r :: reps =>
    (decide (ValueRel m a r) || reuseAtom fs m a r) && checkFieldsFacts fs m args reps
  | _, _ => false

open LowerRegFacts in
theorem checkFieldsFacts_length (fs : List RegFact) (m : VarMap) :
    ∀ (args : List MonoAtom) (reps : List VarRep),
      checkFieldsFacts fs m args reps = true → args.length = reps.length := by
  intro args
  induction args with
  | nil =>
    intro reps h
    cases reps with
    | nil => rfl
    | cons _ _ => simp [checkFieldsFacts] at h
  | cons a args ih =>
    intro reps h
    cases reps with
    | nil => simp [checkFieldsFacts] at h
    | cons r reps => exact congrArg Nat.succ (ih reps (Bool.and_eq_true_iff.mp h).2)

open LowerRegFacts in
theorem fieldsFacts_sound {fs : List RegFact} {m : VarMap} {env : MonoEnv} {st : IRState}
    (hf : FactsHold fs st)
    (hm : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {args reps} (h : checkFieldsFacts fs m args reps = true) :
    ∃ vs, evalAtoms env args = some vs ∧ VarRep.MatchesList st reps vs := by
  induction args generalizing reps with
  | nil =>
    cases reps
    · exact ⟨[], rfl, True.intro⟩
    · simp [checkFieldsFacts] at h
  | cons a args ih =>
    cases reps with
    | nil => simp [checkFieldsFacts] at h
    | cons r reps =>
      obtain ⟨ha, hs⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨v, hv, hr⟩ : ∃ v, evalAtom env a = some v ∧ r.Matches st v := by
        obtain hval | hreuse := Bool.or_eq_true_iff.mp ha
        · exact value_sound hm (of_decide_eq_true hval)
        · exact reuse_matches hreuse hf hm
      obtain ⟨vs, hvs, hrs⟩ := ih hs
      exact ⟨v :: vs, by simp [evalAtoms, hv, hvs], hr, hrs⟩

open LowerRegFacts in
def checkJmpFacts (fs : List RegFact) (ctx : LowerCtx) (n : LowerNode)
    (j : MonoVar) (args : List MonoAtom) : Bool :=
  match termAt ctx n, n.jpMap.find? (fun q => q.1 == j) with
  | some (.jmp tgt irArgs), some q =>
    n.succs.contains q.2 &&
    match ctx.cert.nodes[q.2]?, blockAt ctx n tgt with
    | some s, some tb =>
      match joinFields ((s.varMap.take args.length).map Prod.snd) tb.params.toList irArgs.toList with
      | none => false
      | some fields =>
        edgeCheck ctx n s tgt irArgs && checkFieldsFacts fs n.varMap args fields &&
        decide (fields.length = args.length) &&
        listNoDup ((s.varMap.take args.length).map Prod.fst) &&
        (s.varMap.drop args.length).all (fun p =>
          decide (p.1 ∉ (s.varMap.take args.length).map Prod.fst) &&
          tb.params.toList.all (fun pr => avoids pr p.2))
    | _, _ => false
  | _, _ => false

open LowerRegFacts in
/-- Runtime form of `checkJmpFacts`: hoists `takeNames` and `tb.params` outside `drop.all`. -/
def checkJmpFactsFast (fs : List RegFact) (ctx : LowerCtx) (n : LowerNode)
    (j : MonoVar) (args : List MonoAtom) : Bool :=
  match termAt ctx n, n.jpMap.find? (fun q => q.1 == j) with
  | some (.jmp tgt irArgs), some q =>
    n.succs.contains q.2 &&
    match ctx.cert.nodes[q.2]?, blockAt ctx n tgt with
    | some s, some tb =>
      let take := s.varMap.take args.length
      match joinFields (take.map Prod.snd) tb.params.toList irArgs.toList with
      | none => false
      | some fields =>
        let takeNames := take.map Prod.fst
        edgeCheck ctx n s tgt irArgs && checkFieldsFacts fs n.varMap args fields &&
        decide (fields.length = args.length) &&
        listNoDup takeNames &&
        LowerEdgeFast.dropAvoidsFast takeNames tb.params.toList (s.varMap.drop args.length)
    | _, _ => false
  | _, _ => false

@[csimp] theorem checkJmpFacts_eq_fast : @checkJmpFacts = @checkJmpFactsFast := by
  funext fs ctx n j args
  unfold checkJmpFacts checkJmpFactsFast
  simp only [LowerEdgeFast.dropAvoidsFast_eq]

open LowerRegFacts in
def checkJmpZeroFacts (fs : List RegFact) (ctx : LowerCtx) (n : LowerNode)
    (j : MonoVar) (args : List MonoAtom) : Bool :=
  match n.jpMap.find? (fun q => q.1 == j) with
  | some q =>
    match ctx.cert.nodes[q.2]? with
    | some s =>
      n.succs.contains q.2 && decide (s.irLoc = n.irLoc) && decide (Flow n s) &&
      checkFieldsFacts fs n.varMap args ((s.varMap.take args.length).map Prod.snd) &&
      listNoDup ((s.varMap.take args.length).map Prod.fst) &&
      (s.varMap.drop args.length).all (fun p =>
        decide (p.1 ∉ (s.varMap.take args.length).map Prod.fst))
    | none => false
  | none => false

open LowerRegFacts in
/-- Runtime form of `checkJmpZeroFacts`: hoists `takeNames` outside `drop.all`. -/
def checkJmpZeroFactsFast (fs : List RegFact) (ctx : LowerCtx) (n : LowerNode)
    (j : MonoVar) (args : List MonoAtom) : Bool :=
  match n.jpMap.find? (fun q => q.1 == j) with
  | some q =>
    match ctx.cert.nodes[q.2]? with
    | some s =>
      let take := s.varMap.take args.length
      let takeNames := take.map Prod.fst
      n.succs.contains q.2 && decide (s.irLoc = n.irLoc) && decide (Flow n s) &&
      checkFieldsFacts fs n.varMap args (take.map Prod.snd) &&
      listNoDup takeNames &&
      LowerEdgeFast.dropNotInFast takeNames (s.varMap.drop args.length)
    | none => false
  | none => false

@[csimp] theorem checkJmpZeroFacts_eq_fast : @checkJmpZeroFacts = @checkJmpZeroFactsFast := by
  funext fs ctx n j args
  unfold checkJmpZeroFacts checkJmpZeroFactsFast
  simp only [LowerEdgeFast.dropNotInFast_eq]

open LowerRegFacts in
def checkControlFacts (fs : List RegFact) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .control && match n.srcCode with
  | .jmp j args => checkJmpFacts fs ctx n j args || checkJmpZeroFacts fs ctx n j args
  | _ => false

open LowerRegFacts in
theorem checkJmpFacts_step {K : KontSpec} {fs ctx n j args ks x ms ic cs}
    (hmove : ∀ {s x ic k ks cs tb tgt irArgs},
      s.irLoc.helperLabel? = n.irLoc.helperLabel? →
      Flow n s →
      n.irLoc.AtCursor ctx.target ic →
      findBlock? ic.func.blocks.toList tgt = some tb →
      IRStep ctx.target ic (jumpCursor ic tb tgt irArgs) →
      K ctx n x ic k ks cs → K ctx s x (jumpCursor ic tb tgt irArgs) k ks cs)
    (hc : n.srcCode = .jmp j args) (h : checkJmpFacts fs ctx n j args = true)
    (hrel : StateRelWith K ctx n ks x ms ic cs) (hhere : FactsHold fs ic.st) :
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        ObsEq x y z) ∧
    (∀ code' env' k' mc', MonoStep ctx.source ctx.rodata ms (.running code' env' k' mc') →
      ∃ i ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[i]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRelWith K ctx n' ks' x (.running code' env' k' mc') ic' cs') := by
  obtain ⟨code, env, k, mc, hms, hcode, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
    hm, hh, hsp, hro, hv, hj⟩ := hrel
  subst ms
  rw [hcode, hc]
  refine ⟨(fun y hstep => by cases hstep), ?_⟩
  intro code' env' k' mc' hstep
  cases hstep with
  | jmp hJ =>
    have hJ0 := hJ
    unfold checkJmpFacts at h
    cases hT : termAt ctx n with
    | none => simp [hT] at h
    | some t =>
      cases t with
      | jmp tgt irArgs =>
        cases hq : n.jpMap.find? (fun q => q.1 == j) with
        | none => simp [hT, hq] at h
        | some q =>
          cases hs : ctx.cert.nodes[q.2]? with
          | none => simp [hT, hq, hs] at h
          | some s =>
            cases hbt : blockAt ctx n tgt with
            | none => simp [hT, hq, hs, hbt] at h
            | some tb =>
              cases hfields : joinFields ((s.varMap.take args.length).map Prod.snd)
                  tb.params.toList irArgs.toList with
              | none => simp only [hT, hq, hs, hbt, hfields, Bool.and_false, Bool.false_eq_true] at h
              | some fields =>
                simp only [hT, hq, hs, hbt, hfields, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true, List.contains_iff_mem] at h
                obtain ⟨hsucc, ⟨⟨⟨hEdge, hflds⟩, _⟩, hnd⟩, hdrop⟩ := h
                have hqm : q ∈ n.jpMap := List.mem_of_find?_eq_some hq
                have hqj : q.1 = j := by simpa using List.find?_some hq
                have hj0 := hj
                obtain ⟨tb', hbt', hfind, _, hndp, hprot, hloc, hdep, hstep⟩ :=
                  edge_run hT rfl hEdge hf hb hblk hstmts
                have htb : tb' = tb := Option.some.inj (hbt'.symm.trans hbt)
                subst htb
                have hhl : s.irLoc.helperLabel? = n.irLoc.helperLabel? := by rw [hloc]
                have hseg : IRSegs ctx.target ic (jumpCursor ic tb' tgt irArgs) := IRSegs.single hstep
                have hmem : (jumpCursor ic tb' tgt irArgs).st.mem = ic.st.mem := by
                  simp [jumpCursor, LowerProofs.bindBlockParams, LowerProofs.bindParallelVals_mem]
                have hsptr : (jumpCursor ic tb' tgt irArgs).st.stackPtr = ic.st.stackPtr := by
                  simp [jumpCursor, LowerProofs.bindBlockParams, LowerProofs.bindParallelVals_stackPtr]
                have hrod2 : (jumpCursor ic tb' tgt irArgs).st.rodataBytes = ic.st.rodataBytes := by
                  simp [jumpCursor, LowerProofs.bindBlockParams, LowerProofs.bindParallelVals_rodataBytes]
                refine ⟨q.2, (ctx.mem_succsOf_of_mem hsucc), s, ks, jumpCursor ic tb' tgt irArgs, cs, hs,
                  StackSegs.of_segs hseg cs, ?_⟩
                unfold jmpTarget at hJ
                cases hfj : env.findJp j with
                | none => simp [hfj] at hJ
                | some jp =>
                  cases hev : evalAtoms env args with
                  | none => simp [hfj, hev] at hJ
                  | some xs =>
                    simp only [hfj, hev, Option.map_eq_some_iff, Prod.mk.injEq] at hJ
                    obtain ⟨e1, hbind, rfl, rfl⟩ := hJ
                    cases hj0 with
                    | mk h1 _ =>
                      obtain ⟨jp0, s0, hfi, hn0, hb0, hpar, _, hcap⟩ := h1 q hqm
                      have hfi' : findJpIn env.jps j = some jp0 := hqj ▸ hfi
                      have hjp : jp0 = jp := Option.some.inj (hfi'.symm.trans hfj)
                      have hs0 : s0 = s := Option.some.inj (hn0.symm.trans hs)
                      subst hjp
                      subst hs0
                      obtain ⟨vs, hevs, hml⟩ := fieldsFacts_sound hhere hv hflds
                      have hvs : vs = xs := Option.some.inj (hevs.symm.trans hev)
                      subst hvs
                      have hlen : jp0.params.length = args.length :=
                        (bindAll_length _ _ _ _ hbind).trans
                          ((matchesList_length _ _ hml).symm.trans
                            (checkFieldsFacts_length _ _ _ _ hflds).symm)
                      rw [hlen] at hpar
                      have hndps : listNoDup jp0.params = true := hpar ▸ hnd
                      have htake : s0.varMap.take args.length =
                          jp0.params.zip ((s0.varMap.take args.length).map Prod.snd) := by
                        rw [← hpar]
                        exact (zip_fst_snd _).symm
                      have hpost := joinFields_matches _ _ _ _ _ hfields
                        (bpv_zip ic.st.vregs tb'.params.toList irArgs.toList ic.st hndp) hml
                      refine ⟨jp0.body, e1, k, mc, rfl, hb0.symm,
                        hmove hhl hdep ⟨hf, hb, blk, hblk, hstmts⟩ hfind hstep hk, hdep.depth hd,
                        by simpa [hloc, IRLoc.func?, jumpCursor] using hf, by simp [hloc, jumpCursor],
                        ⟨tb', hfind, by simp [hloc, jumpCursor]⟩,
                        by simpa [hmem] using hm, hh, by simpa [hsptr] using hsp,
                        by simpa [hrod2] using hro, ?_, ?_⟩
                      · intro p hp
                        have hsplit : p ∈ s0.varMap.take args.length ∨ p ∈ s0.varMap.drop args.length := by
                          rw [← List.mem_append, List.take_append_drop]
                          exact hp
                        rcases hsplit with ht | hdr
                        · rw [htake] at ht
                          exact bindAll_zip_matches jp0.params _ vs _ e1 hbind hndps hpost p.1 p.2 ht
                        · have hdp := hdrop p hdr
                          have hpn : p.1 ∉ jp0.params := hpar ▸ hdp.1
                          obtain ⟨val, hjv, hmt⟩ := hcap p (List.mem_of_mem_drop hdr) hpn
                          exact ⟨val, (bindAll_not_mem jp0.params vs _ e1 hbind hpn).trans hjv,
                            matches_bbp tb'.params irArgs ic.st hdp.2 hmt⟩
                      · have hjr := JpEnvRel.jmp hj hqm (by simpa only [hqj] using hJ0) hs
                        exact jp_bbp tb'.params irArgs hprot hjr
      | _ => simp [hT] at h

open LowerRegFacts in
theorem checkJmpZeroFacts_step {K : KontSpec} {fs ctx n j args ks x ms ic cs}
    (hmoveZero : ∀ {s x ic k ks cs},
      s.irLoc = n.irLoc → Flow n s →
      K ctx n x ic k ks cs → K ctx s x ic k ks cs)
    (hc : n.srcCode = .jmp j args) (h : checkJmpZeroFacts fs ctx n j args = true)
    (hrel : StateRelWith K ctx n ks x ms ic cs) (hhere : FactsHold fs ic.st) :
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        ObsEq x y z) ∧
    (∀ code' env' k' mc', MonoStep ctx.source ctx.rodata ms (.running code' env' k' mc') →
      ∃ i ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[i]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRelWith K ctx n' ks' x (.running code' env' k' mc') ic' cs') := by
  obtain ⟨code, env, k, mc, hms, hcode, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
    hm, hh, hsp, hro, hv, hj⟩ := hrel
  subst ms
  rw [hcode, hc]
  refine ⟨(fun y hstep => by cases hstep), ?_⟩
  intro code' env' k' mc' hstep
  cases hstep with
  | jmp hJ =>
    have hJ0 := hJ
    unfold checkJmpZeroFacts at h
    cases hq : n.jpMap.find? (fun q => q.1 == j) with
    | none => simp [hq] at h
    | some q =>
      cases hs : ctx.cert.nodes[q.2]? with
      | none => simp [hq, hs] at h
      | some s =>
        simp only [hq, hs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨⟨hsucc, hloc⟩, hflow⟩, hflds⟩, hnd⟩, hdrop⟩ := h
        have hqm : q ∈ n.jpMap := List.mem_of_find?_eq_some hq
        have hqj : q.1 = j := by simpa using List.find?_some hq
        have hj0 := hj
        refine ⟨q.2, (ctx.mem_succsOf_of_mem hsucc), s, ks, ic, cs, hs, .refl _, ?_⟩
        unfold jmpTarget at hJ
        cases hfj : env.findJp j with
        | none => simp [hfj] at hJ
        | some jp =>
          cases hev : evalAtoms env args with
          | none => simp [hfj, hev] at hJ
          | some xs =>
            simp only [hfj, hev, Option.map_eq_some_iff, Prod.mk.injEq] at hJ
            obtain ⟨e1, hbind, rfl, rfl⟩ := hJ
            cases hj0 with
            | mk h1 _ =>
              obtain ⟨jp0, s0, hfi, hn0, hb0, hpar, _, hcap⟩ := h1 q hqm
              have hfi' : findJpIn env.jps j = some jp0 := hqj ▸ hfi
              have hjp : jp0 = jp := Option.some.inj (hfi'.symm.trans hfj)
              have hs0 : s0 = s := Option.some.inj (hn0.symm.trans hs)
              subst hjp
              subst hs0
              obtain ⟨vs, hevs, hml⟩ := fieldsFacts_sound hhere hv hflds
              have hvs : vs = xs := Option.some.inj (hevs.symm.trans hev)
              subst hvs
              have hlen : jp0.params.length = args.length :=
                (bindAll_length _ _ _ _ hbind).trans
                  ((matchesList_length _ _ hml).symm.trans
                    (checkFieldsFacts_length _ _ _ _ hflds).symm)
              rw [hlen] at hpar
              have hndps : listNoDup jp0.params = true := hpar ▸ hnd
              have htake : s0.varMap.take args.length =
                  jp0.params.zip ((s0.varMap.take args.length).map Prod.snd) := by
                rw [← hpar]
                exact (zip_fst_snd _).symm
              refine ⟨jp0.body, e1, k, mc, rfl, hb0.symm,
                hmoveZero hloc hflow hk, hflow.depth hd,
                hloc ▸ hf, hloc ▸ hb, ⟨blk, hblk, hloc ▸ hstmts⟩, hm, hh, hsp, hro, ?_, ?_⟩
              · intro p hp
                have hsplit : p ∈ s0.varMap.take args.length ∨ p ∈ s0.varMap.drop args.length := by
                  rw [← List.mem_append, List.take_append_drop]
                  exact hp
                rcases hsplit with ht | hdr
                · rw [htake] at ht
                  exact bindAll_zip_matches jp0.params _ vs _ e1 hbind hndps hml p.1 p.2 ht
                · have hpn : p.1 ∉ jp0.params := hpar ▸ hdrop p hdr
                  obtain ⟨val, hjv, hmt⟩ := hcap p (List.mem_of_mem_drop hdr) hpn
                  exact ⟨val, (bindAll_not_mem jp0.params vs _ e1 hbind hpn).trans hjv, hmt⟩
              · exact JpEnvRel.jmp hj hqm (by simpa only [hqj] using hJ0) hs

open LowerRegFacts in
theorem checkControlFacts_step {K : KontSpec} {fs ctx n ks x ms ic cs}
    (hmoveJmp : ∀ {s x ic k ks cs tb tgt irArgs},
      s.irLoc.helperLabel? = n.irLoc.helperLabel? →
      Flow n s →
      n.irLoc.AtCursor ctx.target ic →
      findBlock? ic.func.blocks.toList tgt = some tb →
      IRStep ctx.target ic (jumpCursor ic tb tgt irArgs) →
      K ctx n x ic k ks cs → K ctx s x (jumpCursor ic tb tgt irArgs) k ks cs)
    (hmoveZero : ∀ {s x ic k ks cs},
      s.irLoc = n.irLoc → Flow n s →
      K ctx n x ic k ks cs → K ctx s x ic k ks cs)
    (h : checkControlFacts fs ctx n = true)
    (hrel : StateRelWith K ctx n ks x ms ic cs) (hhere : FactsHold fs ic.st) :
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        ObsEq x y z) ∧
    (∀ code' env' k' mc', MonoStep ctx.source ctx.rodata ms (.running code' env' k' mc') →
      ∃ i ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[i]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRelWith K ctx n' ks' x (.running code' env' k' mc') ic' cs') := by
  simp only [checkControlFacts, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  cases hc : n.srcCode with
  | jmp j args =>
    simp only [hc, Bool.or_eq_true] at h
    rcases h with hj | hj0
    · exact checkJmpFacts_step hmoveJmp hc hj hrel hhere
    · exact checkJmpZeroFacts_step hmoveZero hc hj0 hrel hhere
  | _ => simp [hc] at h

open LowerRegFacts in
/-- A `cases` on a joined step whose tag register is proven to be `0`, as when every jump passes the result of
    an operation that cannot fail. The block then has no branch and goes on to the success arm. -/
def checkOkStepCasesFacts (fs : List RegFact) (ctx : LowerCtx) (n : LowerNode) (d : MonoVar)
    (alts : List (Nat × List MonoVar × MonoCode)) : Bool :=
  match n.varMap.lookup? d, termAt ctx n with
  | some (.joinedStep tag payload), some (.jmp tgt args) =>
    decide (args = #[] ∧ .eqImm tag 0 ∈ fs) &&
      match alts.find? (fun a => a.1 == 0) with
      | some (_, ps, body) => joinedArm ctx n payload ps body tgt
      | none => false
  | _, _ => false

open LowerRegFacts in
theorem checkOkStepCasesFacts_step {K : KontSpec} {fs ctx n d alts dflt ks x ms ic cs}
    (hmove : ∀ {s x ic k ks cs tb tgt irArgs},
      s.irLoc.helperLabel? = n.irLoc.helperLabel? →
      Flow n s →
      n.irLoc.AtCursor ctx.target ic →
      findBlock? ic.func.blocks.toList tgt = some tb →
      IRStep ctx.target ic (jumpCursor ic tb tgt irArgs) →
      K ctx n x ic k ks cs → K ctx s x (jumpCursor ic tb tgt irArgs) k ks cs)
    (hc : n.srcCode = .cases d alts dflt) (h : checkOkStepCasesFacts fs ctx n d alts = true)
    (hrel : StateRelWith K ctx n ks x ms ic cs) (hhere : FactsHold fs ic.st) :
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        ObsEq x y z) ∧
    (∀ code' env' k' mc', MonoStep ctx.source ctx.rodata ms (.running code' env' k' mc') →
      ∃ i ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[i]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRelWith K ctx n' ks' x (.running code' env' k' mc') ic' cs') := by
  obtain ⟨code, env, k, mc, hms, hcode, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
    hm, hh, hsp, hro, hv, hj⟩ := hrel
  subst ms
  rw [hcode, hc]
  refine ⟨(fun y hstep => by cases hstep), ?_⟩
  intro code' env' k' mc' hstep
  unfold checkOkStepCasesFacts at h
  split at h
  next tag payload tgt args hl hT =>
    obtain ⟨hshape, harm⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨rfl, htag⟩ := of_decide_eq_true hshape
    split at harm
    next t0 ps body hfind =>
      obtain ⟨v, he, hmv⟩ := hv _ (lookup_mem hl)
      have h0 : ic.st.vregs tag = 0 := hhere _ htag
      simp only [VarRep.Matches, h0, ↓reduceIte] at hmv
      subst hmv
      cases hstep with
      | casesTake htake =>
        simp only [casesTarget, he, selectAlt, hfind, Option.map_eq_some_iff, Prod.mk.injEq] at htake
        obtain ⟨e1, hbind, rfl, rfl⟩ := htake
        simp only [joinedArm, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at harm
        obtain ⟨⟨hnd, _⟩, i, hi, ha⟩ := harm
        split at ha
        next s tb hn htb =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true] at ha
          obtain ⟨⟨⟨⟨hbody, hparams⟩, hedge⟩, hjpsub⟩, hvars⟩ := ha
          obtain ⟨tb', htb', hfindb, _, _, _, hloc, hflow, hirstep⟩ :=
            edge_run hT rfl hedge hf hb hblk hstmts
          cases Option.some.inj (htb.symm.trans htb')
          have hst : (jumpCursor ic tb tgt #[]).st = ic.st := by
            simp [jumpCursor, hparams, bindBlockParams_empty]
          have hhl : s.irLoc.helperLabel? = n.irLoc.helperLabel? := by rw [hloc]
          refine ⟨i, ctx.mem_succsOf_of_mem hi, s, ks, jumpCursor ic tb tgt #[], cs, hn,
            StackSegs.of_segs (IRSegs.single hirstep) cs, ?_⟩
          refine ⟨_, _, _, _, rfl, hbody.symm,
            hmove hhl hflow ⟨hf, hb, blk, hblk, hstmts⟩ hfindb hirstep hk, hflow.depth hd,
            by simpa [hloc, IRLoc.func?, jumpCursor] using hf, by simp [hloc, jumpCursor],
            ⟨tb, hfindb, by simp [hloc, jumpCursor]⟩,
            by simpa [hst] using hm, hh, by simpa [hst] using hsp, by simpa [hst] using hro, ?_, ?_⟩
          · intro p hp
            rw [hst]
            by_cases hmem : p.1 ∈ ps
            · have hzip := hvars p hp
              simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hzip
              exact bindAll_zip_matches ps [.reg payload, .erased] _ env e1 hbind hnd
                (by simp [VarRep.MatchesList, VarRep.Matches]) p.1 p.2 hzip
            · have hmem' := hvars p hp
              simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hmem'
              obtain ⟨v, he', hm'⟩ := hv p hmem'
              exact ⟨v, (bindAll_not_mem ps _ env e1 hbind hmem).trans he', hm'⟩
          · rw [hst, bindAll_jps env ps _ e1 hbind]
            exact jp_subset hjpsub hj
        next => contradiction
    next => contradiction
  next => contradiction

open LowerRegFacts in
/-- A trailing `constImm d _` statement before a jump does not clobber any live variable or
    captured join environment of `n`. -/
def constImmSafe (ctx : LowerCtx) (n : LowerNode) (s : Stmt) : Bool :=
  match s with
  | .constImm d _ =>
    n.varMap.all (fun p => avoids d p.2) && decide (jpProtected ctx d n.jpMap)
  | _ => false

open LowerRegFacts in
/-- Fact-aware join-point jump preceded by a non-empty suffix of fresh `constImm` statements
    (e.g. materializing a `joinedStep` constructor tag before `jmp`). -/
def checkJmpConstFacts (fs : List RegFact) (ctx : LowerCtx) (n : LowerNode)
    (j : MonoVar) (args : List MonoAtom) : Bool :=
  match blockAt ctx n n.irLoc.blockId with
  | none => false
  | some blk =>
    decide (n.irLoc.stmtIdx < blk.stmts.size) &&
    let rem := blk.stmts.toList.drop n.irLoc.stmtIdx
    rem.all (constImmSafe ctx n) &&
    let nEnd : LowerNode := { n with irLoc := { n.irLoc with stmtIdx := blk.stmts.size } }
    checkJmpFacts (transferBlock fs rem) ctx nEnd j args

open LowerRegFacts in
private theorem constImmPrefix_run {K : KontSpec} {ctx : LowerCtx} {n : LowerNode}
    {x} {k : MonoKont} {ks} {cs : List IRCursor}
    {env : MonoEnv} {blk : Block} {f : Func}
    (hf : n.irLoc.func? ctx.target = some f)
    (hblk : findBlock? f.blocks.toList n.irLoc.blockId = some blk)
    (hstepConst : ∀ {idx : Nat} {ic : IRCursor} {d : VReg} {w : UInt64} {rest : List Stmt},
      n.irLoc.stmtIdx ≤ idx →
      idx < blk.stmts.size →
      ({ n.irLoc with stmtIdx := idx } : IRLoc).AtCursor ctx.target ic →
      ic.stmts = .constImm d w :: rest →
      IRStep ctx.target ic { ic with stmts := rest, st := ic.st.setVReg d w } →
      constImmSafe ctx n (.constImm d w) = true →
      K ctx n x ic k ks cs →
      K ctx n x { ic with stmts := rest, st := ic.st.setVReg d w } k ks cs)
    (rem : List Stmt) :
    ∀ {idx : Nat} {fs : List RegFact} {ic : IRCursor},
      n.irLoc.stmtIdx ≤ idx →
      blk.stmts.toList.drop idx = rem →
      ic.func = f →
      ic.bid = n.irLoc.blockId →
      ic.stmts = rem →
      rem.all (constImmSafe ctx n) = true →
      FactsHold fs ic.st →
      (∀ p ∈ n.varMap, ∃ val, env.vars p.1 = some val ∧ p.2.Matches ic.st val) →
      JpEnvRel ctx n.jpMap env.jps ic.st →
      K ctx n x ic k ks cs →
      ∃ ic1 : IRCursor,
        IRSegs ctx.target ic ic1 ∧
        ic1.func = ic.func ∧ ic1.bid = ic.bid ∧ ic1.stmts = [] ∧
        ic1.st.mem = ic.st.mem ∧ ic1.env = ic.env ∧
        ic1.st.stackPtr = ic.st.stackPtr ∧ ic1.st.rodataBytes = ic.st.rodataBytes ∧
        FactsHold (transferBlock fs rem) ic1.st ∧
        (∀ p ∈ n.varMap, ∃ val, env.vars p.1 = some val ∧ p.2.Matches ic1.st val) ∧
        JpEnvRel ctx n.jpMap env.jps ic1.st ∧
        K ctx n x ic1 k ks cs := by
  induction rem with
  | nil =>
    intro idx fs ic _ _ _ _ hst _ hf0 hv hj hk
    exact ⟨ic, .refl ic, rfl, rfl, hst, rfl, rfl, rfl, rfl, hf0, hv, hj, hk⟩
  | cons s rest ih =>
    intro idx fs ic hge hdrop hfu hbid hst hall hf0 hv hj hk
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hsafe, hrest⟩ := hall
    have hlt : idx < blk.stmts.size := by
      apply Nat.lt_of_not_le
      intro hnot
      have hge' : blk.stmts.toList.length ≤ idx := by simpa using hnot
      have hnil : blk.stmts.toList.drop idx = [] := List.drop_eq_nil_of_le hge'
      rw [hdrop] at hnil
      cases hnil
    have hdrop' : blk.stmts.toList.drop (idx + 1) = rest := by
      have htail := congrArg List.tail hdrop
      rw [← List.drop_one, List.drop_drop] at htail
      simpa using htail
    have hat : ({ n.irLoc with stmtIdx := idx } : IRLoc).AtCursor ctx.target ic :=
      ⟨by simpa [IRLoc.func?, hfu] using hf, hbid,
        ⟨blk, by simpa [hfu, hbid] using hblk, hst.trans hdrop.symm⟩⟩
    cases s with
    | constImm d w =>
      have hstep : IRStep ctx.target ic { ic with stmts := rest, st := ic.st.setVReg d w } :=
        IRStep.plain hst rfl rfl
      have hf' : FactsHold (transferStmt fs (.constImm d w)) (ic.st.setVReg d w) :=
        transfer_sound hf0 (by simp [evalIRStmt])
      have hsafe0 := hsafe
      simp only [constImmSafe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsafe
      obtain ⟨hav, hprot⟩ := hsafe
      have hv' : ∀ p ∈ n.varMap, ∃ val, env.vars p.1 = some val ∧
          p.2.Matches (ic.st.setVReg d w) val := by
        intro p hp
        obtain ⟨val, hev, hvm⟩ := hv p hp
        exact ⟨val, hev, matches_write d w ic.st p.2 val (hav p hp) hvm⟩
      have hj' : JpEnvRel ctx n.jpMap env.jps (ic.st.setVReg d w) :=
        jp_write hprot hj w
      have hk' := hstepConst hge hlt hat hst hstep hsafe0 hk
      obtain ⟨ic1, hseg, hfu1, hbid1, hst1, hmem1, hhost1, hsp1, hro1, hf1, hv1, hj1, hk1⟩ :=
        ih (ic := { ic with stmts := rest, st := ic.st.setVReg d w })
          (Nat.le_succ_of_le hge) hdrop' hfu hbid rfl hrest hf' hv' hj' hk'
      exact ⟨ic1, IRSegs.trans (IRSegs.single hstep) hseg, hfu1, hbid1, hst1,
        hmem1, hhost1, hsp1, hro1, hf1, hv1, hj1, hk1⟩
    | _ => simp [constImmSafe] at hsafe

open LowerRegFacts in
theorem checkJmpConstFacts_step {K : KontSpec} {fs ctx n j args ks x ms ic cs}
    (hstepConst : ∀ {blk : Block} {idx : Nat} {ic : IRCursor} {d : VReg} {w : UInt64}
      {rest : List Stmt} {k : MonoKont},
      blockAt ctx n n.irLoc.blockId = some blk →
      n.irLoc.stmtIdx ≤ idx →
      idx < blk.stmts.size →
      blk.stmts.toList[idx]? = some (.constImm d w) →
      ({ n.irLoc with stmtIdx := idx } : IRLoc).AtCursor ctx.target ic →
      IRStep ctx.target ic { ic with stmts := rest, st := ic.st.setVReg d w } →
      K ctx n x ic k ks cs →
      K ctx n x { ic with stmts := rest, st := ic.st.setVReg d w } k ks cs)
    (hsetIdx : ∀ {idx : Nat} {ic : IRCursor} {k : MonoKont},
      K ctx n x ic k ks cs →
      K ctx { n with irLoc := { n.irLoc with stmtIdx := idx } } x ic k ks cs)
    (hmove : ∀ {blk s x ic k ks cs tb tgt irArgs},
      blockAt ctx n n.irLoc.blockId = some blk →
      n.irLoc.stmtIdx < blk.stmts.size →
      s.irLoc.helperLabel? = n.irLoc.helperLabel? →
      Flow { n with irLoc := { n.irLoc with stmtIdx := blk.stmts.size } } s →
      ({ n with irLoc := { n.irLoc with stmtIdx := blk.stmts.size } } : LowerNode).irLoc.AtCursor
        ctx.target ic →
      findBlock? ic.func.blocks.toList tgt = some tb →
      IRStep ctx.target ic (jumpCursor ic tb tgt irArgs) →
      K ctx { n with irLoc := { n.irLoc with stmtIdx := blk.stmts.size } } x ic k ks cs →
      K ctx s x (jumpCursor ic tb tgt irArgs) k ks cs)
    (hc : n.srcCode = .jmp j args) (h : checkJmpConstFacts fs ctx n j args = true)
    (hrel : StateRelWith K ctx n ks x ms ic cs) (hhere : FactsHold fs ic.st) :
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        ObsEq x y z) ∧
    (∀ code' env' k' mc', MonoStep ctx.source ctx.rodata ms (.running code' env' k' mc') →
      ∃ i ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[i]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRelWith K ctx n' ks' x (.running code' env' k' mc') ic' cs') := by
  unfold checkJmpConstFacts at h
  cases hblk? : blockAt ctx n n.irLoc.blockId with
  | none => simp [hblk?] at h
  | some blk =>
    have h' : n.irLoc.stmtIdx < blk.stmts.size ∧
        (blk.stmts.toList.drop n.irLoc.stmtIdx).all (constImmSafe ctx n) = true ∧
        checkJmpFacts (transferBlock fs (blk.stmts.toList.drop n.irLoc.stmtIdx)) ctx
          { n with irLoc := { n.irLoc with stmtIdx := blk.stmts.size } } j args = true := by
      simpa only [hblk?, Bool.and_eq_true, decide_eq_true_eq] using h
    obtain ⟨hlt, hall, hjmp⟩ := h'
    obtain ⟨code, env, k, mc, hms, hcode, hk, hd, hf, hb, ⟨blk0, hblk0, hstmts⟩,
      hm, hh, hsp, hro, hv, hj⟩ := hrel
    have hblk0' : findBlock? ic.func.blocks.toList n.irLoc.blockId = some blk0 := by
      rwa [← hb]
    have hba0 : blockAt ctx n n.irLoc.blockId = some blk0 := by
      simp [blockAt, hf, hblk0']
    have hblkeq : blk = blk0 := Option.some.inj (hblk?.symm.trans hba0)
    subst hblkeq
    obtain ⟨ic1, hseg1, hfu1, hbid1, hst1, hmem1, hhost1, hsp1, hro1, hf1, hv1, hj1, hk1⟩ :=
      constImmPrefix_run hf hblk0'
        (fun {idx ic0 d w rest} hge hlt0 hat hst0 hstep _ hk0 => by
          have hget : blk.stmts.toList[idx]? = some (.constImm d w) := by
            obtain ⟨b', hb', hst'⟩ := hat.2.2
            have hfu' : ic0.func = ic.func := Option.some.inj (hat.1.symm.trans hf)
            have hbid' : ic0.bid = n.irLoc.blockId := hat.2.1
            rw [hfu', hbid'] at hb'
            have hb'eq : b' = blk := Option.some.inj (hb'.symm.trans hblk0')
            subst b'
            have hdr : List.drop idx blk.stmts.toList = .constImm d w :: rest :=
              hst'.symm.trans hst0
            have h0 := congrArg List.head? hdr
            simpa [List.head?_drop] using h0
          exact hstepConst hblk? hge hlt0 hget hat hstep hk0)
        (blk.stmts.toList.drop n.irLoc.stmtIdx) (Nat.le_refl _) rfl rfl hb hstmts hall hhere
        hv hj hk
    let nEnd : LowerNode := { n with irLoc := { n.irLoc with stmtIdx := blk.stmts.size } }
    have hrel1 : StateRelWith K ctx nEnd ks x ms ic1 cs := by
      refine ⟨code, env, k, mc, hms, hcode, hsetIdx hk1, hd, ?_, ?_, ⟨blk, ?_, ?_⟩,
        hmem1.symm ▸ hm, hhost1.trans hh, hsp1.trans hsp, hro1.trans hro, hv1, hj1⟩
      · simpa [nEnd, IRLoc.func?, hfu1] using hf
      · exact hbid1.trans hb
      · rw [hfu1, hbid1]
        exact hblk0
      · simp [nEnd, hst1]
    have hres := checkJmpFacts_step (K := K) (n := nEnd)
      (fun hhl hflow hat hfind hstep hk0 => hmove hblk? hlt hhl hflow hat hfind hstep hk0)
      hc hjmp hrel1 hf1
    constructor
    · intro y hs
      obtain ⟨ic', z, hseg2, hret, hobs⟩ := hres.1 y hs
      exact ⟨ic', z, IRSegs.trans hseg1 hseg2, hret, hobs⟩
    · intro code' env' k' mc' hs
      obtain ⟨i, hi, n', ks', ic', cs', hni, hseg2, hrel2⟩ := hres.2 code' env' k' mc' hs
      exact ⟨i, hi, n', ks', ic', cs', hni,
        StackSegs.trans (StackSegs.of_segs hseg1 cs) hseg2, hrel2⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerControl."

end LeanSVM.Compiler.LowerControl

#print axioms LeanSVM.Compiler.LowerControl.checkJoinedStepCases_sound

#print axioms LeanSVM.Compiler.LowerControl.ctor_payload_match

#print axioms LeanSVM.Compiler.LowerControl.checkFoldedJoinedStepCases_sound

#print axioms LeanSVM.Compiler.LowerControl.branchShape_sound

#print axioms LeanSVM.Compiler.LowerControl.switchChain?_sound

#print axioms LeanSVM.Compiler.LowerControl.switchArm_sound

#print axioms LeanSVM.Compiler.LowerControl.checkSwitchChain_sound

#print axioms LeanSVM.Compiler.LowerControl.joinFields_matches

#print axioms LeanSVM.Compiler.LowerControl.checkJp_sound

#print axioms LeanSVM.Compiler.LowerControl.checkJmp_sound

#print axioms LeanSVM.Compiler.LowerControl.selectAlt_boolReg
