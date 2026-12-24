/-
  LeanSVM.Compiler.DataLenBoundsContractSound
  Soundness of the helper contracts that speak about the account walk: the facts a call must give,
  the fact it gains, and the header parameter keeping its value (`aeyakovenko/lean-svm#136`).
-/
import LeanSVM.Compiler.DataLenBoundsTransfer
import LeanSVM.Compiler.LowerIRBridge

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge

/-! ### 1. The facts a call gives and gains -/

/-- Two account slots with one header address are one slot. -/
theorem slot_index_eq {layout : DataLenLayout} {i j : Nat} {si sj : SlotLayout}
    (hi : layout.slots[i]? = some si) (hj : layout.slots[j]? = some sj)
    (h : si.basePtr = sj.basePtr) : i = j := by
  by_cases hij : i = j
  · exact hij
  · have hD := layout.hDisjSlots i j si sj hi hj hij
    rw [h] at hD
    omega

/-- A parameter fact that the caller shows of an argument holds of that value in any state. -/
theorem argSatisfies_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {a : VReg} {f : WalkFact} (hEnv : DataLenEnvHolds layout env st)
    (hRef : f.ref = none) (h : argSatisfies env a f = true) (vr : VReg → UInt64) :
    WalkHolds layout vr (st.vregs a) f := by
  have hRegs := hEnv.hRegs a
  cases f with
  | hdr =>
    simp only [argSatisfies, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i r hw
        rcases walkGet_sound hEnv.hWalk hw with ⟨_, _, s, hs, hv⟩
        exact ⟨s, List.mem_of_getElem? hs, hv⟩
      · rename_i hw
        exact walkGet_sound hEnv.hWalk hw
      · cases h
    · split at h
      · rename_i k hk
        rw [hk] at hRegs
        rcases hRegs with ⟨s, hs, hv⟩
        exact ⟨s, List.mem_of_getElem? hs, hv⟩
      · cases h
  | first k =>
    simp only [argSatisfies, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact walkGet_sound hEnv.hWalk h
    · rw [h] at hRegs
      exact Or.inl hRegs
  | numDec k =>
    simp only [argSatisfies, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | ⟨h0, h⟩
    · exact walkGet_sound hEnv.hWalk h
    · rw [h] at hRegs
      change st.vregs a = UInt64.ofNat layout.slots.length at hRegs
      show (st.vregs a).toNat + k = layout.slots.length
      rw [hRegs, UInt64.toNat_ofNat', Nat.mod_eq_of_lt layout.hNumLt, h0, Nat.add_zero]
  | ixFits _ _ =>
    simp only [argSatisfies, beq_iff_eq] at h
    exact walkGet_sound hEnv.hWalk h
  | times _ _ _ | sumLe _ _ _ | sumPos _ _ _ | sumNext _ _ _ => cases hRef
  | cur _ | slot _ | len _ | strideU _ | stride _ | next _ | dec _ | lenOf _ | strideUOf _
  | strideOf _ | after _ | below _ => cases hRef

/-- A parameter fact of the callee, shown by the caller of the arguments, holds of the argument
    once the parameters hold the arguments' values. -/
theorem argFact_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {params args : Array VReg} {a : VReg} {f g : WalkFact}
    (hEnv : DataLenEnvHolds layout env st) (hF : argFact params args f = some g)
    (h : argSatisfies env a g = true) (vr : VReg → UInt64)
    (hVr : ∀ q ∈ params.toList.zip args.toList, vr q.1 = st.vregs q.2) :
    WalkHolds layout vr (st.vregs a) f := by
  unfold argFact at hF
  cases hRef : f.ref with
  | none =>
    rw [hRef] at hF
    cases hF
    exact argSatisfies_sound hEnv hRef h vr
  | some r =>
    rw [hRef] at hF
    obtain ⟨q, hq, hg⟩ := Option.map_eq_some_iff.mp hF
    have hqr : q.1 = r := by simpa using List.find?_some hq
    have hVal := hVr q (List.mem_of_find?_eq_some hq)
    subst hg
    cases f with
    | below s =>
      have hs : s = r := Option.some.inj hRef
      subst hs
      simp only [WalkFact.withRef, argSatisfies, beq_iff_eq] at h
      have hB : (st.vregs a).toNat < (st.vregs q.2).toNat := walkGet_sound hEnv.hWalk h
      show (st.vregs a).toNat < (vr s).toNat
      rw [← hqr, hVal]
      exact hB
    | sumLe c k s =>
      have hs : s = r := Option.some.inj hRef
      subst hs
      simp only [WalkFact.withRef, argSatisfies] at h
      split at h
      rotate_left
      · cases h
      rename_i x y hx hy
      have hX := hEnv.hRegs a
      have hY := hEnv.hRegs q.2
      rw [hx] at hX
      rw [hy] at hY
      change st.vregs a = x at hX
      change st.vregs q.2 = y at hY
      show (st.vregs a).toNat + c * (vr s).toNat ≤ k
      rw [← hqr, hVal, hX, hY]
      exact of_decide_eq_true h
    | first _ | numDec _ | hdr | ixFits _ _ => cases hRef
    | sumPos _ _ _ | sumNext _ _ _ | cur _ | slot _ | len _ | strideU _ | stride _ | next _
    | dec _ | lenOf _ | strideUOf _
    | strideOf _ | after _ | times _ _ _ => simp [WalkFact.withRef, argSatisfies] at h

/-- A call that returns the boundary after the account in `a` gives the fact of `afterFact`. -/
theorem afterFact_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {a : VReg} {f : WalkFact} {rv : UInt64} (hEnv : DataLenEnvHolds layout env st)
    (h : afterFact env a = some f)
    (hAfter : ∃ i s, layout.slots[i]? = some s ∧ st.vregs a = s.basePtr ∧
      AtBoundary layout (i + 1) rv) :
    WalkHolds layout st.vregs rv f := by
  obtain ⟨i, s, hs, hv, hB⟩ := hAfter
  unfold afterFact at h
  split at h
  · rename_i r hw
    cases h
    rcases walkGet_sound hEnv.hWalk hw with ⟨h0, h1, s', hs', hv'⟩
    have hi := slot_index_eq hs hs' (hv.symm.trans hv')
    subst hi
    exact ⟨h0, h1, hB⟩
  · split at h
    · rename_i k hk
      cases h
      have hRegs := hEnv.hRegs a
      rw [hk] at hRegs
      rcases hRegs with ⟨s', hs', hv'⟩
      have hi := slot_index_eq hs hs' (hv.symm.trans hv')
      subst hi
      exact hB
    · cases h

/-- Adding facts that hold keeps the environment true. -/
theorem addWalks_sound {layout : DataLenLayout} {st : IRState} {params : Array VReg}
    (facts : List (Nat × WalkFact)) (env : DataLenEnv) (hEnv : DataLenEnvHolds layout env st)
    (h : ∀ p ∈ facts, ∀ r, params[p.1]? = some r →
      WalkHolds layout st.vregs (st.vregs r) p.2) :
    DataLenEnvHolds layout (facts.foldl (fun acc p => match params[p.1]? with
      | some r => acc.addWalk r p.2
      | none => acc) env) st := by
  induction facts generalizing env with
  | nil => exact hEnv
  | cons p rest ih =>
    refine ih _ ?_ fun q hq => h q (List.mem_cons_of_mem _ hq)
    dsimp only
    split
    · rename_i r hr
      exact addWalk_sound hEnv fun _ => h p List.mem_cons_self r hr
    · exact hEnv

/-! ### 2. A register that a function never writes keeps its value -/

private theorem evalIRStmt_keeps {s : Stmt} {st st1 : IRState} {r : VReg}
    (h : evalIRStmt s st = some st1) (hd : stmtDst s ≠ some r) : st1.vregs r = st.vregs r := by
  have hSet : ∀ (d : VReg) (v : UInt64), some d ≠ some r →
      (st.setVReg d v).vregs r = st.vregs r := fun d v hne =>
    IRState.setVReg_ne st d r v fun he => hne (he ▸ rfl)
  cases s with
  | binOp op d lhs rhs | binImm op d lhs imm =>
    simp only [evalIRStmt] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact hSet _ _ hd
  | store _ _ _ _ | storeImm _ _ _ _ | storeStack _ _ _ | storeStackImm _ _ _ =>
    cases h
    rfl
  | syscall _ _ _ | call _ _ _ => cases h
  | _ =>
    cases h
    exact hSet _ _ hd

private theorem hostResult_keeps {st : IRState} {dst? : Option VReg} {rv : UInt64}
    {mem' : UInt64 → UInt8} {r : VReg} (h : dst? ≠ some r) :
    (hostResult st dst? rv mem').vregs r = st.vregs r := by
  unfold hostResult
  cases dst? with
  | none => rfl
  | some d => exact IRState.setVReg_ne _ d r rv fun he => h (he ▸ rfl)

theorem bindParallelVals_other (ps : List VReg) (vs : List UInt64) (st : IRState)
    (x : VReg) (hx : x ∉ ps) : (bindParallelVals st (ps.zip vs)).vregs x = st.vregs x := by
  induction ps generalizing vs st with
  | nil => rfl
  | cons p rest ih =>
    cases vs with
    | nil => rfl
    | cons u us =>
      simp only [List.mem_cons, not_or] at hx
      simp only [List.zip_cons_cons, bindParallelVals]
      rw [ih us _ hx.2, IRState.setVReg_ne st p x u hx.1]

theorem bindParallelVals_at (vr : VReg → UInt64) (ps args : List VReg) (st : IRState)
    (hNoDup : listNoDupNat ps = true) (q a : VReg) (h : (q, a) ∈ ps.zip args) :
    (bindParallelVals st (ps.zip (args.map vr))).vregs q = vr a := by
  induction ps generalizing args st with
  | nil => cases h
  | cons p rest ih =>
    cases args with
    | nil => cases h
    | cons b bs =>
      simp only [listNoDupNat, Bool.and_eq_true, Bool.not_eq_true'] at hNoDup
      simp only [List.zip_cons_cons, List.mem_cons] at h
      simp only [List.map_cons, List.zip_cons_cons, bindParallelVals]
      rcases h with h | h
      · cases h
        rw [bindParallelVals_other _ _ _ _ (by simpa using hNoDup.1), IRState.setVReg_same]
      · exact ih bs _ hNoDup.2 h

/-- A cursor of `f` in whose remaining statements `r` is not written. -/
private def Keeps (f : Func) (r : VReg) (v : UInt64) (c : IRCursor) : Prop :=
  c.func = f ∧ (∀ s ∈ c.stmts, stmtDst s ≠ some r) ∧ c.st.vregs r = v

/-- No statement and no block of `f` writes `r`. -/
def NeverWritten (f : Func) (r : VReg) : Prop :=
  ∀ b ∈ f.blocks.toList, r ∉ b.params.toList ∧ ∀ s ∈ b.stmts.toList, stmtDst s ≠ some r

theorem segs_keeps {prog : Program} {f : Func} {r : VReg} {v : UInt64}
    (hNW : NeverWritten f r) {a b : IRCursor} (hSegs : IRSegs prog a b) :
    Keeps f r v a → Keeps f r v b := by
  refine @IRSegs.rec prog
    (motive_1 := fun a b _ => Keeps f r v a → Keeps f r v b)
    (motive_2 := fun a b _ => Keeps f r v a → Keeps f r v b)
    ?_ ?_ ?_ ?_ ?_ ?_ a b hSegs
  · intro c s rest st1 hStmts _ hEval ⟨hF, hS, hV⟩
    rw [hStmts] at hS
    exact ⟨hF, fun t ht => hS t (List.mem_cons_of_mem _ ht),
      (evalIRStmt_keeps hEval (hS s List.mem_cons_self)).trans hV⟩
  · intro c dst? sym args rest rv mem' env' hStmts _ ⟨hF, hS, hV⟩
    rw [hStmts] at hS
    exact ⟨hF, fun t ht => hS t (List.mem_cons_of_mem _ ht),
      (hostResult_keeps (hS _ List.mem_cons_self)).trans hV⟩
  · intro c dst? lbl args rest hf blk0 ce rv mem' env' hStmts _ _ _ _ _ _ ⟨hF, hS, hV⟩
    rw [hStmts] at hS
    exact ⟨hF, fun t ht => hS t (List.mem_cons_of_mem _ ht),
      (hostResult_keeps (hS _ List.mem_cons_self)).trans hV⟩
  · intro c blk tb tgt args _ _ _ hTb _ ⟨hF, _, hV⟩
    have hMem : tb ∈ f.blocks.toList := hF ▸ List.mem_of_find?_eq_some hTb
    exact ⟨hF, (hNW tb hMem).2,
      (bindParallelVals_other _ _ _ _ (hNW tb hMem).1).trans hV⟩
  · exact fun _ h => h
  · exact fun _ _ ih1 ih2 h => ih2 (ih1 h)

/-- What `contractOk` says of the header parameter. -/
theorem neverWritten_of_contractOk {f : Func} {fcert : FuncDataLenCert} {r : VReg}
    (h : contractOk f fcert = true) (hr : fcert.retAfter = some r) :
    f.params[0]? = some r ∧ NeverWritten f r := by
  simp only [contractOk, hr, Option.all_some, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at h
  refine ⟨h.2.1, fun b hb => ?_⟩
  have hB := h.2.2 b hb
  simp only [Bool.not_eq_true', bne_iff_ne] at hB
  refine ⟨fun hm => ?_, hB.2⟩
  have hc : b.params.contains r = true := by simpa using hm
  rw [hB.1] at hc
  cases hc

end LeanSVM.Compiler.DataLenBounds
