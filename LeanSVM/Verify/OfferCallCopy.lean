import LeanSVM.Verify.OfferCallRun
import LeanSVM.Verify.OfferCallTouch

/-!
# What `copyWords` and `addWords` write

If the bytes read and the bytes written are apart, it writes the words that the source held at the start.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract

/-- The words written by `copyWords src dst l`, as read from `s`. -/
def copied (s : SvmState) (src : Ptr) (l : List (UInt64 × UInt64)) : Contract.Words :=
  l.map fun w => (w.2, s.readU64 (src + w.1))

theorem copyWords_run (src dst : Ptr) (n m : Nat) (srcFit : src.toNat + n < 2 ^ 64) (dstFit : dst.toNat + m < 2 ^ 64)
    (apart : src.toNat + n ≤ dst.toNat ∨ dst.toNat + m ≤ src.toNat) :
    ∀ (l : List (UInt64 × UInt64)), (∀ w ∈ l, w.1.toNat + 8 ≤ n ∧ w.2.toNat + 8 ≤ m) → ∀ s : SvmState,
      copyWords src dst l s = .ok () (Contract.writeWords dst s (copied s src l))
  | [], _, _ => rfl
  | (a, b) :: rest, inside, s => by
    have here := inside (a, b) List.mem_cons_self
    have later := fun w at_ => inside w (List.mem_cons_of_mem _ at_)
    have inSrc : a.toNat + 8 ≤ n := here.1
    have inDst : b.toNat + 8 ≤ m := here.2
    have to_ : (dst + b).toNat = dst.toNat + b.toNat := u64_add_toNat_noWrap (by omega)
    have load : loadU64 src a s = .ok (s.readU64 (src + a)) s := (TxForward.fwd_loadU64 src a s).run
    have store : storeU64 dst b (s.readU64 (src + a)) s = .ok () (s.writeU64 (dst + b) (s.readU64 (src + a))) :=
      (TxForward.fwd_storeU64 dst b _ s (by omega)).run
    have same : copied (s.writeU64 (dst + b) (s.readU64 (src + a))) src rest = copied s src rest := by
      refine List.map_congr_left fun w at_ => ?_
      have there : w.1.toNat + 8 ≤ n := (later w at_).1
      have from_ : (src + w.1).toNat = src.toNat + w.1.toNat := u64_add_toNat_noWrap (by omega)
      have top : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := rfl
      have eight : (8 : UInt64).toNat = 8 := rfl
      have low : (dst + b).toNat ≤ 2 ^ 64 - 9 := by omega
      have low' : (src + w.1).toNat ≤ 2 ^ 64 - 9 := by omega
      refine congrArg (Prod.mk w.2) (SvmState.readU64_writeU64_disjoint s _ _ _ ?_ (UInt64.le_iff_toNat_le.mpr low)
        (UInt64.le_iff_toNat_le.mpr low'))
      have one : (dst + b + 8).toNat = (dst + b).toNat + 8 := u64_add_toNat_noWrap (by omega)
      have two : (src + w.1 + 8).toNat = (src + w.1).toNat + 8 := u64_add_toNat_noWrap (by omega)
      rcases apart with h | h
      · refine .inr (UInt64.le_iff_toNat_le.mpr ?_)
        omega
      · refine .inl (UInt64.le_iff_toNat_le.mpr ?_)
        omega
    unfold copyWords
    rw [CheckedDispatch.bind_ok load, CheckedDispatch.bind_ok store,
      copyWords_run src dst n m srcFit dstFit apart rest later, same]
    rfl

/-- A read after word stores whose targets are multiples of 8: the last store at that offset, else what was there. -/
theorem readU64_writeWords (p : Ptr) (n : Nat) (fit : p.toNat + n < 2 ^ 64) (o : UInt64) (inside : o.toNat + 8 ≤ n)
    (even : o.toNat % 8 = 0) : ∀ (fs : Contract.Words),
      (∀ f ∈ fs, f.1.toNat + 8 ≤ n ∧ f.1.toNat % 8 = 0) → ∀ s : SvmState,
      (Contract.writeWords p s fs).readU64 (p + o) = (fs.reverse.lookup o).getD (s.readU64 (p + o))
  | [], _, _ => rfl
  | f :: rest, all, s => by
    have here := all f List.mem_cons_self
    have later := fun g at_ => all g (List.mem_cons_of_mem _ at_)
    have at_ : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    have to_ : (p + f.1).toNat = p.toNat + f.1.toNat := u64_add_toNat_noWrap (by omega)
    rw [show Contract.writeWords p s (f :: rest) = Contract.writeWords p (s.writeU64 (p + f.1) f.2) rest from rfl,
      readU64_writeWords p n fit o inside even rest later, List.reverse_cons, List.lookup_append]
    cases rest.reverse.lookup o with
    | some v => rfl
    | none =>
      rw [Option.none_or]
      change (s.writeU64 (p + f.1) f.2).readU64 (p + o) = ([(f.1, f.2)].lookup o).getD (s.readU64 (p + o))
      rw [List.lookup_cons]
      by_cases same : o = f.1
      · subst same
        rw [beq_self_eq_true]
        exact SvmState.readU64_writeU64_same ..
      · rw [beq_false_of_ne same]
        have apart : o.toNat ≠ f.1.toNat := fun e => same (UInt64.toNat_inj.mp e)
        have top : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := rfl
        have low : (p + f.1).toNat ≤ 2 ^ 64 - 9 := by omega
        have low' : (p + o).toNat ≤ 2 ^ 64 - 9 := by omega
        have one : (p + f.1 + 8).toNat = (p + f.1).toNat + 8 :=
          u64_add_toNat_noWrap (show (p + f.1).toNat + 8 < 2 ^ 64 by omega)
        have two : (p + o + 8).toNat = (p + o).toNat + 8 :=
          u64_add_toNat_noWrap (show (p + o).toNat + 8 < 2 ^ 64 by omega)
        refine SvmState.readU64_writeU64_disjoint s _ _ _ ?_ (UInt64.le_iff_toNat_le.mpr low)
          (UInt64.le_iff_toNat_le.mpr low')
        have split : f.1.toNat + 8 ≤ o.toNat ∨ o.toNat + 8 ≤ f.1.toNat := by omega
        rcases split with h | h
        · exact .inl (UInt64.le_iff_toNat_le.mpr (by omega))
        · exact .inr (UInt64.le_iff_toNat_le.mpr (by omega))

/-- The words written by `addWords dst src l`, as read from `s`. -/
def added (s : SvmState) (dst src : Ptr) (l : List (UInt64 × UInt64)) : Contract.Words :=
  l.map fun w => (w.1, s.readU64 (dst + w.1) + s.readU64 (src + w.2))

/-- No sum of `addWords dst src l` overflows. -/
def SumsFit (s : SvmState) (dst src : Ptr) (l : List (UInt64 × UInt64)) : Prop :=
  ∀ w ∈ l, (s.readU64 (dst + w.1)).toNat + (s.readU64 (src + w.2)).toNat < 2 ^ 64

private theorem add_run (a b : UInt64) (s : SvmState) :
    (a.toNat + b.toNat < 2 ^ 64 → checkedAdd64 a b s = .ok (a + b) s) ∧
    (¬ a.toNat + b.toNat < 2 ^ 64 → ∃ code s', checkedAdd64 a b s = .err code s') := by
  unfold checkedAdd64
  constructor
  · intro fits
    have ge : (a + b >= a) = True := eq_true ((u64_add_ge_self_iff a b).mpr fits)
    simp only [Bind.bind, SolanaM.bind, SolanaM.require, ge, decide_true, ↓reduceIte, Pure.pure, SolanaM.pure]
  · intro over
    have lt : (a + b >= a) = False := eq_false fun ge => over ((u64_add_ge_self_iff a b).mp ge)
    simp only [Bind.bind, SolanaM.bind, SolanaM.require, lt, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
    exact ⟨_, _, rfl⟩

theorem addWords_run (dst src : Ptr) (n m : Nat) (dstFit : dst.toNat + n < 2 ^ 64) (srcFit : src.toNat + m < 2 ^ 64)
    (apart : src.toNat + m ≤ dst.toNat ∨ dst.toNat + n ≤ src.toNat) :
    ∀ (l : List (UInt64 × UInt64)),
      (∀ w ∈ l, w.1.toNat + 8 ≤ n ∧ w.1.toNat % 8 = 0 ∧ w.2.toNat + 8 ≤ m) → (l.map Prod.fst).Nodup →
      ∀ s : SvmState,
      (SumsFit s dst src l → addWords dst src l s = .ok () (Contract.writeWords dst s (added s dst src l))) ∧
      (¬ SumsFit s dst src l → ∃ code s', addWords dst src l s = .err code s')
  | [], _, _, _ => ⟨fun _ => rfl, fun no => absurd (fun _ h => absurd h List.not_mem_nil) no⟩
  | (a, b) :: rest, inside, once, s => by
    have here := inside (a, b) List.mem_cons_self
    have later := fun w at_ => inside w (List.mem_cons_of_mem _ at_)
    have inDst : a.toNat + 8 ≤ n := here.1
    have even : a.toNat % 8 = 0 := here.2.1
    rw [List.map_cons, List.nodup_cons] at once
    have to_ : (dst + a).toNat = dst.toNat + a.toNat := u64_add_toNat_noWrap (by omega)
    let x := s.readU64 (dst + a) + s.readU64 (src + b)
    let t := s.writeU64 (dst + a) x
    have keep : ∀ q : Ptr, q.toNat + 8 < 2 ^ 64 → (q.toNat + 8 ≤ (dst + a).toNat ∨ (dst + a).toNat + 8 ≤ q.toNat) →
        t.readU64 q = s.readU64 q := fun q small far => by
      have top : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := rfl
      have low : (dst + a).toNat ≤ 2 ^ 64 - 9 := by omega
      have low' : q.toNat ≤ 2 ^ 64 - 9 := by omega
      have one : (dst + a + 8).toNat = (dst + a).toNat + 8 :=
        u64_add_toNat_noWrap (show (dst + a).toNat + 8 < 2 ^ 64 by omega)
      have two : (q + 8).toNat = q.toNat + 8 := u64_add_toNat_noWrap (show q.toNat + 8 < 2 ^ 64 from small)
      refine SvmState.readU64_writeU64_disjoint s _ _ _ ?_ (UInt64.le_iff_toNat_le.mpr low)
        (UInt64.le_iff_toNat_le.mpr low')
      rcases far with h | h
      · exact .inr (UInt64.le_iff_toNat_le.mpr (by omega))
      · exact .inl (UInt64.le_iff_toNat_le.mpr (by omega))
    have dstKept : ∀ w ∈ rest, t.readU64 (dst + w.1) = s.readU64 (dst + w.1) := fun w at_ => by
      have there := later w at_
      have ne : w.1.toNat ≠ a.toNat := fun e =>
        once.1 (List.mem_map.mpr ⟨w, at_, UInt64.toNat_inj.mp e⟩)
      have : (dst + w.1).toNat = dst.toNat + w.1.toNat := u64_add_toNat_noWrap (by omega)
      exact keep _ (by omega) (by omega)
    have srcKept : ∀ w ∈ rest, t.readU64 (src + w.2) = s.readU64 (src + w.2) := fun w at_ => by
      have there := later w at_
      have : (src + w.2).toNat = src.toNat + w.2.toNat := u64_add_toNat_noWrap (by omega)
      exact keep _ (by omega) (by omega)
    have fitsIff : SumsFit s dst src ((a, b) :: rest) ↔
        (s.readU64 (dst + a)).toNat + (s.readU64 (src + b)).toNat < 2 ^ 64 ∧ SumsFit t dst src rest := by
      unfold SumsFit
      rw [List.forall_mem_cons]
      refine and_congr Iff.rfl (forall₂_congr fun w at_ => ?_)
      rw [dstKept w at_, srcKept w at_]
    have same : added t dst src rest = added s dst src rest :=
      List.map_congr_left fun w at_ => by rw [dstKept w at_, srcKept w at_]
    have ih := addWords_run dst src n m dstFit srcFit apart rest later once.2 t
    have loadA : loadU64 dst a s = .ok (s.readU64 (dst + a)) s := (TxForward.fwd_loadU64 dst a s).run
    have loadB : loadU64 src b s = .ok (s.readU64 (src + b)) s := (TxForward.fwd_loadU64 src b s).run
    have step : (s.readU64 (dst + a)).toNat + (s.readU64 (src + b)).toNat < 2 ^ 64 →
        addWords dst src ((a, b) :: rest) s = addWords dst src rest t := fun fits => by
      have store : storeU64 dst a x s = .ok () t := (TxForward.fwd_storeU64 dst a x s (by omega)).run
      conv =>
        lhs
        unfold addWords
      rw [CheckedDispatch.bind_ok loadA, CheckedDispatch.bind_ok loadB,
        CheckedDispatch.bind_ok ((add_run _ _ s).1 fits), CheckedDispatch.bind_ok store]
    constructor
    · intro all
      obtain ⟨first, others⟩ := fitsIff.mp all
      rw [step first, ih.1 others, same]
      rfl
    · intro no
      by_cases first : (s.readU64 (dst + a)).toNat + (s.readU64 (src + b)).toNat < 2 ^ 64
      · rw [step first]
        exact ih.2 fun others => no (fitsIff.mpr ⟨first, others⟩)
      · obtain ⟨code, s', over⟩ := (add_run _ _ s).2 first
        refine ⟨code, s', ?_⟩
        unfold addWords
        rw [CheckedDispatch.bind_ok loadA, CheckedDispatch.bind_ok loadB]
        simp only [Bind.bind, SolanaM.bind, over]

end LeanSVM.Verify.OfferCall

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.OfferCall.copyWords_run"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.OfferCall.readU64_writeWords"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.OfferCall.addWords_run"
