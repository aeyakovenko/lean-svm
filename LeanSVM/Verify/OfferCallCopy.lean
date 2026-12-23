import LeanSVM.Verify.OfferCallRun
import LeanSVM.Verify.OfferCallTouch

/-!
# What `copyWords` writes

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

end LeanSVM.Verify.OfferCall

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.OfferCall.copyWords_run"
