import LeanSVM.Verify.Hygiene

/-! The word-sized range check shared by optional fields and instruction sysvar reads. -/

set_option autoImplicit false

namespace LeanSVM.Verify.IxWindow

/-- A word-sized end offset must both stay above the start and fit the slice.
    In natural numbers a single comparison expresses both conditions. -/
theorem fits_iff (off w len : UInt64) :
    (off <= off + w && off + w <= len) = true ↔ off.toNat + w.toNat ≤ len.toNat := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_add]
  have ho : off.toNat < 2 ^ 64 := off.toNat_lt
  have hw : w.toNat < 2 ^ 64 := w.toNat_lt
  have hl : len.toNat < 2 ^ 64 := len.toNat_lt
  by_cases fit : off.toNat + w.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt fit]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem fits_decide (off w : UInt64) {n : Nat} (hn : n < 2 ^ 64) :
    (off <= off + w && off + w <= UInt64.ofNat n) = decide (off.toNat + w.toNat ≤ n) := by
  apply Bool.eq_iff_iff.mpr
  rw [fits_iff, decide_eq_true_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]

end LeanSVM.Verify.IxWindow

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.IxWindow."
