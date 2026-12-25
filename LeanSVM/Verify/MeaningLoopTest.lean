import LeanSVM.Compiler.CertifyDriver

/-!
Recursive functions that `Compiler.Meaning` reads back (lean-svm#173): one shape of counter each.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.MeaningLoopTest
open LeanSVM

/-- A counter that goes down to zero. -/
@[noinline] def clear (base off n : UInt64) : SolanaM Unit := do
  if _h : n = 0 then return ()
  else
    storeU64 base off 0
    clear base (off + 8) (n - 1)
termination_by n.toNat
decreasing_by
  have h0 : n.toNat ≠ 0 := fun e => _h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega), UInt64.toNat_one]
  omega

/-- A counter that goes up below a bound. -/
@[noinline] def mark (base i n : UInt64) : SolanaM Unit := do
  if _h : i < n then
    storeU64 base 16 i
    mark base (i + 1) n
  else return ()
termination_by (n - i).toNat
decreasing_by
  rw [UInt64.lt_iff_toNat_lt] at _h
  have hn := n.toNat_lt
  have h1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, UInt64.toNat_one]; omega
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega),
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), h1]
  omega

/-- A counter that halves. -/
@[noinline] def bits (base bit : UInt64) : SolanaM Unit := do
  if _h : bit = 0 then return ()
  else
    storeU64 base 24 bit
    bits base (bit >>> 1)
termination_by bit.toNat
decreasing_by
  have h0 : bit.toNat ≠ 0 := fun e => _h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_shiftRight]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

/-- A pure function, halving by division. -/
@[noinline] def total (acc bit : UInt64) : UInt64 :=
  if _h : bit > 0 then total (acc + bit) (bit / 2) else acc
termination_by bit.toNat
decreasing_by
  have h0 : 0 < bit.toNat := UInt64.lt_iff_toNat_lt.mp _h
  rw [UInt64.toNat_div]
  exact Nat.div_lt_self h0 (by decide)

/-- The call of itself is in a join point, declared before the counter is checked. -/
@[noinline] def capped (acc cap bit : UInt64) : UInt64 :=
  if _h : bit > 0 then
    let next := if acc + bit <= cap then acc + bit else acc
    capped next cap (bit / 2)
  else acc
termination_by bit.toNat
decreasing_by
  have h0 : 0 < bit.toNat := UInt64.lt_iff_toNat_lt.mp _h
  rw [UInt64.toNat_div]
  exact Nat.div_lt_self h0 (by decide)

/-- All three shapes: below a bound read from the input, halving, and down to zero. -/
def loopsEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  mark input 0 n
  bits input 64
  storeU64 input 8 (total 0 n)
  storeU64 input 24 (capped 0 n 4096)
  clear input 8 2

end LeanSVM.Verify.MeaningLoopTest
