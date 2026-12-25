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

def clearEntry (input : Ptr) : SolanaM Unit := do
  clear input 8 2

end LeanSVM.Verify.MeaningLoopTest
