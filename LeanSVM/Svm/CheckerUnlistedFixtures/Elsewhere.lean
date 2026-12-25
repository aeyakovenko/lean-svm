import LeanSVM.Svm.CheckerUnlistedFixtures.Impl

/-! A handler with a step that no field shows, outside of `Impl`. -/
set_option autoImplicit false

namespace LeanSVM.Svm.CheckerUnlistedFixtures.Elsewhere
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

def count (now : UInt64) : Handler 1 (Fin 1) 0 UInt64 UInt64 :=
  { Impl.count now with after := fun _ _ _ p => storePubkeyAt (p.slot 0) 8 Pubkey.zero }

end LeanSVM.Svm.CheckerUnlistedFixtures.Elsewhere
