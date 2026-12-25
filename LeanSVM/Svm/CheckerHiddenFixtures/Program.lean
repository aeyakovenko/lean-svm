import LeanSVM.Svm.CheckerHiddenFixtures.Impl

/-! The entry of the program with a hidden step in `Impl`. -/
set_option autoImplicit false

namespace LeanSVM.Svm.CheckerHiddenFixtures.Program
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entry Impl.count noClock Err.invalidAccountData input)

end LeanSVM.Svm.CheckerHiddenFixtures.Program
