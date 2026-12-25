import LeanSVM.Svm.CheckerSharedFixtures.Impl

/-! The entry of the program that uses modules of several programs. -/
set_option autoImplicit false

namespace LeanSVM.Svm.CheckerSharedFixtures.Program
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entry Impl.count noClock Err.invalidAccountData input)

end LeanSVM.Svm.CheckerSharedFixtures.Program
