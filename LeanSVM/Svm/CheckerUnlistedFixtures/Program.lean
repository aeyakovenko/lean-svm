import LeanSVM.Svm.CheckerUnlistedFixtures.Elsewhere

/-! The entry is unrolled, so it does not name the handler of `Elsewhere` any more. -/
set_option autoImplicit false

namespace LeanSVM.Svm.CheckerUnlistedFixtures.Program
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.entry Elsewhere.count noClock Err.invalidAccountData input)

end LeanSVM.Svm.CheckerUnlistedFixtures.Program
