import LeanSVM
import LeanSVM.Compiler.CertifyDriver

/-!
`sol_invoke_signed_c`, as `Compiler.Meaning` reads it back (lean-svm#173).
-/

set_option autoImplicit false

namespace LeanSVM.Verify.MeaningCallTest

open LeanSVM

/-- Calls with an instruction taken from the input, and fails with what the call answers. -/
def callEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let rc ← sysInvokeSignedC input (input + 40) n 0 0
  SolanaM.require (rc == 0) rc

end LeanSVM.Verify.MeaningCallTest
