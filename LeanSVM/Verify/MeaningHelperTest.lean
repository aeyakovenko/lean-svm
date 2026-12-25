import LeanSVM.Compiler.CertifyDriver

/-!
Programs with functions of their own that stay calls in compiled code (lean-svm#173).
-/

set_option autoImplicit false

namespace LeanSVM.Verify.MeaningHelperTest
open LeanSVM

@[noinline] def mix (x y : UInt64) : UInt64 := x + y + x

@[noinline] def note (x : UInt64) : SolanaM Unit := log64 x (mix x 1) 0 0 0

/-- One pure function and one infallible one. -/
def helpersEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  note (mix n 7)

end LeanSVM.Verify.MeaningHelperTest
