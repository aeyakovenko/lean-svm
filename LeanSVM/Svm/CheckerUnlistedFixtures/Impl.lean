import LeanSVM.Program

/-! For `CheckerImplTest`: `Impl` is clean, but the program runs the handler of `Elsewhere`. -/
set_option autoImplicit false

namespace LeanSVM.Svm.CheckerUnlistedFixtures.Impl
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

def count (_ : UInt64) : Handler 1 (Fin 1) 0 UInt64 UInt64 where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 48 })]
  read := Query.word 0 0
  compute := fun n _ => .add n 1
  fields := fun _ _ _ n => Writes.put 0 n Writes.nil
  event := fun _ _ n => ⟨1, n, 0, 0, 0⟩

end LeanSVM.Svm.CheckerUnlistedFixtures.Impl
