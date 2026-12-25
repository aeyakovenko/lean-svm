import LeanSVM.Svm.CheckerSharedFixtures.Clearing
import LeanSVM.Svm.CheckerSharedFixtures.Records

/-! For `CheckerImplTest`: a handler that uses `Records`, and one that uses the step of `Clearing`. -/
set_option autoImplicit false

namespace LeanSVM.Svm.CheckerSharedFixtures.Impl
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

def count (_ : UInt64) : Handler 1 (Fin 1) 0 UInt64 UInt64 where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 48 })]
  read := Query.word 0 Records.numberOff
  compute := fun n _ => .add n 1
  fields := fun _ _ _ n => Writes.put Records.numberOff n Writes.nil
  event := fun _ _ n => ⟨1, n, 0, 0, 0⟩

def countAndClear (now : UInt64) : Handler 1 (Fin 1) 0 UInt64 UInt64 :=
  { count now with after := fun _ _ _ p => Clearing.clear (p.slot 0) }

end LeanSVM.Svm.CheckerSharedFixtures.Impl
