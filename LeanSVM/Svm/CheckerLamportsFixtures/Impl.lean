import LeanSVM.Svm.Decl
import LeanSVM.Verify.DslMultiWrite

/-!
# LeanSVM.Svm.CheckerLamportsFixtures.Impl

Implementation half of a small program with two program-owned accounts, a writable record and a read-only
configuration. `LeanSVM.Svm.CheckerLamportsTest` audits it and runs it with empty and funded accounts.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerLamportsFixtures.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite

/-- Uses the default lamports check of `owner := .program`. -/
def recordSpec : AccountSpec (Fin 2) where
  writable := true
  owner := .program
  minSize := 8

/-- Read-only, with its own error code. -/
def configSpec : AccountSpec (Fin 2) where
  owner := .program
  minSize := 8
  errLamports := 4242

/-- Adds the configured step to the counter in the record. -/
def countHandler : VerifiedHandlerN 1 (Fin 2) 0 (UInt64 × UInt64) UInt64 where
  targets := fun _ => 0
  specs := [(0, recordSpec), (1, configSpec)]
  distinct := [(0, 1)]
  read := do
    let count ← Query.word 0 0
    let step ← Query.word 1 0
    return (count, step)
  compute := fun v _ => Scalar.add v.1 v.2
  fields := fun _ _ _ next => Writes.put 0 next Writes.nil
  event := fun _ _ next => ⟨1, next, 0, 0, 0⟩

end LeanSVM.Svm.CheckerLamportsFixtures.Impl
