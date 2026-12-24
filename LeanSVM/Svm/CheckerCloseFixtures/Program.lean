import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerClosesForm
import LeanSVM.Verify.Transaction

/-!
# LeanSVM.Svm.CheckerCloseFixtures.Program

A small program whose only instruction closes a record. `LeanSVM.Svm.CheckerCloseTest` runs `#audit_check` on it.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerCloseFixtures.Program

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslGenericEntry

def ERR_NONZERO : UInt64 := 1

/-- The signer in slot 1 finishes the record in slot 0, if its balance word is 0. -/
@[inline] def finish (_ : UInt64) : Handler 1 (Fin 2) 1 UInt64 Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 16 }), (1, { writable := true, signer := true })]
  errAlias := Err.invalidAccountData
  read := Query.word 0 8
  compute := fun balance _ => Scalar.require (balance == 0) ERR_NONZERO
  fields := fun _ _ _ _ => Writes.nil
  event := fun _ slot _ => ⟨7, slot, 0, 0, 0⟩

/-- `finish`, after which the record is closed and its lamports go to the signer. -/
def closeEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun now => (finish now).closes 0 1) getClockSlot Err.invalidAccountData input

end LeanSVM.Svm.CheckerCloseFixtures.Program
