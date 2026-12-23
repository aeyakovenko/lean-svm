import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerCreateFixtures.Proofs
import LeanSVM.Svm.CheckerCreateNegFixtures.Audit

/-!
# LeanSVM.Svm.CheckerCreateTest

A program that creates an account with `Handler.createEntry` passes `#audit_check` (`lean-svm#140`). A program that
calls the parts of a creation itself, without the address check, is refused.
-/

set_option autoImplicit false

#audit_check LeanSVM.Svm.CheckerCreateFixtures [LeanSVM.Svm.CheckerCreateFixtures.Program]

-- The definition under the step has a private name, so a program cannot go around the refusals below.
/-- error: Unknown constant `LeanSVM.Verify.CreateCall.allocate` -/
#guard_msgs in
#check @LeanSVM.Verify.CreateCall.allocate

open LeanSVM.Svm.Checker in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let errors ← collectAuditErrors `LeanSVM.Svm.CheckerCreateNegFixtures
    (extraAllowed := [`LeanSVM.Svm.CheckerCreateNegFixtures.Program])
  let expected :=
    ["Program.fundsUnchecked reaches forbidden constant LeanSVM.Verify.DslCreateRecord.allocateRentExempt",
     "Program.createsUnchecked reaches forbidden constant LeanSVM.Verify.DslCreateRecord.createRecord",
     "Program.signsForAnother reaches forbidden constant LeanSVM.Verify.CreateCall.run"]
  for message in expected do
    unless errors.any fun e => (e.splitOn message).length > 1 do
      throwError "expected an error with `{message}`, got {errors}"
