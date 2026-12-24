import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerSplSendFixtures.Audit

/-!
# LeanSVM.Svm.CheckerSplSendTest

The declared SPL transfer checks the token program in `run`. A handler that uses `send`, the call without the
check, must be rejected by the audit.
-/

set_option autoImplicit false

open LeanSVM.Svm.Checker in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let errors ← collectAuditErrors `LeanSVM.Svm.CheckerSplSendFixtures
    (extraAllowed := [`LeanSVM.Svm.CheckerSplSendFixtures.Program])
  let refused := errors.filter fun e => (e.splitOn "REACH RULE").length > 1
  let sends := "Program.unchecked reaches forbidden constant LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.send"
  unless refused.length == 1 && refused.all fun e => (e.splitOn sends).length > 1 do
    throwError "expected exactly one reach error, `{sends}`, got {refused}"
