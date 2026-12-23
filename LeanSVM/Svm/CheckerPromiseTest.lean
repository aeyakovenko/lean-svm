import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerPromiseFixtures.Proofs
import LeanSVM.Svm.CheckerPromiseNegFixtures.Audit

/-!
# LeanSVM.Svm.CheckerPromiseTest

Promises written with `svm_call` about a program with two instructions, one of which moves tokens, pass
`#audit_check` (`lean-svm#192`). A promise that names the proof machinery (`EntryKeeps`) is refused.
-/

set_option autoImplicit false

#audit_check LeanSVM.Svm.CheckerPromiseFixtures [LeanSVM.Svm.CheckerPromiseFixtures.Program]

open Lean Elab Command LeanSVM.Svm.Checker in
run_cmd do
  let report ← collectAuditReport `LeanSVM.Svm.CheckerPromiseNegFixtures false
  unless report.errors.any fun e =>
      (e.splitOn "imports forbidden module LeanSVM.Verify.TransactionKept").length > 1 do
    throwError s!"a promise that names EntryKeeps passed: {report.errors}"
