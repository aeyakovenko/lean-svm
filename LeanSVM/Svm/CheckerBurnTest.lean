import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerBurnFixtures.Proofs
import LeanSVM.Svm.CheckerBurnNegFixtures.Audit

/-!
# LeanSVM.Svm.CheckerBurnTest

The SPL burn descriptors are on the audited declaration surface, their proof modules are not:
1. a downstream program that writes an `SplBurnSignedCall` passes `#audit_check`,
2. an `Audit` module that uses `DslCpiBurnCommit` fails the import rule and the reach rule.
-/

set_option autoImplicit false

#audit_check LeanSVM.Svm.CheckerBurnFixtures

open LeanSVM.Svm.Checker in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let errors ← collectAuditErrors `LeanSVM.Svm.CheckerBurnNegFixtures
  let expected :=
    ["CheckerBurnNegFixtures.Audit imports forbidden module LeanSVM.Verify.DslCpiBurnCommit",
     "Audit.usesProofModule reaches forbidden constant " ++
       "LeanSVM.Verify.DslCpiMintBurn.SplBurnSignedCall.NoDelegate"]
  for message in expected do
    unless errors.any fun e => (e.splitOn message).length > 1 do
      throwError "expected an error with `{message}`, got {errors}"
