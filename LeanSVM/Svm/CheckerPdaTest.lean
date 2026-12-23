import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerPdaFixtures.Proofs
import LeanSVM.Svm.CheckerPdaNegFixtures.Audit

/-!
# LeanSVM.Svm.CheckerPdaTest

The PDA checks are on the audited declaration surface, their internals are not (`lean-svm#137`):
1. a downstream program that uses `entryWithPda`, `Handler.entryPda`, `Handler.signedEntry`,
   `Handler.signedClosesEntry`, a `PdaCheck` and its `storedBump` passes `#audit_check`,
2. an `Audit` module that reads seeds or a bump without a bounds check, or takes a bump from anywhere, fails,
   and so does one that builds a signer without a check, also to run a handler of `entryPda` without `entryPda`.
-/

set_option autoImplicit false

#audit_check LeanSVM.Svm.CheckerPdaFixtures [LeanSVM.Svm.CheckerPdaFixtures.Program]

open LeanSVM.Svm.Checker in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let errors ← collectAuditErrors `LeanSVM.Svm.CheckerPdaNegFixtures
  let expected :=
    ["CheckerPdaNegFixtures.Audit imports forbidden module LeanSVM.Verify.DslPdaFind",
     "CheckerPdaNegFixtures.Audit imports forbidden module LeanSVM.Verify.DslPdaGivenBump",
     "Audit.usesUncheckedSearch reaches forbidden constant LeanSVM.Verify.DslPdaExt.PdaSeeds.findUnchecked",
     "Audit.usesUncheckedTable reaches forbidden constant LeanSVM.Verify.DslPdaExt.PdaSeeds.writeTable",
     "Audit.usesUncheckedBump reaches forbidden constant LeanSVM.Verify.DslPdaExt.PdaBump.read",
     "Audit.usesGivenBump reaches forbidden constant LeanSVM.Verify.DslPdaExt.VerifiedPdaCheckExt.gate",
     "Audit.usesWithBump reaches forbidden constant LeanSVM.Verify.DslPdaExt.PdaCheck.withBump",
     "Audit.forgedSigner reaches forbidden constant", "DslPdaExt.PdaSigner.mk",
     "Audit.usesHandlerWithoutCheck reaches forbidden constant",
     "Audit.usesSignerOfInputs reaches forbidden constant LeanSVM.Verify.DslPdaExt.PdaGate.signer",
     "Audit.closesWithoutCheck reaches forbidden constant LeanSVM.Verify.DslPdaExt.PdaGate.signer"]
  for message in expected do
    unless errors.any fun e => (e.splitOn message).length > 1 do
      throwError "expected an error with `{message}`, got {errors}"
