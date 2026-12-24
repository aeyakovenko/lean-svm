import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerCloseFixtures.Proofs
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Svm.CheckerCloseTest

A program with a declared close (`lean-svm#199`) passes `#audit_check`. Its promise says on the accounts that no
instruction leaves a part of a record behind.
-/

set_option autoImplicit false

#audit_check LeanSVM.Svm.CheckerCloseFixtures [LeanSVM.Svm.CheckerCloseFixtures.Program]
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.CheckerCloseFixtures."
