import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerHandlerFixtures.Proofs

/-!
# LeanSVM.Svm.CheckerHandlerTest

A program written with `Handler`, also one that closes a record with `Handler.closes`, passes `#audit_check`
(`lean-svm#192`, `#199`).
-/

set_option autoImplicit false

#audit_check LeanSVM.Svm.CheckerHandlerFixtures [LeanSVM.Svm.CheckerHandlerFixtures.Program]
