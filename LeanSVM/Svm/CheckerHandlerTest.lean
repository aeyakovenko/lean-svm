import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerHandlerFixtures.Proofs

/-!
# LeanSVM.Svm.CheckerHandlerTest

A program written with `Handler` passes `#audit_check` (`lean-svm#192`).
-/

set_option autoImplicit false

#audit_check LeanSVM.Svm.CheckerHandlerFixtures [LeanSVM.Svm.CheckerHandlerFixtures.Program]
