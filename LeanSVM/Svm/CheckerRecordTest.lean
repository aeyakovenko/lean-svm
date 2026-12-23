import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerRecordFixtures.Proofs

/-!
# LeanSVM.Svm.CheckerRecordTest

A program with a record passes `#audit_check` (`lean-svm#213`).
-/

set_option autoImplicit false

#audit_check LeanSVM.Svm.CheckerRecordFixtures [LeanSVM.Svm.CheckerRecordFixtures.Program]
