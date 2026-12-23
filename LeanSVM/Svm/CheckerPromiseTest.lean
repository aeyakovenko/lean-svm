import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerPromiseFixtures.Proofs

/-!
# LeanSVM.Svm.CheckerPromiseTest

Promises written with `svm_call` about a program with two instructions, one of which moves tokens, pass
`#audit_check` (`lean-svm#192`).
-/

set_option autoImplicit false

#audit_check LeanSVM.Svm.CheckerPromiseFixtures [LeanSVM.Svm.CheckerPromiseFixtures.Program]
