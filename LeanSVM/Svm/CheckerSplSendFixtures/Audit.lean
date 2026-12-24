import LeanSVM.Svm.CheckerSplSendFixtures.Program

/-!
# LeanSVM.Svm.CheckerSplSendFixtures.Audit

A promise that reaches both programs.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerSplSendFixtures.Audit

open LeanSVM.Svm.CheckerSplSendFixtures.Program

def AllPromises : Prop := (checked 0).specs.length = 1 ∧ (unchecked 0).specs.length = 1

end LeanSVM.Svm.CheckerSplSendFixtures.Audit
