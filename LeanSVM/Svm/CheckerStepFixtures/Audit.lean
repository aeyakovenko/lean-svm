import LeanSVM.Svm.CheckerStepFixtures.Program

/-!
# LeanSVM.Svm.CheckerStepFixtures.Audit

A promise that `#audit_check` must refuse: it names the loop that runs the steps. A promise about a step loop speaks
about the chain before and after.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerStepFixtures.Audit

open LeanSVM

def NamesLoop : Prop := ∀ body s t, Verify.StepLoop.steps body 0 0 s = .ok () t → True

def AllPromises : Prop := NamesLoop

end LeanSVM.Svm.CheckerStepFixtures.Audit
