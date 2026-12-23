import LeanSVM.Svm.CheckerCreateNegFixtures.Program

/-!
# LeanSVM.Svm.CheckerCreateNegFixtures.Audit

A promise that reaches the programs.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerCreateNegFixtures.Audit

open LeanSVM.Svm.CheckerCreateNegFixtures.Program

def AllPromises : Prop :=
  fundsUnchecked = fundsUnchecked ∧ createsUnchecked = createsUnchecked ∧ signsForAnother = signsForAnother

end LeanSVM.Svm.CheckerCreateNegFixtures.Audit
