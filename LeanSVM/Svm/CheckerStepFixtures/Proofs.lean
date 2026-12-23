import LeanSVM.Svm.CheckerStepFixtures.Audit

/-!
# LeanSVM.Svm.CheckerStepFixtures.Proofs

The promise is true, so that only what it names is refused.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerStepFixtures.Proofs

open LeanSVM.Svm.CheckerStepFixtures.Audit

theorem audit_complete : AllPromises := fun _ _ _ _ => trivial

end LeanSVM.Svm.CheckerStepFixtures.Proofs
