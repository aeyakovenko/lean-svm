import LeanSVM.Svm.CheckerWalkBadFixtures.Audit

/-!
# LeanSVM.Svm.CheckerWalkBadFixtures.Proofs

The promises are true, so that only what they name is refused.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerWalkBadFixtures.Proofs

open LeanSVM.Svm.CheckerWalkBadFixtures.Audit

theorem audit_complete : AllPromises := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ => rfl⟩

end LeanSVM.Svm.CheckerWalkBadFixtures.Proofs
