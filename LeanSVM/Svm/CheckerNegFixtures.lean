import LeanSVM.Svm.CheckerNegFixtures.Proofs
import LeanSVM.Svm.CheckerNegFixtures.Audit

/-!
# LeanSVM.Svm.CheckerNegFixtures

Umbrella negative fixture module imported ONLY by `LeanSVM.Svm.CheckerTest` (never by
`LeanSVM.lean`), wiring `Proofs.audit_complete` against the imported `Audit.AllPromises`
so `CheckerTest` exercises cross-module `IMPORT RULE` and `REACH RULE` checks end-to-end.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerNegFixtures

theorem Proofs.audit_complete : Audit.AllPromises :=
  ⟨Nat.add_zero, ⟨1, rfl⟩⟩

end LeanSVM.Svm.CheckerNegFixtures
