/-!
# LeanSVM.Svm.CheckerNegFixtures.Proofs

Negative test fixture (`Proofs` module) imported ONLY by `LeanSVM.Svm.CheckerNegFixtures.Audit`
and `LeanSVM.Svm.CheckerTest` (never by `LeanSVM.lean`).
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerNegFixtures.Proofs

theorem secretProof : 1 + 1 = 2 := rfl

end LeanSVM.Svm.CheckerNegFixtures.Proofs
