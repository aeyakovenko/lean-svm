import LeanSVM.CPI
import LeanSVM.Svm.CheckerNegFixtures.Proofs

/-!
# LeanSVM.Svm.CheckerNegFixtures.Audit

Negative test fixture (`Audit` module) imported ONLY by `LeanSVM.Svm.CheckerNegFixtures`
and `LeanSVM.Svm.CheckerTest` (never by `LeanSVM.lean`). Deliberately imports `Proofs` and
`LeanSVM.CPI`, leaking both inside `Audit` definitions.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerNegFixtures.Audit

def leakyDef : Nat :=
  let _ : 1 + 1 = 2 := LeanSVM.Svm.CheckerNegFixtures.Proofs.secretProof
  42

def cpiLeak : UInt64 := LeanSVM.CPI.TOKEN_2022_W0

theorem cleanThm : 1 + 1 = 2 :=
  LeanSVM.Svm.CheckerNegFixtures.Proofs.secretProof

def OkProp : Prop := ∀ n : Nat, n + 0 = n
def OkPropNV : Prop := ∃ n : Nat, n + 1 = 2
def AllPromises : Prop := OkProp ∧ OkPropNV

end LeanSVM.Svm.CheckerNegFixtures.Audit
