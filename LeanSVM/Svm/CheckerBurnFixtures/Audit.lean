import LeanSVM.Svm.CheckerBurnFixtures.Impl

/-!
# LeanSVM.Svm.CheckerBurnFixtures.Audit

Promise half of the fixture: it names the handler and the burn contract of its descriptor.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerBurnFixtures.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Svm.CheckerBurnFixtures.Impl

/-- The handler burns through `burnCall`, and that burn is enabled only within the balance. -/
def BurnsWithinBalance : Prop :=
  burnHandler.effect = burnCall.toCpiEffectWhenNonZero amountQ ∧
  ∀ (pda : Pubkey → Pubkey → Prop) (db : AccountDb) (x : Query.Inputs (Fin 6)) (amount : UInt64),
    (burnCall.contract db x amount).Enabled pda (burnCall.childScope x) db →
      amount ≤ (db (x.key 3)).splAmount

/-- Some nonzero burn is enabled. -/
def BurnsWithinBalanceNV : Prop :=
  ∃ (db : AccountDb) (x : Query.Inputs (Fin 6)) (amount : UInt64), amount = 7 ∧
    (burnCall.contract db x amount).Enabled (fun _ _ => False) (burnCall.childScope x) db

def AllPromises : Prop := BurnsWithinBalance ∧ BurnsWithinBalanceNV

end LeanSVM.Svm.CheckerBurnFixtures.Audit
