import LeanSVM.Svm.CheckerLamportsFixtures.Impl

/-!
# LeanSVM.Svm.CheckerLamportsFixtures.Audit

Promise half of the fixture.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerLamportsFixtures.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Svm.CheckerLamportsFixtures.Impl

/-- The handler succeeds only when both program-owned accounts hold lamports. -/
def NeedsLamports : Prop :=
  ∀ (x : Query.Inputs (Fin 2)) (slot : UInt64) (writes : Fin 1 → HandlerContract.Contract.Words),
    countHandler.toUpdateN.eval x slot = .ok writes →
      (x.acct 0).lamports ≠ 0 ∧ (x.acct 1).lamports ≠ 0

/-- One lamport in each account is enough. -/
def NeedsLamportsNV : Prop :=
  ∃ (x : Query.Inputs (Fin 2)) (writes : Fin 1 → HandlerContract.Contract.Words),
    countHandler.toUpdateN.eval x 0 = .ok writes ∧ (x.acct 0).lamports = 1 ∧ (x.acct 1).lamports = 1

def AllPromises : Prop := NeedsLamports ∧ NeedsLamportsNV

end LeanSVM.Svm.CheckerLamportsFixtures.Audit
