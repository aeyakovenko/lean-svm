import LeanSVM.Svm.CheckerWalkFixtures.Program

/-!
# LeanSVM.Svm.CheckerWalkBadFixtures.Audit

Three promises that `#audit_check` must refuse: they name the model of a walk, one of its loops, and its static
conditions. A promise about a walk speaks about the chain before and after.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerWalkBadFixtures.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.PassedWalk LeanSVM.Svm.CheckerWalkFixtures.Impl

def NamesEval : Prop := ∀ x slot, (walk.eval x slot).isOk = true → walk.max = 4
def NamesLoop : Prop := ∀ cur first run count i s t,
  lookLoop walk cur first run count i s = .ok () t → walk.max = 4
def NamesWellFormed : Prop := walk.WellFormed → walk.max = 4

def AllPromises : Prop := NamesEval ∧ NamesLoop ∧ NamesWellFormed

end LeanSVM.Svm.CheckerWalkBadFixtures.Audit
