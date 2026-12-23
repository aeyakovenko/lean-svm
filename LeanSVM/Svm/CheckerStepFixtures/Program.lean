import LeanSVM.Verify.StepHandler
import LeanSVM.Verify.StepLoop

/-!
# LeanSVM.Svm.CheckerStepFixtures.Program

A loop of one step, for the checker test.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerStepFixtures.Program

open LeanSVM LeanSVM.Verify

def loop : StepHandler.Loop 1 Unit :=
  { table := 0
    count := fun _ => 1
    step := fun _ _ _ table => .ok table
    body := fun _ _ ix _ => storeU8 ix 0 1 }

def steps : SolanaM Unit := StepLoop.steps (loop.body () 0 0) 0 1

end LeanSVM.Svm.CheckerStepFixtures.Program
