import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerStepFixtures.Proofs

/-!
# LeanSVM.Svm.CheckerStepTest

A promise may not name the loop of a step handler (`lean-svm#188`).
-/

set_option autoImplicit false

/--
error: REACH RULE [LeanSVM.Svm.CheckerStepFixtures]: LeanSVM.Svm.CheckerStepFixtures.Audit.NamesLoop reaches forbidden
constant LeanSVM.SvmStep
---
error: REACH RULE [LeanSVM.Svm.CheckerStepFixtures]: LeanSVM.Svm.CheckerStepFixtures.Audit.NamesLoop reaches forbidden
constant LeanSVM.SvmState
---
error: REACH RULE [LeanSVM.Svm.CheckerStepFixtures]: LeanSVM.Svm.CheckerStepFixtures.Audit.NamesLoop reaches forbidden
constant LeanSVM.Verify.StepLoop.steps
---
error: REACH RULE [LeanSVM.Svm.CheckerStepFixtures]: LeanSVM.Svm.CheckerStepFixtures.Audit.NamesLoop reaches forbidden
constant LeanSVM.SvmStep.ok
---
error: REACH RULE [LeanSVM.Svm.CheckerStepFixtures]: LeanSVM.Svm.CheckerStepFixtures.Audit.NamesLoop reaches forbidden
constant LeanSVM.SolanaM
---
error: WITNESS RULE [LeanSVM.Svm.CheckerStepFixtures]: promise
`LeanSVM.Svm.CheckerStepFixtures.Audit.NamesLoop` in LeanSVM.Svm.CheckerStepFixtures.Audit.AllPromises lacks distinct
`LeanSVM.Svm.CheckerStepFixtures.Audit.NamesLoopNV` or `LeanSVM.Svm.CheckerStepFixtures.Audit.NamesLoopWitness`
-/
#guard_msgs (whitespace := lax, error, drop info) in
#audit_check LeanSVM.Svm.CheckerStepFixtures [LeanSVM.Svm.CheckerStepFixtures.Program]
