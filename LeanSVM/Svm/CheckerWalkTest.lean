import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerWalkFixtures.Proofs
import LeanSVM.Svm.CheckerWalkBadFixtures.Proofs

/-!
# LeanSVM.Svm.CheckerWalkTest

A program over a list of accounts, with promises about the list, passes `#audit_check` (`lean-svm#188`). A promise may
not name the model of the walk, its loops or its static conditions.
-/

set_option autoImplicit false

#audit_check LeanSVM.Svm.CheckerWalkFixtures [LeanSVM.Svm.CheckerWalkFixtures.Program]

/--
error: REACH RULE [LeanSVM.Svm.CheckerWalkBadFixtures]: LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesWellFormed
reaches forbidden constant LeanSVM.Svm.CheckerWalkFixtures.Impl.walk
---
error: REACH RULE [LeanSVM.Svm.CheckerWalkBadFixtures]: LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesWellFormed
reaches forbidden constant LeanSVM.Verify.PassedWalk.Walk.WellFormed
---
error: REACH RULE [LeanSVM.Svm.CheckerWalkBadFixtures]: LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesEval reaches
forbidden constant LeanSVM.Verify.PassedWalk.Walk.eval
---
error: REACH RULE [LeanSVM.Svm.CheckerWalkBadFixtures]: LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesEval reaches
forbidden constant LeanSVM.Svm.CheckerWalkFixtures.Impl.walk
---
error: REACH RULE [LeanSVM.Svm.CheckerWalkBadFixtures]: LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesLoop reaches
forbidden constant LeanSVM.SvmStep
---
error: REACH RULE [LeanSVM.Svm.CheckerWalkBadFixtures]: LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesLoop reaches
forbidden constant LeanSVM.Verify.PassedWalk.lookLoop
---
error: REACH RULE [LeanSVM.Svm.CheckerWalkBadFixtures]: LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesLoop reaches
forbidden constant LeanSVM.Svm.CheckerWalkFixtures.Impl.walk
---
error: REACH RULE [LeanSVM.Svm.CheckerWalkBadFixtures]: LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesLoop reaches
forbidden constant LeanSVM.SvmState
---
error: REACH RULE [LeanSVM.Svm.CheckerWalkBadFixtures]: LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesLoop reaches
forbidden constant LeanSVM.SvmStep.ok
---
error: WITNESS RULE [LeanSVM.Svm.CheckerWalkBadFixtures]: promise
`LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesEval` in LeanSVM.Svm.CheckerWalkBadFixtures.Audit.AllPromises lacks
distinct `LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesEvalNV` or
`LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesEvalWitness`
---
error: WITNESS RULE [LeanSVM.Svm.CheckerWalkBadFixtures]: promise
`LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesLoop` in LeanSVM.Svm.CheckerWalkBadFixtures.Audit.AllPromises lacks
distinct `LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesLoopNV` or
`LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesLoopWitness`
---
error: WITNESS RULE [LeanSVM.Svm.CheckerWalkBadFixtures]: promise
`LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesWellFormed` in LeanSVM.Svm.CheckerWalkBadFixtures.Audit.AllPromises
lacks distinct `LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesWellFormedNV` or
`LeanSVM.Svm.CheckerWalkBadFixtures.Audit.NamesWellFormedWitness`
-/
#guard_msgs (whitespace := lax, error, drop info) in
#audit_check LeanSVM.Svm.CheckerWalkBadFixtures [LeanSVM.Svm.CheckerWalkFixtures.Program]
