import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslAccountsMacroTest
import LeanSVM.Verify.DslPostStageTest
import LeanSVM.Verify.DslLedgerTest

/-!
`dsl_safe` and `dsl_bounded` on handlers of the other test files: a close, two writes with events, and two
writes followed by a call. `TransactionBallotTest` uses them for one and two plain writes.
-/
namespace LeanSVM.Verify.DslAutoTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open VerifiedHandler DslAccountsMacroTest DslPostStageTest DslLedgerTest

example : closeEscrowNamed.toClose.Safe := by dsl_safe closeEscrowNamed
example : closeEscrowNamed.toClose.Bounded := by dsl_bounded closeEscrowNamed
example : midNEv2Stage.toUpdateNEv.Safe := by dsl_safe midNEv2Stage
example : midNEv2Stage.toUpdateNEv.Bounded := by dsl_bounded midNEv2Stage
example : poolDeposit.toCpiUpdate2.Safe := by dsl_safe poolDeposit
example : poolDeposit.toCpiUpdate2.Bounded := by dsl_bounded poolDeposit

/-- A write to an account that the handler does not declare writable. -/
def readOnly : VerifiedHandler (Fin 1) 1 Unit Unit where
  target   := 0
  specs    := [(0, { owner := .program, minSize := 8 })]
  distinct := []
  read     := Pure.pure ()
  compute  := fun _ _ => Pure.pure ()
  fields   := fun _ _ _ => Writes.put 0 1 Writes.nil
  event    := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩

example : True := by
  fail_if_success
    have : readOnly.toUpdate.Safe := by dsl_safe readOnly
  trivial

end LeanSVM.Verify.DslAutoTest
