import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionStepFacts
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

/-- An account the program may write. -/
def cell : AccountSpec (Fin 3) := { writable := true, owner := .program, minSize := 48 }

/-- One write with an event: the reads hold an address comparison and checked arithmetic. -/
def one : DslEvent.VerifiedHandlerEv (Fin 3) 1 (Bool × UInt64 × UInt64) UInt64 where
  target   := 0
  specs    := [(0, cell), (1, cell), (2, {})]
  distinct := [(0, 1)]
  read     := do
    let same ← Query.same (.field 0 0) (.account 2)
    let a ← Query.word 0 8
    let b ← Query.word 1 0
    return (same, a, b)
  compute  := fun r _ => do
    Scalar.require r.1 1
    DslArith.requireLt r.2.1 100 2
    DslArith.checkedAdd r.2.1 r.2.2
  fields   := fun _ _ sum => Writes.put 8 sum Writes.nil
  event    := fun _ _ _ => DslEvent.DeclEvent.silent

/-- Two writes without an event. -/
def two : DslMultiWrite.VerifiedHandlerN 2 (Fin 3) 1 UInt64 UInt64 where
  targets  := fun i => if i.val == 0 then 0 else 1
  specs    := [(0, cell), (1, cell)]
  distinct := [(0, 1)]
  read     := Query.word 0 0
  compute  := fun a _ => Pure.pure a
  fields   := fun _ _ _ a => Writes.put 8 a Writes.nil
  event    := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩

example : one.toUpdateEv.Safe := by dsl_safe one
example : one.toUpdateEv.Bounded := by dsl_bounded one
example : two.toUpdateN.Safe := by dsl_safe two
example : two.toUpdateN.Bounded := by dsl_bounded two

/-- The step facts of `k` writes, without and with events: accounts of other programs are as before. -/
example (pid : Pubkey) : KeepsForeign (two.entry getClockSlot Err.invalidAccountData) pid := by
  intro c ms sg ix c' bounds ran k a get other
  obtain ⟨_, _, _, _, _, _, _, _, wrote⟩ := two.did (by dsl_safe two) (by dsl_bounded two) bounds ran
  exact ⟨_, Nat.le_refl _, wrote.foreign get other⟩

example (pid : Pubkey) : KeepsForeign (midNEv2Stage.entry getClockSlot Err.invalidAccountData) pid := by
  intro c ms sg ix c' bounds ran k a get other
  obtain ⟨_, _, _, _, _, _, _, _, wrote⟩ :=
    midNEv2Stage.did (by dsl_safe midNEv2Stage) (by dsl_bounded midNEv2Stage) bounds ran
  exact ⟨_, Nat.le_refl _, wrote.foreign get other⟩

/-- `dsl_unpack` states the conditions on the accounts, with the comparison and the arithmetic opened. -/
example (x : Query.Inputs (Fin 3)) (slot : UInt64) (r : Bool × UInt64 × UInt64) (sum : UInt64)
    (read : one.read.eval x = .ok r) (compute : (one.compute r slot).eval = .ok sum) :
    sum = r.2.1 + r.2.2 ∧ r.2.1 = byteArrayReadU64 (x.acct 0).data 8 := by
  dsl_unpack one at read compute
  obtain ⟨_, _, _, added, _⟩ := compute
  subst read
  exact ⟨added, rfl⟩

/-- A handler with an argument: the tactics take it after the name. -/
def stamp (now : UInt64) : DslEvent.VerifiedHandlerEv (Fin 3) 1 (Bool × UInt64 × UInt64) UInt64 :=
  { one with compute := fun _ _ => Pure.pure now }

example (now : UInt64) : (stamp now).toUpdateEv.Safe := by dsl_safe stamp now
example (now : UInt64) : (stamp now).toUpdateEv.Bounded := by dsl_bounded stamp now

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
