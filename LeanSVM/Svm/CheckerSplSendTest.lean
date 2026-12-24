import LeanSVM.Svm.Checker
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.DslTrailAndMatcher

/-!
# LeanSVM.Svm.CheckerSplSendTest

The declared SPL transfer checks the token program in `run`. A handler that uses `send`, the call without the
check, must be rejected by the audit. The same holds for `invokeMatcher` and `sendMatcher`.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerSplSendTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedCpiHandler

namespace Program

def Impl.transfer : SplTransferCall (Fin 7) UInt64 UInt64 where
  tokProg := 2
  src := 3
  mint := 4
  dst := 5
  auth := .pda 6 1 0 fun _ => 255
  amount := fun _ amount => amount
  decimals := fun _ => 6

/-- A handler that only makes the call `after`. -/
@[reducible] def Impl.handler (after : UInt64 → UInt64 → UInt64 → Query.Cursor (Fin 7) → SolanaM Unit) :
    VerifiedCpiHandler2 (Fin 7) 8 UInt64 UInt64 where
  first := 0
  second := 1
  specs := []
  distinct := [(0, 1)]
  read := Query.arg 0
  compute := fun amount _ => Scalar.pure amount
  fields₁ := fun _ _ _ => .nil
  fields₂ := fun _ _ _ => .nil
  after := after

def Impl.usesRun := Impl.handler fun amount _ b cur => Impl.transfer.run amount b cur
def Impl.sendsTransfer := Impl.handler fun amount _ b cur => Impl.transfer.send amount b cur

def Impl.invokesMatcher := Impl.handler fun _ _ _ cur =>
  DslTrailAndMatcher.invokeMatcher 112 (cur.slot 2) (cur.slot 3) [] cur.ix cur.pid
def Impl.invokesMatcher1 := Impl.handler fun _ _ _ cur =>
  DslTrailAndMatcher.invokeMatcher1 (cur.slot 2) (cur.slot 3) cur.ix cur.pid
def Impl.sendsMatcher := Impl.handler fun _ _ _ cur =>
  DslTrailAndMatcher.sendMatcher 112 (cur.slot 2) (cur.slot 3) [] cur.ix
def Impl.sendsMatcher1 := Impl.handler fun _ _ _ cur =>
  DslTrailAndMatcher.sendMatcher1 (cur.slot 2) (cur.slot 3) cur.ix

def Audit.FirstSlots : Prop :=
  Impl.invokesMatcher.first = 0 ∧ Impl.sendsMatcher.first = 0 ∧ Impl.sendsMatcher1.first = 0 ∧
    Impl.invokesMatcher1.first = 0 ∧
  Impl.usesRun.first = 0 ∧ Impl.sendsTransfer.first = 0

end Program

open LeanSVM.Svm.Checker in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let errors ← collectAuditErrors `LeanSVM.Svm.CheckerSplSendTest.Program
  let has (message : String) := errors.any fun e => (e.splitOn message).length > 1
  let expected :=
    ["Impl.sendsTransfer reaches forbidden constant LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.send",
     "Impl.sendsMatcher reaches forbidden constant LeanSVM.Verify.DslTrailAndMatcher.sendMatcher",
     "Impl.sendsMatcher1 reaches forbidden constant LeanSVM.Verify.DslTrailAndMatcher.sendMatcher1"]
  for message in expected do
    unless has message do
      throwError "expected an error with `{message}`, got {errors}"
  for allowed in ["Impl.usesRun", "Impl.invokesMatcher", "Impl.invokesMatcher1"] do
    if has s!"{allowed} reaches" then
      throwError "`{allowed}` must be allowed, got {errors}"

end LeanSVM.Svm.CheckerSplSendTest
