import LeanSVM.Svm.Checker
import LeanSVM.Verify.VerifiedCpiHandler

/-!
# LeanSVM.Svm.CheckerSplSendTest

The declared SPL transfer checks the token program in `run`. A handler that uses `send`, the call without the
check, must be rejected by the audit.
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

def Audit.FirstSlots : Prop :=
  Impl.usesRun.first = 0 ∧ Impl.sendsTransfer.first = 0

end Program

open LeanSVM.Svm.Checker in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let errors ← collectAuditErrors `LeanSVM.Svm.CheckerSplSendTest.Program
  let has (message : String) := errors.any fun e => (e.splitOn message).length > 1
  let expected :=
    ["Impl.sendsTransfer reaches forbidden constant LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.send"]
  for message in expected do
    unless has message do
      throwError "expected an error with `{message}`, got {errors}"
  if has "Impl.usesRun reaches" then
    throwError "`Impl.usesRun` must be allowed, got {errors}"

end LeanSVM.Svm.CheckerSplSendTest
