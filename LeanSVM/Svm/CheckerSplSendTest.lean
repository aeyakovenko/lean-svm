import LeanSVM.Svm.Checker
import LeanSVM.Verify.DslCpiBurnSigned

/-!
# LeanSVM.Svm.CheckerSplSendTest

The declared SPL calls check the token program in `run`. A handler that uses `send`, the call without the
check, must be rejected by the audit.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerSplSendTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedCpiHandler
  LeanSVM.Verify.DslCpiMintBurn

namespace Program

def Impl.transfer : SplTransferCall (Fin 7) UInt64 UInt64 where
  tokProg := 2
  src := 3
  mint := 4
  dst := 5
  auth := .pda 6 1 0 fun _ => 255
  amount := fun _ amount => amount
  decimals := fun _ => 6

def Impl.mint : SplMintToCall (Fin 7) UInt64 UInt64 where
  tokProg := 2
  mint := 3
  dest := 4
  auth := 6
  tag := 1
  seedAcct := 0
  bump := fun _ => 255
  amount := fun _ amount => amount

def Impl.burn : SplBurnCall (Fin 7) UInt64 UInt64 where
  tokProg := 2
  account := 3
  mint := 4
  auth := 6
  amount := fun _ amount => amount

def Impl.burnSigned : SplBurnSignedCall (Fin 7) UInt64 where
  tokProg := 2
  account := 3
  mint := 4
  auth := 6
  tag := 1
  seedAcct := 0
  bump := fun _ => 255
  amount := id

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
def Impl.sendsMint := Impl.handler fun amount _ b cur => Impl.mint.send (cur.slot 2) amount b cur
def Impl.sendsBurn := Impl.handler fun amount _ b cur => Impl.burn.send (cur.slot 2) amount b cur
def Impl.sendsBurnSigned := Impl.handler fun amount _ _ cur => Impl.burnSigned.send (cur.slot 2) amount cur

def Audit.FirstSlots : Prop :=
  Impl.usesRun.first = 0 ∧ Impl.sendsTransfer.first = 0 ∧ Impl.sendsMint.first = 0 ∧
    Impl.sendsBurn.first = 0 ∧ Impl.sendsBurnSigned.first = 0

end Program

open LeanSVM.Svm.Checker in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let errors ← collectAuditErrors `LeanSVM.Svm.CheckerSplSendTest.Program
  let has (message : String) := errors.any fun e => (e.splitOn message).length > 1
  let expected :=
    ["Impl.sendsTransfer reaches forbidden constant LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.send",
     "Impl.sendsMint reaches forbidden constant LeanSVM.Verify.DslCpiMintBurn.SplMintToCall.send",
     "Impl.sendsBurn reaches forbidden constant LeanSVM.Verify.DslCpiMintBurn.SplBurnCall.send",
     "Impl.sendsBurnSigned reaches forbidden constant LeanSVM.Verify.DslCpiMintBurn.SplBurnSignedCall.send"]
  for message in expected do
    unless has message do
      throwError "expected an error with `{message}`, got {errors}"
  if has "Impl.usesRun reaches" then
    throwError "`run` must be allowed, got {errors}"

end LeanSVM.Svm.CheckerSplSendTest
