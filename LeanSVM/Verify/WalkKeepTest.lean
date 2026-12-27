import LeanSVM.Verify.HandlerClosesTest

/-!
Named accounts read after the walk over the remaining accounts, in a program with a stack buffer: the loop head has
to keep their pointers (lean-svm#173). `scripts/check-certify-kernel.sh` certifies `keptEntry`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.WalkKeepTest

open LeanSVM LeanSVM.Input LeanSVM.Verify ConstructiveChainAuto TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.CallRecord
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslGenericEntry

/-- Writes the slot into the second named account, read after the walk. The clock is read into a buffer. -/
@[inline] def kept (now : UInt64) : Handler 1 (Fin 7) 9 UInt64 Unit where
  targets := fun _ => 6
  specs := [(5, { signer := true, writable := true }), (6, { writable := true, owner := .program, minSize := 8 })]
  distinct := []
  errAlias := Err.invalidAccountData
  read := Query.arg 1
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.put 0 now Writes.nil
  event := fun a slot _ => ⟨7, a, slot, 0, 0⟩
  after := fun _ _ _ _ => Pure.pure ()

def keptEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry kept getClockSlot 1 input

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.WalkKeepTest"

end LeanSVM.Verify.WalkKeepTest
