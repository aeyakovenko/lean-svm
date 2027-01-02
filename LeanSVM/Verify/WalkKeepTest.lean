import LeanSVM.Verify.Arguments
import LeanSVM.Verify.HandlerClosesTest

/-!
Named accounts read after the walk over the remaining accounts, in a program with a stack buffer: the loop head has
to keep their pointers (lean-svm#173). With two or three accounts the compiler writes each step from one account to the
next in place, where the check has to follow it (lean-svm#285, lean-svm#303). `scripts/check-certify-kernel.sh` certifies
`keptEntry`, `twoEntry` and `threeEntry`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.WalkKeepTest

open LeanSVM LeanSVM.Input LeanSVM.Verify ConstructiveChainAuto TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.CallRecord
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslGenericEntry

arguments AmountArgs where
  amount : u64

/-- Writes the slot into the second named account, read after the walk. The clock is read into a buffer. -/
@[inline] def kept (now : UInt64) : Handler 1 (Fin 7) 9 UInt64 Unit where
  targets := fun _ => 6
  specs := [(5, { signer := true, writable := true }), (6, { writable := true, owner := .program, minSize := 8 })]
  distinct := []
  errAlias := Err.invalidAccountData
  read := AmountArgs.arg.amount
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.put 0 now Writes.nil
  event := fun a slot _ => ⟨7, a, slot, 0, 0⟩
  after := fun _ _ _ _ => Pure.pure ()

def keptEntry (input : Ptr) : SolanaM Unit := do
  dsl_entry kept getClockSlot 1 input

/-- Writes the slot into the last of `n + 1` accounts. -/
@[inline] def last (n : Nat) (now : UInt64) : Handler 1 (Fin (n + 1)) 1 Unit Unit where
  targets := fun _ => Fin.last n
  specs := [(Fin.last n, { writable := true, owner := .program, minSize := 8 })]
  errAlias := Err.invalidAccountData
  read := Pure.pure ()
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.put 0 now Writes.nil
  event := fun _ slot _ => ⟨1, slot, 0, 0, 0⟩

def twoEntry (input : Ptr) : SolanaM Unit := dsl_entry (last 1) getClockSlot 1 input

def threeEntry (input : Ptr) : SolanaM Unit := dsl_entry (last 2) getClockSlot 1 input

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.WalkKeepTest"

end LeanSVM.Verify.WalkKeepTest
