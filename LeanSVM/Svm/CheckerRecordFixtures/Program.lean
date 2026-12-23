import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.Transaction
import LeanSVM.Verify.TypedRecordForm

/-!
# LeanSVM.Svm.CheckerRecordFixtures.Program

A small program with a record for `CheckerRecordTest`: an owner who signs writes the slot into an empty record.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerRecordFixtures.Program

open LeanSVM

def programId : LeanSVM.Verify.Pubkey := ⟨1, 0, 0, 0⟩

svm_struct Stamp marker "STMP" where
  | slot : u64

/-- Accounts: the record and the owner. -/
@[inline] def stamp (now : UInt64) : LeanSVM.Verify.Handler 1 (Fin 2) 1 Unit Unit where
  targets := fun _ => 0
  specs := [(1, { signer := true }), (0, Stamp.account { writable := true })]
  errAlias := Err.invalidAccountData
  read := do LeanSVM.Verify.Query.check ((← Stamp.q.slot 0) == 0) Err.invalidAccountData
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Stamp.set [.slot now]
  event := fun _ slot _ => ⟨1, slot, 0, 0, 0⟩

def stampEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry stamp LeanSVM.getClockSlot Err.invalidAccountData input

def deployment : LeanSVM.Verify.Deployment :=
  LeanSVM.Verify.Deployment.anyone programId stampEntry (fun _ => False) (fun _ => False)

end LeanSVM.Svm.CheckerRecordFixtures.Program
