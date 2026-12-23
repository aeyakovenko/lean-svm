import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerClosesForm
import LeanSVM.Verify.Transaction

/-!
# LeanSVM.Svm.CheckerHandlerFixtures.Program

A small program on `Handler` for `CheckerHandlerTest`: an owner who signs writes the slot into a record.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerHandlerFixtures.Program

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslGenericEntry

def programId : Pubkey := ⟨1, 0, 0, 0⟩

/-- Accounts: the record and the owner. -/
@[inline] def stamp (now : UInt64) : Handler 1 (Fin 2) 1 Unit Unit where
  targets := fun _ => 0
  specs := [(1, { signer := true }), (0, { writable := true, owner := .program, minSize := 8 })]
  errAlias := Err.invalidAccountData
  read := Pure.pure ()
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.put 0 now Writes.nil
  event := fun _ slot _ => ⟨1, slot, 0, 0, 0⟩

def stampEntry (input : Ptr) : SolanaM Unit := dsl_entry stamp getClockSlot Err.invalidAccountData input

/-- `stamp`, after which the record is closed and its lamports go to the owner. -/
def closeEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun now => (stamp now).closes 0 1) getClockSlot Err.invalidAccountData input

def deployment : Deployment := Deployment.anyone programId stampEntry (fun _ => False) (fun _ => False)

end LeanSVM.Svm.CheckerHandlerFixtures.Program
