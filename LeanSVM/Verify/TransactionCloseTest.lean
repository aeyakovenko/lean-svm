import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerClosesForm
import LeanSVM.Verify.Transaction
import LeanSVM.Verify.Hygiene

/-!
# What a close leaves right after the instruction (`lean-svm#196`)

One concrete close, run in the kernel: the lamports go to the second account, and the closed address holds nothing,
before the transaction ends (`lean-svm#199`). At the end of the transaction the account is gone. An account of another
program, one account given twice, and a payee who did not sign are refused.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.TransactionCloseTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslGenericEntry

def programId : Pubkey := ⟨1, 0, 0, 0⟩
def recordKey : Pubkey := ⟨2, 0, 0, 0⟩
def payeeKey : Pubkey := ⟨3, 0, 0, 0⟩

@[inline] def finish (_ : UInt64) : Handler 1 (Fin 2) 1 Unit Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 16 }), (1, { writable := true, signer := true })]
  errAlias := Err.invalidAccountData
  read := Pure.pure ()
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.nil
  event := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩

/-- `finish`, after which the record is closed and its lamports go to the payee. -/
def closeEntry (input : Ptr) : SolanaM Unit := dsl_entry (fun now => (finish now).closes 0 1) getClockSlot 1 input

private def account (key owner : Pubkey) (lamports : UInt64) (data : List UInt8) : ChainAcct :=
  { key, owner, lamports, data := ByteArray.mk data.toArray, executable := false }

private def record : ChainAcct := account recordKey programId 5 (List.replicate 16 7)
private def payee : ChainAcct := account payeeKey Pubkey.zero 1 []

private def start : Chain :=
  { accts := fun k => if k = recordKey then some record else if k = payeeKey then some payee else none
    keysConsistent := fun k a h => by
      split at h
      · cases h
        simp [record, account, *]
      · split at h
        · cases h
          simp [payee, account, *]
        · cases h }

private def metas : List TxAccMeta :=
  [{ key := recordKey, isWritable := true }, { key := payeeKey, isWritable := true }]

/-- Owner, lamports and data of the closed account and the payee's lamports, right after the instruction, and
    whether the account is still there after the transaction. -/
private def outcome (metas : List TxAccMeta) (signers : List Pubkey) (program : Pubkey) :
    Option (Pubkey × UInt64 × List UInt8 × UInt64 × Bool) :=
  match closeEntry ACC_MEM_LO (serializeTx start metas signers ⟨#[0]⟩ program) with
  | .ok _ post =>
    let after := commitIx start metas signers post
    (after.accts recordKey).bind fun a => (after.accts payeeKey).map fun p =>
      (a.owner, a.lamports, a.data.data.toList, p.lamports, ((reapZeroLamportAccounts after).accts recordKey).isSome)
  | .err _ _ => none

theorem closed_holds_nothing : outcome metas [payeeKey] programId = some (Pubkey.zero, 0, [], 6, false) := by
  decide +kernel

theorem unsigned_refused : outcome metas [] programId = none := by
  decide +kernel

theorem foreign_refused : outcome metas [payeeKey] ⟨9, 0, 0, 0⟩ = none := by
  decide +kernel

theorem twice_refused :
    outcome [⟨recordKey, true⟩, ⟨recordKey, true⟩] [recordKey] programId = none := by
  decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionCloseTest."

end LeanSVM.Verify.TransactionCloseTest
