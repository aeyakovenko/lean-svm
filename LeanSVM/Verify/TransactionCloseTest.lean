import LeanSVM.Verify.TransactionDsl
import LeanSVM.Verify.Hygiene

/-!
# What a close leaves right after the instruction (`lean-svm#196`)

One concrete close: the handler writes 0 into the first word and pays the lamports to the second account. The
closed account is still there, owned by the program, and its second word is untouched. Only the end of the
transaction removes it.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.TransactionCloseTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler

def programId : Pubkey := ⟨1, 0, 0, 0⟩
def recordKey : Pubkey := ⟨2, 0, 0, 0⟩
def payeeKey : Pubkey := ⟨3, 0, 0, 0⟩

def close : VerifiedCloseHandler (Fin 2) 0 Unit Unit where
  target  := 0
  dest    := 1
  specs   := [(0, { writable := true, owner := .program, minSize := 16 }), (1, { writable := true })]
  read    := Pure.pure ()
  compute := fun _ _ => Pure.pure ()
  fields  := fun _ _ _ => Writes.put 0 0 Writes.nil
  event   := fun _ _ _ _ => ⟨0, 0, 0, 0, 0⟩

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

private def before : SvmState := serializeTx start metas [] ByteArray.empty programId

/-- Owner, lamports and data of the closed account and the payee's lamports, right after the instruction, and
    whether the account is still there after the transaction. -/
private def outcome : Option (Pubkey × UInt64 × List UInt8 × UInt64 × Bool) :=
  match close.entryNoClock Err.invalidAccountData ACC_MEM_LO before with
  | .ok _ post =>
    let after := commitIx start metas [] post
    (after.accts recordKey).bind fun a => (after.accts payeeKey).map fun p =>
      (a.owner, a.lamports, a.data.data.toList, p.lamports, ((reapZeroLamportAccounts after).accts recordKey).isSome)
  | .err _ _ => none

theorem closed_is_still_there :
    outcome = some (programId, 0, List.replicate 8 0 ++ List.replicate 8 7, 6, false) := by
  decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionCloseTest."

end LeanSVM.Verify.TransactionCloseTest
