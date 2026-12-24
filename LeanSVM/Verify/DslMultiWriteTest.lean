import LeanSVM.Verify.DslGenericEntryTest
import LeanSVM.Svm.WitnessKit

/-!
One handler that writes four accounts, on concrete accounts (`settle4` of `DslGenericEntryTest`): with everything right
all four change in one transaction and the cash is conserved, and a missing signature or one account in two places is
refused.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslMultiWriteTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit
open LeanSVM.Verify.DslGenericEntryTest

private def pid : Pubkey := ⟨1, 0, 0, 0⟩
private def payer : Pubkey := ⟨2, 0, 0, 0⟩
private def payee : Pubkey := ⟨3, 0, 0, 0⟩
private def market : Pubkey := ⟨4, 0, 0, 0⟩
private def dex : Pubkey := ⟨5, 0, 0, 0⟩
private def keeper : Pubkey := ⟨6, 0, 0, 0⟩

private def account (key : Pubkey) (magic value : UInt64) : Pubkey × ChainAcct :=
  (key, ⟨key, pid, 1000, patchFieldList 24 [(0, u64ToLeBytes magic), (8, u64ToLeBytes value)], false⟩)

private def chain : Chain :=
  mkChain [account payer VAULT_MAGIC 200, account payee VAULT_MAGIC 100, account market POOL_MAGIC 500,
    account dex (VAULT_MAGIC + 2) 10, (keeper, ⟨keeper, systemProgId, 500, ByteArray.empty, false⟩)] 77

/-- The words at 8 and 16 of the four accounts after a settlement of 50 with a fee of 5, or the error code. -/
private def settled (signers : List Pubkey := [keeper]) (second : Pubkey := payee) :
    Except UInt64 (List (UInt64 × UInt64)) :=
  let metas : List TxAccMeta := [⟨payer, true⟩, ⟨second, true⟩, ⟨market, true⟩, ⟨dex, true⟩, ⟨keeper, false⟩]
  let data := ByteArray.mk (u64ToLeBytes 50 ++ u64ToLeBytes 5).toArray
  match settle4Entry ACC_MEM_LO (serializeTx chain metas signers data pid) with
  | .ok _ post => .ok ([payer, payee, market, dex].map fun key =>
      let bytes := ((commitTx chain metas signers post).acctOrEmpty key).data
      (byteArrayReadU64 bytes 8, byteArrayReadU64 bytes 16))
  | .err e _ => .error e

deriving instance DecidableEq for Except

/-- 200 + 100 + 10 = 145 + 150 + 15. -/
theorem settle_commits : settled = .ok [(145, 77), (150, 77), (550, 77), (15, 77)] := by decide +kernel

theorem missing_signer_refused : settled (signers := []) = .error Err.missingRequiredSignature := by decide +kernel

theorem same_account_refused : settled (second := payer) = .error Err.invalidAccountData := by decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslMultiWrite."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslMultiWriteTest."

end LeanSVM.Verify.DslMultiWriteTest
