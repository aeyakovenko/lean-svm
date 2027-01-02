import LeanSVM.Verify.Arguments
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerForm
import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.Hygiene

/-!
What the declared checks of a deposit handler refuse: a missing signer, a wrong owner, short data, a wrong magic, and
the same account twice. With everything right it writes `100 + 42 = 142`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.HandlerRefusalsTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslGenericEntry LeanSVM.Svm.WitnessKit

def DEMO_MAGIC : UInt64 := 0x5641554C54303031

def vaultSpec : AccountSpec (Fin 2) where
  writable := true
  owner    := .program
  minSize  := 16
  magic    := some (0, DEMO_MAGIC)

def authSpec : AccountSpec (Fin 2) where
  signer := true

arguments DepositArgs where
  amount : u64 @ 0

def deposit (_ : UInt64) : Handler 1 (Fin 2) 8 (UInt64 × UInt64) UInt64 where
  targets  := fun _ => 0
  specs    := [(0, vaultSpec), (1, authSpec)]
  distinct := [(0, 1)]
  read     := do
    let bal ← Query.word 0 8
    let amt ← DepositArgs.arg.amount
    return (bal, amt)
  compute  := fun v _slot => Scalar.add v.1 v.2
  fields   := fun _ _ _ newBal => Writes.put 8 newBal Writes.nil
  event    := fun _ _ newBal => ⟨1, newBal, 0, 0, 0⟩

def depositEntry (input : Ptr) : SolanaM Unit := dsl_entry deposit getClockSlot Err.invalidAccountData input

private def pid : Pubkey := ⟨1, 0, 0, 0⟩
private def vault : Pubkey := ⟨2, 0, 0, 0⟩
private def authority : Pubkey := ⟨3, 0, 0, 0⟩

/-- A vault of `size` bytes with this magic and the balance 100. -/
private def bytes (size : Nat) (magic : UInt64) : ByteArray :=
  patchFieldList size [(0, u64ToLeBytes magic), (8, u64ToLeBytes 100)]

/-- The balance after a deposit of 42, or the error code. -/
private def deposited (owner : Pubkey := pid) (data : ByteArray := bytes 16 DEMO_MAGIC)
    (signers : List Pubkey := [authority]) (second : Pubkey := authority) : Except UInt64 UInt64 :=
  let chain := mkChain [(vault, ⟨vault, owner, 1000, data, false⟩),
    (authority, ⟨authority, systemProgId, 500, ByteArray.empty, false⟩)]
  let metas : List TxAccMeta := [⟨vault, true⟩, ⟨second, false⟩]
  match depositEntry ACC_MEM_LO (serializeTx chain metas signers ⟨(u64ToLeBytes 42).toArray⟩ pid) with
  | .ok _ post => .ok (byteArrayReadU64 ((commitTx chain metas signers post).acctOrEmpty vault).data 8)
  | .err e _ => .error e

deriving instance DecidableEq for Except

theorem deposit_commits : deposited = .ok 142 := by decide +kernel

theorem missing_signer_refused : deposited (signers := []) = .error Err.missingRequiredSignature := by decide +kernel

theorem wrong_owner_refused : deposited (owner := authority) = .error Err.illegalOwner := by decide +kernel

theorem short_data_refused : deposited (data := bytes 8 DEMO_MAGIC) = .error Err.invalidAccountData := by
  decide +kernel

theorem wrong_magic_refused : deposited (data := bytes 16 0) = .error Err.invalidAccountData := by decide +kernel

/-- The vault in both places, and it signs. -/
theorem same_account_refused : deposited (signers := [vault]) (second := vault) = .error Err.invalidAccountData := by
  decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerRefusalsTest."

end LeanSVM.Verify.HandlerRefusalsTest
