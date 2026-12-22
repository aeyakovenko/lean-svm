import LeanSVM.Verify.DslPdaSignerTest
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaSignerRunTest

Transactions for the programs of `DslPdaSignerTest` (`lean-svm#137`), run by the kernel. They show that the theorems
there are about runs that exist: each success hypothesis is true for a transaction here.
1. `payEntry_example`: `payEntry` succeeds, and the callee accepts only a signed payment.
2. `payEntry_wrong_authority`: with another address in account 2, the check rejects and no CPI is sent. The address is
   a valid program address of the same seeds, but not the canonical one.
3. `payFromPoolEntry_example`, `payFromPool_clock_example`: the pool pays and its total goes down.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaSignerTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.CpiInvokeAuto

private def program : Pubkey := ⟨0x4142434445464748, 0x5152535455565758, 0x6162636465666768, 0x7172737475767778⟩
private def source : Pubkey := ⟨0x0102030405060708, 0x1112131415161718, 0x2122232425262728, 0x3132333435363738⟩
private def receiptKey : Pubkey := ⟨7, 7, 7, 7⟩
private def payProgramKey : Pubkey := ⟨9, 9, 9, 9⟩

private def vaultSeeds : List UInt8 := u32ToLeBytes 0x54554156 ++ pubkeyToBytes source
private def poolSeeds : List UInt8 :=
  u32ToLeBytes 0x4c4f4f50 ++ pubkeyToBytes source ++ u64ToLeBytes 700 ++ u64ToLeBytes 900

/-- The vault or pool: total 100 at `+8`, the pool seeds 700 and 900 at `+16` and `+24`, the pay program at `+32`. -/
private def sourceData : ByteArray :=
  ByteArray.mk (u64ToLeBytes 0 ++ u64ToLeBytes 100 ++ u64ToLeBytes 700 ++ u64ToLeBytes 900 ++
    pubkeyToBytes payProgramKey).toArray

private def accounts (k : Pubkey) : Option ChainAcct :=
  if k = source then some ⟨source, program, 1, sourceData, false⟩
  else if k = receiptKey then some ⟨receiptKey, program, 1, ByteArray.mk (List.replicate 16 0).toArray, false⟩
  else none

private theorem accounts_key (k : Pubkey) (a : ChainAcct) (h : accounts k = some a) : a.key = k := by
  unfold accounts at h
  split at h
  · rename_i hEq
    cases h
    exact hEq.symm
  · split at h
    · rename_i hEq
      cases h
      exact hEq.symm
    · cases h

private def bank : Chain := { accts := accounts, slot := 33, keysConsistent := accounts_key }

/-- The accounts of a transaction with `authority` as account 2. Nobody signs it. -/
private def accountsWith (authority : Pubkey) : List TxAccMeta :=
  [⟨source, true⟩, ⟨receiptKey, true⟩, ⟨authority, false⟩, ⟨payProgramKey, false⟩]

/-- Pay 5. -/
private def payFive : ByteArray := ByteArray.mk (u64ToLeBytes 5).toArray

private theorem bank_size (k : Pubkey) : (bank.acctOrEmpty k).data.size ≤ 64 := by
  have hSome : ∀ a, accounts k = some a → a.data.size ≤ 64 := fun a h => by
    unfold accounts at h
    split at h
    · cases h
      decide
    · split at h
      · cases h
        decide
      · cases h
  unfold Chain.acctOrEmpty
  split
  · rename_i a h
    exact hSome a h
  · exact Nat.zero_le _

private def tx (authority : Pubkey) (h : ((accountsWith authority).map TxAccMeta.key).Nodup) :
    TxSlotBundle bank (accountsWith authority) [] payFive program (accountsWith authority).length :=
  TxBuilderAuto.mkBundle (c := bank) (metas := accountsWith authority) (signers := []) (ix := payFive)
    (pid := program) h (by simp [accountsWith, MAX_TX_ACCOUNTS]) (by decide)
    (fun m _ => Nat.le_trans (bank_size m.key) (by decide))

/-- The pay program, as far as these runs need it: it accepts one instruction, a payment signed by an account. The
    runtime lets the signer flag through only if the caller signed with valid seeds. -/
private def payProgram : VerifyCpiHandler := fun mem inv =>
  if mem inv.dataPtr == 3 && (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).any (·.isSigner) then (0, mem)
  else (1, mem)

private theorem four (authority : Pubkey) : 4 ≤ (accountsWith authority).length := Nat.le_refl 4

private abbrev index (authority : Pubkey) : Fin 4 → Fin (accountsWith authority).length :=
  prefixIndex 4 (four authority)

private theorem nonDup (authority : Pubkey) (h) (i : Fin 4) : (tx authority h).nonDup (index authority i) = true := by
  simp [tx, TxBuilderAuto.mkBundle, AgaveConstructiveStep.ofBounds]

/-- The total at `+8` in the data of account 0. -/
def total (s : SvmState) : UInt64 := s.readU64 (AccountView.dataPtr (ACC_MEM_LO + 8) + 8)

private def paid (r : SvmStep Unit) (left : UInt64) : Bool :=
  match r with
  | .ok _ t => total t == left
  | .err _ _ => false

private theorem paid_ok {r : SvmStep Unit} {left : UInt64} (h : paid r left = true) :
    ∃ t, r = .ok () t ∧ total t = left := by
  cases r with
  | ok _ t => exact ⟨t, rfl, beq_iff_eq.mp h⟩
  | err _ _ => cases h

/-! ### The vault -/

@[irreducible] private def vaultKey : Pubkey := createProgramAddress (vaultSeeds ++ [250]) program

private theorem vault_nodup : ((accountsWith vaultKey).map TxAccMeta.key).Nodup := by decide +kernel

private theorem payEntry_paid :
    paid (payEntry ACC_MEM_LO ((tx vaultKey vault_nodup).sPreCpi payProgram)) 100 = true := by decide +kernel

/-- `payEntry` succeeds: the callee got a payment signed by the authority, and the program sent only this CPI. The
    signer group signs for `vaultKey` only. The success hypothesis of `payEntry_signs` is discharged here. -/
theorem payEntry_example :
    ∃ post, payEntry ACC_MEM_LO ((tx vaultKey vault_nodup).sPreCpi payProgram) = .ok () post ∧
      SignsOnlyFor vaultKey post := by
  obtain ⟨post, hRun, _⟩ := paid_ok payEntry_paid
  exact ⟨post, hRun, (payEntry_signs _ (four _) (nonDup _ _) payProgram hRun).2⟩

/-- An address of the same seeds with another valid bump. -/
@[irreducible] private def otherKey : Pubkey := createProgramAddress (vaultSeeds ++ [248]) program

private theorem other_nodup : ((accountsWith otherKey).map TxAccMeta.key).Nodup := by decide +kernel

/-- The runtime would sign for `otherKey`: it is an address of the vault seeds, off the curve. -/
theorem otherKey_valid : Ed25519.isOffCurveBytes (pubkeyToBytes otherKey) = true := by decide +kernel

private def rejected (r : SvmStep Unit) (err : UInt64) : Bool :=
  match r with
  | .ok _ _ => false
  | .err e t => e == err && t.cpiTrace.isEmpty

/-- With `otherKey` as account 2 and all else equal, the check fails with its own error and no CPI is sent. -/
theorem payEntry_wrong_authority :
    ∃ t, payEntry ACC_MEM_LO ((tx otherKey other_nodup).sPreCpi payProgram) = .err Err.invalidSeeds t ∧
      t.cpiTrace = [] := by
  have h : rejected (payEntry ACC_MEM_LO ((tx otherKey other_nodup).sPreCpi payProgram)) Err.invalidSeeds = true := by
    decide +kernel
  revert h
  generalize payEntry ACC_MEM_LO ((tx otherKey other_nodup).sPreCpi payProgram) = r
  intro h
  cases r with
  | ok _ _ => cases h
  | err e t =>
    simp only [rejected, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    exact ⟨t, by rw [h.1], h.2⟩

/-! ### The pool -/

@[irreducible] private def poolKey : Pubkey := ((tryFindPda poolSeeds (pubkeyToBytes program)).map fun r =>
  createProgramAddress (poolSeeds ++ [r.2]) program).getD Pubkey.zero

private theorem pool_nodup : ((accountsWith poolKey).map TxAccMeta.key).Nodup := by decide +kernel

private theorem pool_total : total ((tx poolKey pool_nodup).sPreCpi payProgram) = 100 := by decide +kernel

private theorem payFromPoolEntry_paid :
    paid (payFromPoolEntry ACC_MEM_LO ((tx poolKey pool_nodup).sPreCpi payProgram)) 95 = true := by decide +kernel

private theorem payFromPool_clock_paid :
    paid (payFromPool.entry getClockSlot ACC_MEM_LO Err.invalidAccountData
      ((tx poolKey pool_nodup).sPreCpi payProgram)) 95 =
      true := by decide +kernel

/-- The entry point changes the total of the pool from 100 to 95 and signs for `poolKey` only. -/
theorem payFromPoolEntry_example :
    ∃ post, payFromPoolEntry ACC_MEM_LO ((tx poolKey pool_nodup).sPreCpi payProgram) = .ok () post ∧
      total ((tx poolKey pool_nodup).sPreCpi payProgram) = 100 ∧ total post = 95 ∧
      SignsOnlyFor poolKey post := by
  obtain ⟨post, hRun, hTotal⟩ := paid_ok payFromPoolEntry_paid
  exact ⟨post, hRun, pool_total, hTotal,
    (payFromPoolEntry_signs _ (four _) (nonDup _ _) payProgram hRun).2⟩

/-- The same run with the real clock. -/
theorem payFromPool_clock_example :
    ∃ post, payFromPool.entry getClockSlot ACC_MEM_LO Err.invalidAccountData
      ((tx poolKey pool_nodup).sPreCpi payProgram) =
        .ok () post ∧
      total ((tx poolKey pool_nodup).sPreCpi payProgram) = 100 ∧ total post = 95 ∧
      SignsOnlyFor poolKey post := by
  obtain ⟨post, hRun, hTotal⟩ := paid_ok payFromPool_clock_paid
  exact ⟨post, hRun, pool_total, hTotal,
    (payFromPool_clock_signs _ (four _) (nonDup _ _) payProgram hRun).2⟩

end LeanSVM.Verify.DslPdaSignerTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaSignerTest."
