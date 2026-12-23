import LeanSVM.Verify.TransactionHandlerPdaTest

/-!
The pool of `TransactionHandlerSignedTest` on concrete accounts. Nobody signs any of these transactions. The rewards are
sent with the signature of the pool's address, found by search or with the stored bump. An account at another address is
rejected. The stored bump accepts an address that the search does not: it is valid for the seeds, but not the one
address of the seeds.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionHandlerSignedRunTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TransactionHandlerSignedTest

private def programId : Pubkey := ⟨1, 0, 0, 0⟩
private def pool : Pubkey := ⟨11, 0, 0, 0⟩
private def vault : Pubkey := ⟨13, 0, 0, 0⟩
private def staking : Pubkey := ⟨14, 0, 0, 0⟩
private def extra : Pubkey := ⟨15, 0, 0, 0⟩

/-- The address of `pool` with number 5, at bump 255. -/
private def pda : Pubkey := ⟨5734459557553534251, 5184284971611924122, 13982338523880286995, 17409046322433086968⟩

/-- Another valid address of the same seeds, at bump 254. -/
private def second : Pubkey := ⟨1038920105630045497, 18098652711724030185, 1448790523763007290, 16343203334871517069⟩

private def account (key holder : Pubkey) (data : List UInt8) (executable : Bool := false) : ChainAcct :=
  { key, owner := holder, lamports := 1, data := ByteArray.mk data.toArray, executable }

/-- An initialized SPL Token account. -/
private def tokens (holder : Pubkey) (amount : UInt64) : List UInt8 :=
  pubkeyToBytes ⟨9, 0, 0, 0⟩ ++ pubkeyToBytes holder ++ u64ToLeBytes amount ++ List.replicate 36 0 ++ [1] ++
    List.replicate 56 0

/-- The pool with `due` rewards and the bump `bump`. `authority` is the address passed as account 1. -/
private def holdings (due : UInt64) (bump : UInt8) (authority : Pubkey) : List ChainAcct :=
  [account pool programId (u64ToLeBytes 5 ++ u64ToLeBytes due ++ u64ToLeBytes 0 ++ [bump] ++ List.replicate 7 0),
   account authority ⟨0, 0, 0, 0⟩ [], account vault splTokenProgId (tokens authority 100),
   account staking splTokenProgId (tokens ⟨30, 0, 0, 0⟩ 0), account splTokenProgId ⟨0, 0, 0, 0⟩ [] true,
   account extra ⟨0, 0, 0, 0⟩ []]

private def start (due : UInt64) (bump : UInt8) (authority : Pubkey) : Chain :=
  { accts := fun k => (holdings due bump authority).find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def metas (authority : Pubkey) (rest : List TxAccMeta) : List TxAccMeta :=
  [{ key := pool, isWritable := true }, { key := authority, isWritable := false },
   { key := vault, isWritable := true }, { key := staking, isWritable := true },
   { key := splTokenProgId, isWritable := false }] ++ rest

/-- The accounts and flags of the calls that a successful run made, or none if the instruction failed. -/
private def made (run : Ptr → SolanaM Unit) (due : UInt64) (bump : UInt8) (authority : Pubkey)
    (rest : List TxAccMeta := []) : Option (List (List (List UInt8 × Bool × Bool))) :=
  match run ACC_MEM_LO { serializeTxWithCpi (start due bump authority) (metas authority rest) [] (ByteArray.mk #[2])
      programId defaultCpiHandler with linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none } with
  | .ok _ post => some (post.cpiCalls.map (·.accounts))
  | .err _ _ => none

private def sent (authority : Pubkey) : List (List (List UInt8 × Bool × Bool)) :=
  [[(pubkeyToBytes vault, true, false), (pubkeyToBytes staking, true, false), (pubkeyToBytes authority, false, true)]]

/-- Rewards are due: one call, signed by the address and nobody else. -/
theorem sends : made startEpochEntry 40 0 pda = some (sent pda) := by decide +kernel

/-- Nothing is due: the epoch starts without a call. -/
theorem skips : made startEpochEntry 0 0 pda = some [] := by decide +kernel

/-- Without a call the address is checked all the same. -/
theorem skip_checks : made startEpochEntry 0 0 extra = none := by decide +kernel

/-- Accounts after the declared ones are allowed. -/
theorem more_accounts : made startEpochEntry 40 0 pda [{ key := extra, isWritable := false }] = some (sent pda) := by
  decide +kernel

theorem stored_sends : made storedBumpEntry 40 255 pda = some (sent pda) := by decide +kernel

theorem stored_wrong_bump : made storedBumpEntry 40 254 pda = none := by decide +kernel

/-- The stored bump is weaker: with bump 254 in the pool, the second address passes. The search rejects it. -/
theorem stored_second : made storedBumpEntry 40 254 second = some (sent second) := by decide +kernel

theorem search_rejects_second : made startEpochEntry 40 254 second = none := by decide +kernel

/-- The slot and the bump that the set-up leaves in the pool, for a pool with bump 0, or none if it failed. -/
private def setUp (authority : Pubkey) (signs : Bool) : Option (List UInt8) :=
  let ms := metas authority []
  let sg := if signs then [pool] else []
  match TransactionHandlerPdaTest.setUpEntry ACC_MEM_LO { serializeTxWithCpi { start 40 0 authority with slot := 77 } ms
      sg (ByteArray.mk #[1]) programId defaultCpiHandler with linkedCalleeProgs := [] } with
  | .ok _ post =>
    some (((commitIx { start 40 0 authority with slot := 77 } ms sg post).acctOrEmpty pool).data.data.toList.drop 16)
  | .err _ _ => none

/-- The set-up stores the bump of the search. -/
theorem setUp_stores : setUp pda true = some (u64ToLeBytes 77 ++ u64ToLeBytes 255) := by decide +kernel

theorem setUp_unsigned : setUp pda false = none := by decide +kernel

/-- So the second address never gets its bump into the pool. -/
theorem setUp_rejects_second : setUp second true = none := by decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionHandlerSignedRunTest."

end LeanSVM.Verify.TransactionHandlerSignedRunTest
