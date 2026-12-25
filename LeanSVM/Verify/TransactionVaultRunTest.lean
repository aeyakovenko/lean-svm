import LeanSVM.Verify.TransactionVaultTest

/-!
The vault of `TransactionVaultTest` on concrete accounts: a payer's `deposit` and the owner's `withdraw` succeed
and call the token program, and with a `deposit` that signs in the vault's name a transaction that nobody signed
moves the vault's tokens.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.TransactionVaultRunTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.TransactionVaultTest

/-- The address that the program signs for: seeds "vult" and bump 253. -/
private def pda : Pubkey :=
  ⟨17199076285226271341, 12837429413943863288, 18131269143281041488, 2626941431389186236⟩

private def payer : Pubkey := ⟨21, 0, 0, 0⟩
private def stranger : Pubkey := ⟨30, 0, 0, 0⟩

/-- The transfer signed with the vault's address by naming its seeds, without a check. -/
def payOut : BoundCpiSpecExt (Fin 7) UInt64 Unit :=
  { transfer with signer := fun _ _ _ => some { tag := 0x746c7576, bump := 253 } }

/-- `deposit` with the vault's signature on its transfer instead of the payer's. -/
def badDeposit (now : UInt64) : Handler 0 (Fin 7) 9 UInt64 Unit :=
  { deposit now with
    specs := [(0, cell), (1, cell), (2, {}), (3, {})]
    after := fun a slot b p => payOut.toAfter a slot b p }

def badDepositEntry (input : Ptr) : SolanaM Unit := dsl_entry badDeposit getClockSlot Err.invalidAccountData input

def broken (input : Ptr) : SolanaM Unit :=
  unroll_entry (dispatchRows [(0, badDepositEntry), (1, withdrawEntry)] Err.invalidInstructionData input)

private def account (key holder : Pubkey) (data : List UInt8) (executable : Bool := false) : ChainAcct :=
  { key, owner := holder, lamports := 1, data := ByteArray.mk data.toArray, executable }

/-- An initialized SPL Token account. -/
private def tokens (holder : Pubkey) (amount : UInt64) : List UInt8 :=
  pubkeyToBytes ⟨9, 0, 0, 0⟩ ++ pubkeyToBytes holder ++ u64ToLeBytes amount ++ List.replicate 36 0 ++ [1] ++
    List.replicate 56 0

/-- Two counters of the program, the vault (13), a stranger's and the payer's token accounts. -/
private def holdings : List ChainAcct :=
  [account ⟨11, 0, 0, 0⟩ programId (List.replicate 8 0), account ⟨12, 0, 0, 0⟩ programId (List.replicate 8 0),
   account ⟨13, 0, 0, 0⟩ splTokenProgId (tokens pda 100), account ⟨14, 0, 0, 0⟩ splTokenProgId (tokens stranger 0),
   account ⟨15, 0, 0, 0⟩ splTokenProgId (tokens payer 100), account splTokenProgId ⟨0, 0, 0, 0⟩ [] true,
   account owner ⟨0, 0, 0, 0⟩ []]

private def start : Chain :=
  { accts := fun k => holdings.find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

/-- The accounts of an instruction: transfer from `source` to `dest` in the name of `auth`. -/
private def metas (source dest auth last : Pubkey) : List TxAccMeta :=
  [{ key := ⟨11, 0, 0, 0⟩, isWritable := true }, { key := ⟨12, 0, 0, 0⟩, isWritable := true },
   { key := source, isWritable := true }, { key := dest, isWritable := true },
   { key := auth, isWritable := false }, { key := splTokenProgId, isWritable := false },
   { key := last, isWritable := false }]

private def data (tag : UInt8) : ByteArray := ByteArray.mk (tag :: u64ToLeBytes 40).toArray

private def before (ms : List TxAccMeta) (sg : List Pubkey) (tag : UInt8) : SvmState :=
  { serializeTxWithCpi start ms sg (data tag) programId defaultCpiHandler with
    linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none }

/-- The accounts and flags of the calls that a successful run made. -/
private def made (run : Ptr → SolanaM Unit) (ms : List TxAccMeta) (sg : List Pubkey) (tag : UInt8) :
    Option (List (List (List UInt8 × Bool × Bool))) :=
  match run ACC_MEM_LO (before ms sg tag) with
  | .ok _ post => some (post.cpiCalls.map (·.accounts))
  | .err _ _ => none

private def transferred (source dest auth : Pubkey) : List (List (List UInt8 × Bool × Bool)) :=
  [[(pubkeyToBytes source, true, false), (pubkeyToBytes dest, true, false), (pubkeyToBytes auth, false, true)]]

private def vault : Pubkey := ⟨13, 0, 0, 0⟩
private def thief : Pubkey := ⟨14, 0, 0, 0⟩
private def savings : Pubkey := ⟨15, 0, 0, 0⟩

/-- A payer's `deposit` succeeds, and signs nothing in the vault's name. -/
theorem takes : made entry (metas savings vault payer stranger) [payer] 0 = some (transferred savings vault payer) := by
  decide +kernel

/-- The owner's `withdraw` succeeds and makes a call in the name of the vault's address. -/
theorem pays : made entry (metas vault thief pda owner) [owner] 1 = some (transferred vault thief pda) := by
  decide +kernel

private theorem steals : made broken (metas vault thief pda stranger) [] 0 = some (transferred vault thief pda) := by
  decide +kernel

/-- With `badDeposit` in place of `deposit` the promise is false: a history of one transaction that nobody signed
    moves the vault's tokens, in the vault's name. -/
theorem broken_breaks : ∃ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (calls : List CpiCall) (call : CpiCall),
    Transactions { deployment pda with entrypoint := broken } c c' [[.ours ms sg ix calls]] ∧ call ∈ calls ∧
      call.hasAccount pda false true ∧ owner ∉ sg := by
  have stolen := steals
  unfold made at stolen
  split at stolen
  case h_2 => cases stolen
  rename_i post run
  obtain ⟨call, h, accounts⟩ := List.map_eq_singleton_iff.mp (Option.some.inj stolen)
  have bounds : AgaveTxBounds start (metas vault thief pda stranger) [] (data 0) := by
    unfold AgaveTxBounds
    decide +kernel
  have step : EntryStep { deployment pda with entrypoint := broken } start
      (.ours (metas vault thief pda stranger) [] (data 0) [call])
      (commitIx start (metas vault thief pda stranger) [] post) :=
    .ours (cpi := defaultCpiHandler) (linked := []) (returns := fun _ _ => none)
      (defaultCpiHandler_satisfies_cpiPolicyNested _) (fun _ member => nomatch member) bounds unlinked_nil run h
      (EndAccepted.of_step (by decide +kernel) run)
  refine ⟨start, _, _, _, _, _, call, .cons (.transaction (.cons step (.nil _))) (.nil _), List.mem_singleton.mpr rfl,
    ?_, List.not_mem_nil⟩
  unfold CpiCall.hasAccount
  rw [accounts]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionVaultRunTest."

end LeanSVM.Verify.TransactionVaultRunTest
