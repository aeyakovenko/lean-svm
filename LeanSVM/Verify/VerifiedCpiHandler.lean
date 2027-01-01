import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.QueryUpdate
import LeanSVM.Verify.HandlerCpiValidate
import LeanSVM.Verify.HandlerLedger
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.CalleeOrdered

/-!
The declared SPL Token transfer: `SplTransferCall`, a `TransferChecked` that a `Handler` makes in
`after`, and what its run means.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.VerifiedCpiHandler

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame CheckedDispatch
open LeanSVM.Verify.VerifiedHandler HandlerCpiWriteback
open LeanSVM.Verify.CpiInvokeAuto CpiCommitAuto CpiSlotEffect CpiCallerTransport
open LeanSVM.AccountView (dataPtr)

/-! ### 1. From a validated run to the chain -/

section ContractCombinators
variable {a : Contract} {pda : Pubkey → Pubkey → Prop} {s : Scope}

/-- Execute a `SvmStep Unit` against chain `c`, committing writable accounts on `.ok` and rolling back on `.err`. -/
def commitStep (c : Chain) (s : Scope) (r : SvmStep Unit) : Chain :=
  match r with | .ok () t => commitTx c s.metas s.signers t | .err _ _ => c
/-- Lift any `Contract.Validates` (including linked-CPI initial states) directly to `Contract.Outcome`. -/
theorem outcome_of_validates {c : Chain} {r : SvmStep Unit} (v : a.Validates pda s c r) :
    a.Outcome pda s c (Contract.succeeded r) (commitStep c s r).accts := by
  cases v with
  | ok en bytes => exact ⟨iff_of_true rfl en, Contract.commit_eq bytes⟩
  | err h => exact ⟨iff_of_false Bool.false_ne_true h, rfl⟩

end ContractCombinators

/-! ### 2. Declarative SPL `TransferChecked` CPI Combinator (`SplTransferCall`, `splAfter`) -/

/-- Authorization mode for a declarative SPL `TransferChecked` CPI call:
    either a transaction signer or a 3-seed PDA `[tag(4B), key(seedAcct)(32B), bump(1B)]`. -/
inductive SplAuthKind (ι α : Type) where
  | signer (auth : ι)
  | pda (auth : ι) (tag : UInt32) (seedAcct : ι) (bump : α → UInt8)

namespace SplAuthKind
variable {ι α : Type}

/-- Authority account index for both signer- and PDA-authorized SPL transfers. -/
@[inline] def acct : SplAuthKind ι α → ι
  | .signer auth => auth
  | .pda auth _ _ _ => auth

/-- Minimum caller stack headroom required by `CPI.tokenTransferChecked` / `tokenTransferCheckedSigned`. -/
def minStack : SplAuthKind ι α → Nat
  | .signer _ => 376
  | .pda _ _ _ _ => 449

/-- Post-CPI authorization fact extracted from a successful `TransferChecked`:
    either the authority signed the outer transaction or it derives from the declared 3-seed PDA. -/
def AuthOk (auth : SplAuthKind ι α) (x : Query.Inputs ι) (sg : List Pubkey) (a : α) : Prop :=
  match auth with
  | .signer k => x.key k ∈ sg
  | .pda k tag seedAcct bump =>
    x.key k ∉ sg →
      pdaDerive (pda3SeedsBytes tag (x.key seedAcct) (bump a)) (pubkeyToBytes x.pid) =
        pubkeyToBytes (x.key k)

end SplAuthKind

/-- Which token programs a declared call accepts. -/
inductive TokenPrograms where
  /-- Only the SPL Token program. -/
  | classic
  /-- The SPL Token program or Token-2022. -/
  | tokenOr2022

namespace TokenPrograms

/-- Whether program `k` is accepted. -/
def allows : TokenPrograms → Pubkey → Bool
  | .classic, k => k == splTokenProgId
  | .tokenOr2022, k => k == splTokenProgId || k == splToken2022ProgId

/-- Fail with `Err.incorrectProgramId` unless `tokProg` is an accepted program. -/
@[inline] def check (t : TokenPrograms) (tokProg : AccountView) : SolanaM Unit :=
  match t with
  | .classic => CPI.checkTokenProg tokProg
  | .tokenOr2022 => CPI.checkTokenOr2022Prog tokProg

/-- The run-time check decides exactly `allows`, and changes nothing. -/
theorem check_eq (t : TokenPrograms) (tokProg : AccountView) (s : SvmState) :
    t.check tokProg s =
      if t.allows (accKey s tokProg) then .ok () s else .err Err.incorrectProgramId s := by
  cases t with
  | classic =>
    simp only [check, allows, CPI.checkTokenProg, loadU64, rawLoadU64, SolanaM.require,
      Bind.bind, SolanaM.bind, u64_add_0, accKey, readPubkey, splTokenProgId, beq_iff_eq, Pubkey.mk.injEq,
      Bool.and_eq_true, and_assoc]
    split
    · rfl
    · rfl
  | tokenOr2022 =>
    simp only [check, allows, CPI.checkTokenOr2022Prog, loadU64, rawLoadU64, SolanaM.require,
      Bind.bind, SolanaM.bind, u64_add_0, accKey, readPubkey, splTokenProgId, splToken2022ProgId, beq_iff_eq,
      Pubkey.mk.injEq, Bool.and_eq_true, Bool.or_eq_true, and_assoc]
    split
    · rfl
    · rfl

/-- Every declaration accepts the SPL Token program. -/
theorem allows_token (t : TokenPrograms) : t.allows splTokenProgId = true := by
  cases t
  · decide
  · decide

end TokenPrograms

/-- Declarative specification of an SPL Token / Token-2022 `TransferChecked` CPI call
    for use as `Handler.after` via `splAfter` (no raw `SolanaM` boilerplate).
    `programs` says which program the call accepts in slot `tokProg`. Any other program is rejected
    before the call. The default accepts SPL Token and Token-2022, but the model moves exactly `amount`,
    as SPL Token does. A Token-2022 mint with a transfer fee can deliver less to `dst`. -/
structure SplTransferCall (ι α β : Type) where
  tokProg  : ι
  src      : ι
  mint     : ι
  dst      : ι
  auth     : SplAuthKind ι α
  amount   : α → β → UInt64
  decimals : α → UInt8
  /-- Which token programs the call accepts. With Token-2022 nothing is promised about a successful instruction, not
      even balances (`SplTransferCall.transferred`): a promise about amounts must require `programs := .classic`
      or assume `Token2022PlainTransfer`. -/
  programs : TokenPrograms := .tokenOr2022

namespace SplTransferCall
variable {ι α β : Type} (spl : SplTransferCall ι α β)

/-- Authority account index of the transfer. -/
@[inline] def authAcct : ι := spl.auth.acct

/-- The CPI alone, without the check of the token program. Only `run` should call it. -/
@[inline] def send (a : α) (b : β) (p : Query.Cursor ι) : SolanaM Unit :=
  match spl.auth with
  | .signer auth =>
    CPI.tokenTransferChecked (p.slot spl.tokProg) (p.slot spl.src) (p.slot spl.mint) (p.slot spl.dst)
      (p.slot auth) (spl.amount a b) (spl.decimals a)
  | .pda auth tag seedAcct bump =>
    CPI.tokenTransferCheckedSigned (p.slot spl.tokProg) (p.slot spl.src) (p.slot spl.mint) (p.slot spl.dst)
      (p.slot auth) (spl.amount a b) (spl.decimals a) tag (AccountView.keyPtr (p.slot seedAcct)) (bump a)

/-- Execute the declarative `TransferChecked` CPI (user-signed or 3-seed PDA-signed). The token program is
    checked first, so no other program is called or receives a signature. -/
@[inline] def run (a : α) (b : β) (p : Query.Cursor ι) : SolanaM Unit := do
  spl.programs.check (p.slot spl.tokProg)
  spl.send a b p

theorem run_eq (a : α) (b : β) (p : Query.Cursor ι) (s : SvmState) :
    spl.run a b p s = if spl.programs.allows (accKey s (p.slot spl.tokProg)) then spl.send a b p s
      else .err Err.incorrectProgramId s := by
  cases h : spl.programs.allows (accKey s (p.slot spl.tokProg)) with
  | true => simp only [run, Bind.bind, SolanaM.bind, TokenPrograms.check_eq, h, ite_true]
  | false => simp only [run, Bind.bind, SolanaM.bind, TokenPrograms.check_eq, h, Bool.false_eq_true, ite_false]

/-- A successful run called an accepted program. -/
theorem run_ok_iff {a : α} {b : β} {p : Query.Cursor ι} {s t : SvmState} :
    spl.run a b p s = .ok () t ↔
      spl.programs.allows (accKey s (p.slot spl.tokProg)) = true ∧ spl.send a b p s = .ok () t := by
  rw [run_eq]
  split
  · next h => simp only [h, true_and]
  · next h => simp only [h, false_and, reduceCtorEq]

/-- Any other program: the run fails in the state it started in, so nothing was called or signed. -/
theorem run_other_program {a : α} {b : β} {p : Query.Cursor ι} {s : SvmState}
    (other : spl.programs.allows (accKey s (p.slot spl.tokProg)) = false) :
    spl.run a b p s = .err Err.incorrectProgramId s := by
  rw [run_eq, other]
  rfl

/-- With the SPL Token program in the slot, the check always passes. -/
theorem run_token {a : α} {b : β} {p : Query.Cursor ι} {s : SvmState}
    (key : accKey s (p.slot spl.tokProg) = splTokenProgId) : spl.run a b p s = spl.send a b p s := by
  rw [run_eq, key, TokenPrograms.allows_token]
  rfl

/-- Drop-in `Handler.after` executing `spl.run`. -/
@[inline] def after : α → UInt64 → β → Query.Cursor ι → SolanaM Unit :=
  fun a _ b p => spl.run a b p

end SplTransferCall

/-- Drop-in `Handler.after` for a declarative `SplTransferCall`. -/
@[inline] def splAfter {ι α β : Type} (spl : SplTransferCall ι α β) :
    α → UInt64 → β → Query.Cursor ι → SolanaM Unit :=
  spl.after

private theorem seedKeyPtr_props {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c ms sg ix pid n}
    {dirty : List (Fin n)} {i : Fin n} (hnd : b.nonDup i = true) {sMid : SvmState}
    (hPre : MemStackOr b.sPre sMid (dirtyData b dirty)) :
    ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr i.val)).toNat ∧
    (AccountView.keyPtr (b.slotPtr i.val)).toNat + 32 < 2 ^ 64 ∧
    readPubkey sMid (AccountView.keyPtr (b.slotPtr i.val)) = b.key i := by
  have hInfo := b.slot_info hnd
  have hKeyPtr : (AccountView.keyPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 8 :=
    keyPtr_toNat_of_lt (by omega)
  have hHdr := b.hdr_unchanged_of_inDirtyDataSlots hPre hnd
  have hHdrInfo := b.slot_hdr_info_of_unchanged hnd hHdr
  exact ⟨by omega, by omega, hHdrInfo.1⟩

/-- Data writes to dirty slots do not change the key in a slot's header. -/
theorem _root_.LeanSVM.Verify.TxSlotBundle.accKey_after_writes {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    {b : TxSlotBundle c ms sg ix pid n} {dirty : List (Fin n)} {i : Fin n} (hnd : b.nonDup i = true)
    {mid : SvmState} (pre : MemStackOr b.sPre mid (dirtyData b dirty)) : accKey mid (b.slotPtr i.val) = b.key i :=
  (seedKeyPtr_props hnd pre).2.2

/-- `run_token` on the slots of a transaction, after data writes to dirty slots. -/
theorem _root_.LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run_slots {ι α β : Type}
    (spl : SplTransferCall ι α β) {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length} {idx : ι → Fin ms.length}
    {dirty : List (Fin ms.length)} {mid : SvmState} {v : α} {res : β} (hnd : b.nonDup (idx spl.tokProg) = true)
    (pre : MemStackOr b.sPre mid (dirtyData b dirty)) (key : b.key (idx spl.tokProg) = splTokenProgId) :
    spl.run v res (Query.slotCursor b idx) mid = spl.send v res (Query.slotCursor b idx) mid :=
  spl.run_token (p := Query.slotCursor b idx) ((TxSlotBundle.accKey_after_writes hnd pre).trans key)

end LeanSVM.Verify.VerifiedCpiHandler
