import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.QueryMultiUpdate
import LeanSVM.Verify.HandlerCpiValidate
import LeanSVM.Verify.HandlerLedger
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.CalleeOrdered

/-!
The declared SPL Token transfer, and what the proofs about calls share:
1. Bidirectional `Contract` combinators (`guardContract`, `ofExcept`, `Exact`).
2. `SplTransferCall`, a `TransferChecked` that a `Handler` makes in `after`: `run`, `childScope`, `contract`,
   `contract_foreign`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.VerifiedCpiHandler

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame CheckedDispatch
open LeanSVM.Verify.VerifiedHandler HandlerCpiWriteback
open LeanSVM.Verify.CpiInvokeAuto CpiCommitAuto CpiSlotEffect CpiCallerTransport
open LeanSVM.AccountView (dataPtr)

/-! ### 1. Bidirectional `Contract` Combinators (`guardContract`, `ofExcept`, `Exact`) -/

/-- Guard a `Contract` with a boolean precondition (`cond = false` unconditionally disables). -/
def guardContract (cond : Bool) (body : Contract) : Contract := .seq (.require cond) body

/-- Build a bidirectional `Contract` from an `Except`: `.error _` disables via `.require false`. -/
def ofExcept {ε α : Type} (res : Except ε α) (body : α → Contract) : Contract :=
  match res with | .error _ => .require false | .ok a => body a

/-- Exact bidirectional enablement specification: `a.Enabled pda s db` holds iff `P` holds. -/
def Exact (a : Contract) (P : Prop) (pda : Pubkey → Pubkey → Prop) (s : Scope) (db : AccountDb) : Prop :=
  a.Enabled pda s db ↔ P

section ContractCombinators
variable {ε α : Type} {a b : Contract} {P Q : Prop} {pda : Pubkey → Pubkey → Prop}
  {s child : Scope} {db : AccountDb} {owner pid : Pubkey}

theorem guardContract_enabled (cond : Bool) (body : Contract) :
    (guardContract cond body).Enabled pda s db ↔ cond = true ∧ body.Enabled pda s db := Iff.rfl
theorem guardContract_foreign (cond : Bool) (body : Contract) (hNe : pid ≠ owner)
    (hBody : body.Foreign owner pid) : (guardContract cond body).Foreign owner pid := ⟨hNe, hBody⟩
theorem ofExcept_enabled (res : Except ε α) (body : α → Contract) :
    (ofExcept res body).Enabled pda s db ↔ ∃ a, res = .ok a ∧ (body a).Enabled pda s db := by
  cases res with | error _ => simp [ofExcept, Contract.Enabled] | ok _ => simp [ofExcept]
theorem ofExcept_foreign (res : Except ε α) (body : α → Contract) (hNe : pid ≠ owner)
    (hBody : ∀ v, res = .ok v → (body v).Foreign owner pid) : (ofExcept res body).Foreign owner pid := by
  cases hR : res with | error _ => exact hNe | ok v => exact hBody v hR
theorem Exact.of_guard (cond : Bool) (body : Contract) (hBody : cond = true → body.Enabled pda s db) :
    Exact (guardContract cond body) (cond = true) pda s db := ⟨fun h => h.1, fun hc => ⟨hc, hBody hc⟩⟩
theorem Exact.of_except (res : Except ε α) (body : α → Contract)
    (hBody : ∀ v, res = .ok v → (body v).Enabled pda s db) :
    Exact (ofExcept res body) (res.isOk = true) pda s db := by
  cases res with
  | error _ => simp [Exact, ofExcept, Contract.Enabled, Except.isOk, Except.toBool]
  | ok v => simpa [Exact, ofExcept, Except.isOk, Except.toBool] using hBody v rfl
theorem Exact.of_seq (ha : Exact a P pda s db) (hb : P → Exact b Q pda s (a.apply db)) :
    Exact (.seq a b) (P ∧ Q) pda s db :=
  ⟨fun ⟨h1, h2⟩ => ⟨ha.mp h1, (hb (ha.mp h1)).mp h2⟩, fun ⟨hp, hq⟩ => ⟨ha.mpr hp, (hb hp).mpr hq⟩⟩
theorem Exact.of_invoke (hb : Exact b Q pda child db) :
    Exact (.invoke child b) (s.grants child pda ∧ Q) pda s db :=
  ⟨fun ⟨hg, hq⟩ => ⟨hg, hb.mp hq⟩, fun ⟨hg, hq⟩ => ⟨hg, hb.mpr hq⟩⟩
/-- Extract full bidirectional semantics from `Exact` + `Contract.Outcome`. -/
theorem Exact.outcome_iff {c : Chain} {ok : Bool} {next : Pubkey → Option ChainAcct}
    (hEx : Exact a P pda s c.acctOrEmpty) (hOut : a.Outcome pda s c ok next) :
    (ok = true ↔ P) ∧ (ok = false ↔ ¬ P) ∧ (¬ P → next = c.accts) ∧ (P → next = a.commit s c) := by
  have hOk : ok = true ↔ P := hOut.1.trans hEx
  have hErr : ok = false ↔ ¬ P := by
    cases ok
    · exact ⟨fun _ hp => Bool.noConfusion (hOk.mpr hp), fun _ => rfl⟩
    · exact ⟨fun h => Bool.noConfusion h, fun hnp => False.elim (hnp (hOk.mp rfl))⟩
  exact ⟨hOk, hErr, fun hnp => by simpa [hErr.mpr hnp] using hOut.2,
    fun hp => by simpa [hOk.mpr hp] using hOut.2⟩
private theorem exact_of_enabled_iff {r : Except ε α}
    (h : a.Enabled pda s db ↔ ∃ v, r = .ok v) : Exact a (r.isOk = true) pda s db :=
  h.trans (by cases r with | error _ => simp [Except.isOk, Except.toBool] | ok _ => simp [Except.isOk, Except.toBool])
theorem Exact.of_verifiedHandler {ι β : Type} {len : UInt64} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (h : VerifiedHandler ι len α β) (safe : h.toUpdate.Safe)
    (index : ι → Fin ms.length) (slot : UInt64) :
    let x := Query.inputs c ms sg ix pid index
    Exact (h.model x slot) ((h.toUpdate.eval x slot).isOk = true) (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty :=
  exact_of_enabled_iff (h.toUpdate.enabled safe index slot)
theorem Exact.of_verifiedHandler2 {ι β : Type} {len : UInt64} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (h : VerifiedHandler2 ι len α β) (safe : h.toUpdate2.Safe)
    (index : ι → Fin ms.length) (slot : UInt64) :
    let x := Query.inputs c ms sg ix pid index
    Exact (h.model x slot) ((h.toUpdate2.eval x slot).isOk = true) (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty :=
  exact_of_enabled_iff (h.toUpdate2.enabled safe index slot)
/-- Execute a `SvmStep Unit` against chain `c`, committing writable accounts on `.ok` and rolling back on `.err`. -/
def commitStep (c : Chain) (s : Scope) (r : SvmStep Unit) : Chain :=
  match r with | .ok () t => commitTx c s.metas s.signers t | .err _ _ => c
/-- Lift ANY `Contract.Validates` (including linked-CPI initial states) directly to `Contract.Outcome`. -/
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

/-- PDA authorization predicate matching a `SplAuthKind` for `HandlerContract.Scope.grants`. -/
def pdaPred (auth : SplAuthKind ι α) (x : Query.Inputs ι) (a : α) : Pubkey → Pubkey → Prop :=
  match auth with
  | .signer _ => fun _ _ => False
  | .pda _ tag seedAcct bump => fun pid k =>
    pdaDerive (pda3SeedsBytes tag (x.key seedAcct) (bump a)) (pubkeyToBytes pid) = pubkeyToBytes k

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

/-- What a declaration that accepts Token-2022 accepts. -/
theorem allows_either {t : TokenPrograms} (t22 : t.allows splToken2022ProgId = true) {k : Pubkey}
    (key : k = splTokenProgId ∨ k = splToken2022ProgId) : t.allows k = true := by
  rcases key with rfl | rfl
  · exact t.allows_token
  · exact t22

theorem allows_classic {k : Pubkey} : allows .classic k = true ↔ k = splTokenProgId := beq_iff_eq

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
      even balances (`SplTransferCall.transferred`): a promise about amounts must require `programs := .classic`. -/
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

/-- Functional `HandlerContract` model for the SPL transfer against intermediate database `db`.
    Like the run, it is enabled only for an accepted token program. -/
def contract (db : AccountDb) (x : Query.Inputs ι) (a : α) (b : β) : Contract :=
  guardContract (spl.programs.allows (x.key spl.tokProg))
    (Contract.splTransfer db (x.key spl.src) (x.key spl.dst) (spl.amount a b))

/-- For an accepted program, the model is the plain transfer contract. -/
theorem contract_enabled_of {db db' : AccountDb} {x : Query.Inputs ι} {a : α} {b : β}
    {pda : Pubkey → Pubkey → Prop} {s : Scope} (allowed : spl.programs.allows (x.key spl.tokProg) = true) :
    (spl.contract db x a b).Enabled pda s db' ↔
      (Contract.splTransfer db (x.key spl.src) (x.key spl.dst) (spl.amount a b)).Enabled pda s db' :=
  ⟨fun h => h.2, fun h => ⟨allowed, h⟩⟩

theorem contract_enabled_token {db db' : AccountDb} {x : Query.Inputs ι} {a : α} {b : β}
    {pda : Pubkey → Pubkey → Prop} {s : Scope} (key : x.key spl.tokProg = splTokenProgId) :
    (spl.contract db x a b).Enabled pda s db' ↔
      (Contract.splTransfer db (x.key spl.src) (x.key spl.dst) (spl.amount a b)).Enabled pda s db' :=
  spl.contract_enabled_of (key ▸ spl.programs.allows_token)

/-- The model accepts only an allowed program. -/
theorem allowed_of_contract {db db' : AccountDb} {x : Query.Inputs ι} {a : α} {b : β}
    {pda : Pubkey → Pubkey → Prop} {s : Scope} (h : (spl.contract db x a b).Enabled pda s db') :
    spl.programs.allows (x.key spl.tokProg) = true := h.1

/-- The model rejects every program that the run rejects. -/
theorem contract_other_program {db db' : AccountDb} {x : Query.Inputs ι} {a : α} {b : β}
    {pda : Pubkey → Pubkey → Prop} {s : Scope} (other : spl.programs.allows (x.key spl.tokProg) = false) :
    ¬ (spl.contract db x a b).Enabled pda s db' := by
  exact fun h => Bool.noConfusion (other.symm.trans (spl.allowed_of_contract h))

/-- Canonical 4-account SPL `TransferChecked` child `Scope`: `[src(W), mint(R), dst(W), auth(S)]`
    invoked on `x.key spl.tokProg`. -/
def childScope (x : Query.Inputs ι) : Scope where
  program := x.key spl.tokProg
  metas   := [⟨x.key spl.src, true⟩, ⟨x.key spl.mint, false⟩, ⟨x.key spl.dst, true⟩, ⟨x.key spl.authAcct, false⟩]
  signers := [x.key spl.authAcct]

/-- Every account not owned by `x.key spl.tokProg` (e.g. non-SPL/Token-2022 program accounts) is
    foreign-protected across the declarative SPL transfer contract. -/
theorem contract_foreign (db : AccountDb) (x : Query.Inputs ι) (a : α) (b : β)
    {owner : Pubkey} (hNe : x.key spl.tokProg ≠ owner) :
    (spl.contract db x a b).Foreign owner (spl.childScope x).program :=
  guardContract_foreign _ _ hNe (Contract.splTransfer_foreign (x.key spl.src) (x.key spl.dst) (spl.amount a b) hNe)

theorem childScope_grants_iff (x : Query.Inputs ι) (parent : Scope) (pda : Pubkey → Pubkey → Prop) :
    parent.grants (spl.childScope x) pda ↔
      metaIsWritable parent.metas (x.key spl.src) = true ∧
      metaIsWritable parent.metas (x.key spl.dst) = true ∧
      (x.key spl.authAcct ∈ parent.signers ∨ pda parent.program (x.key spl.authAcct)) := by
  constructor
  · rintro ⟨hWr, hSg⟩
    refine ⟨hWr (x.key spl.src) ?_, hWr (x.key spl.dst) ?_, hSg (x.key spl.authAcct) (by simp [childScope])⟩
    · simp [childScope, metaIsWritable]
    · simp [childScope, metaIsWritable]
  · rintro ⟨hSrc, hDst, hAuth⟩
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simp only [childScope, metaIsWritable, List.any_cons, List.any_nil, Bool.and_false,
        Bool.and_true, Bool.or_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hk
      rcases hk with rfl | rfl
      · exact hSrc
      · exact hDst
    · simp only [childScope, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact hk ▸ hAuth

private theorem prefixIndex_inj {ms : List TxAccMeta} {n : Nat} {h : n ≤ ms.length} {a b : Fin n}
    (hEq : prefixIndex n h a = prefixIndex n h b) : a = b :=
  Fin.ext (congrArg (fun x : Fin ms.length => x.val) hEq)

/-- Build `TxCommitFrame.TransferSlots` for a prefix-indexed `SplTransferCall`. -/
def transferSlots {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (spl : SplTransferCall (Fin n) α β)
    (b : TxSlotBundle c ms sg ix pid ms.length) (hLen : n ≤ ms.length)
    (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    (hNeSD : spl.src ≠ spl.dst)
    (hTokKey : b.key (prefixIndex n hLen spl.tokProg) = splTokenProgId) :
    TransferSlots b where
  token := prefixIndex n hLen spl.tokProg
  source := prefixIndex n hLen spl.src
  mint := prefixIndex n hLen spl.mint
  destination := prefixIndex n hLen spl.dst
  authority := prefixIndex n hLen spl.authAcct
  token_nonDup := hNd spl.tokProg
  source_nonDup := hNd spl.src
  mint_nonDup := hNd spl.mint
  destination_nonDup := hNd spl.dst
  authority_nonDup := hNd spl.authAcct
  source_ne_destination := fun hEq => hNeSD (prefixIndex_inj hEq)
  token_key := hTokKey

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
