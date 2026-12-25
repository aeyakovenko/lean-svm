/-
  LeanSVM.Verify.OwnerNiAuto
  Generic multi-account owner-scoped non-interference, read-only chain framing, `AccountDb`
  discrimination, concrete `Type`-valued `OwnerScopedAgaveStep` / `OwnerScopedAgaveHistory`
  single-obligation trace lifters, and `FieldSpan` / `AccountView` disjointness & multi-field
  preservation combinators for `lean-svm` Solana programs:
    1. Account-delta relations (`DataOwnerEq`, `LamportCreditOnly`, `AcctDelta`, `AcctDeltaTrace`)
       and data/owner-determined account predicates (`AcctAt`) with transport & size-based
       key discrimination (`acct_ne_of_data_size_ne`, `AcctAt.key_ne_of_data_size_ne`).
    2. Read-only and unmodified-account chain readback (`TxDisjointFromAcct`,
       `metaIsWritable_false_of_forall`, `commitTx_readOnly_of_forall`,
       `executeChainTxnWithCpi_readOnly_eq`, `executeChainTxn_readOnly_eq`,
       `externalTx_lamportCreditOnly`, `externalTx_preserves_acctAt`).
    3. Concrete `Type`-valued `OwnerScopedAgaveStep` and `OwnerScopedAgaveHistory` parameterized
       by `AgaveWorldCfg`, with `.toProgramAgaveStep`, `.slot_mono`, and single-obligation
       step/history lifting theorems (`ownerScopedAgaveStep_preserves`,
       `ownerScopedAgaveHistory_preserves`, `ownerScopedAgaveStep_delta`,
       `ownerScopedAgaveHistory_delta`).
    4. `FieldSpan` / `AccountView` / `TxSlotBundle` disjointness & multi-field preservation
       combinators (`FieldSpan.avoids`, `FieldSpan.readU64_eq`, `FieldSpan.readPubkey_eq`,
       `FieldSpan.readBytes_eq`, `nonDup_all_of_markers`, `bundle_disjoint_data`,
       `bundle_clean_field_u64`, `bundle_clean_field_pubkey`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  Clean default-budget kernel proofs with zero warnings.
-/
import LeanSVM.Verify.ProgramTrace
import LeanSVM.Verify.SlotFrameAuto
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.OwnerNiAuto

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto.CpiBufAuto

/-! ### 1. Account-Delta Relations & `AcctAt` Predicates -/

section AcctDeltas

/-- Runtime ownership and every account data byte are unchanged. -/
def DataOwnerEq (before after : ChainAcct) : Prop :=
  after.owner = before.owner ∧ after.data = before.data

/-- Rent-reclaim / external-program lamport-only credit: data, runtime owner, executable flag,
    and account key are preserved, and lamports cannot decrease. -/
def LamportCreditOnly (before after : ChainAcct) : Prop :=
  after.data = before.data ∧ after.owner = before.owner ∧
    after.executable = before.executable ∧ after.key = before.key ∧
    before.lamports ≤ after.lamports

theorem DataOwnerEq.refl (a : ChainAcct) : DataOwnerEq a a :=
  ⟨rfl, rfl⟩

theorem DataOwnerEq.symm {a b : ChainAcct} (h : DataOwnerEq a b) : DataOwnerEq b a :=
  ⟨h.1.symm, h.2.symm⟩

theorem DataOwnerEq.trans {a b c : ChainAcct} (h1 : DataOwnerEq a b) (h2 : DataOwnerEq b c) :
    DataOwnerEq a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem DataOwnerEq.of_eq {a b : ChainAcct} (h : b = a) : DataOwnerEq a b :=
  h ▸ DataOwnerEq.refl a

theorem DataOwnerEq.data_size {a b : ChainAcct} (h : DataOwnerEq a b) :
    b.data.size = a.data.size :=
  congrArg ByteArray.size h.2

theorem DataOwnerEq.readBytes_eq {α : Type} (codec : TypedStructCodec α)
    {a b : ChainAcct} (h : DataOwnerEq a b) :
    codec.readBytes b.data = codec.readBytes a.data :=
  congrArg codec.readBytes h.2

theorem DataOwnerEq.readU64_eq {a b : ChainAcct} (h : DataOwnerEq a b) (off : Nat) :
    byteArrayReadU64 b.data off = byteArrayReadU64 a.data off :=
  congrArg (fun bs => byteArrayReadU64 bs off) h.2

theorem DataOwnerEq.readU32_eq {a b : ChainAcct} (h : DataOwnerEq a b) (off : Nat) :
    byteArrayReadU32 b.data off = byteArrayReadU32 a.data off :=
  congrArg (fun bs => byteArrayReadU32 bs off) h.2

theorem DataOwnerEq.readU16_eq {a b : ChainAcct} (h : DataOwnerEq a b) (off : Nat) :
    byteArrayReadU16 b.data off = byteArrayReadU16 a.data off :=
  congrArg (fun bs => byteArrayReadU16 bs off) h.2

theorem DataOwnerEq.readU8_eq {a b : ChainAcct} (h : DataOwnerEq a b) (off : Nat) :
    byteArrayRead b.data off = byteArrayRead a.data off :=
  congrArg (fun bs => byteArrayRead bs off) h.2

theorem DataOwnerEq.readPubkey_eq {a b : ChainAcct} (h : DataOwnerEq a b) (off : Nat) :
    byteArrayReadPubkey b.data off = byteArrayReadPubkey a.data off :=
  congrArg (fun bs => byteArrayReadPubkey bs off) h.2

theorem LamportCreditOnly.refl (a : ChainAcct) : LamportCreditOnly a a :=
  ⟨rfl, rfl, rfl, rfl, UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)⟩

theorem LamportCreditOnly.of_eq {a b : ChainAcct} (h : b = a) : LamportCreditOnly a b :=
  h ▸ LamportCreditOnly.refl a

theorem LamportCreditOnly.trans {a b c : ChainAcct}
    (h1 : LamportCreditOnly a b) (h2 : LamportCreditOnly b c) :
    LamportCreditOnly a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1,
    h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    UInt64.le_iff_toNat_le.mpr
      (Nat.le_trans (UInt64.le_iff_toNat_le.mp h1.2.2.2.2)
        (UInt64.le_iff_toNat_le.mp h2.2.2.2.2))⟩

theorem LamportCreditOnly.eq_with_lamports {a b : ChainAcct} (h : LamportCreditOnly a b) :
    b = { a with lamports := b.lamports } := by
  cases a
  cases b
  simp only [LamportCreditOnly] at h
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
  rfl

theorem LamportCreditOnly.toDataOwnerEq {a b : ChainAcct} (h : LamportCreditOnly a b) :
    DataOwnerEq a b :=
  ⟨h.2.1, h.1⟩

theorem LamportCreditOnly.data_size {a b : ChainAcct} (h : LamportCreditOnly a b) :
    b.data.size = a.data.size :=
  h.toDataOwnerEq.data_size

theorem LamportCreditOnly.readBytes_eq {α : Type} (codec : TypedStructCodec α)
    {a b : ChainAcct} (h : LamportCreditOnly a b) :
    codec.readBytes b.data = codec.readBytes a.data :=
  h.toDataOwnerEq.readBytes_eq codec

theorem LamportCreditOnly.readU64_eq {a b : ChainAcct} (h : LamportCreditOnly a b) (off : Nat) :
    byteArrayReadU64 b.data off = byteArrayReadU64 a.data off :=
  h.toDataOwnerEq.readU64_eq off

theorem LamportCreditOnly.readPubkey_eq {a b : ChainAcct} (h : LamportCreditOnly a b) (off : Nat) :
    byteArrayReadPubkey b.data off = byteArrayReadPubkey a.data off :=
  h.toDataOwnerEq.readPubkey_eq off

/-- Generic per-step account delta relation: stutter, lamport-only credit, or a protocol-specific
    extra transition `Extra`. -/
inductive AcctDelta (Extra : ChainAcct → ChainAcct → Prop) : ChainAcct → ChainAcct → Prop where
  | stutter {a b : ChainAcct} (h : b = a) : AcctDelta Extra a b
  | lamportCreditOnly {a b : ChainAcct} (h : LamportCreditOnly a b) : AcctDelta Extra a b
  | extra {a b : ChainAcct} (h : Extra a b) : AcctDelta Extra a b

/-- Reflexive-transitive closure of `AcctDelta Extra`. -/
inductive AcctDeltaTrace (Extra : ChainAcct → ChainAcct → Prop) : ChainAcct → ChainAcct → Prop where
  | refl (a : ChainAcct) : AcctDeltaTrace Extra a a
  | step {a b c : ChainAcct} (tr : AcctDeltaTrace Extra a b) (d : AcctDelta Extra b c) :
      AcctDeltaTrace Extra a c

theorem AcctDeltaTrace.single {Extra : ChainAcct → ChainAcct → Prop} {a b : ChainAcct}
    (d : AcctDelta Extra a b) : AcctDeltaTrace Extra a b :=
  .step (.refl a) d

theorem AcctDeltaTrace.trans {Extra : ChainAcct → ChainAcct → Prop} {a b c : ChainAcct}
    (h1 : AcctDeltaTrace Extra a b) (h2 : AcctDeltaTrace Extra b c) :
    AcctDeltaTrace Extra a c := by
  induction h2 with
  | refl => exact h1
  | step _ d ih => exact .step ih d

theorem AcctDelta.map {E1 E2 : ChainAcct → ChainAcct → Prop}
    (f : ∀ {a b}, E1 a b → E2 a b) {a b : ChainAcct} (d : AcctDelta E1 a b) :
    AcctDelta E2 a b := by
  cases d with
  | stutter h => exact .stutter h
  | lamportCreditOnly h => exact .lamportCreditOnly h
  | extra h => exact .extra (f h)

theorem AcctDeltaTrace.map {E1 E2 : ChainAcct → ChainAcct → Prop}
    (f : ∀ {a b}, E1 a b → E2 a b) {a b : ChainAcct} (tr : AcctDeltaTrace E1 a b) :
    AcctDeltaTrace E2 a b := by
  induction tr with
  | refl => exact .refl _
  | step _ d ih => exact .step ih (d.map f)

theorem AcctDelta.preserves {Extra : ChainAcct → ChainAcct → Prop} {P : ChainAcct → Prop}
    (hData : ∀ {a b}, DataOwnerEq a b → P a → P b)
    (hExtra : ∀ {a b}, Extra a b → P a → P b)
    {a b : ChainAcct} (d : AcctDelta Extra a b) (ha : P a) : P b := by
  cases d with
  | stutter h => exact h ▸ ha
  | lamportCreditOnly h => exact hData h.toDataOwnerEq ha
  | extra h => exact hExtra h ha

theorem AcctDeltaTrace.preserves {Extra : ChainAcct → ChainAcct → Prop} {P : ChainAcct → Prop}
    (hData : ∀ {a b}, DataOwnerEq a b → P a → P b)
    (hExtra : ∀ {a b}, Extra a b → P a → P b)
    {a b : ChainAcct} (tr : AcctDeltaTrace Extra a b) (ha : P a) : P b := by
  induction tr with
  | refl => exact ha
  | step _ d ih => exact d.preserves hData hExtra ih

theorem AcctDelta.preserves_obs {Extra : ChainAcct → ChainAcct → Prop} {α : Type}
    (obs : ChainAcct → α)
    (hData : ∀ {a b}, DataOwnerEq a b → obs b = obs a)
    (hExtra : ∀ {a b}, Extra a b → obs b = obs a)
    {a b : ChainAcct} (d : AcctDelta Extra a b) : obs b = obs a := by
  cases d with
  | stutter h => exact congrArg obs h
  | lamportCreditOnly h => exact hData h.toDataOwnerEq
  | extra h => exact hExtra h

theorem AcctDeltaTrace.preserves_obs {Extra : ChainAcct → ChainAcct → Prop} {α : Type}
    (obs : ChainAcct → α)
    (hData : ∀ {a b}, DataOwnerEq a b → obs b = obs a)
    (hExtra : ∀ {a b}, Extra a b → obs b = obs a)
    {a b : ChainAcct} (tr : AcctDeltaTrace Extra a b) : obs b = obs a := by
  induction tr with
  | refl => rfl
  | step _ d ih => exact (d.preserves_obs obs hData hExtra).trans ih

/-- Generic account existence & predicate wrapper at key `k` in `Chain`. -/
def AcctAt (P : ChainAcct → Prop) (c : Chain) (k : Pubkey) : Prop :=
  ∃ a, c.accts k = some a ∧ P a

theorem AcctAt.unique {P : ChainAcct → Prop} {c : Chain} {k : Pubkey} {a : ChainAcct}
    (hAt : AcctAt P c k) (hLk : c.accts k = some a) : P a := by
  obtain ⟨a0, h0, hp⟩ := hAt
  cases Option.some.inj (h0.symm.trans hLk)
  exact hp

theorem AcctAt.of_lookup_eq {P : ChainAcct → Prop} {c c' : Chain} {k : Pubkey}
    (hAt : AcctAt P c k) (hEq : c'.accts k = c.accts k) : AcctAt P c' k := by
  obtain ⟨a, hLk, hp⟩ := hAt
  exact ⟨a, hEq.trans hLk, hp⟩

theorem AcctAt.of_accts_eq {P : ChainAcct → Prop} {c c' : Chain} {k : Pubkey}
    (hAt : AcctAt P c k) (hEq : c'.accts = c.accts) : AcctAt P c' k :=
  hAt.of_lookup_eq (congrFun hEq k)

theorem AcctAt.of_dataOwnerEq {P : ChainAcct → Prop}
    (hData : ∀ {a b}, DataOwnerEq a b → P a → P b)
    {c c' : Chain} {k : Pubkey} {before after : ChainAcct}
    (hAt : AcctAt P c k) (hPre : c.accts k = some before) (hPost : c'.accts k = some after)
    (hDO : DataOwnerEq before after) : AcctAt P c' k :=
  ⟨after, hPost, hData hDO (hAt.unique hPre)⟩

theorem AcctAt.of_lamportCreditOnly {P : ChainAcct → Prop}
    (hData : ∀ {a b}, DataOwnerEq a b → P a → P b)
    {c c' : Chain} {k : Pubkey} {before after : ChainAcct}
    (hAt : AcctAt P c k) (hPre : c.accts k = some before) (hPost : c'.accts k = some after)
    (hCred : LamportCreditOnly before after) : AcctAt P c' k :=
  hAt.of_dataOwnerEq hData hPre hPost hCred.toDataOwnerEq

theorem AcctAt.of_delta {Extra : ChainAcct → ChainAcct → Prop} {P : ChainAcct → Prop}
    (hData : ∀ {a b}, DataOwnerEq a b → P a → P b)
    (hExtra : ∀ {a b}, Extra a b → P a → P b)
    {c c' : Chain} {k : Pubkey} {before after : ChainAcct}
    (hAt : AcctAt P c k) (hPre : c.accts k = some before) (hPost : c'.accts k = some after)
    (d : AcctDelta Extra before after) : AcctAt P c' k :=
  ⟨after, hPost, d.preserves hData hExtra (hAt.unique hPre)⟩

theorem AcctAt.mono {P Q : ChainAcct → Prop} (h : ∀ a, P a → Q a)
    {c : Chain} {k : Pubkey} (hAt : AcctAt P c k) : AcctAt Q c k := by
  obtain ⟨a, hLk, hp⟩ := hAt
  exact ⟨a, hLk, h a hp⟩

/-- Two accounts in the same `Chain` with different data lengths must reside at distinct keys. -/
theorem key_ne_of_data_size_ne {c : Chain} {k1 k2 : Pubkey} {a1 a2 : ChainAcct}
    (h1 : c.accts k1 = some a1) (h2 : c.accts k2 = some a2)
    (hne : a1.data.size ≠ a2.data.size) : k1 ≠ k2 := by
  intro heq
  subst heq
  have ha : a1 = a2 := Option.some.inj (h1.symm.trans h2)
  exact hne (congrArg (fun a => a.data.size) ha)

/-- Two accounts in the same `Chain` with different runtime owners must reside at distinct keys. -/
theorem key_ne_of_owner_ne {c : Chain} {k1 k2 : Pubkey} {a1 a2 : ChainAcct}
    (h1 : c.accts k1 = some a1) (h2 : c.accts k2 = some a2)
    (hne : a1.owner ≠ a2.owner) : k1 ≠ k2 := by
  intro heq
  subst heq
  have ha : a1 = a2 := Option.some.inj (h1.symm.trans h2)
  exact hne (congrArg ChainAcct.owner ha)

/-- Two accounts in the same `Chain` with different byte values at offset `off` (e.g., different
    account discriminators/tags) must reside at distinct keys. -/
theorem key_ne_of_byte_ne {c : Chain} {k1 k2 : Pubkey} {a1 a2 : ChainAcct} {off : Nat}
    (h1 : c.accts k1 = some a1) (h2 : c.accts k2 = some a2)
    (hne : byteArrayRead a1.data off ≠ byteArrayRead a2.data off) : k1 ≠ k2 := by
  intro heq
  subst heq
  have ha : a1 = a2 := Option.some.inj (h1.symm.trans h2)
  exact hne (congrArg (fun a => byteArrayRead a.data off) ha)

/-- Two `AcctAt` predicates implying incompatible data sizes cannot coexist at the same key. -/
theorem AcctAt.key_ne_of_data_size_ne {P1 P2 : ChainAcct → Prop} {c : Chain} {k1 k2 : Pubkey}
    (h1 : AcctAt P1 c k1) (h2 : AcctAt P2 c k2)
    (hne : ∀ a1 a2, P1 a1 → P2 a2 → a1.data.size ≠ a2.data.size) : k1 ≠ k2 := by
  obtain ⟨a1, lk1, p1⟩ := h1
  obtain ⟨a2, lk2, p2⟩ := h2
  exact OwnerNiAuto.key_ne_of_data_size_ne lk1 lk2 (hne a1 a2 p1 p2)

end AcctDeltas

/-! ### 2. Read-Only & Unmodified-Account Chain Readback -/

section ChainReadOnly

/-- Per-transaction owner-scoped disjointness premise: either `ownerKey` did not sign, or
    `targetKey` is not writable in `metas`. -/
def TxDisjointFromAcct (targetKey : Pubkey) (metas : List TxAccMeta)
    (signers : List Pubkey) (ownerKey : Pubkey) : Prop :=
  ownerKey ∉ signers ∨ ∀ m ∈ metas, m.isWritable = true → m.key ≠ targetKey

theorem metaIsWritable_false_of_forall {metas : List TxAccMeta} {k : Pubkey}
    (hRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ k) :
    metaIsWritable metas k = false := by
  unfold metaIsWritable
  refine Bool.eq_false_iff.mpr fun hAny => ?_
  obtain ⟨m, hm, hEq⟩ := List.any_eq_true.mp hAny
  obtain ⟨hKey, hWr⟩ := Bool.and_eq_true_iff.mp hEq
  exact hRO m hm hWr (eq_of_beq hKey)

theorem commitTx_readOnly_of_forall (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) {k : Pubkey}
    (hRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ k) :
    (commitTx c metas signers sPost).accts k = c.accts k :=
  commitTx_readOnly_eq c metas signers sPost (metaIsWritable_false_of_forall hRO)

theorem executeChainTxnWithCpi_readOnly_eq (c : Chain) (progId : Pubkey)
    (prog : SvmProgram) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) {k : Pubkey}
    (hRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ k) :
    (executeChainTxnWithCpi c progId prog metas signers ix hCpi).accts k = c.accts k := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => rfl
  | ok v post =>
    cases v
    exact commitTx_readOnly_of_forall c metas signers post hRO

theorem executeChainTxn_readOnly_eq (c : Chain) (progId : Pubkey)
    (prog : SvmProgram) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) {k : Pubkey}
    (hRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ k) :
    (executeChainTxn c progId prog metas signers ix).accts k = c.accts k :=
  executeChainTxnWithCpi_readOnly_eq c progId prog metas signers ix defaultCpiHandler hRO

theorem executeChainTxnWithCpi_slot_eq (c : Chain) (progId : Pubkey)
    (prog : SvmProgram) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) :
    (executeChainTxnWithCpi c progId prog metas signers ix hCpi).slot = c.slot := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => rfl
  | ok v post =>
    cases v
    unfold commitTx
    rfl

theorem executeChainTxn_slot_eq (c : Chain) (progId : Pubkey)
    (prog : SvmProgram) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) :
    (executeChainTxn c progId prog metas signers ix).slot = c.slot :=
  executeChainTxnWithCpi_slot_eq c progId prog metas signers ix defaultCpiHandler

theorem acctOrEmpty_eq_of_accts_eq {c c' : Chain} {k : Pubkey}
    (hEq : c'.accts k = c.accts k) : c'.acctOrEmpty k = c.acctOrEmpty k := by
  unfold Chain.acctOrEmpty
  rw [hEq]

theorem acctOrEmpty_data_eq_of_lookup {c c' : Chain} {k : Pubkey} {a a' : ChainAcct}
    (h1 : c.accts k = some a) (h2 : c'.accts k = some a') (hData : a'.data = a.data) :
    (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup h1, AgaveAuto.acctOrEmpty_eq_of_lookup h2, hData]

theorem readU64_eq_of_accts_eq {c c' : Chain} {k : Pubkey} (off : Nat)
    (hEq : c'.accts k = c.accts k) :
    byteArrayReadU64 (c'.acctOrEmpty k).data off =
      byteArrayReadU64 (c.acctOrEmpty k).data off := by
  rw [acctOrEmpty_eq_of_accts_eq hEq]

theorem readPubkey_eq_of_accts_eq {c c' : Chain} {k : Pubkey} (off : Nat)
    (hEq : c'.accts k = c.accts k) :
    byteArrayReadPubkey (c'.acctOrEmpty k).data off =
      byteArrayReadPubkey (c.acctOrEmpty k).data off := by
  rw [acctOrEmpty_eq_of_accts_eq hEq]

theorem codec_readBytes_eq_of_accts_eq {α : Type} (codec : TypedStructCodec α)
    {c c' : Chain} {k : Pubkey} (hEq : c'.accts k = c.accts k) :
    codec.readBytes (c'.acctOrEmpty k).data = codec.readBytes (c.acctOrEmpty k).data :=
  congrArg (fun a => codec.readBytes a.data) (acctOrEmpty_eq_of_accts_eq hEq)

/-- Foreign programs (`extProgId ≠ progId`) can only credit lamports on `progId`-owned accounts,
    preserving `data`, `owner`, `executable`, and `key`. -/
theorem externalTx_lamportCreditOnly {progId extProgId : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c c' : Chain} {k : Pubkey} {before : ChainAcct}
    (hNe : extProgId ≠ progId)
    (hExt : PlainExternalIxStep extProgId isOffCurve isProgPda allowedSigners c c')
    (hLk : c.accts k = some before) (hOwn : before.owner = progId) :
    ∃ after, c'.accts k = some after ∧ LamportCreditOnly before after ∧
      after = { before with lamports := after.lamports } := by
  obtain ⟨lam', hMono, hPost⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt.toAgaveExternalIxStep hLk hOwn
  exact ⟨{ before with lamports := lam' }, hPost,
    ⟨rfl, rfl, rfl, rfl, UInt64.le_iff_toNat_le.mpr hMono⟩, rfl⟩

/-- Any foreign-program transaction preserves any data/owner-determined `AcctAt P` predicate on
    `progId`-owned accounts. -/
theorem externalTx_preserves_acctAt {progId extProgId : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {P : ChainAcct → Prop}
    (hOwn : ∀ a, P a → a.owner = progId)
    (hData : ∀ {a b}, DataOwnerEq a b → P a → P b)
    {c c' : Chain} {k : Pubkey}
    (hNe : extProgId ≠ progId)
    (hExt : PlainExternalIxStep extProgId isOffCurve isProgPda allowedSigners c c')
    (hAt : AcctAt P c k) : AcctAt P c' k := by
  obtain ⟨before, hLk, hP⟩ := hAt
  obtain ⟨after, hPost, hCred, _⟩ := externalTx_lamportCreditOnly hNe hExt hLk (hOwn before hP)
  exact ⟨after, hPost, hData hCred.toDataOwnerEq hP⟩

end ChainReadOnly

/-! ### 3. Concrete `Type`-Valued `OwnerScopedAgaveStep` & `OwnerScopedAgaveHistory` -/

section OwnerScopedHistory

/-- Protocol-agnostic configuration for a Solana program's Agave world. -/
structure AgaveWorldCfg where
  progId : Pubkey
  prog : SvmProgram
  isOffCurve : IsOffCurvePda
  isProgPda : Pubkey → Prop
  allowedSigners : Pubkey → Prop
  allowedInboundPdas : Pubkey → Prop
  matcherIxGuard : ByteArray → Prop := fun _ => True
  cpiExtra : VerifyCpiHandler → Prop
  defaultCpiExtra : cpiExtra defaultCpiHandler

/-- Concrete data-valued (`Type`) owner-scoped Agave transition step, avoiding `Prop` proof
    irrelevance while covering ticks, foreign-program transactions, top-level transactions,
    inbound CPI, and arbitrary Agave external-callee/matcher transactions. -/
inductive OwnerScopedAgaveStep (cfg : AgaveWorldCfg) (ownerKey targetKey : Pubkey) :
    Chain → Chain → List Pubkey → Type where
  | tick {c c' : Chain}
      (hSlot : c.slot.toNat ≤ c'.slot.toNat) (hAccts : c'.accts = c.accts) :
      OwnerScopedAgaveStep cfg ownerKey targetKey c c' []
  | externalTx {c c' : Chain} (extProgId : Pubkey)
      (hNe : extProgId ≠ cfg.progId)
      (hExt : PlainExternalIxStep extProgId cfg.isOffCurve cfg.isProgPda cfg.allowedSigners c c') :
      OwnerScopedAgaveStep cfg ownerKey targetKey c c' []
  | targetTx {c c' : Chain} (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c metas signers ix)
      (hSign : ∀ k ∈ signers, cfg.allowedSigners k ∧ ¬ cfg.isOffCurve k)
      (hEq : c' = executeChainTxn c cfg.progId cfg.prog metas signers ix)
      (hScope : TxDisjointFromAcct targetKey metas signers ownerKey) :
      OwnerScopedAgaveStep cfg ownerKey targetKey c c' signers
  | inboundCpi {c c' : Chain} (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c metas signers ix)
      (hSign : ExtendedSignerOk cfg.isOffCurve cfg.allowedSigners cfg.allowedInboundPdas signers)
      (hEq : c' = executeChainTxn c cfg.progId cfg.prog metas signers ix)
      (hScope : TxDisjointFromAcct targetKey metas signers ownerKey) :
      OwnerScopedAgaveStep cfg ownerKey targetKey c c' signers
  | matcherTx {c c' : Chain} (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (hPol : CpiPolicyAgave cfg.progId hCpi)
      (hExtra : cfg.cpiExtra hCpi) (hGuard : cfg.matcherIxGuard ix)
      (hB : AgaveTxBounds c metas signers ix)
      (hSign : ExtendedSignerOk cfg.isOffCurve cfg.allowedSigners cfg.allowedInboundPdas signers)
      (hEq : c' = executeChainTxnWithCpi c cfg.progId cfg.prog metas signers ix hCpi)
      (hScope : TxDisjointFromAcct targetKey metas signers ownerKey) :
      OwnerScopedAgaveStep cfg ownerKey targetKey c c' signers

/-- Erase a concrete `OwnerScopedAgaveStep` to its underlying `ProgramAgaveStep`. -/
theorem OwnerScopedAgaveStep.toProgramAgaveStep {cfg : AgaveWorldCfg} {ownerKey targetKey : Pubkey}
    {c c' : Chain} {signers : List Pubkey}
    (step : OwnerScopedAgaveStep cfg ownerKey targetKey c c' signers) :
    ProgramAgaveStep cfg.progId cfg.prog cfg.isOffCurve cfg.isProgPda
      cfg.allowedSigners cfg.allowedInboundPdas cfg.matcherIxGuard c c' signers := by
  cases step with
  | tick hSlot hAccts => exact ProgramAgaveStep.tick hSlot hAccts
  | externalTx extProgId hNe hExt => exact ProgramAgaveStep.externalTx extProgId hNe hExt
  | targetTx metas signers ix hB hSign hEq _ =>
    subst hEq
    exact ProgramAgaveStep.targetTx c metas signers ix hB hSign
  | inboundCpi metas signers ix hB hSign hEq _ =>
    subst hEq
    exact ProgramAgaveStep.inboundCpi c metas signers ix hB hSign
  | matcherTx metas signers ix hCpi hPol _ hGuard hB hSign hEq _ =>
    subst hEq
    exact ProgramAgaveStep.matcherTx c metas signers ix hCpi hPol hGuard hB hSign

/-- Slot monotonicity across every `OwnerScopedAgaveStep`. -/
theorem OwnerScopedAgaveStep.slot_mono {cfg : AgaveWorldCfg} {ownerKey targetKey : Pubkey}
    {c c' : Chain} {signers : List Pubkey}
    (step : OwnerScopedAgaveStep cfg ownerKey targetKey c c' signers) :
    c.slot.toNat ≤ c'.slot.toNat :=
  step.toProgramAgaveStep.slot_mono

/-- Concrete data-valued (`Type`) finite history of `OwnerScopedAgaveStep`s. -/
inductive OwnerScopedAgaveHistory (cfg : AgaveWorldCfg) (ownerKey targetKey : Pubkey) :
    Chain → Chain → Type where
  | refl (c : Chain) : OwnerScopedAgaveHistory cfg ownerKey targetKey c c
  | step {c0 c1 c2 : Chain} {signers : List Pubkey}
      (hist : OwnerScopedAgaveHistory cfg ownerKey targetKey c0 c1)
      (st : OwnerScopedAgaveStep cfg ownerKey targetKey c1 c2 signers) :
      OwnerScopedAgaveHistory cfg ownerKey targetKey c0 c2

/-- Number of steps in a concrete `OwnerScopedAgaveHistory`. -/
def OwnerScopedAgaveHistory.length {cfg : AgaveWorldCfg} {ownerKey targetKey : Pubkey}
    {c0 c1 : Chain} : OwnerScopedAgaveHistory cfg ownerKey targetKey c0 c1 → Nat
  | .refl _ => 0
  | .step hist _ => hist.length + 1

/-- Concatenate two concrete `OwnerScopedAgaveHistory` traces. -/
def OwnerScopedAgaveHistory.trans {cfg : AgaveWorldCfg} {ownerKey targetKey : Pubkey}
    {c0 c1 c2 : Chain} (h1 : OwnerScopedAgaveHistory cfg ownerKey targetKey c0 c1)
    (h2 : OwnerScopedAgaveHistory cfg ownerKey targetKey c1 c2) :
    OwnerScopedAgaveHistory cfg ownerKey targetKey c0 c2 :=
  match h2 with
  | .refl _ => h1
  | .step rest st => .step (h1.trans rest) st

theorem OwnerScopedAgaveHistory.slot_mono {cfg : AgaveWorldCfg} {ownerKey targetKey : Pubkey}
    {c0 c1 : Chain} (hist : OwnerScopedAgaveHistory cfg ownerKey targetKey c0 c1) :
    c0.slot.toNat ≤ c1.slot.toNat := by
  induction hist with
  | refl => exact Nat.le_refl _
  | step _ st ih => exact Nat.le_trans ih st.slot_mono

/-- Single-obligation preservation lift across `executeChainTxnWithCpi` under `TxDisjointFromAcct`. -/
theorem executeChainTxnWithCpi_preserves_scoped {cfg : AgaveWorldCfg} {ownerKey targetKey : Pubkey}
    {P : ChainAcct → Prop} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hScope : TxDisjointFromAcct targetKey metas signers ownerKey)
    (hAt : AcctAt P c targetKey)
    (hDispatch : ∀ {post : SvmState},
      ownerKey ∉ signers →
      cfg.prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix cfg.progId hCpi) = .ok () post →
      AcctAt P (commitTx c metas signers post) targetKey) :
    AcctAt P (executeChainTxnWithCpi c cfg.progId cfg.prog metas signers ix hCpi) targetKey := by
  rcases hScope with hAbsent | hRO
  · unfold executeChainTxnWithCpi
    dsimp only
    cases hRun : cfg.prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix cfg.progId hCpi) with
    | err _ _ => exact hAt
    | ok v post =>
      cases v
      exact hDispatch hAbsent hRun
  · exact hAt.of_lookup_eq (executeChainTxnWithCpi_readOnly_eq c cfg.progId cfg.prog metas signers ix hCpi hRO)

/-- **Master Single-Obligation Step Preservation**: lifts a single per-dispatch preservation theorem
    (assuming `ownerKey ∉ signers`) to all 5 constructors of `OwnerScopedAgaveStep`. -/
theorem ownerScopedAgaveStep_preserves {cfg : AgaveWorldCfg} {ownerKey targetKey : Pubkey}
    {P : ChainAcct → Prop}
    (hOwn : ∀ a, P a → a.owner = cfg.progId)
    (hData : ∀ {a b}, DataOwnerEq a b → P a → P b)
    (hDispatch : ∀ {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      {hCpi : VerifyCpiHandler} {post : SvmState},
      AcctAt P c targetKey →
      ownerKey ∉ signers →
      AgaveTxBounds c metas signers ix →
      CpiPolicyAgave cfg.progId hCpi →
      cfg.cpiExtra hCpi →
      cfg.prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix cfg.progId hCpi) = .ok () post →
      AcctAt P (commitTx c metas signers post) targetKey)
    {c c' : Chain} {signers : List Pubkey}
    (step : OwnerScopedAgaveStep cfg ownerKey targetKey c c' signers)
    (hAt : AcctAt P c targetKey) : AcctAt P c' targetKey := by
  cases step with
  | tick _ hAccts => exact hAt.of_accts_eq hAccts
  | externalTx _ hNe hExt => exact externalTx_preserves_acctAt hOwn hData hNe hExt hAt
  | targetTx metas sg ix hB _ hEq hScope =>
    subst hEq
    exact executeChainTxnWithCpi_preserves_scoped hScope hAt
      (fun hAbs hRun => hDispatch hAt hAbs hB
        (defaultCpiHandler_satisfies_cpiPolicyAgave cfg.progId) cfg.defaultCpiExtra hRun)
  | inboundCpi metas sg ix hB _ hEq hScope =>
    subst hEq
    exact executeChainTxnWithCpi_preserves_scoped hScope hAt
      (fun hAbs hRun => hDispatch hAt hAbs hB
        (defaultCpiHandler_satisfies_cpiPolicyAgave cfg.progId) cfg.defaultCpiExtra hRun)
  | matcherTx metas sg ix hCpi hPol hExtra _ hB _ hEq hScope =>
    subst hEq
    exact executeChainTxnWithCpi_preserves_scoped hScope hAt
      (fun hAbs hRun => hDispatch hAt hAbs hB hPol hExtra hRun)

/-- **Master Single-Obligation History Preservation**: lifts a single per-dispatch preservation
    theorem across any finite `OwnerScopedAgaveHistory`. -/
theorem ownerScopedAgaveHistory_preserves {cfg : AgaveWorldCfg} {ownerKey targetKey : Pubkey}
    {P : ChainAcct → Prop}
    (hOwn : ∀ a, P a → a.owner = cfg.progId)
    (hData : ∀ {a b}, DataOwnerEq a b → P a → P b)
    (hDispatch : ∀ {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      {hCpi : VerifyCpiHandler} {post : SvmState},
      AcctAt P c targetKey →
      ownerKey ∉ signers →
      AgaveTxBounds c metas signers ix →
      CpiPolicyAgave cfg.progId hCpi →
      cfg.cpiExtra hCpi →
      cfg.prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix cfg.progId hCpi) = .ok () post →
      AcctAt P (commitTx c metas signers post) targetKey)
    {c0 c1 : Chain}
    (hist : OwnerScopedAgaveHistory cfg ownerKey targetKey c0 c1)
    (hAt : AcctAt P c0 targetKey) : AcctAt P c1 targetKey := by
  induction hist with
  | refl => exact hAt
  | step _ st ih => exact ownerScopedAgaveStep_preserves hOwn hData hDispatch st ih

/-- Single-obligation delta lift across `executeChainTxnWithCpi` under `TxDisjointFromAcct`. -/
theorem executeChainTxnWithCpi_delta_scoped {cfg : AgaveWorldCfg} {ownerKey targetKey : Pubkey}
    {Extra : ChainAcct → ChainAcct → Prop} {P : ChainAcct → Prop}
    (hData : ∀ {a b}, DataOwnerEq a b → P a → P b)
    (hExtraPres : ∀ {a b}, Extra a b → P a → P b)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {pre : ChainAcct}
    (hAt : AcctAt P c targetKey) (hLk : c.accts targetKey = some pre)
    (hScope : TxDisjointFromAcct targetKey metas signers ownerKey)
    (hDispatch : ∀ {post : SvmState},
      ownerKey ∉ signers →
      cfg.prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix cfg.progId hCpi) = .ok () post →
      ∃ after, (commitTx c metas signers post).accts targetKey = some after ∧
        AcctDelta Extra pre after) :
    ∃ after, (executeChainTxnWithCpi c cfg.progId cfg.prog metas signers ix hCpi).accts targetKey =
        some after ∧
      AcctDelta Extra pre after ∧
      AcctAt P (executeChainTxnWithCpi c cfg.progId cfg.prog metas signers ix hCpi) targetKey := by
  rcases hScope with hAbsent | hRO
  · unfold executeChainTxnWithCpi
    dsimp only
    cases hRun : cfg.prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix cfg.progId hCpi) with
    | err _ _ => exact ⟨pre, hLk, .stutter rfl, hAt⟩
    | ok v post =>
      cases v
      obtain ⟨after, hPost, hDelta⟩ := hDispatch hAbsent hRun
      exact ⟨after, hPost, hDelta, hAt.of_delta hData hExtraPres hLk hPost hDelta⟩
  · have hEq := executeChainTxnWithCpi_readOnly_eq c cfg.progId cfg.prog metas signers ix hCpi hRO
    exact ⟨pre, hEq.trans hLk, .stutter rfl, hAt.of_lookup_eq hEq⟩

/-- **Master Single-Obligation Step Delta Lift**: produces an exact `AcctDelta Extra` witness and
    post-state `AcctAt P` across all 5 constructors of `OwnerScopedAgaveStep`. -/
theorem ownerScopedAgaveStep_delta {cfg : AgaveWorldCfg} {ownerKey targetKey : Pubkey}
    {Extra : ChainAcct → ChainAcct → Prop} {P : ChainAcct → Prop}
    (hOwn : ∀ a, P a → a.owner = cfg.progId)
    (hData : ∀ {a b}, DataOwnerEq a b → P a → P b)
    (hExtraPres : ∀ {a b}, Extra a b → P a → P b)
    (hDispatch : ∀ {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      {hCpi : VerifyCpiHandler} {pre : ChainAcct} {post : SvmState},
      AcctAt P c targetKey →
      c.accts targetKey = some pre →
      ownerKey ∉ signers →
      AgaveTxBounds c metas signers ix →
      CpiPolicyAgave cfg.progId hCpi →
      cfg.cpiExtra hCpi →
      cfg.prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix cfg.progId hCpi) = .ok () post →
      ∃ after, (commitTx c metas signers post).accts targetKey = some after ∧
        AcctDelta Extra pre after)
    {c c' : Chain} {signers : List Pubkey} {pre : ChainAcct}
    (step : OwnerScopedAgaveStep cfg ownerKey targetKey c c' signers)
    (hAt : AcctAt P c targetKey) (hLk : c.accts targetKey = some pre) :
    ∃ after, c'.accts targetKey = some after ∧ AcctDelta Extra pre after ∧ AcctAt P c' targetKey := by
  cases step with
  | tick _ hAccts =>
    exact ⟨pre, (congrFun hAccts targetKey).trans hLk, .stutter rfl, hAt.of_accts_eq hAccts⟩
  | externalTx _ hNe hExt =>
    have hP : P pre := hAt.unique hLk
    obtain ⟨after, hPost, hCred, _⟩ := externalTx_lamportCreditOnly hNe hExt hLk (hOwn pre hP)
    exact ⟨after, hPost, .lamportCreditOnly hCred, hAt.of_lamportCreditOnly hData hLk hPost hCred⟩
  | targetTx metas sg ix hB _ hEq hScope =>
    subst hEq
    exact executeChainTxnWithCpi_delta_scoped hData hExtraPres hAt hLk hScope
      (fun hAbs hRun => hDispatch hAt hLk hAbs hB
        (defaultCpiHandler_satisfies_cpiPolicyAgave cfg.progId) cfg.defaultCpiExtra hRun)
  | inboundCpi metas sg ix hB _ hEq hScope =>
    subst hEq
    exact executeChainTxnWithCpi_delta_scoped hData hExtraPres hAt hLk hScope
      (fun hAbs hRun => hDispatch hAt hLk hAbs hB
        (defaultCpiHandler_satisfies_cpiPolicyAgave cfg.progId) cfg.defaultCpiExtra hRun)
  | matcherTx metas sg ix hCpi hPol hExtra _ hB _ hEq hScope =>
    subst hEq
    exact executeChainTxnWithCpi_delta_scoped hData hExtraPres hAt hLk hScope
      (fun hAbs hRun => hDispatch hAt hLk hAbs hB hPol hExtra hRun)

/-- **Master Single-Obligation History Delta Lift**: composes per-step `AcctDelta Extra` witnesses
    into `AcctDeltaTrace Extra pre after` across arbitrary finite `OwnerScopedAgaveHistory`. -/
theorem ownerScopedAgaveHistory_delta {cfg : AgaveWorldCfg} {ownerKey targetKey : Pubkey}
    {Extra : ChainAcct → ChainAcct → Prop} {P : ChainAcct → Prop}
    (hOwn : ∀ a, P a → a.owner = cfg.progId)
    (hData : ∀ {a b}, DataOwnerEq a b → P a → P b)
    (hExtraPres : ∀ {a b}, Extra a b → P a → P b)
    (hDispatch : ∀ {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      {hCpi : VerifyCpiHandler} {pre : ChainAcct} {post : SvmState},
      AcctAt P c targetKey →
      c.accts targetKey = some pre →
      ownerKey ∉ signers →
      AgaveTxBounds c metas signers ix →
      CpiPolicyAgave cfg.progId hCpi →
      cfg.cpiExtra hCpi →
      cfg.prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix cfg.progId hCpi) = .ok () post →
      ∃ after, (commitTx c metas signers post).accts targetKey = some after ∧
        AcctDelta Extra pre after)
    {c0 c1 : Chain} {pre : ChainAcct}
    (hist : OwnerScopedAgaveHistory cfg ownerKey targetKey c0 c1)
    (hAt : AcctAt P c0 targetKey) (hLk : c0.accts targetKey = some pre) :
    ∃ after, c1.accts targetKey = some after ∧ AcctDeltaTrace Extra pre after ∧
      AcctAt P c1 targetKey := by
  induction hist with
  | refl => exact ⟨pre, hLk, .refl pre, hAt⟩
  | step _ st ih =>
    obtain ⟨mid, hMid, hTr, hAtMid⟩ := ih
    obtain ⟨after, hPost, hDelta, hAtPost⟩ :=
      ownerScopedAgaveStep_delta hOwn hData hExtraPres hDispatch st hAtMid hMid
    exact ⟨after, hPost, .step hTr hDelta, hAtPost⟩

end OwnerScopedHistory

/-! ### 4. `FieldSpan` / `AccountView` / `TxSlotBundle` Disjointness & Multi-Field Preservation -/

section FieldSpanDisjoint

/-- Two `FieldSpan`s with `f1.disjoint f2 = true` inside a valid `inAccMem` region satisfy
    `CpiBufAuto.Avoids` in both directions. -/
theorem fieldSpan_avoids {base sz : UInt64} {f1 f2 : FieldSpan}
    (hm : inAccMem base sz.toNat) (hd : f1.disjoint f2 = true)
    (h1 : f1.off.toNat + f1.size.toNat ≤ sz.toNat)
    (h2 : f2.off.toNat + f2.size.toNat ≤ sz.toNat) :
    Avoids (base + f1.off) f1.size (inSpan (base + f2.off) f2.size) := by
  have h1o : base.toNat + f1.off.toNat < 2 ^ 64 := by
    have := hm.2
    omega
  have h2o : base.toNat + f2.off.toNat < 2 ^ 64 := by
    have := hm.2
    omega
  have hDisj := FieldSpan.disjoint_sound hd h1o h2o
  intro x hx hw
  exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisj) hx hw

/-- Any `FieldSpan` inside an `inAccMem` region has a valid non-wrapping `SpanValid` above stack. -/
theorem fieldSpan_spanValid {base sz : UInt64} {f : FieldSpan}
    (hm : inAccMem base sz.toNat) (hf : f.off.toNat + f.size.toNat ≤ sz.toNat) :
    SpanValid (base + f.off) f.size := by
  have hAdd := hm.add_toNat (off := f.off) (by omega)
  have h1 := hm.1
  have h2 := hm.2
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩

/-- If `MemStackOr s t W` avoids `FieldSpan f`, then `AccMemUnchanged` holds on `f`. -/
theorem fieldSpan_unchanged {base sz : UInt64} {f : FieldSpan} {s t : SvmState} {W : Ptr → Prop}
    (hm : inAccMem base sz.toNat) (hf : f.off.toNat + f.size.toNat ≤ sz.toNat)
    (hFrame : MemStackOr s t W) (hAv : Avoids (base + f.off) f.size W) :
    AccMemUnchanged s t (base + f.off) f.size :=
  hFrame.accMemUnchanged (fieldSpan_spanValid hm hf) hAv

/-- Readback of an 8-byte `FieldSpan` is preserved across `MemStackOr` when `W` avoids it. -/
theorem fieldSpan_readU64_eq {base sz : UInt64} {f : FieldSpan} {s t : SvmState} {W : Ptr → Prop}
    (hm : inAccMem base sz.toNat) (hsz : f.size = 8)
    (hf : f.off.toNat + 8 ≤ sz.toNat)
    (hFrame : MemStackOr s t W) (hAv : Avoids (base + f.off) 8 W) :
    t.readU64 (base + f.off) = s.readU64 (base + f.off) := by
  have hSv : SpanValid (base + f.off) 8 := by
    have hF : f.off.toNat + f.size.toNat ≤ sz.toNat := by
      rw [hsz]
      exact hf
    have h := fieldSpan_spanValid hm hF
    rwa [hsz] at h
  exact (readU64_eq_of_memEqRange (Nat.le_of_lt hSv.2) (hFrame.accMemUnchanged hSv hAv)).symm

/-- Readback of a 32-byte pubkey `FieldSpan` is preserved across `MemStackOr` when `W` avoids it. -/
theorem fieldSpan_readPubkey_eq {base sz : UInt64} {f : FieldSpan} {s t : SvmState} {W : Ptr → Prop}
    (hm : inAccMem base sz.toNat) (hsz : f.size = 32)
    (hf : f.off.toNat + 32 ≤ sz.toNat)
    (hFrame : MemStackOr s t W) (hAv : Avoids (base + f.off) 32 W) :
    readPubkey t (base + f.off) = readPubkey s (base + f.off) := by
  have hSv : SpanValid (base + f.off) 32 := by
    have hF : f.off.toNat + f.size.toNat ≤ sz.toNat := by
      rw [hsz]
      exact hf
    have h := fieldSpan_spanValid hm hF
    rwa [hsz] at h
  exact (readPubkey_eq_of_memEqRange (Nat.le_of_lt hSv.2) (hFrame.accMemUnchanged hSv hAv)).symm

/-- Writing to a disjoint `FieldSpan f2` preserves a `readU64` at `f1`. -/
theorem fieldSpan_readU64_disjoint {base sz : UInt64} {f1 f2 : FieldSpan}
    {s t : SvmState}
    (hm : inAccMem base sz.toNat) (hd : f1.disjoint f2 = true) (hsz1 : f1.size = 8)
    (h1 : f1.off.toNat + 8 ≤ sz.toNat) (h2 : f2.off.toNat + f2.size.toNat ≤ sz.toNat)
    (hFrame : MemStackOr s t (inSpan (base + f2.off) f2.size)) :
    t.readU64 (base + f1.off) = s.readU64 (base + f1.off) := by
  have hAv : Avoids (base + f1.off) 8 (inSpan (base + f2.off) f2.size) := by
    have hF1 : f1.off.toNat + f1.size.toNat ≤ sz.toNat := by
      rw [hsz1]
      exact h1
    have h := fieldSpan_avoids hm hd hF1 h2
    rwa [hsz1] at h
  exact fieldSpan_readU64_eq hm hsz1 h1 hFrame hAv

/-- Writing to a disjoint `FieldSpan f2` preserves a `readPubkey` at `f1`. -/
theorem fieldSpan_readPubkey_disjoint {base sz : UInt64} {f1 f2 : FieldSpan}
    {s t : SvmState}
    (hm : inAccMem base sz.toNat) (hd : f1.disjoint f2 = true) (hsz1 : f1.size = 32)
    (h1 : f1.off.toNat + 32 ≤ sz.toNat) (h2 : f2.off.toNat + f2.size.toNat ≤ sz.toNat)
    (hFrame : MemStackOr s t (inSpan (base + f2.off) f2.size)) :
    readPubkey t (base + f1.off) = readPubkey s (base + f1.off) := by
  have hAv : Avoids (base + f1.off) 32 (inSpan (base + f2.off) f2.size) := by
    have hF1 : f1.off.toNat + f1.size.toNat ≤ sz.toNat := by
      rw [hsz1]
      exact h1
    have h := fieldSpan_avoids hm hd hF1 h2
    rwa [hsz1] at h
  exact fieldSpan_readPubkey_eq hm hsz1 h1 hFrame hAv

/-- Upgrade any `TxSlotBundle` to an all-non-duplicate bundle once every slot `i : Fin n` has
    `ABI.nonDupMarker` at byte 0 of `b.slotPtr i.val` in `serializeTxWithCpi`. -/
theorem nonDup_of_slot_marker {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n}
    (hMk : (serializeTxWithCpi c metas signers ix pid hCpi).readU8 (b.slotPtr i.val) =
      ABI.nonDupMarker) :
    ((txAccSpecs c metas signers)[i.val]'(by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le i.isLt b.hLen)).isDup = false := by
  rw [serializeTxWithCpi_readU8] at hMk
  exact nonDup_of_marker_on_validInput b.validInput
    (by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      exact Nat.lt_of_lt_of_le i.isLt b.hLen) hMk

/-- Construct an all-non-duplicate `TxSlotBundle` from a uniform marker hypothesis across `Fin n`,
    eliminating manual per-slot `rcases` enumerations. -/
noncomputable def mkAllNonDupBundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix pid n)
    (hMk : ∀ i : Fin n,
      (serializeTxWithCpi c metas signers ix pid hCpi).readU8 (b.slotPtr i.val) =
        ABI.nonDupMarker) :
    TxSlotBundle c metas signers ix pid n :=
  { hB := b.hB
    hLen := b.hLen
    nonDup := fun _ => true
    hNonDup := fun i _ => nonDup_of_slot_marker b (hMk i) }

theorem mkAllNonDupBundle_nonDup {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix pid n)
    (hMk : ∀ i : Fin n,
      (serializeTxWithCpi c metas signers ix pid hCpi).readU8 (b.slotPtr i.val) =
        ABI.nonDupMarker)
    (i : Fin n) :
    (mkAllNonDupBundle b hMk).nonDup i = true :=
  rfl

theorem mkAllNonDupBundle_slotPtr {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix pid n)
    (hMk : ∀ i : Fin n,
      (serializeTxWithCpi c metas signers ix pid hCpi).readU8 (b.slotPtr i.val) =
        ABI.nonDupMarker)
    (k : Nat) :
    (mkAllNonDupBundle b hMk).slotPtr k = b.slotPtr k :=
  rfl

theorem mkAllNonDupBundle_dataPtr {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix pid n)
    (hMk : ∀ i : Fin n,
      (serializeTxWithCpi c metas signers ix pid hCpi).readU8 (b.slotPtr i.val) =
        ABI.nonDupMarker)
    (k : Nat) :
    (mkAllNonDupBundle b hMk).dataPtr k = b.dataPtr k :=
  rfl

/-- Any two distinct non-duplicate slots in a `TxSlotBundle` have disjoint data spans. -/
theorem bundle_disjoint_data {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {i j : Fin n}
    (hne : i ≠ j) (ndi : b.nonDup i = true) (ndj : b.nonDup j = true)
    {wi wj : UInt64}
    (hwi : wi.toNat ≤ (b.acct i).data.size) (hwj : wj.toNat ≤ (b.acct j).data.size) :
    spansDisjoint (b.dataPtr i.val) wi (b.dataPtr j.val) wj :=
  FrameAuto.slots_disjoint
    (FrameAuto.slot_data_span ndi (Nat.le_trans hwi (Nat.le_add_right _ _)))
    (FrameAuto.slot_data_span ndj (Nat.le_trans hwj (Nat.le_add_right _ _)))
    hne ndi ndj

/-- Preserving a `UInt64` field at offset `off` inside a clean non-duplicate slot `i` across any
    `MemStackOr` step whose dirty list excludes `i`. -/
theorem bundle_clean_field_u64 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n} {dirty : List (Fin n)}
    (ndi : b.nonDup i = true) (hclean : i ∉ dirty) {off : UInt64}
    (hfit : off.toNat + 8 ≤ (b.acct i).data.size)
    {s t : SvmState} (hf : MemStackOr s t (TxCommitFrame.dirtyData b dirty)) :
    t.readU64 (b.dataPtr i.val + off) = s.readU64 (b.dataPtr i.val + off) := by
  have hWithin : FrameAuto.WithinSlot b i (b.dataPtr i.val + off) 8 :=
    FrameAuto.slot_data_subspan ndi (by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega)
  have hSv : SpanValid (b.dataPtr i.val + off) 8 := FrameAuto.slot_spanValid hWithin ndi
  exact (readU64_eq_of_memEqRange (Nat.le_of_lt hSv.2)
    (AgaveAuto.cleanSlot_unchanged hf hWithin ndi hclean)).symm

/-- Preserving a `Pubkey` field at offset `off` inside a clean non-duplicate slot `i` across any
    `MemStackOr` step whose dirty list excludes `i`. -/
theorem bundle_clean_field_pubkey {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n} {dirty : List (Fin n)}
    (ndi : b.nonDup i = true) (hclean : i ∉ dirty) {off : UInt64}
    (hfit : off.toNat + 32 ≤ (b.acct i).data.size)
    {s t : SvmState} (hf : MemStackOr s t (TxCommitFrame.dirtyData b dirty)) :
    readPubkey t (b.dataPtr i.val + off) = readPubkey s (b.dataPtr i.val + off) := by
  have hWithin : FrameAuto.WithinSlot b i (b.dataPtr i.val + off) 32 :=
    FrameAuto.slot_data_subspan ndi (by
      have h32 : (32 : UInt64).toNat = 32 := rfl
      omega)
  have hSv : SpanValid (b.dataPtr i.val + off) 32 := FrameAuto.slot_spanValid hWithin ndi
  exact (readPubkey_eq_of_memEqRange (Nat.le_of_lt hSv.2)
    (AgaveAuto.cleanSlot_unchanged hf hWithin ndi hclean)).symm

/-- Preserving a `UInt8` field at offset `off` inside a clean non-duplicate slot `i` across any
    `MemStackOr` step whose dirty list excludes `i`. -/
theorem bundle_clean_field_u8 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n} {dirty : List (Fin n)}
    (ndi : b.nonDup i = true) (hclean : i ∉ dirty) {off : UInt64}
    (hfit : off.toNat + 1 ≤ (b.acct i).data.size)
    {s t : SvmState} (hf : MemStackOr s t (TxCommitFrame.dirtyData b dirty)) :
    t.readU8 (b.dataPtr i.val + off) = s.readU8 (b.dataPtr i.val + off) := by
  have hWithin : FrameAuto.WithinSlot b i (b.dataPtr i.val + off) 1 :=
    FrameAuto.slot_data_subspan ndi (by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      omega)
  have hUnc := AgaveAuto.cleanSlot_unchanged hf hWithin ndi hclean
  have hMem : inSpan (b.dataPtr i.val + off) 1 (b.dataPtr i.val + off) := by
    unfold inSpan
    have h1 : (1 : UInt64).toNat = 1 := rfl
    omega
  exact (hUnc (b.dataPtr i.val + off) hMem).symm

end FieldSpanDisjoint

end LeanSVM.Verify.OwnerNiAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.OwnerNiAuto."
