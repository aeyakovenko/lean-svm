/-
  LeanSVM.Verify.World
  Shared multi-transaction Account-Database Solana world model (`ChainAcct`, `Chain`, `TxAccMeta`,
  `serializeTx`, `serializeTx_valid_input`, `serializeTx_isSigner_iff`, `commitTx`,
  `executeChainTxn`, `ChainStep`, `ChainTrace`, `chainTrace_preserves`, A5/C12),
  opcode dispatch combinators (`executeTxn`, `dispatchTag_preserves_of_handlers`,
  `parseAndDispatch_preserves`), AND generic token-ledger conservation + CPI bridge
  (`VaultLedgerTrace`, `vault_delta_eq_signed_transfers`,
   `vaultLedger_of_splTransferChecked_credit`, `vaultLedger_of_splTransferChecked_debit`, C13).

  Design discipline (strictly anti-circular & unforgeable):
  - Signer flags do NOT live in persistent `Chain` state; `serializeTx` computes `isSigner`
    freshly on EVERY transaction ONLY from the verified `signers` list (`∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k`).
  - `ValidSerializedInput` is a THEOREM (`serializeTx_valid_input`), not an assumed hypothesis.
  - `commitTx` writes back ALL writable accounts in `metas` from `sPost` (reaping any writable
    account with post-tx `lamports == 0` to `none` per Agave, and otherwise propagating both
    program-owned state and CPI-mutated SPL/System accounts across multi-tx traces), and
    `executeChainTxn` atomically reverts on `.err`.
  - Non-debit of PDA-owned SPL vaults under `externalTx` is DERIVED from SPL Token v1's
    authority rule + Ed25519 off-curve separation (`externalTx_pda_vault_non_debit`), NOT assumed!
  - Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.Cpi
import Std.Data.HashSet

namespace LeanSVM.Verify

/-! ### 1. Atomic Solana Transaction Execution & Opcode Dispatch (A5/C12) -/

/-- Execute one Solana transaction against entrypoint `prog` on serialized buffer `input`:
    commits `s'` on `.ok () s'`, and atomically reverts to `s` on `.err _ _`. -/
def executeTxn (prog : Ptr → SolanaM Unit) (input : Ptr) (s : SvmState) : SvmState :=
  match prog input s with
  | .ok () s' => s'
  | .err _ _  => s

/-- Atomic transaction invariant preservation: if every succeeding execution of `prog input`
    preserves `Inv`, then `executeTxn prog input` ALWAYS preserves `Inv` (including on error!). -/
theorem executeTxn_preserves {prog : Ptr → SolanaM Unit} {Inv : SvmState → Prop}
    (hOk : ∀ input s s', Inv s → prog input s = .ok () s' → Inv s')
    (input : Ptr) (s : SvmState) (hInv : Inv s) :
    Inv (executeTxn prog input s) := by
  unfold executeTxn
  cases h : prog input s with
  | err _ _ => exact hInv
  | ok u s' => cases u; exact hOk input s s' hInv h

/-- Generic opcode-dispatch combinator: looks up `tag` in `handlers` and executes the matching
    handler, failing with `unknownErr` if no handler matches. -/
def dispatchTag (handlers : List (UInt8 × SolanaM Unit)) (tag : UInt8)
    (unknownErr : UInt64 := Err.invalidInstructionData) : SolanaM Unit :=
  match handlers.find? (fun p => p.1 == tag) with
  | some (_, h) => h
  | none        => SolanaM.fail unknownErr

/-- **THEOREM (`dispatchTag_preserves_of_handlers`, A5/C12)**:
    If every handler `(t, h) ∈ handlers` preserves `Inv` on `.ok ()`, then `dispatchTag handlers tag`
    preserves `Inv` for EVERY `tag : UInt8` (including all unknown opcodes, which fail cleanly)! -/
theorem dispatchTag_preserves_of_handlers
    (handlers : List (UInt8 × SolanaM Unit))
    (Inv : SvmState → Prop)
    (hAll : ∀ entry ∈ handlers, ∀ s s', Inv s → entry.2 s = .ok () s' → Inv s')
    (tag : UInt8) (unknownErr : UInt64 := Err.invalidInstructionData)
    (s s' : SvmState) (hInv : Inv s)
    (hok : dispatchTag handlers tag unknownErr s = .ok () s') :
    Inv s' := by
  unfold dispatchTag at hok
  cases hf : handlers.find? (fun p => p.1 == tag) with
  | none => rw [hf] at hok; unfold SolanaM.fail at hok; cases hok
  | some entry =>
    rw [hf] at hok
    exact hAll entry (List.mem_of_find?_eq_some hf) s s' hInv hok

/-- Generic dispatch-preservation lemma for any program `prog` that parses an opcode `tag` via
    a pure parser `parseTag` and then dispatches via `dispatchTag`. -/
theorem parseAndDispatch_preserves
    (parseTag : Ptr → SolanaM UInt8)
    (hPure : ∀ input, PureM (parseTag input))
    (handlers : Ptr → List (UInt8 × SolanaM Unit))
    (Inv : SvmState → Prop)
    (hAll : ∀ input, ∀ entry ∈ handlers input, ∀ s s', Inv s → entry.2 s = .ok () s' → Inv s')
    (unknownErr : UInt64 := Err.invalidInstructionData)
    (input : Ptr) (s s' : SvmState) (hInv : Inv s)
    (hok : (do let tag ← parseTag input; dispatchTag (handlers input) tag unknownErr) s = .ok () s') :
    Inv s' := by
  rcases (bind_ok_iff _ _ () s s').mp hok with ⟨tag, s1, hp, hd⟩
  have hs1 : s1 = s := hPure input s tag s1 hp
  rw [hs1] at hd
  exact dispatchTag_preserves_of_handlers (handlers input) Inv (hAll input) tag unknownErr s s' hInv hd

/-! ### 2. Account-Database Solana World (`Chain`, `serializeTx`, `commitTx`, `ChainStep`, A5/C12) -/

deriving instance Hashable for Pubkey

instance instLawfulBEqPubkey : LawfulBEq Pubkey where
  eq_of_beq {a b} h := by
    rcases a with ⟨a0, a1, a2, a3⟩
    rcases b with ⟨b0, b1, b2, b3⟩
    simp only [BEq.beq, instBEqPubkey.beq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  rfl {a} := by
    rcases a with ⟨a0, a1, a2, a3⟩
    simp [BEq.beq, instBEqPubkey.beq]

/-- Safe total byte read from a `ByteArray` (zero outside bounds). -/
def byteArrayRead (ba : ByteArray) (i : Nat) : UInt8 :=
  if h : i < ba.size then ba[i] else 0

/-- Little-endian `UInt32` read from a `ByteArray` at byte offset `off`. -/
def byteArrayReadU32 (ba : ByteArray) (off : Nat) : UInt32 :=
  (byteArrayRead ba off).toUInt32 |||
  ((byteArrayRead ba (off + 1)).toUInt32 <<< 8) |||
  ((byteArrayRead ba (off + 2)).toUInt32 <<< 16) |||
  ((byteArrayRead ba (off + 3)).toUInt32 <<< 24)

/-- Little-endian `UInt64` read from a `ByteArray` at byte offset `off`. -/
def byteArrayReadU64 (ba : ByteArray) (off : Nat) : UInt64 :=
  (byteArrayReadU32 ba off).toUInt64 |||
  ((byteArrayReadU32 ba (off + 4)).toUInt64 <<< 32)

/-- Reading a little-endian `UInt32` from `ba` at `off` equals the low half of `byteArrayReadU64`. -/
theorem byteArrayReadU32_eq_u64_toUInt32 (ba : ByteArray) (off : Nat) :
    byteArrayReadU32 ba off = (byteArrayReadU64 ba off).toUInt32 :=
  (SvmState.u32_or_shl32_toUInt32 (byteArrayReadU32 ba off) (byteArrayReadU32 ba (off + 4))).symm

/-- Reading a little-endian `UInt32` at `p` equals the low half of `readU64 p`. -/
theorem readU32_eq_readU64_toUInt32 (s : SvmState) (p : Ptr) :
    s.readU32 p = (s.readU64 p).toUInt32 :=
  SvmState.readU32_eq_readU64_toUInt32 s p

/-- 32-byte `Pubkey` read from a `ByteArray` at byte offset `off`. -/
def byteArrayReadPubkey (ba : ByteArray) (off : Nat) : Pubkey :=
  ⟨byteArrayReadU64 ba off, byteArrayReadU64 ba (off + 8),
   byteArrayReadU64 ba (off + 16), byteArrayReadU64 ba (off + 24)⟩

/-- Persistent on-chain Solana account record stored in the account database. -/
structure ChainAcct where
  key        : Pubkey
  owner      : Pubkey
  lamports   : UInt64
  data       : ByteArray
  executable : Bool := false

/-- SPL Token v1 field accessors on a persistent `ChainAcct` (complete 165-byte `Account` layout). -/
def ChainAcct.splMint (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data 0
def ChainAcct.splOwner (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data 32
def ChainAcct.splAmount (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data 64
def ChainAcct.splDelegateOpt (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 72
def ChainAcct.splDelegate (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data 76
def ChainAcct.splState (a : ChainAcct) : UInt8 := byteArrayRead a.data 108
def ChainAcct.splIsNative (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 109
def ChainAcct.splNativeReserve (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data 113
def ChainAcct.splDelegatedAmount (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data 121
def ChainAcct.splCloseAuthOpt (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 129
def ChainAcct.splCloseAuth (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data 133

/-- Predicate: `a` is an initialized 165-byte SPL Token v1 account. -/
def ChainAcct.isInitSplTokenV1 (a : ChainAcct) : Prop :=
  a.owner = splTokenProgId ∧ a.data.size = 165 ∧ a.splState = 1

/-- Persistent Solana blockchain state (account database + sysvars).
    Signer bits do NOT live in `Chain`; they are freshly serialized per transaction ONLY from
    the transaction's verified signer list! -/
structure Chain where
  accts               : Pubkey → Option ChainAcct
  slot                : UInt64 := 0
  epochStartTimestamp : UInt64 := 0
  epoch               : UInt64 := 0
  leaderScheduleEpoch : UInt64 := 0
  unixTimestamp       : UInt64 := 0
  rent                : RentSysvar := {}
  keysConsistent      : ∀ k a, accts k = some a → a.key = k := by intro _ _ h; cases h

/-- Look up account `k` in `c`, defaulting to an empty System-owned account if absent
    (exact Agave behavior for uninitialized accounts passed into a transaction). -/
def Chain.acctOrEmpty (c : Chain) (k : Pubkey) : ChainAcct :=
  match c.accts k with
  | some a => a
  | none   => { key := k, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty, executable := false }

/-- Per-transaction account metadata supplied in the transaction header (`AccountMeta`). -/
structure TxAccMeta where
  key        : Pubkey
  isWritable : Bool
  deriving DecidableEq, Repr

/-- Effective writability of `k` in a transaction (`true` if any `AccountMeta` for `k` is writable,
    matching Agave's privilege merging across duplicate account metas). -/
def metaIsWritable (metas : List TxAccMeta) (k : Pubkey) : Bool :=
  metas.any (fun m => m.key == k && m.isWritable)

/-- First index of `k` in `xs`, if present. -/
def findKeyIdx (k : Pubkey) : List Pubkey → Option Nat
  | [] => none
  | x :: rest => if x == k then some 0 else (findKeyIdx k rest).map (· + 1)

theorem findKeyIdx_lt {k : Pubkey} {xs : List Pubkey} {j : Nat}
    (h : findKeyIdx k xs = some j) : j < xs.length := by
  induction xs generalizing j with
  | nil => simp [findKeyIdx] at h
  | cons x rest ih =>
    unfold findKeyIdx at h
    split at h
    · cases h; simp
    · cases hf : findKeyIdx k rest with
      | none => rw [hf] at h; cases h
      | some j' =>
        rw [hf] at h; cases h
        have := ih hf; simp; omega

/-- Build the exact list of `SerializedAccSpec`s for a transaction `(c, metas, signers)`:
    - Duplicate occurrences of an earlier key become 8-byte dup stubs (`isDup = true, dupIdx = j`).
    - First occurrences become full non-duplicate slots (`isDup = false`) whose `isSigner` byte
      is `1` IFF `m.key ∈ signers`! -/
def txAccSpecsAux (c : Chain) (allMetas : List TxAccMeta) (signers : List Pubkey)
    (seenRev : List Pubkey) : List TxAccMeta → List SerializedAccSpec
  | [] => []
  | m :: rest =>
    let seen := seenRev.reverse
    let spec : SerializedAccSpec :=
      match findKeyIdx m.key seen with
      | some j => { isDup := true, dupIdx := UInt8.ofNat j }
      | none =>
        let a := c.acctOrEmpty m.key
        { isDup        := false
          dupIdx       := ABI.nonDupMarker
          isSigner     := if signers.contains m.key then 1 else 0
          isWritable   := if metaIsWritable allMetas m.key then 1 else 0
          isExecutable := if a.executable then 1 else 0
          key          := m.key
          owner        := a.owner
          lamports     := a.lamports
          dataLen      := UInt64.ofNat a.data.size }
    spec :: txAccSpecsAux c allMetas signers (m.key :: seenRev) rest

/-- Exact `SerializedAccSpec` list generated by `serializeTx c metas signers`. -/
def txAccSpecs (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) : List SerializedAccSpec :=
  txAccSpecsAux c metas signers [] metas

theorem txAccSpecsAux_length (c : Chain) (allMetas : List TxAccMeta) (signers : List Pubkey)
    (ms : List TxAccMeta) (sRev : List Pubkey) :
    (txAccSpecsAux c allMetas signers sRev ms).length = ms.length := by
  induction ms generalizing sRev with
  | nil => rfl
  | cons m rest ih => simp [txAccSpecsAux, ih]

theorem txAccSpecs_length (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) :
    (txAccSpecs c metas signers).length = metas.length :=
  txAccSpecsAux_length c metas signers metas []

/-- `findKeyIdx` after appending one key: an earlier hit wins, else the new key sits at the old length. -/
private theorem findKeyIdx_concat (k x : Pubkey) (xs : List Pubkey) :
    findKeyIdx k (xs ++ [x]) = (findKeyIdx k xs).or (if x == k then some xs.length else none) := by
  induction xs with
  | nil => simp [findKeyIdx]
  | cons y ys ih =>
    simp only [List.cons_append, findKeyIdx, ih]
    split
    · rfl
    · cases findKeyIdx k ys with
      | some _ => rfl
      | none => simp

/-- O(N) form of `txAccSpecs` (installed by `txAccSpecs_eq_fast`): two linear passes over the metas
    (one fold building `writableSet`, then `go`) with hash tables for the signer keys, writable keys,
    and each key's first slot index. A first occurrence is laid out by `txAccSpecs` itself on the
    one-meta transaction holding the two looked-up bits, so the non-duplicate slot layout stays
    defined in `txAccSpecsAux` only. -/
def txAccSpecsFast (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) : List SerializedAccSpec :=
  go (Std.HashSet.ofList signers) (metas.foldl (fun w m => if m.isWritable then w.insert m.key else w) {}) {} 0
    metas
where
  /-- `first` maps every key among the `i` metas already emitted to its first slot index. -/
  go (signerSet writableSet : Std.HashSet Pubkey) (first : Std.HashMap Pubkey Nat) (i : Nat) :
      List TxAccMeta → List SerializedAccSpec
  | [] => []
  | m :: rest =>
    (match first[m.key]? with
      | some j => [{ isDup := true, dupIdx := UInt8.ofNat j }]
      | none =>
        txAccSpecs c [⟨m.key, writableSet.contains m.key⟩] (if signerSet.contains m.key then [m.key] else [])) ++
      go signerSet writableSet (first.insertIfNew m.key i) (i + 1) rest

/-- The writable-key table answers `metaIsWritable` (OR over every meta of the key). -/
private theorem writableSet_contains (k : Pubkey) (metas : List TxAccMeta) (w : Std.HashSet Pubkey) :
    (metas.foldl (fun w m => if m.isWritable then w.insert m.key else w) w).contains k =
      (w.contains k || metaIsWritable metas k) := by
  induction metas generalizing w with
  | nil => simp [metaIsWritable]
  | cons m rest ih =>
    rw [List.foldl_cons, ih]
    unfold metaIsWritable
    cases hw : m.isWritable with
    | false => simp [hw]
    | true => simp [hw, Std.HashSet.contains_insert, Bool.or_left_comm, Bool.or_assoc]

private theorem txAccSpecsFast_go_eq (c : Chain) (allMetas : List TxAccMeta) (signers : List Pubkey)
    (signerSet writableSet : Std.HashSet Pubkey) (hS : ∀ k, signerSet.contains k = signers.contains k)
    (hW : ∀ k, writableSet.contains k = metaIsWritable allMetas k) :
    ∀ (ms : List TxAccMeta) (seenRev : List Pubkey) (first : Std.HashMap Pubkey Nat),
      (∀ k, first[k]? = findKeyIdx k seenRev.reverse) →
      txAccSpecsFast.go c signerSet writableSet first seenRev.length ms =
        txAccSpecsAux c allMetas signers seenRev ms := by
  intro ms
  induction ms with
  | nil => exact fun _ _ _ => rfl
  | cons m rest ih =>
    intro seenRev first hF
    rw [txAccSpecsFast.go, txAccSpecsAux, ← ih (m.key :: seenRev) (first.insertIfNew m.key seenRev.length) fun k => by
      rw [List.reverse_cons, findKeyIdx_concat, Std.HashMap.getElem?_insertIfNew, ← hF, List.length_reverse]
      grind, hF, hS, hW]
    cases findKeyIdx m.key seenRev.reverse with
    | some _ => rfl
    | none => simp [txAccSpecs, txAccSpecsAux, findKeyIdx, metaIsWritable]

@[csimp] theorem txAccSpecs_eq_fast : @txAccSpecs = @txAccSpecsFast := by
  funext c metas signers
  exact (txAccSpecsFast_go_eq c metas signers _ _ (fun _ => Std.HashSet.contains_ofList)
    (fun k => by simp [writableSet_contains]) metas [] {} (fun _ => by simp [findKeyIdx])).symm

/-- Extract byte `i` (`0 ≤ i < 8`) of little-endian `UInt64`. -/
def u64Byte (v : UInt64) (i : Nat) : UInt8 :=
  (v >>> UInt64.ofNat (8 * i)).toUInt8

/-- Extract byte `i` (`0 ≤ i < 32`) of a `Pubkey`. -/
def pubkeyByte (pk : Pubkey) (i : Nat) : UInt8 :=
  if i < 8 then u64Byte pk.w0 i
  else if i < 16 then u64Byte pk.w1 (i - 8)
  else if i < 24 then u64Byte pk.w2 (i - 16)
  else u64Byte pk.w3 (i - 24)

/-- Byte value at relative offset `off` inside one serialized Solana sBPF v1 account slot. -/
def slotByte (spec : SerializedAccSpec) (data : ByteArray) (off : Nat) : UInt8 :=
  if spec.isDup then
    if off == 0 then spec.dupIdx else 0
  else
    if off == 0 then ABI.nonDupMarker
    else if off == 1 then spec.isSigner
    else if off == 2 then spec.isWritable
    else if off == 3 then spec.isExecutable
    else if off < 8 then 0
    else if off < 40 then pubkeyByte spec.key (off - 8)
    else if off < 72 then pubkeyByte spec.owner (off - 40)
    else if off < 80 then u64Byte spec.lamports (off - 72)
    else if off < 88 then u64Byte spec.dataLen (off - 80)
    else if off < 88 + data.size then byteArrayRead data (off - 88)
    else 0

/-- Direct piecewise reader across serialized account slots at relative byte offset `rel`. -/
def readAccsMem (c : Chain) (rel : Nat) : List (TxAccMeta × SerializedAccSpec) → UInt8
  | [] => 0
  | (m, spec) :: rest =>
    if rel < spec.stride.toNat then
      slotByte spec (c.acctOrEmpty m.key).data rel
    else
      readAccsMem c (rel - spec.stride.toNat) rest

/-- Pure Agave sBPF v1 serialized input memory image `[ACC_MEM_LO, ...)`. -/
def serializeMem (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) : UInt64 → UInt8 :=
  let specs := txAccSpecs c metas signers
  let pairs := metas.zip specs
  let totalAccs := totalAccsBytes specs
  fun addr =>
    if addr.toNat < ACC_MEM_LO.toNat then 0
    else
      let r := addr.toNat - ACC_MEM_LO.toNat
      if r < 8 then
        u64Byte (UInt64.ofNat specs.length) r
      else if r < 8 + totalAccs then
        readAccsMem c (r - 8) pairs
      else if r < 8 + totalAccs + 8 then
        u64Byte (UInt64.ofNat ix.size) (r - (8 + totalAccs))
      else if r < 8 + totalAccs + 8 + ix.size then
        byteArrayRead ix (r - (8 + totalAccs + 8))
      else if r < 8 + totalAccs + 8 + ix.size + 32 then
        pubkeyByte progId (r - (8 + totalAccs + 8 + ix.size))
      else 0

/-- **Per-Transaction Serializer (`serializeTx`)**:
    Constructs a fresh `SvmState` from persistent `Chain` state `c`, resetting all per-transaction
    runtime state (`stackSp := STACK_MEM_HI`, `txDataAllocated := 0`, `cpiHandler := defaultCpiHandler`,
    `returnData := []`, `logs := []`) and faithfully serializing `metas`, `signers`, `ix`, and `progId`! -/
def serializeTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) : SvmState :=
  { mem                 := serializeMem c metas signers ix progId
    stackSp             := STACK_MEM_HI
    slot                := c.slot
    epochStartTimestamp := c.epochStartTimestamp
    epoch               := c.epoch
    leaderScheduleEpoch := c.leaderScheduleEpoch
    unixTimestamp       := c.unixTimestamp
    rent                := c.rent
    callerProgramId     := pubkeyToBytes progId
    txDataAllocated     := 0
    cpiHandler          := defaultCpiHandler
    cpiTrace            := []
    callerSlotPrivileges := pinCpiCallerSlots fun p =>
      let specs := txAccSpecs c metas signers
      let idxs := List.range specs.length
      (idxs.find? fun i => p == accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset).bind fun i =>
        match specs[i]? with
        | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
        | none => none
    callerSlotOrigDataLens := origDataLensOfSpecs ACC_MEM_LO (txAccSpecs c metas signers) }

/-! #### Soundness Theorems for `serializeTx`: `ValidSerializedInput` & Signer Unforgeability -/

private theorem readU32_of_bytes (b0 b1 b2 b3 : UInt8) (v : UInt32)
    (h0 : b0 = v.toUInt8) (h1 : b1 = (v >>> 8).toUInt8)
    (h2 : b2 = (v >>> 16).toUInt8) (h3 : b3 = (v >>> 24).toUInt8) :
    (b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) = v := by
  subst h0; subst h1; subst h2; subst h3
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have h4 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases h4 with hc | hc | hc | hc
  · simp [hc, hi, show i < 16 by omega, show i < 24 by omega]
  · simp [show ¬ (i < 8) by omega, show i < 16 by omega, show i < 24 by omega,
          show i - 8 < 8 by omega, hi, show 8 + (i - 8) = i by omega]
  · simp [show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show i < 24 by omega,
          show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega, hi, show 16 + (i - 16) = i by omega]
  · simp [show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega,
          show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
          show i - 24 < 8 by omega, hi, show 24 + (i - 24) = i by omega]

private theorem u64Byte_lo_eq (v : UInt64) (i : Nat) (hi : i < 4) :
    u64Byte v i = (v.toUInt32 >>> UInt32.ofNat (8 * i)).toUInt8 := by
  unfold u64Byte
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj;
     simp [hj, show 8 + j < 32 by omega, show 16 + j < 32 by omega, show 24 + j < 32 by omega,
           show 8 + j < 64 by omega, show 16 + j < 64 by omega, show 24 + j < 64 by omega])

private theorem u64Byte_hi_eq (v : UInt64) (i : Nat) (hi : i < 4) :
    u64Byte v (4 + i) = ((v >>> 32).toUInt32 >>> UInt32.ofNat (8 * i)).toUInt8 := by
  unfold u64Byte
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj;
     simp [hj, show 8 + j < 32 by omega, show 16 + j < 32 by omega, show 24 + j < 32 by omega,
           show 32 + j < 64 by omega, show 32 + (8 + j) = 40 + j by omega,
           show 32 + (16 + j) = 48 + j by omega, show 32 + (24 + j) = 56 + j by omega])

private theorem readU64_of_u64Byte (s : SvmState) (p v : UInt64)
    (_hp : p.toNat + 8 ≤ 2 ^ 64)
    (hb : ∀ i : Nat, i < 8 → s.mem (p + UInt64.ofNat i) = u64Byte v i) :
    s.readU64 p = v := by
  have h0 : s.mem p = u64Byte v 0 := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : s.mem (p + 1) = u64Byte v 1 := hb 1 (by decide)
  have h2 : s.mem (p + 2) = u64Byte v 2 := hb 2 (by decide)
  have h3 : s.mem (p + 3) = u64Byte v 3 := hb 3 (by decide)
  have h4 : s.mem (p + 4) = u64Byte v 4 := hb 4 (by decide)
  have h5 : s.mem (p + 5) = u64Byte v 5 := hb 5 (by decide)
  have h6 : s.mem (p + 6) = u64Byte v 6 := hb 6 (by decide)
  have h7 : s.mem (p + 7) = u64Byte v 7 := hb 7 (by decide)
  have h41 : p + 4 + 1 = p + 5 := u64_add_assoc p 4 1
  have h42 : p + 4 + 2 = p + 6 := u64_add_assoc p 4 2
  have h43 : p + 4 + 3 = p + 7 := u64_add_assoc p 4 3
  have hLo : s.readU32 p = v.toUInt32 := by
    unfold SvmState.readU32
    rw [h0, h1, h2, h3]
    exact readU32_of_bytes _ _ _ _ v.toUInt32
      (by simpa using u64Byte_lo_eq v 0 (by decide))
      (u64Byte_lo_eq v 1 (by decide))
      (u64Byte_lo_eq v 2 (by decide))
      (u64Byte_lo_eq v 3 (by decide))
  have hHi : s.readU32 (p + 4) = (v >>> 32).toUInt32 := by
    unfold SvmState.readU32
    rw [h41, h42, h43, h4, h5, h6, h7]
    exact readU32_of_bytes _ _ _ _ (v >>> 32).toUInt32
      (by simpa using u64Byte_hi_eq v 0 (by decide))
      (u64Byte_hi_eq v 1 (by decide))
      (u64Byte_hi_eq v 2 (by decide))
      (u64Byte_hi_eq v 3 (by decide))
  unfold SvmState.readU64
  rw [hLo, hHi]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  by_cases hlt : i < 32
  · simp [hlt, hi]
  · simp [hlt, hi, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]

private theorem readPubkey_of_pubkeyByte (s : SvmState) (p : Ptr) (pk : Pubkey)
    (hp : p.toNat + 32 ≤ 2 ^ 64)
    (hb : ∀ i : Nat, i < 32 → s.mem (p + UInt64.ofNat i) = pubkeyByte pk i) :
    readPubkey s p = pk := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hOff : ∀ c i : Nat, c ≤ 24 → i < 8 → p + UInt64.ofNat c + UInt64.ofNat i = p + UInt64.ofNat (c + i) := by
    intro c i hc hi
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
        u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  rcases pk with ⟨w0, w1, w2, w3⟩
  unfold readPubkey
  congr 1
  · exact readU64_of_u64Byte s p w0 (by omega) fun i hi => by
      have := hb i (by omega); simpa [pubkeyByte, hi] using this
  · exact readU64_of_u64Byte s (p + 8) w1 (by rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]; omega)
      fun i hi => by
        rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, hOff 8 i (by decide) hi, hb (8 + i) (by omega)]
        unfold pubkeyByte; simp [show ¬ (8 + i < 8) by omega, show 8 + i < 16 by omega]
  · exact readU64_of_u64Byte s (p + 16) w2 (by rw [u64_add_toNat_noWrap (by rw [h16]; omega), h16]; omega)
      fun i hi => by
        rw [show (16 : UInt64) = UInt64.ofNat 16 from rfl, hOff 16 i (by decide) hi, hb (16 + i) (by omega)]
        unfold pubkeyByte; simp [show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega, show 16 + i < 24 by omega]
  · exact readU64_of_u64Byte s (p + 24) w3 (by rw [u64_add_toNat_noWrap (by rw [h24]; omega), h24]; omega)
      fun i hi => by
        rw [show (24 : UInt64) = UInt64.ofNat 24 from rfl, hOff 24 i (by decide) hi, hb (24 + i) (by omega)]
        unfold pubkeyByte; simp [show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega]

private theorem readAccsMem_at (c : Chain) :
    ∀ (ms : List TxAccMeta) (ss : List SerializedAccSpec),
      ms.length = ss.length →
      ∀ (k : Nat) (hk : k < ss.length) (hmk : k < ms.length) (off : Nat),
        off < (ss[k]'hk).stride.toNat →
        readAccsMem c (accOffsetNat ss k + off) (ms.zip ss) =
          slotByte (ss[k]'hk) (c.acctOrEmpty (ms[k]'hmk).key).data off := by
  intro ms
  induction ms with
  | nil => intro ss hlen k hk; cases ss <;> simp at hk hlen
  | cons m rest ih =>
    intro ss hlen k hk hmk off hoff
    cases ss with
    | nil => simp at hlen
    | cons sp srest =>
      have hlen' : rest.length = srest.length := by simpa using hlen
      cases k with
      | zero =>
        simp only [List.zip_cons_cons, readAccsMem, accOffsetNat, Nat.zero_add,
          List.getElem_cons_zero] at hoff ⊢
        simp [hoff]
      | succ k' =>
        have hk' : k' < srest.length := by simpa using hk
        have hmk' : k' < rest.length := by simpa using hmk
        simp only [List.zip_cons_cons, readAccsMem, accOffsetNat, List.getElem_cons_succ] at hoff ⊢
        have hNotLt : ¬ (sp.stride.toNat + accOffsetNat srest k' + off < sp.stride.toNat) := by omega
        simp only [hNotLt, ↓reduceIte]
        have hSub : sp.stride.toNat + accOffsetNat srest k' + off - sp.stride.toNat = accOffsetNat srest k' + off := by omega
        rw [hSub]
        exact ih srest hlen' k' hk' hmk' off hoff

private theorem txAccSpecsAux_dupIdx_lt (c : Chain) (allMetas : List TxAccMeta) (signers : List Pubkey) :
    ∀ (seenRev : List Pubkey) (ms : List TxAccMeta) (k : Nat) (hk : k < ms.length),
      seenRev.length + ms.length ≤ 255 →
      let specs := txAccSpecsAux c allMetas signers seenRev ms
      let spec := specs[k]'(by rw [txAccSpecsAux_length c allMetas signers ms seenRev]; exact hk)
      spec.isDup = true → spec.dupIdx ≠ ABI.nonDupMarker := by
  intro seenRev ms
  induction ms generalizing seenRev with
  | nil => intro k hk; simp at hk
  | cons m rest ih =>
    intro k hk hlen
    cases k with
    | zero =>
      dsimp only [txAccSpecsAux, List.getElem_cons_zero]
      cases hf : findKeyIdx m.key seenRev.reverse with
      | none => intro h; cases h
      | some j =>
        intro _
        have hj : j < seenRev.reverse.length := findKeyIdx_lt hf
        rw [List.length_reverse] at hj
        intro heq
        have ht := congrArg UInt8.toNat heq
        have h255 : ABI.nonDupMarker.toNat = 255 := rfl
        have hlt256 : j < 256 := by omega
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt256, h255] at ht
        simp at hlen
        omega
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have hlen' : (m.key :: seenRev).length + rest.length ≤ 255 := by simp at hlen ⊢; omega
      simpa [txAccSpecsAux] using ih (m.key :: seenRev) k' hk' hlen'

private theorem txAccSpecsAux_nonDup_fields (c : Chain) (allMetas : List TxAccMeta) (signers : List Pubkey) :
    ∀ (seenRev : List Pubkey) (ms : List TxAccMeta) (k : Nat) (hk : k < ms.length),
      let specs := txAccSpecsAux c allMetas signers seenRev ms
      let spec := specs[k]'(by rw [txAccSpecsAux_length c allMetas signers ms seenRev]; exact hk)
      spec.isDup = false →
        spec.isSigner = (if signers.contains (ms[k]'hk).key then 1 else 0) ∧
        spec.dataLen = UInt64.ofNat (c.acctOrEmpty (ms[k]'hk).key).data.size := by
  intro seenRev ms
  induction ms generalizing seenRev with
  | nil => intro k hk; simp at hk
  | cons m rest ih =>
    intro k hk
    cases k with
    | zero =>
      dsimp only [txAccSpecsAux, List.getElem_cons_zero]
      cases hf : findKeyIdx m.key seenRev.reverse with
      | some _ => intro h; cases h
      | none => intro _; exact ⟨rfl, rfl⟩
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      simpa [txAccSpecsAux] using ih (m.key :: seenRev) k' hk'

/-- **THEOREM (`serializeTx_valid_input`, Blocker 2 / C7)**:
    `serializeTx c metas signers ix progId` ALWAYS satisfies `ValidSerializedInput` at `ACC_MEM_LO`
    (so downstream handler proofs NEVER have to assume input-buffer layout, slot disjointness,
    or stack separation — they get all of `Layout.lean` for FREE from `serializeTx`!). -/
theorem serializeTx_valid_input (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey)
    (hMaxAccs : metas.length ≤ 255)
    (hDataSmall : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hNoWrap : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 < 2 ^ 64) :
    ValidSerializedInput (serializeTx c metas signers ix progId)
      ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) := by
  have hLenEq : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hIxLt64 : ix.size < 2 ^ 64 := by omega
  have hIxNat : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt64]
  have hMemSlot : ∀ (k : Nat) (hk : k < (txAccSpecs c metas signers).length) (off : Nat),
      off < ((txAccSpecs c metas signers)[k]'hk).stride.toNat →
      (serializeTx c metas signers ix progId).mem
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + UInt64.ofNat off) =
        slotByte ((txAccSpecs c metas signers)[k]'hk) (c.acctOrEmpty (metas[k]'(by omega)).key).data off := by
    intro k hk off hoff
    have hTot := accOffsetNat_add_stride_le_total hk
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
      rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
    have hPk : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) k := by
      unfold accPtr
      rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
    have hAddr : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + UInt64.ofNat off).toNat =
        ACC_MEM_LO.toNat + 8 + (accOffsetNat (txAccSpecs c metas signers) k + off) := by
      rw [u64_add_ofNat_toNat_noWrap (by rw [hPk]; omega), hPk]; omega
    change serializeMem c metas signers ix progId
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + UInt64.ofNat off) = _
    unfold serializeMem
    dsimp only
    rw [hAddr]
    have h1 : ¬ (ACC_MEM_LO.toNat + 8 + (accOffsetNat (txAccSpecs c metas signers) k + off) < ACC_MEM_LO.toNat) := by omega
    have hSubLo : ACC_MEM_LO.toNat + 8 + (accOffsetNat (txAccSpecs c metas signers) k + off) - ACC_MEM_LO.toNat =
        8 + (accOffsetNat (txAccSpecs c metas signers) k + off) := by omega
    have h2 : ¬ (8 + (accOffsetNat (txAccSpecs c metas signers) k + off) < 8) := by omega
    have h3 : 8 + (accOffsetNat (txAccSpecs c metas signers) k + off) < 8 + totalAccsBytes (txAccSpecs c metas signers) := by omega
    have hSub8 : 8 + (accOffsetNat (txAccSpecs c metas signers) k + off) - 8 =
        accOffsetNat (txAccSpecs c metas signers) k + off := by omega
    simp only [h1, hSubLo, h2, h3, hSub8, ↓reduceIte]
    exact readAccsMem_at c metas (txAccSpecs c metas signers) hLenEq.symm k hk (by omega) off hoff
  refine
    { aboveAccLo := Nat.le_refl _
      noWrap     := by rw [hIxNat]; exact hNoWrap
      lenLt64    := by omega
      numAccsEq  := ?_
      slotsValid := ?_
      ixLenEq    := ?_ }
  · -- numAccsEq
    exact readU64_of_u64Byte (serializeTx c metas signers ix progId) ACC_MEM_LO
      (UInt64.ofNat (txAccSpecs c metas signers).length) (by omega) fun i hi => by
      have hAddr : (ACC_MEM_LO + UInt64.ofNat i).toNat = ACC_MEM_LO.toNat + i :=
        u64_add_ofNat_toNat_noWrap (by omega)
      change serializeMem c metas signers ix progId (ACC_MEM_LO + UInt64.ofNat i) = _
      unfold serializeMem; dsimp only; rw [hAddr]
      have h1 : ¬ (ACC_MEM_LO.toNat + i < ACC_MEM_LO.toNat) := by omega
      have h2 : ACC_MEM_LO.toNat + i - ACC_MEM_LO.toNat = i := by omega
      simp [h1, h2, hi]
  · -- slotsValid
    intro k hk
    have hmk : k < metas.length := by omega
    have hTot := accOffsetNat_add_stride_le_total hk
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
      rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
    have hPk : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) k := by
      unfold accPtr; rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
    unfold ValidAccSlot
    cases hdup : ((txAccSpecs c metas signers)[k]'hk).isDup with
    | true =>
      simp only [↓reduceIte]
      have hStr : ((txAccSpecs c metas signers)[k]'hk).stride.toNat = 8 := by
        simp [SerializedAccSpec.stride, hdup]
      have hm0 := hMemSlot k hk 0 (by omega)
      simp only [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0, slotByte, hdup,
        beq_self_eq_true, ↓reduceIte] at hm0
      exact ⟨hm0, txAccSpecsAux_dupIdx_lt c metas signers [] metas k hmk (by simpa using hMaxAccs) hdup⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hFields := txAccSpecsAux_nonDup_fields c metas signers [] metas k hmk hdup
      have hDsz : (c.acctOrEmpty (metas[k]'hmk).key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
        hDataSmall (metas[k]'hmk) (List.getElem_mem hmk)
      have hDlenNat : ((txAccSpecs c metas signers)[k]'hk).dataLen.toNat =
          (c.acctOrEmpty (metas[k]'hmk).key).data.size := by
        have hEqD : ((txAccSpecs c metas signers)[k]'hk).dataLen =
            UInt64.ofNat (c.acctOrEmpty (metas[k]'hmk).key).data.size := hFields.2
        rw [hEqD, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hNWData : ((txAccSpecs c metas signers)[k]'hk).dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
        rw [hDlenNat]; exact hDsz
      have hStrBd := accStride_bounds ((txAccSpecs c metas signers)[k]'hk).dataLen hNWData
      have hStrEq : ((txAccSpecs c metas signers)[k]'hk).stride =
          (((txAccSpecs c metas signers)[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        simp [SerializedAccSpec.stride, hdup]
      have hStrGe88 : 88 ≤ ((txAccSpecs c metas signers)[k]'hk).stride.toNat := by rw [hStrEq]; omega
      have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
      have hOwnOff : ABI.accOwnerOffset.toNat = 40 := rfl
      have hLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
      have hDlenOff : ABI.accDataLenOffset.toNat = 80 := rfl
      have hOffAdd : ∀ c0 i : Nat, c0 + i < 88 →
          accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + UInt64.ofNat c0 + UInt64.ofNat i =
          accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + UInt64.ofNat (c0 + i) := by
        intro c0 i hci
        apply UInt64.toNat_inj.mp
        rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by rw [hPk]; omega), hPk]; omega),
            u64_add_ofNat_toNat_noWrap (by rw [hPk]; omega),
            u64_add_ofNat_toNat_noWrap (by rw [hPk]; omega), hPk]
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hNWData⟩
      · simpa [SvmState.readU8, u64_add_0, slotByte, hdup] using hMemSlot k hk 0 (by omega)
      · simpa [SvmState.readU8, ABI.accIsSignerOffset, slotByte, hdup] using hMemSlot k hk 1 (by omega)
      · simpa [SvmState.readU8, ABI.accIsWritableOffset, slotByte, hdup] using hMemSlot k hk 2 (by omega)
      · simpa [SvmState.readU8, ABI.accIsExecutableOffset, slotByte, hdup] using hMemSlot k hk 3 (by omega)
      · unfold AccountView.keyPtr
        exact readPubkey_of_pubkeyByte (serializeTx c metas signers ix progId)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + ABI.accKeyOffset)
          ((txAccSpecs c metas signers)[k]'hk).key
          (by rw [u64_add_toNat_noWrap (by rw [hPk, hKeyOff]; omega), hPk, hKeyOff]; omega)
          fun i hi => by
            rw [show ABI.accKeyOffset = UInt64.ofNat 8 from rfl, hOffAdd 8 i (by omega),
                hMemSlot k hk (8 + i) (by omega)]
            unfold slotByte; simp [hdup, show 8 + i < 40 by omega, show ¬ (8 + i < 8) by omega,
              show ¬ (8 + i = 1) by omega, show ¬ (8 + i = 2) by omega, show ¬ (8 + i = 3) by omega]
      · unfold AccountView.ownerPtr
        exact readPubkey_of_pubkeyByte (serializeTx c metas signers ix progId)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + ABI.accOwnerOffset)
          ((txAccSpecs c metas signers)[k]'hk).owner
          (by rw [u64_add_toNat_noWrap (by rw [hPk, hOwnOff]; omega), hPk, hOwnOff]; omega)
          fun i hi => by
            rw [show ABI.accOwnerOffset = UInt64.ofNat 40 from rfl, hOffAdd 40 i (by omega),
                hMemSlot k hk (40 + i) (by omega)]
            unfold slotByte; simp [hdup, show 40 + i < 72 by omega, show ¬ (40 + i < 40) by omega,
              show ¬ (40 + i < 8) by omega, show ¬ (40 + i = 1) by omega,
              show ¬ (40 + i = 2) by omega, show ¬ (40 + i = 3) by omega]
      · exact readU64_of_u64Byte (serializeTx c metas signers ix progId)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + ABI.accLamportsOffset)
          ((txAccSpecs c metas signers)[k]'hk).lamports
          (by rw [u64_add_toNat_noWrap (by rw [hPk, hLamOff]; omega), hPk, hLamOff]; omega)
          fun i hi => by
            rw [show ABI.accLamportsOffset = UInt64.ofNat 72 from rfl, hOffAdd 72 i (by omega),
                hMemSlot k hk (72 + i) (by omega)]
            unfold slotByte; simp [hdup, show 72 + i < 80 by omega, show ¬ (72 + i < 72) by omega,
              show ¬ (72 + i < 40) by omega, show ¬ (72 + i < 8) by omega,
              show ¬ (72 + i = 1) by omega, show ¬ (72 + i = 2) by omega, show ¬ (72 + i = 3) by omega]
      · exact readU64_of_u64Byte (serializeTx c metas signers ix progId)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + ABI.accDataLenOffset)
          ((txAccSpecs c metas signers)[k]'hk).dataLen
          (by rw [u64_add_toNat_noWrap (by rw [hPk, hDlenOff]; omega), hPk, hDlenOff]; omega)
          fun i hi => by
            rw [show ABI.accDataLenOffset = UInt64.ofNat 80 from rfl, hOffAdd 80 i (by omega),
                hMemSlot k hk (80 + i) (by omega)]
            unfold slotByte; simp [hdup, show 80 + i < 88 by omega, show ¬ (80 + i < 80) by omega,
              show ¬ (80 + i < 72) by omega, show ¬ (80 + i < 40) by omega, show ¬ (80 + i < 8) by omega,
              show ¬ (80 + i = 1) by omega, show ¬ (80 + i = 2) by omega, show ¬ (80 + i = 3) by omega]
  · -- ixLenEq
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
      rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
    have hAfter : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
      unfold afterAccsPtr accPtr
      change (ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes (txAccSpecs c metas signers))).toNat = _
      rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
    exact readU64_of_u64Byte (serializeTx c metas signers ix progId)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)) (UInt64.ofNat ix.size)
      (by rw [hAfter]; omega) fun i hi => by
      have hAddr : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + UInt64.ofNat i).toNat =
          ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + i := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hAfter]; omega), hAfter]
      change serializeMem c metas signers ix progId
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + UInt64.ofNat i) = _
      unfold serializeMem; dsimp only; rw [hAddr]
      have h1 : ¬ (ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + i < ACC_MEM_LO.toNat) := by omega
      have hSub : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + i - ACC_MEM_LO.toNat =
          8 + totalAccsBytes (txAccSpecs c metas signers) + i := by omega
      have h2 : ¬ (8 + totalAccsBytes (txAccSpecs c metas signers) + i < 8) := by omega
      have h3 : ¬ (8 + totalAccsBytes (txAccSpecs c metas signers) + i < 8 + totalAccsBytes (txAccSpecs c metas signers)) := by omega
      have h4 : 8 + totalAccsBytes (txAccSpecs c metas signers) + i < 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by omega
      have h5 : 8 + totalAccsBytes (txAccSpecs c metas signers) + i - (8 + totalAccsBytes (txAccSpecs c metas signers)) = i := by omega
      simp [h1, hSub, h2, h3, h4, h5]

/-- **THEOREM (`serializeTx_isSigner_iff`, Blocker 2 — Unforgeable Signers!)**:
    For ANY non-duplicate account slot `k` in `serializeTx c metas signers ix progId`,
    the serialized `isSigner` byte is nonzero IF AND ONLY IF `metas[k].key ∈ signers`!
    External transactions can NEVER forge or corrupt this byte. -/
theorem serializeTx_isSigner_iff (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey)
    (hMaxAccs : metas.length ≤ 255)
    (hDataSmall : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hNoWrap : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 < 2 ^ 64)
    {k : Nat} (hk : k < metas.length)
    (hNonDup : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false) :
    (serializeTx c metas signers ix progId).readU8
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + ABI.accIsSignerOffset) ≠ 0 ↔
      (metas[k]'hk).key ∈ signers := by
  have hv := serializeTx_valid_input c metas signers ix progId hMaxAccs hDataSmall hNoWrap
  have hk' : k < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hk
  have hslot := hv.slotsValid k hk'
  unfold ValidAccSlot at hslot
  simp only [hNonDup, Bool.false_eq_true, ↓reduceIte] at hslot
  have hSig : ((txAccSpecs c metas signers)[k]'hk').isSigner =
      (if signers.contains (metas[k]'hk).key then 1 else 0) :=
    (txAccSpecsAux_nonDup_fields c metas signers [] metas k hk hNonDup).1
  rw [hslot.2.1, hSig]
  cases hc : signers.contains (metas[k]'hk).key with
  | true =>
    have hmem : (metas[k]'hk).key ∈ signers := List.contains_iff_mem.mp hc
    simp [hmem]
  | false =>
    have hnmem : (metas[k]'hk).key ∉ signers := fun hm => by
      have := List.contains_iff_mem.mpr hm; rw [this] at hc; cases hc
    simp [hnmem]

/-- **THEOREM (`serializeTx_resets_runtime`)**:
    Every transaction begins with fresh per-tx runtime fields (`stackSp = STACK_MEM_HI`,
    `txDataAllocated = 0`, `cpiHandler = defaultCpiHandler`, `slot = c.slot`,
    `callerProgramId = pubkeyToBytes progId`). -/
theorem serializeTx_resets_runtime (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) :
    let s := serializeTx c metas signers ix progId
    s.stackSp = STACK_MEM_HI ∧ s.txDataAllocated = 0 ∧
    s.cpiHandler = defaultCpiHandler ∧ s.slot = c.slot ∧
    s.callerProgramId = pubkeyToBytes progId :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **THEOREM (`serializeTx_cpiTrace_empty`)**:
    Every transaction begins with an empty ghost CPI trace (`cpiTrace = []`). -/
theorem serializeTx_cpiTrace_empty (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) :
    (serializeTx c metas signers ix progId).cpiTrace = [] := rfl

/-- **THEOREM (`serializeTx_data_byte`)**:
    Every byte `i < a.data.size` of a non-duplicate account `k` is copied verbatim from `c`
    into `AccountView.dataPtr (accPtr ACC_MEM_LO specs k) + i`! -/
theorem serializeTx_data_byte (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey)
    (hDataSmall : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hNoWrap : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 < 2 ^ 64)
    {k : Nat} (hk : k < metas.length)
    (hNonDup : ((txAccSpecs c metas signers)[k]'(by simpa only [txAccSpecs_length] using hk)).isDup = false)
    {i : Nat} (hi : i < (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    (serializeTx c metas signers ix progId).mem
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + UInt64.ofNat i) =
      byteArrayRead (c.acctOrEmpty (metas[k]'hk).key).data i := by
  have hLenEq : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hk' : k < (txAccSpecs c metas signers).length := by omega
  have hFields := txAccSpecsAux_nonDup_fields c metas signers [] metas k hk hNonDup
  have hDsz := hDataSmall (metas[k]'hk) (List.getElem_mem hk)
  have hDlenNat : ((txAccSpecs c metas signers)[k]'hk').dataLen.toNat =
      (c.acctOrEmpty (metas[k]'hk).key).data.size := by
    change ((txAccSpecsAux c metas signers [] metas)[k]'(by rw [txAccSpecsAux_length]; exact hk)).dataLen.toNat = _
    rw [hFields.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hNWData : ((txAccSpecs c metas signers)[k]'hk').dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    rw [hDlenNat]; exact hDsz
  have hStrBd := accStride_bounds ((txAccSpecs c metas signers)[k]'hk').dataLen hNWData
  have hStrEq : ((txAccSpecs c metas signers)[k]'hk').stride =
      (((txAccSpecs c metas signers)[k]'hk').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hNonDup]
  have hOffLt : 88 + i < ((txAccSpecs c metas signers)[k]'hk').stride.toNat := by rw [hStrEq]; omega
  have hTot := accOffsetNat_add_stride_le_total hk'
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
  have hPk : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c metas signers) k := by
    unfold accPtr; rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
  have hDp : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k).toNat + 88 := by
    unfold AccountView.dataPtr; rw [u64_add_toNat_noWrap (by rw [hPk, h88]; omega), h88]
  have hAddr : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + UInt64.ofNat i).toNat =
      ACC_MEM_LO.toNat + 8 + (accOffsetNat (txAccSpecs c metas signers) k + (88 + i)) := by
    rw [u64_add_ofNat_toNat_noWrap (by rw [hDp, hPk]; omega), hDp, hPk]; omega
  change serializeMem c metas signers ix progId
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + UInt64.ofNat i) = _
  unfold serializeMem; dsimp only; rw [hAddr]
  have h1 : ¬ (ACC_MEM_LO.toNat + 8 + (accOffsetNat (txAccSpecs c metas signers) k + (88 + i)) < ACC_MEM_LO.toNat) := by omega
  have hSubLo : ACC_MEM_LO.toNat + 8 + (accOffsetNat (txAccSpecs c metas signers) k + (88 + i)) - ACC_MEM_LO.toNat =
      8 + (accOffsetNat (txAccSpecs c metas signers) k + (88 + i)) := by omega
  have h2 : ¬ (8 + (accOffsetNat (txAccSpecs c metas signers) k + (88 + i)) < 8) := by omega
  have h3 : 8 + (accOffsetNat (txAccSpecs c metas signers) k + (88 + i)) < 8 + totalAccsBytes (txAccSpecs c metas signers) := by omega
  have hSub8 : 8 + (accOffsetNat (txAccSpecs c metas signers) k + (88 + i)) - 8 =
      accOffsetNat (txAccSpecs c metas signers) k + (88 + i) := by omega
  simp only [h1, hSubLo, h2, h3, hSub8, ↓reduceIte]
  rw [readAccsMem_at c metas (txAccSpecs c metas signers) hLenEq.symm k hk' hk (88 + i) hOffLt]
  unfold slotByte
  have h88sub : 88 + i - 88 = i := by omega
  simp [hNonDup, h88sub, show 88 + i < 88 + (c.acctOrEmpty (metas[k]'hk).key).data.size by omega,
    show ¬ (88 + i < 88) by omega, show ¬ (88 + i < 80) by omega,
    show ¬ (88 + i < 72) by omega, show ¬ (88 + i < 40) by omega,
    show ¬ (88 + i < 8) by omega,
    show ¬ (88 + i = 1) by omega, show ¬ (88 + i = 2) by omega, show ¬ (88 + i = 3) by omega]

/-- **THEOREM (`serializeTx_ix_byte`)**:
    Every instruction-data byte `i < ix.size` is copied verbatim into `afterAccsPtr + 8 + i`! -/
theorem serializeTx_ix_byte (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey)
    (hNoWrap : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 < 2 ^ 64)
    {i : Nat} (hi : i < ix.size) :
    (serializeTx c metas signers ix progId).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat i) =
      byteArrayRead ix i := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
  have hAfter : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
    unfold afterAccsPtr accPtr
    change (ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes (txAccSpecs c metas signers))).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
  have hAfter8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hAfter, h8]; omega), hAfter, h8]
  have hAddr : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat i).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + i := by
    rw [u64_add_ofNat_toNat_noWrap (by rw [hAfter8]; omega), hAfter8]
  change serializeMem c metas signers ix progId
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat i) = _
  unfold serializeMem; dsimp only; rw [hAddr]
  have h1 : ¬ (ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + i < ACC_MEM_LO.toNat) := by omega
  have hSub : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + i - ACC_MEM_LO.toNat =
      8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + i := by omega
  have h2 : ¬ (8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + i < 8) := by omega
  have h3 : ¬ (8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + i < 8 + totalAccsBytes (txAccSpecs c metas signers)) := by omega
  have h4 : ¬ (8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + i < 8 + totalAccsBytes (txAccSpecs c metas signers) + 8) := by omega
  have h5 : 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + i < 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size := by omega
  have h6 : 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + i - (8 + totalAccsBytes (txAccSpecs c metas signers) + 8) = i := by omega
  simp [h1, hSub, h2, h3, h4, h5, h6]

/-! #### Post-Transaction Commit (`commitTx`) & Persistent `ChainStep` / `ChainTrace` -/

/-- Read `len` bytes from `s.mem` starting at `base` into a `ByteArray`. -/
def readByteArray (s : SvmState) (base : Ptr) (len : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := len) fun i => s.mem (base + UInt64.ofNat i.val))

theorem byteArrayRead_readByteArray (s : SvmState) (base : Ptr) (len i : Nat) (hi : i < len) :
    byteArrayRead (readByteArray s base len) i = s.mem (base + UInt64.ofNat i) := by
  unfold byteArrayRead readByteArray
  have hsz : (ByteArray.mk (Array.ofFn (n := len) fun j => s.mem (base + UInt64.ofNat j.val))).size = len := by
    simp [ByteArray.size]
  simp only [hsz, hi, ↓reduceDIte]
  change (Array.ofFn (n := len) fun j => s.mem (base + UInt64.ofNat j.val))[i]'(by simp [hi]) = _
  simp

/-- Reading a `UInt64` at byte offset `off` from `readByteArray s base len` equals `s.readU64 (base + off)`! -/
theorem byteArrayReadU64_readByteArray (s : SvmState) (base : Ptr) (len off : Nat)
    (hlen : off + 8 ≤ len) (hNW : base.toNat + off + 8 ≤ 2 ^ 64) :
    byteArrayReadU64 (readByteArray s base len) off = s.readU64 (base + UInt64.ofNat off) := by
  have hAdd : ∀ c : Nat, c < 8 → base + UInt64.ofNat (off + c) = base + UInt64.ofNat off + UInt64.ofNat c := by
    intro c hc
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by omega),
        u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
        u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have h0 := byteArrayRead_readByteArray s base len off (by omega)
  have h1 := byteArrayRead_readByteArray s base len (off + 1) (by omega)
  have h2 := byteArrayRead_readByteArray s base len (off + 2) (by omega)
  have h3 := byteArrayRead_readByteArray s base len (off + 3) (by omega)
  have h4 := byteArrayRead_readByteArray s base len (off + 4) (by omega)
  have h5 := byteArrayRead_readByteArray s base len (off + 5) (by omega)
  have h6 := byteArrayRead_readByteArray s base len (off + 6) (by omega)
  have h7 := byteArrayRead_readByteArray s base len (off + 7) (by omega)
  have h41 : base + UInt64.ofNat off + 4 + 1 = base + UInt64.ofNat off + 5 := u64_add_assoc _ 4 1
  have h42 : base + UInt64.ofNat off + 4 + 2 = base + UInt64.ofNat off + 6 := u64_add_assoc _ 4 2
  have h43 : base + UInt64.ofNat off + 4 + 3 = base + UInt64.ofNat off + 7 := u64_add_assoc _ 4 3
  unfold byteArrayReadU64 byteArrayReadU32 SvmState.readU64 SvmState.readU32
  rw [h41, h42, h43, h0, h1, h2, h3, h4,
      show off + 4 + 1 = off + 5 by omega, h5,
      show off + 4 + 2 = off + 6 by omega, h6,
      show off + 4 + 3 = off + 7 by omega, h7,
      hAdd 1 (by decide), hAdd 2 (by decide), hAdd 3 (by decide),
      hAdd 4 (by decide), hAdd 5 (by decide), hAdd 6 (by decide), hAdd 7 (by decide)]
  rfl

/-- Reconstruct a `ChainAcct` from a non-duplicate account slot at `p` in `sPost`. -/
def readChainAcctFromSlot (sPost : SvmState) (key : Pubkey) (p : Ptr) (exec : Bool) : ChainAcct :=
  let owner := readPubkey sPost (AccountView.ownerPtr p)
  let lamports := sPost.readU64 (p + ABI.accLamportsOffset)
  let dataLen := (sPost.readU64 (p + ABI.accDataLenOffset)).toNat
  let data := readByteArray sPost (AccountView.dataPtr p) dataLen
  { key := key, owner := owner, lamports := lamports, data := data, executable := exec }

/-- Write back ALL writable non-duplicate accounts in `metas` from `sPost` into `accts`.
    Matches real Agave (`solana_svm::transaction_processor`): any writable account whose
    post-transaction `lamports == 0` is deleted/reaped (`none`, NOT a 0-lamport tombstone),
    while live accounts (`lamports != 0`) write back `some aPost` (propagating BOTH `progId`-owned
    account mutations AND CPI-mutated writable accounts such as SPL Token v1 balances, System
    Program allocations/assignments, and external matchers). Read-only accounts and accounts not
    in `metas` are left untouched! -/
def commitAcctsGo (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec) (sPost : SvmState)
    (idx : Nat) : List TxAccMeta → List SerializedAccSpec → (Pubkey → Option ChainAcct) →
    (Pubkey → Option ChainAcct)
  | m :: ms', spec :: ss', acc =>
    let acc' :=
      if metaIsWritable allMetas m.key && !spec.isDup then
        let p := accPtr ACC_MEM_LO allSpecs idx
        let aPost := readChainAcctFromSlot sPost m.key p (spec.isExecutable != 0)
        fun k => if k == m.key then (if aPost.lamports == 0 then none else some aPost) else acc k
      else acc
    commitAcctsGo allMetas allSpecs sPost (idx + 1) ms' ss' acc'
  | _, _, acc => acc

private theorem commitAcctsGo_keysConsistent (allMetas : List TxAccMeta)
    (allSpecs : List SerializedAccSpec) (sPost : SvmState) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct),
      (∀ k a, acc k = some a → a.key = k) →
      ∀ k a, commitAcctsGo allMetas allSpecs sPost idx ms ss acc k = some a → a.key = k := by
  intro idx ms
  induction ms generalizing idx with
  | nil => intro ss acc hkc k a ha; exact hkc k a ha
  | cons m ms' ih =>
    intro ss acc hkc k a ha
    cases ss with
    | nil => exact hkc k a ha
    | cons sp ss' =>
      apply ih (idx + 1) ss' _ ?_ k a ha
      intro k' a' ha'
      dsimp only at ha'
      split at ha'
      · dsimp only at ha'
        split at ha'
        · rename_i heq
          split at ha'
          · cases ha'
          · cases ha'
            exact (beq_iff_eq.mp heq).symm
        · exact hkc k' a' ha'
      · exact hkc k' a' ha'

/-- Commit a succeeding transaction's writable account updates back to persistent `Chain` state.
    Writes back ALL writable non-duplicate accounts in `metas` from `sPost` — reaping any
    writable account with post-transaction `lamports == 0` to `none` (exact Agave 0-lamport
    account deletion semantics, allowing closed accounts to be re-created cleanly at the same
    pubkey), and otherwise writing `some aPost` (propagating both `progId`-owned state and
    CPI-mutated writable accounts such as SPL Token v1, System Program, and external matchers).
    `sysInvokeSignedC` enforces Agave's ownership/lamport rules on callees and programs establish
    `WritesWithin` their own accounts + CPI targets.

    Note (Issue #81): Agave (`svm/src/transaction_processor.rs:1188-1199`) runs a post-transaction
    rent-state verification (`InsufficientFundsForRent`) rejecting transactions that leave a writable
    account rent-paying unless it was already rent-paying without growing data, losing lamports, or
    changing owner. Omitting that check in `commitTx` is a model-loose over-approximation (preserving
    universal commit-safety invariants) while `RentStateTransitionValid` captures the exact Agave rule. -/
def commitTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState) : Chain :=
  let specs := txAccSpecs c metas signers
  { c with
    accts := commitAcctsGo metas specs sPost 0 metas specs c.accts
    keysConsistent := commitAcctsGo_keysConsistent metas specs sPost 0 metas specs c.accts c.keysConsistent }

-- `LeanSVM.rentExemptMinBalance` is defined in `LeanSVM.Runtime`.

/-- Executable Agave post-transaction rent-state transition check (`rent_calculator.rs:96-186`
    and SIMD-392 `transaction_account_state_info.rs:75-89`).
    Returns `true` iff `pre ↦ post` avoids `InsufficientFundsForRent`: `post.lamports = 0`,
    `post` is rent-exempt (`post.lamports ≥ rentExemptMinBalance r post.data.size`), or `pre`
    was already nonzero and neither shrunk lamports, grew data, nor changed owner. -/
def rentStateTransitionValid (r : RentSysvar) (pre post : ChainAcct) : Bool :=
  post.lamports == 0 ||
  decide (rentExemptMinBalance r post.data.size ≤ post.lamports.toNat) ||
  (pre.lamports > 0 &&
   decide (post.data.size ≤ pre.data.size) &&
   post.owner == pre.owner &&
   post.lamports ≥ pre.lamports)

/-- Prop-level Agave post-transaction rent-state transition validity. -/
def RentStateTransitionValid (r : RentSysvar) (pre post : ChainAcct) : Prop :=
  rentStateTransitionValid r pre post = true

/-- Read-only accounts (and accounts absent from `metas`) are NEVER modified by `commitTx`. -/
theorem commitTx_readOnly_eq (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) {k : Pubkey} (hRO : metaIsWritable metas k = false) :
    (commitTx c metas signers sPost).accts k = c.accts k := by
  unfold commitTx
  dsimp only
  suffices ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct),
      commitAcctsGo metas (txAccSpecs c metas signers) sPost idx ms ss acc k = acc k from
    this 0 metas (txAccSpecs c metas signers) c.accts
  intro idx ms
  induction ms generalizing idx with
  | nil => intro ss acc; rfl
  | cons m ms' ih =>
    intro ss acc
    cases ss with
    | nil => rfl
    | cons sp ss' =>
      unfold commitAcctsGo
      rw [ih (idx + 1) ss']
      split
      · rename_i hw
        simp only [Bool.and_eq_true] at hw
        by_cases hkm : k = m.key
        · subst hkm
          rw [hRO] at hw; cases hw.1
        · simp only [beq_iff_eq, hkm, ↓reduceIte]
      · rfl

/-- Single-account writable commit lookup lemma (models Agave 0-lamport reaping). -/
theorem commitTx_single_writable (c : Chain) (m : TxAccMeta) (signers : List Pubkey) (sPost : SvmState)
    (hw : m.isWritable = true) :
    let aPost := readChainAcctFromSlot sPost m.key
      (accPtr ACC_MEM_LO (txAccSpecs c [m] signers) 0)
      (c.acctOrEmpty m.key).executable
    (commitTx c [m] signers sPost).accts m.key =
      if aPost.lamports == 0 then none else some aPost := by
  unfold commitTx
  dsimp only
  have hSpec : txAccSpecs c [m] signers =
      [{ isDup := false, dupIdx := ABI.nonDupMarker,
         isSigner := if signers.contains m.key then 1 else 0,
         isWritable := if metaIsWritable [m] m.key then 1 else 0,
         isExecutable := if (c.acctOrEmpty m.key).executable then 1 else 0,
         key := m.key, owner := (c.acctOrEmpty m.key).owner,
         lamports := (c.acctOrEmpty m.key).lamports,
         dataLen := UInt64.ofNat (c.acctOrEmpty m.key).data.size }] := rfl
  have hW : metaIsWritable [m] m.key = true := by
    unfold metaIsWritable; simp [hw]
  rw [hSpec]
  unfold commitAcctsGo commitAcctsGo
  simp only [hW, Bool.not_false, Bool.and_true, ↓reduceIte, beq_self_eq_true]
  cases hEx : (c.acctOrEmpty m.key).executable <;> simp

/-- Single-account writable commit reaping: 0 post-lamports deletes the account (`none`). -/
theorem commitTx_single_writable_reaped (c : Chain) (m : TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) (hw : m.isWritable = true)
    (hZero : sPost.readU64
      (accPtr ACC_MEM_LO (txAccSpecs c [m] signers) 0 + ABI.accLamportsOffset) = 0) :
    (commitTx c [m] signers sPost).accts m.key = none := by
  have h := commitTx_single_writable c m signers sPost hw
  dsimp only at h
  have hLam : (readChainAcctFromSlot sPost m.key
      (accPtr ACC_MEM_LO (txAccSpecs c [m] signers) 0)
      (c.acctOrEmpty m.key).executable).lamports = 0 := hZero
  rw [hLam] at h
  simpa using h

/-- Single-account writable commit live writeback: nonzero post-lamports commits `some aPost`. -/
theorem commitTx_single_writable_live (c : Chain) (m : TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) (hw : m.isWritable = true)
    (hLive : sPost.readU64
      (accPtr ACC_MEM_LO (txAccSpecs c [m] signers) 0 + ABI.accLamportsOffset) ≠ 0) :
    (commitTx c [m] signers sPost).accts m.key =
      some (readChainAcctFromSlot sPost m.key
        (accPtr ACC_MEM_LO (txAccSpecs c [m] signers) 0)
        (c.acctOrEmpty m.key).executable) := by
  have h := commitTx_single_writable c m signers sPost hw
  dsimp only at h
  have hBeq : ((readChainAcctFromSlot sPost m.key
      (accPtr ACC_MEM_LO (txAccSpecs c [m] signers) 0)
      (c.acctOrEmpty m.key).executable).lamports == 0) = false :=
    beq_false_of_ne hLive
  rw [hBeq] at h
  simpa using h

/-- Execute one Solana transaction against `entrypoint` on persistent account database `c`:
    serializes `c` into a fresh `SvmState`, runs `entrypoint ACC_MEM_LO`, commits writable
    accounts via `commitTx` on `.ok () sPost`, and atomically reverts to `c` on `.err`. -/
def executeChainTxn (c : Chain) (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Chain :=
  let sPre := serializeTx c metas signers ix progId
  match entrypoint ACC_MEM_LO sPre with
  | .ok () sPost => commitTx c metas signers sPost
  | .err _ _     => c

/-- Atomic transaction invariant preservation on `Chain`. -/
theorem executeChainTxn_preserves {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {Inv : Chain → Prop} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hInv : Inv c)
    (hOk : ∀ sPost, entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost →
      Inv (commitTx c metas signers sPost)) :
    Inv (executeChainTxn c progId entrypoint metas signers ix) := by
  unfold executeChainTxn
  dsimp only
  cases h : entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) with
  | err _ _ => exact hInv
  | ok u sPost =>
    cases u
    exact hOk sPost h

/-! #### Agave Top-Level Post-Instruction Enforcement (`executeAgaveTxn`, `#125`) -/

/-- Non-duplicate serialized slots `(slotPtr, isWritable)` for Agave top-level enforcement. -/
def agaveSlotSpecsGo (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec)
    (idx : Nat) : List TxAccMeta → List SerializedAccSpec → List (UInt64 × Bool)
  | m :: ms', spec :: ss' =>
    let rest := agaveSlotSpecsGo allMetas allSpecs (idx + 1) ms' ss'
    if !spec.isDup then
      (accPtr ACC_MEM_LO allSpecs idx, metaIsWritable allMetas m.key) :: rest
    else rest
  | _, _ => []

/-- All non-duplicate `(slotPtr, isWritable)` pairs for a serialized transaction. -/
def agaveSlotSpecs (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) :
    List (UInt64 × Bool) :=
  let specs := txAccSpecs c metas signers
  agaveSlotSpecsGo metas specs 0 metas specs

/-- Exact mathematical (`Nat`) lamport sum across non-duplicate transaction slots. -/
def sumSlotLamports (mem : UInt64 → UInt8) (slots : List (UInt64 × Bool)) : Nat :=
  slots.foldl (fun acc slot => acc + (memReadU64 mem (slot.1 + 72)).toNat) 0

/-- Agave top-level serializer: extends `serializeTx` with `cpiBaselineMem` and `cpiBaselineSlots`
    so `sysInvokeSignedC` enforces direct-diff rules before every CPI and refreshes the baseline
    after every successful CPI. -/
def serializeAgaveTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) : SvmState :=
  let sPre := serializeTx c metas signers ix progId
  { sPre with
    cpiBaselineMem := some sPre.mem
    cpiBaselineSlots := agaveSlotSpecs c metas signers }

/-- Agave post-instruction check (`lean-svm#125`):
    1. Read-only immutability: non-writable slots keep identical lamports, owner, length, and data.
    2. Account ownership (CPI-only foreign writes): writable non-`progId`-owned slots cannot be
       directly debited, reassigned, resized, or mutated outside CPI (`cpiDirectDiffValid` against
       the post-last-CPI baseline `cpiBaselineMem`).
    3. Lamport conservation: mathematical sum of lamports across all non-duplicate slots is
       conserved (`sumSlotLamports sPost.mem slots = sumSlotLamports sPre.mem slots`). -/
def agavePostCheck (sPre sPost : SvmState) (progId : Pubkey)
    (slots : List (UInt64 × Bool)) : Bool :=
  let baseMem := sPost.cpiBaselineMem.getD sPre.mem
  cpiDirectDiffValid baseMem sPost.mem (pubkeyToBytes progId) slots &&
  (sumSlotLamports sPost.mem slots == sumSlotLamports sPre.mem slots)

/-- Execute one Solana transaction with Agave top-level enforcement, returning `(postChain, ok)`.
    Any read-only write, illegal direct foreign-account write/debit, or lamport imbalance rolls
    back atomically to `(c, false)`. -/
def executeAgaveTxnWithStatus (c : Chain) (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Chain × Bool :=
  let sPre := serializeAgaveTx c metas signers ix progId
  let slots := agaveSlotSpecs c metas signers
  match entrypoint ACC_MEM_LO sPre with
  | .ok () sPost =>
    if agavePostCheck sPre sPost progId slots then
      (commitTx c metas signers sPost, true)
    else
      (c, false)
  | .err _ _ => (c, false)

/-- Execute one Solana transaction with Agave top-level enforcement, returning the post `Chain`. -/
def executeAgaveTxn (c : Chain) (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Chain :=
  (executeAgaveTxnWithStatus c progId entrypoint metas signers ix).1

/-- Any differing byte at offset `k < n` refutes `memEqRangeBool m1 m2 base n`. -/
theorem memEqRangeBool_false_of_ne {m1 m2 : UInt64 → UInt8} {base : UInt64} {n k : Nat}
    (hk : k < n) (hNe : m1 (base + UInt64.ofNat k) ≠ m2 (base + UInt64.ofNat k)) :
    memEqRangeBool m1 m2 base n = false := by
  induction n generalizing base k with
  | zero => omega
  | succ n' ih =>
    unfold memEqRangeBool
    cases k with
    | zero =>
      have h0 : base + UInt64.ofNat 0 = base := by
        change base + 0 = base
        exact UInt64.add_zero base
      rw [h0] at hNe
      simp [beq_false_of_ne hNe]
    | succ k' =>
      have hStep : base + UInt64.ofNat (k' + 1) = (base + 1) + UInt64.ofNat k' := by
        apply UInt64.toNat_inj.mp
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_one]
        rw [Nat.mod_add_mod, Nat.add_mod (base.toNat + 1), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_assoc, Nat.add_comm 1 k', Nat.add_mod_mod]
      rw [hStep] at hNe
      rw [ih (Nat.lt_of_succ_lt_succ hk) hNe, Bool.and_false]

/-- `commitTx` depends only on `sPost.mem`. -/
theorem commitTx_eq_of_mem_eq (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    {s1 s2 : SvmState} (hMem : s1.mem = s2.mem) :
    commitTx c metas signers s1 = commitTx c metas signers s2 := by
  have hRead : ∀ key p exec, readChainAcctFromSlot s1 key p exec = readChainAcctFromSlot s2 key p exec := by
    intro key p exec
    unfold readChainAcctFromSlot readPubkey readByteArray SvmState.readU64 SvmState.readU32
    dsimp only
    rw [hMem]
  have hGo : ∀ idx ms ss acc,
      commitAcctsGo metas (txAccSpecs c metas signers) s1 idx ms ss acc =
      commitAcctsGo metas (txAccSpecs c metas signers) s2 idx ms ss acc := by
    intro idx ms
    induction ms generalizing idx with
    | nil =>
      intro ss acc
      rfl
    | cons m ms' ih =>
      intro ss acc
      cases ss with
      | nil => rfl
      | cons sp ss' =>
        unfold commitAcctsGo
        simp only [hRead]
        exact ih (idx + 1) ss' _
  unfold commitTx
  simp only [hGo]

/-- Any execution failing `agavePostCheck` is rejected and rolls back to `(c, false)`. -/
theorem executeAgaveTxnWithStatus_reject_of_check_false
    {c : Chain} {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hRun : entrypoint ACC_MEM_LO (serializeAgaveTx c metas signers ix progId) = .ok () sPost)
    (hFail : agavePostCheck (serializeAgaveTx c metas signers ix progId) sPost progId
      (agaveSlotSpecs c metas signers) = false) :
    executeAgaveTxnWithStatus c progId entrypoint metas signers ix = (c, false) := by
  unfold executeAgaveTxnWithStatus
  dsimp only
  rw [hRun]
  dsimp only
  rw [hFail]
  rfl

/-- `ValidSerializedInput` depends only on `s.mem`. -/
theorem ValidSerializedInput.of_mem_eq {s1 s2 : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hMem : s2.mem = s1.mem) (hv : ValidSerializedInput s1 input accs ixLen) :
    ValidSerializedInput s2 input accs ixLen := by
  have hR8 : ∀ p, s2.readU8 p = s1.readU8 p := fun p => congrFun hMem p
  have hR32 : ∀ p, s2.readU32 p = s1.readU32 p := by
    intro p
    unfold SvmState.readU32
    simp only [hMem]
  have hR64 : ∀ p, s2.readU64 p = s1.readU64 p := by
    intro p
    unfold SvmState.readU64
    simp only [hR32]
  have hRPk : ∀ p, readPubkey s2 p = readPubkey s1 p := by
    intro p
    unfold readPubkey
    simp only [hR64]
  refine
    { aboveAccLo := hv.aboveAccLo
      noWrap := hv.noWrap
      lenLt64 := hv.lenLt64
      numAccsEq := (hR64 input).trans hv.numAccsEq
      slotsValid := fun k hk => ?_
      ixLenEq := (hR64 (afterAccsPtr input accs)).trans hv.ixLenEq }
  have hs := hv.slotsValid k hk
  unfold ValidAccSlot at hs ⊢
  simp only [hR8, hRPk, hR64]
  exact hs

/-- `serializeAgaveTx` inherits `serializeTx_valid_input` directly (same `mem`). -/
theorem serializeAgaveTx_valid_input
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hMaxAccs : metas.length ≤ 255)
    (hDataSmall : ∀ m ∈ metas,
      (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hNoWrap :
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 < 2 ^ 64) :
    ValidSerializedInput (serializeAgaveTx c metas signers ix progId) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
  ValidSerializedInput.of_mem_eq
    (s1 := serializeTx c metas signers ix progId)
    (s2 := serializeAgaveTx c metas signers ix progId) rfl
    (serializeTx_valid_input c metas signers ix progId hMaxAccs hDataSmall hNoWrap)

/-- Atomic invariant preservation for `executeAgaveTxn` (with `agavePostCheck = true` available). -/
theorem executeAgaveTxn_preserves {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {Inv : Chain → Prop} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hInv : Inv c)
    (hOk : ∀ sPost,
      entrypoint ACC_MEM_LO (serializeAgaveTx c metas signers ix progId) = .ok () sPost →
      agavePostCheck (serializeAgaveTx c metas signers ix progId) sPost progId
        (agaveSlotSpecs c metas signers) = true →
      Inv (commitTx c metas signers sPost)) :
    Inv (executeAgaveTxn c progId entrypoint metas signers ix) := by
  unfold executeAgaveTxn executeAgaveTxnWithStatus
  dsimp only
  cases h : entrypoint ACC_MEM_LO (serializeAgaveTx c metas signers ix progId) with
  | err _ _ => exact hInv
  | ok u sPost =>
    cases u
    dsimp only
    cases hc : agavePostCheck (serializeAgaveTx c metas signers ix progId) sPost progId
        (agaveSlotSpecs c metas signers) with
    | false => exact hInv
    | true => exact hOk sPost h hc

/-- Equivalence for well-behaved programs: whenever the Agave-monitored execution matches the
    plain `serializeTx` execution on post-memory and passes `agavePostCheck`, `executeAgaveTxn`
    produces the exact same `Chain` as `executeChainTxn` with `agaveOk = true`. -/
theorem executeAgaveTxn_eq_executeChainTxn_of_valid
    (c : Chain) (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPostAg sPost : SvmState)
    (hRunAg : entrypoint ACC_MEM_LO (serializeAgaveTx c metas signers ix progId) = .ok () sPostAg)
    (hRunPlain : entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost)
    (hMem : sPostAg.mem = sPost.mem)
    (hValid : agavePostCheck (serializeAgaveTx c metas signers ix progId) sPostAg progId
      (agaveSlotSpecs c metas signers) = true) :
    executeAgaveTxn c progId entrypoint metas signers ix =
      executeChainTxn c progId entrypoint metas signers ix ∧
    (executeAgaveTxnWithStatus c progId entrypoint metas signers ix).2 = true := by
  unfold executeAgaveTxn executeAgaveTxnWithStatus executeChainTxn
  dsimp only
  rw [hRunAg, hRunPlain]
  dsimp only
  rw [hValid]
  simp only [↓reduceIte]
  exact ⟨commitTx_eq_of_mem_eq c metas signers hMem, trivial⟩

/-- `agavePostCheck = true` guarantees exact mathematical lamport conservation across all slots. -/
theorem agavePostCheck_lamports_conserved {sPre sPost : SvmState} {progId : Pubkey}
    {slots : List (UInt64 × Bool)} (h : agavePostCheck sPre sPost progId slots = true) :
    sumSlotLamports sPost.mem slots = sumSlotLamports sPre.mem slots := by
  unfold agavePostCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- `agavePostCheck = true` guarantees every read-only slot kept identical lamports, owner,
    data length, and data bytes relative to `baseMem = sPost.cpiBaselineMem.getD sPre.mem`. -/
theorem agavePostCheck_ro_unchanged {sPre sPost : SvmState} {progId : Pubkey}
    {slots : List (UInt64 × Bool)} {slotPtr : UInt64}
    (h : agavePostCheck sPre sPost progId slots = true) (hMem : (slotPtr, false) ∈ slots) :
    let baseMem := sPost.cpiBaselineMem.getD sPre.mem
    memReadU64 sPost.mem (slotPtr + 72) = memReadU64 baseMem (slotPtr + 72) ∧
    memEqRangeBool baseMem sPost.mem (slotPtr + 40) 32 = true ∧
    memReadU64 sPost.mem (slotPtr + 80) = memReadU64 baseMem (slotPtr + 80) ∧
    memEqRangeBool baseMem sPost.mem (slotPtr + 88) (memReadU64 baseMem (slotPtr + 80)).toNat = true := by
  unfold agavePostCheck cpiDirectDiffValid at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hSlot := h.1 (slotPtr, false) hMem
  dsimp only at hSlot
  simp only [Bool.not_false, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hSlot
  exact ⟨hSlot.1.1, hSlot.1.2, hSlot.2.1, hSlot.2.2⟩

/-- `agavePostCheck = true` guarantees every writable non-`progId`-owned slot cannot be directly
    debited, reassigned, resized, or data-mutated relative to `baseMem`. -/
theorem agavePostCheck_foreign_no_direct_write {sPre sPost : SvmState} {progId : Pubkey}
    {slots : List (UInt64 × Bool)} {slotPtr : UInt64}
    (h : agavePostCheck sPre sPost progId slots = true) (hMem : (slotPtr, true) ∈ slots)
    (hForeign : memReadBytes (sPost.cpiBaselineMem.getD sPre.mem) (slotPtr + 40) 32 ≠
      pubkeyToBytes progId) :
    let baseMem := sPost.cpiBaselineMem.getD sPre.mem
    memReadU64 sPost.mem (slotPtr + 72) ≥ memReadU64 baseMem (slotPtr + 72) ∧
    memEqRangeBool baseMem sPost.mem (slotPtr + 40) 32 = true ∧
    memReadU64 sPost.mem (slotPtr + 80) = memReadU64 baseMem (slotPtr + 80) ∧
    memEqRangeBool baseMem sPost.mem (slotPtr + 88) (memReadU64 baseMem (slotPtr + 80)).toNat = true := by
  unfold agavePostCheck cpiDirectDiffValid at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hSlot := h.1 (slotPtr, true) hMem
  dsimp only at hSlot
  have hOwnF : (memReadBytes (sPost.cpiBaselineMem.getD sPre.mem) (slotPtr + 40) 32 ==
      pubkeyToBytes progId) = false := beq_false_of_ne hForeign
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hOwnF, Bool.not_false,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSlot
  exact ⟨hSlot.1.1, hSlot.1.2, hSlot.2.1, hSlot.2.2⟩

/-- Keys that an external (non-`progId`) transaction can NEVER sign for:
    1. An off-curve PDA belonging to `progId` (`isOffCurve k ∧ isProgPda k`): cannot sign
       top-level transactions (off-curve) and cannot be signed via `invoke_signed` by any
       program other than `progId`.
    2. An on-curve user key outside `allowedSigners` (`¬ isOffCurve k ∧ ¬ allowedSigners k`):
       an honest non-signing user whose Ed25519 private key the adversary does not control. -/
def ExternalCannotSign (isOffCurve : IsOffCurvePda) (isProgPda : Pubkey → Prop)
    (allowedSigners : Pubkey → Prop) (k : Pubkey) : Prop :=
  (isOffCurve k ∧ isProgPda k) ∨ (¬ isOffCurve k ∧ ¬ allowedSigners k)

/-- **Single-Step Account-Database Solana World Transition (`ChainStep`, Blocker 2 / A5 / C12)**:
    Enforces ONLY real Agave/Solana runtime rules (never under-approximates external programs,
    lamport credits to program-owned accounts, oracle pushes, third-party matchers, unsolicited
    SPL donations, or adversarial slot jumps!):
    1. `targetTx`: executes the ACTUAL `entrypoint` via `executeChainTxn` with unforgeable
       top-level on-curve `signers` (`∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k`).
       *(Note on inbound CPI: `targetTx` models top-level on-curve signers; inbound CPI from
       external programs holding PDA signing authority is covered either by a deployment fact
       that no external program holds PDA signing authority over protected user records, or by
       extending the trace relation with a protocol-specific `cpiTx` step.)*
    2. `tick`: arbitrary non-decreasing slot advance (`c.slot ≤ c'.slot`), accounts unchanged.
    3. `externalTx`: arbitrary external transaction constrained ONLY by:
       - Agave Account Ownership Rule (`progId`-owned accounts keep identical `owner`, `data`,
         and `executable`, while permitting arbitrary non-decreasing external lamport credits
         `a.lamports ≤ lam'`; and no external program can fabricate a nonzero-data `progId`-owned
         account since `SystemProgram::Assign` requires zeroed data),
       - SPL Token v1 External Authority Rule (initialized SPL Token v1 accounts whose owner and
         active delegate both satisfy `ExternalCannotSign` cannot be debited/closed/hijacked,
         while unsolicited credits/donations ARE allowed! Note: `CloseAccount` with an explicit
         `close_authority` on zero-balance or native-wSOL accounts is modeled separately via
         `SplTokenV1AcctRuleFull` in `MessageLayer.lean`; standard vaults initialized by
         `InitializeAccount3` have `splCloseAuthOpt = 0` and `splDelegateOpt = 0`),
       - Non-decreasing slot (`c.slot ≤ c'.slot`). -/
inductive ChainStep (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (isOffCurve : IsOffCurvePda) (isProgPda : Pubkey → Prop)
    (allowedSigners : Pubkey → Prop) : Chain → Chain → Prop where
  | targetTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) :
      ChainStep progId entrypoint isOffCurve isProgPda allowedSigners
        c (executeChainTxn c progId entrypoint metas signers ix)
  | tick {c c' : Chain}
      (hSlot : c.slot.toNat ≤ c'.slot.toNat)
      (hAccts : c'.accts = c.accts) :
      ChainStep progId entrypoint isOffCurve isProgPda allowedSigners c c'
  | externalTx {c c' : Chain}
      (hProgOwned : ∀ k a, c.accts k = some a → a.owner = progId →
        ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts k = some { a with lamports := lam' })
      (hNoFakeProgAcct : ∀ k a', c.accts k = none → c'.accts k = some a' → a'.owner = progId →
        ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0)
      (hSplAuth : ∀ k a, c.accts k = some a →
        a.isInitSplTokenV1 →
        ExternalCannotSign isOffCurve isProgPda allowedSigners a.splOwner →
        (a.splDelegateOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splDelegate) →
        (a.splCloseAuthOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splCloseAuth) →
        ∃ a', c'.accts k = some a' ∧
          a'.isInitSplTokenV1 ∧
          a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
          a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
          a'.splCloseAuthOpt = a.splCloseAuthOpt ∧ a'.splCloseAuth = a.splCloseAuth ∧
          a.splAmount.toNat ≤ a'.splAmount.toNat)
      (hSlot : c.slot.toNat ≤ c'.slot.toNat) :
      ChainStep progId entrypoint isOffCurve isProgPda allowedSigners c c'

/-- **DERIVED THEOREM (`externalTx_pda_vault_non_debit`)**:
    Non-debit of any PDA-owned SPL Token v1 vault (with `splDelegateOpt = 0` and off-curve
    `progId` PDA authority `vaultAuth`) under `externalTx` is DERIVED directly from SPL Token v1
    authority + Ed25519 off-curve separation — NOT assumed as a separate axiom! -/
theorem externalTx_pda_vault_non_debit
    {isOffCurve : IsOffCurvePda} {isProgPda : Pubkey → Prop}
    {allowedSigners : Pubkey → Prop} {c c' : Chain}
    (hSplAuth : ∀ k a, c.accts k = some a →
      a.isInitSplTokenV1 →
      ExternalCannotSign isOffCurve isProgPda allowedSigners a.splOwner →
      (a.splDelegateOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splDelegate) →
      (a.splCloseAuthOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splCloseAuth) →
      ∃ a', c'.accts k = some a' ∧
        a'.isInitSplTokenV1 ∧
        a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
        a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
        a'.splCloseAuthOpt = a.splCloseAuthOpt ∧ a'.splCloseAuth = a.splCloseAuth ∧
        a.splAmount.toNat ≤ a'.splAmount.toNat)
    {vaultKey : Pubkey} {a : ChainAcct}
    (hVault : c.accts vaultKey = some a)
    (hInit : a.isInitSplTokenV1)
    (hOff : isOffCurve a.splOwner)
    (hPda : isProgPda a.splOwner)
    (hNoDel : a.splDelegateOpt = 0)
    (hNoClose : a.splCloseAuthOpt = 0) :
    ∃ a', c'.accts vaultKey = some a' ∧
      a'.isInitSplTokenV1 ∧
      a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
      a'.splDelegateOpt = 0 ∧
      a'.splCloseAuthOpt = 0 ∧
      a.splAmount.toNat ≤ a'.splAmount.toNat := by
  rcases hSplAuth vaultKey a hVault hInit (Or.inl ⟨hOff, hPda⟩) (Or.inl hNoDel) (Or.inl hNoClose) with
    ⟨a', hEq, hInit', hMint, hOwn, hDelOpt, _, hClsOpt, _, hBal⟩
  exact ⟨a', hEq, hInit', hMint, hOwn, by rw [hDelOpt, hNoDel], by rw [hClsOpt, hNoClose], hBal⟩

/-- Arbitrary finite multi-transaction trace over the persistent Account-Database `Chain`. -/
inductive ChainTrace (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (isOffCurve : IsOffCurvePda) (isProgPda : Pubkey → Prop)
    (allowedSigners : Pubkey → Prop) : Chain → Chain → Prop where
  | refl (c : Chain) :
      ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c c
  | step {c0 c1 c2 : Chain}
      (hTr : ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 c1)
      (hStep : ChainStep progId entrypoint isOffCurve isProgPda allowedSigners c1 c2) :
      ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 c2

theorem ChainTrace.single {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda : Pubkey → Prop} {allowedSigners : Pubkey → Prop}
    {c0 c1 : Chain}
    (h : ChainStep progId entrypoint isOffCurve isProgPda allowedSigners c0 c1) :
    ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 c1 :=
  ChainTrace.step (ChainTrace.refl c0) h

theorem ChainTrace.trans {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda : Pubkey → Prop} {allowedSigners : Pubkey → Prop}
    {c0 c1 c2 : Chain}
    (h1 : ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 c1)
    (h2 : ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c1 c2) :
    ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 c2 := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact ChainTrace.step ih hs

/-- **THEOREM (`chainTrace_preserves`, Blocker 2 / A5 / C12 — Master Multi-Tx Preservation)**:
    Prove ANY safety, solvency, or authorization invariant `Inv : Chain → Prop` across ARBITRARY
    interleaved multi-transaction traces (target txs with unforgeable signers + slot ticks +
    arbitrary external txs) by discharging:
    1. `hTarget`: every succeeding `entrypoint` execution with valid on-curve `signers` commits
       a `Chain` preserving `Inv`,
    2. `hTick`: slot advance with unchanged accounts preserves `Inv`,
    3. `hExt`: external transactions obeying Agave's ownership & SPL authority rules preserve `Inv`.
    Atomic revert on `.err` is discharged automatically! -/
theorem chainTrace_preserves {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda : Pubkey → Prop} {allowedSigners : Pubkey → Prop}
    {Inv : Chain → Prop}
    (hTarget : ∀ c metas signers ix sPost,
      Inv c →
      (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost →
      Inv (commitTx c metas signers sPost))
    (hTick : ∀ c c', Inv c → c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Inv c')
    (hExt : ∀ c c', Inv c →
      (∀ k a, c.accts k = some a → a.owner = progId →
        ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts k = some { a with lamports := lam' }) →
      (∀ k a', c.accts k = none → c'.accts k = some a' → a'.owner = progId →
        ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0) →
      (∀ k a, c.accts k = some a →
        a.isInitSplTokenV1 →
        ExternalCannotSign isOffCurve isProgPda allowedSigners a.splOwner →
        (a.splDelegateOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splDelegate) →
        (a.splCloseAuthOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splCloseAuth) →
        ∃ a', c'.accts k = some a' ∧
          a'.isInitSplTokenV1 ∧
          a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
          a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
          a'.splCloseAuthOpt = a.splCloseAuthOpt ∧ a'.splCloseAuth = a.splCloseAuth ∧
          a.splAmount.toNat ≤ a'.splAmount.toNat) →
      c.slot.toNat ≤ c'.slot.toNat →
      Inv c')
    {c0 cN : Chain}
    (hTr : ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 cN)
    (hInit : Inv c0) :
    Inv cN := by
  induction hTr with
  | refl => exact hInit
  | step _ hStep ih =>
    cases hStep with
    | targetTx metas signers ix hSign =>
      exact executeChainTxn_preserves ih (fun sPost hok => hTarget _ metas signers ix sPost ih hSign hok)
    | tick hSlot hAccts => exact hTick _ _ ih hSlot hAccts
    | externalTx hOwn hNoFake hSpl hSlot => exact hExt _ _ ih hOwn hNoFake hSpl hSlot

/-- **THEOREM (`chainTrace_monotonic`, A5/C12)**:
    If a metric `f : Chain → Nat` is non-decreasing on every `ChainStep`, it is non-decreasing
    across any `ChainTrace`. -/
theorem chainTrace_monotonic {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda : Pubkey → Prop} {allowedSigners : Pubkey → Prop}
    (f : Chain → Nat)
    (hStep : ∀ c c', ChainStep progId entrypoint isOffCurve isProgPda allowedSigners c c' → f c ≤ f c')
    {c0 cN : Chain}
    (hTr : ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 cN) :
    f c0 ≤ f cN := by
  induction hTr with
  | refl => exact Nat.le_refl _
  | step _ hs ih => exact Nat.le_trans ih (hStep _ _ hs)

/-! ### 3. Generic Token-Ledger Conservation & CPI → `VaultLedgerTrace` Bridge (C9 → C13) -/

/-- A single signed SPL Token transfer event affecting a vault token account. -/
inductive VaultTransfer where
  | credit (amt : UInt64)
  | debit  (amt : UInt64)
  deriving DecidableEq, Repr

/-- Exact signed integer delta of a single `VaultTransfer`. -/
def VaultTransfer.delta : VaultTransfer → Int
  | .credit amt => (amt.toNat : Int)
  | .debit  amt => - (amt.toNat : Int)

/-- Exact signed integer sum of a list of `VaultTransfer`s. -/
def netTransferDelta : List VaultTransfer → Int
  | [] => 0
  | t :: rest => t.delta + netTransferDelta rest

/-- A trace of intermediate states witnessing that every state transition from `s0` to `sN`
    either leaves `splBalance vaultTok` unchanged (program-owned state writes) OR applies
    a checked SPL Token transfer event (`credit` / `debit`) to `vaultTok`. -/
inductive VaultLedgerTrace (vaultTok : AccountView) :
    SvmState → SvmState → List VaultTransfer → Prop where
  | refl (s : SvmState) : VaultLedgerTrace vaultTok s s []
  | noVaultWrite {s0 s1 s2 : SvmState} {ts : List VaultTransfer}
      (hSame : splBalance s1 vaultTok = splBalance s0 vaultTok)
      (hRest : VaultLedgerTrace vaultTok s1 s2 ts) :
      VaultLedgerTrace vaultTok s0 s2 ts
  | creditStep {s0 s1 s2 : SvmState} {amt : UInt64} {ts : List VaultTransfer}
      (hNoOv : (splBalance s0 vaultTok).toNat + amt.toNat < 2 ^ 64)
      (hUpd  : splBalance s1 vaultTok = splBalance s0 vaultTok + amt)
      (hRest : VaultLedgerTrace vaultTok s1 s2 ts) :
      VaultLedgerTrace vaultTok s0 s2 (.credit amt :: ts)
  | debitStep {s0 s1 s2 : SvmState} {amt : UInt64} {ts : List VaultTransfer}
      (hBal  : amt.toNat ≤ (splBalance s0 vaultTok).toNat)
      (hUpd  : splBalance s1 vaultTok = splBalance s0 vaultTok - amt)
      (hRest : VaultLedgerTrace vaultTok s1 s2 ts) :
      VaultLedgerTrace vaultTok s0 s2 (.debit amt :: ts)

/-- Bridge: any `WritesWithin R m` step whose write region `R` is disjoint from the 8-byte
    `splBalance` word `[AccountView.dataPtr vaultTok + 64, +8)` produces a `noVaultWrite` step! -/
theorem splBalance_preserved_of_writesWithin {α : Type} {R : UInt64 → Prop} {m : SolanaM α}
    (hw : WritesWithin R m) {s s' : SvmState} {a : α} (hok : m s = .ok a s')
    {vaultTok : AccountView} (hNW : (AccountView.dataPtr vaultTok + SPL_TOKEN_AMOUNT_OFF).toNat + 8 ≤ 2 ^ 64)
    (hDisj : ∀ x, inSpan (AccountView.dataPtr vaultTok + SPL_TOKEN_AMOUNT_OFF) 8 x → ¬ R x) :
    splBalance s' vaultTok = splBalance s vaultTok :=
  WritesWithin.readU64_outside hw hok hNW hDisj

/-- **THEOREM (`vaultLedger_of_splTransferChecked_credit`, C9 → C13 Bridge)**:
    Derives a `VaultLedgerTrace.creditStep` directly from a succeeding `defaultCpiHandler`
    SPL Token v1 `TransferChecked` (op 12) whose destination is `vaultTok`! -/
theorem vaultLedger_of_splTransferChecked_credit
    {vaultTok : AccountView} {s s' s2 : SvmState} {ts : List VaultTransfer}
    (inv : CpiInvocation) (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv s.mem inv)
    (hLen : inv.dataLen ≥ 10)
    (hOp : s.mem inv.dataPtr = 12)
    (hResolved : resolveDefaultCpiInfos s.mem inv = some (src :: mint :: dst :: auth :: rest))
    (hOk : defaultCpiHandler s.mem inv = (0, s'.mem))
    (hDstVault : dst.dataPtr = AccountView.dataPtr vaultTok)
    (hNotSelf : memEq32 s.mem src.keyPtr dst.keyPtr = false)
    (hNonNat : memReadU32 s.mem (src.dataPtr + 109) = 0)
    (hDisj : spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8)
    (hSrcNW : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64)
    (hDstNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hRest : VaultLedgerTrace vaultTok s' s2 ts) :
    VaultLedgerTrace vaultTok s s2 (.credit (memReadU64 s.mem (inv.dataPtr + 1)) :: ts) := by
  have hSpec := defaultCpiHandler_splTransferChecked_ok s.mem s'.mem inv src mint dst auth rest
    hProg hLen hOp hResolved hOk
  have ⟨hNoOv, _, hDstUpd, _⟩ := hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hNotSelf hNonNat hDisj hSrcNW hDstNW
  refine VaultLedgerTrace.creditStep (s1 := s') ?_ ?_ hRest
  · simpa only [splBalance, SPL_TOKEN_AMOUNT_OFF, ← hDstVault, memReadU64_eq_readU64] using hNoOv
  · simpa only [splBalance, SPL_TOKEN_AMOUNT_OFF, ← hDstVault, memReadU64_eq_readU64] using hDstUpd

/-- **THEOREM (`vaultLedger_of_splTransferChecked_debit`, C9 → C13 Bridge)**:
    Derives a `VaultLedgerTrace.debitStep` directly from a succeeding `defaultCpiHandler`
    SPL Token v1 `TransferChecked` (op 12) whose source is `vaultTok`! -/
theorem vaultLedger_of_splTransferChecked_debit
    {vaultTok : AccountView} {s s' s2 : SvmState} {ts : List VaultTransfer}
    (inv : CpiInvocation) (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv s.mem inv)
    (hLen : inv.dataLen ≥ 10)
    (hOp : s.mem inv.dataPtr = 12)
    (hResolved : resolveDefaultCpiInfos s.mem inv = some (src :: mint :: dst :: auth :: rest))
    (hOk : defaultCpiHandler s.mem inv = (0, s'.mem))
    (hSrcVault : src.dataPtr = AccountView.dataPtr vaultTok)
    (hNotSelf : memEq32 s.mem src.keyPtr dst.keyPtr = false)
    (hNonNat : memReadU32 s.mem (src.dataPtr + 109) = 0)
    (hDisj : spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8)
    (hSrcNW : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64)
    (hDstNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hRest : VaultLedgerTrace vaultTok s' s2 ts) :
    VaultLedgerTrace vaultTok s s2 (.debit (memReadU64 s.mem (inv.dataPtr + 1)) :: ts) := by
  have hSpec := defaultCpiHandler_splTransferChecked_ok s.mem s'.mem inv src mint dst auth rest
    hProg hLen hOp hResolved hOk
  have hBal := hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ⟨_, hSrcUpd, _, _⟩ := hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hNotSelf hNonNat hDisj hSrcNW hDstNW
  refine VaultLedgerTrace.debitStep (s1 := s') ?_ ?_ hRest
  · simpa only [splBalance, SPL_TOKEN_AMOUNT_OFF, ← hSrcVault, memReadU64_eq_readU64] using hBal
  · simpa only [splBalance, SPL_TOKEN_AMOUNT_OFF, ← hSrcVault, memReadU64_eq_readU64] using hSrcUpd

/-- **THEOREM (`vault_delta_eq_signed_transfers`, C13 — Master Token-Ledger Conservation)**:
    For ANY handler execution decomposed into program-state writes (disjoint from `vaultTok+64`)
    and checked SPL Token `credit`/`debit` transfers on `vaultTok`, the exact integer change in
    `splBalance vaultTok` equals `netTransferDelta transfers`! -/
theorem vault_delta_eq_signed_transfers {vaultTok : AccountView}
    {sInit sFinal : SvmState} {transfers : List VaultTransfer}
    (hTr : VaultLedgerTrace vaultTok sInit sFinal transfers) :
    ((splBalance sFinal vaultTok).toNat : Int) - ((splBalance sInit vaultTok).toNat : Int) =
      netTransferDelta transfers := by
  induction hTr with
  | refl s =>
    simp [netTransferDelta]
  | noVaultWrite hSame _ ih =>
    rw [hSame] at ih
    exact ih
  | @creditStep s0 s1 s2 amt ts hNoOv hUpd _ ih =>
    have hNat : (splBalance s1 vaultTok).toNat = (splBalance s0 vaultTok).toNat + amt.toNat := by
      rw [hUpd, u64_add_toNat_noWrap hNoOv]
    simp only [netTransferDelta, VaultTransfer.delta]
    omega
  | @debitStep s0 s1 s2 amt ts hBal hUpd _ ih =>
    have hNat : (splBalance s1 vaultTok).toNat = (splBalance s0 vaultTok).toNat - amt.toNat := by
      rw [hUpd, u64_sub_toNat_noWrap hBal]
    simp only [netTransferDelta, VaultTransfer.delta]
    omega

/-- One-line corollary for a single deposit (`credit amt`): `bal' = bal + amt`. -/
theorem vault_delta_single_credit {vaultTok : AccountView} {s0 s1 : SvmState} {amt : UInt64}
    (hTr : VaultLedgerTrace vaultTok s0 s1 [.credit amt]) :
    (splBalance s1 vaultTok).toNat = (splBalance s0 vaultTok).toNat + amt.toNat := by
  have h := vault_delta_eq_signed_transfers hTr
  simp only [netTransferDelta, VaultTransfer.delta] at h
  omega

/-- One-line corollary for a single withdrawal (`debit amt`): `bal' + amt = bal`. -/
theorem vault_delta_single_debit {vaultTok : AccountView} {s0 s1 : SvmState} {amt : UInt64}
    (hTr : VaultLedgerTrace vaultTok s0 s1 [.debit amt]) :
    (splBalance s1 vaultTok).toNat + amt.toNat = (splBalance s0 vaultTok).toNat := by
  have h := vault_delta_eq_signed_transfers hTr
  simp only [netTransferDelta, VaultTransfer.delta] at h
  omega

/-! ### 4. Real-Handler Non-Vacuity Witness (`chainTrace_real_handler_witness`) -/

/-- Genuine `SolanaM` counter entrypoint used to witness non-vacuity of `ChainStep` / `ChainTrace`:
    parses 1 non-duplicate account, enforces `requireSigner` + `requireWritable`, reads an 8-byte
    delta from `ix`, and checked-adds it to `acc.data[0..8)`. -/
private def sampleCounterEntry (input : Ptr) : SolanaM Unit := do
  let (acc, ix, _) ← Input.parseStrict1 input
  requireSigner acc
  requireWritable acc
  SolanaM.require (ix.len >= 8) Err.invalidInstructionData
  let delta ← rawLoadU64 ix.ptr
  let _ ← addU64At (AccountView.dataPtr acc) 0 delta
  return ()

/-- **Concrete Real-Handler Non-Vacuity Witness (`chainTrace_real_handler_witness`)**:
    Executes the REAL `sampleCounterEntry` `SolanaM` program across a 3-step `ChainTrace`:
    1. `tick`: advances slot `0 → 10`,
    2. `targetTx` WITH `ownerKey ∈ signers`: SUCCEEDS and commits persisted account data `0 → 42`,
    3. `targetTx` WITHOUT `ownerKey ∈ signers` (`signers = []`): REVERTS atomically, leaving
       persisted account data at `42` (proving signer checks actually enforce authorization!). -/
theorem chainTrace_real_handler_witness :
    let progId : Pubkey := ⟨1, 2, 3, 4⟩
    let ownerKey : Pubkey := ⟨10, 20, 30, 40⟩
    let isOffCurve : IsOffCurvePda := fun k => k = ⟨99, 99, 99, 99⟩
    let isProgPda : Pubkey → Prop := isOffCurve
    let allowedSigners : Pubkey → Prop := fun k => k = ownerKey
    let initAcct : ChainAcct :=
      { key := ownerKey, owner := progId, lamports := 1000,
        data := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0], executable := false }
    let c0 : Chain :=
      { accts := fun k => if k == ownerKey then some initAcct else none
        slot := 0
        keysConsistent := by
          intro k a h; split at h
          · rename_i heq; cases h; exact (beq_iff_eq.mp heq).symm
          · cases h }
    let c1 : Chain := { c0 with slot := 10 }
    let metas : List TxAccMeta := [{ key := ownerKey, isWritable := true }]
    let ix : ByteArray := ByteArray.mk #[42, 0, 0, 0, 0, 0, 0, 0]
    let c2 : Chain := executeChainTxn c1 progId sampleCounterEntry metas [ownerKey] ix
    let c3 : Chain := executeChainTxn c2 progId sampleCounterEntry metas [] ix
    ChainTrace progId sampleCounterEntry isOffCurve isProgPda allowedSigners c0 c3 ∧
    (∃ a, c2.accts ownerKey = some a ∧ byteArrayReadU64 a.data 0 = 42) ∧
    c3 = c2 := by
  dsimp only
  let progId : Pubkey := ⟨1, 2, 3, 4⟩
  let ownerKey : Pubkey := ⟨10, 20, 30, 40⟩
  let isOffCurve : IsOffCurvePda := fun k => k = ⟨99, 99, 99, 99⟩
  let isProgPda : Pubkey → Prop := isOffCurve
  let allowedSigners : Pubkey → Prop := fun k => k = ownerKey
  let initAcct : ChainAcct :=
    { key := ownerKey, owner := progId, lamports := 1000,
      data := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0], executable := false }
  let c0 : Chain :=
    { accts := fun k => if k == ownerKey then some initAcct else none
      slot := 0
      keysConsistent := by
        intro k a h; split at h
        · rename_i heq; cases h; exact (beq_iff_eq.mp heq).symm
        · cases h }
  let c1 : Chain := { c0 with slot := 10 }
  let metas : List TxAccMeta := [{ key := ownerKey, isWritable := true }]
  let ix : ByteArray := ByteArray.mk #[42, 0, 0, 0, 0, 0, 0, 0]
  let c2 : Chain := executeChainTxn c1 progId sampleCounterEntry metas [ownerKey] ix
  let c3 : Chain := executeChainTxn c2 progId sampleCounterEntry metas [] ix
  have hTr : ChainTrace progId sampleCounterEntry isOffCurve isProgPda allowedSigners c0 c3 := by
    apply ChainTrace.step (c1 := c2)
    · apply ChainTrace.step (c1 := c1)
      · exact ChainTrace.single (ChainStep.tick (by decide) rfl)
      · exact ChainStep.targetTx c1 metas [ownerKey] ix (by
          intro k hk
          have heq : k = ownerKey := by simpa using hk
          subst heq
          exact ⟨rfl, by decide⟩)
    · exact ChainStep.targetTx c2 metas [] ix (by intro k hk; cases hk)
  -- Prove step 2 executes sampleCounterEntry cleanly and writes 42
  have hStride8 : ((8 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat = 10344 := by
    rw [align8Mask_toNat]
    have hAdd : (8 + ABI.accStrideRoundAdd).toNat = 10351 := by decide
    rw [hAdd]
  have hSpecs1 : txAccSpecs c1 metas [ownerKey] =
      [{ isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 1, isWritable := 1,
         isExecutable := 0, key := ownerKey, owner := progId, lamports := 1000, dataLen := 8 }] := by
    rfl
  have hTot1 : totalAccsBytes (txAccSpecs c1 metas [ownerKey]) = 10344 := by
    rw [hSpecs1]
    change ((8 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat + 0 = 10344
    rw [hStride8]
  have hValid1 : ValidSerializedInput (serializeTx c1 metas [ownerKey] ix progId)
      ACC_MEM_LO (txAccSpecs c1 metas [ownerKey]) (UInt64.ofNat ix.size) :=
    serializeTx_valid_input c1 metas [ownerKey] ix progId (by decide)
      (by intro m hm; have : m = { key := ownerKey, isWritable := true } := by simpa [metas] using hm
          subst this; decide)
      (by rw [hTot1]; decide)
  have hParse1 := hValid1.parse1_valid (by rw [hSpecs1]; decide)
  have hNonDup1 : AccountView.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c1 metas [ownerKey]) 0)
      Err.invalidAccountData (serializeTx c1 metas [ownerKey] ix progId) =
      .ok () (serializeTx c1 metas [ownerKey] ix progId) := by
    apply hValid1.requireNonDup_at (k := 0) (by rw [hSpecs1]; decide)
    have h0 : (txAccSpecs c1 metas [ownerKey])[0]'(by rw [hSpecs1]; decide) =
        { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 1, isWritable := 1,
          isExecutable := 0, key := ownerKey, owner := progId, lamports := 1000, dataLen := 8 } := by
      simp [hSpecs1]
    rw [h0]
  have hSlot1 := hValid1.slotsValid 0 (by rw [hSpecs1]; decide)
  have hSig1 : (serializeTx c1 metas [ownerKey] ix progId).readU8
      (accPtr ACC_MEM_LO (txAccSpecs c1 metas [ownerKey]) 0 + ABI.accIsSignerOffset) = 1 := by
    unfold ValidAccSlot at hSlot1
    simpa [hSpecs1] using hSlot1.2.1
  have hWrt1 : (serializeTx c1 metas [ownerKey] ix progId).readU8
      (accPtr ACC_MEM_LO (txAccSpecs c1 metas [ownerKey]) 0 + ABI.accIsWritableOffset) = 1 := by
    unfold ValidAccSlot at hSlot1
    simpa [hSpecs1] using hSlot1.2.2.1
  let sPre1 := serializeTx c1 metas [ownerKey] ix progId
  let p0 := accPtr ACC_MEM_LO (txAccSpecs c1 metas [ownerKey]) 0
  have hP0Eq : p0 = ACC_MEM_LO + 8 := by
    dsimp only [p0, accPtr]; rw [hSpecs1]; decide
  have hAfterEq : afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [ownerKey]) =
      ACC_MEM_LO + 8 + UInt64.ofNat 10344 := by
    unfold afterAccsPtr accPtr
    change ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes (txAccSpecs c1 metas [ownerKey])) = _
    rw [hTot1]
  have hDelta : sPre1.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [ownerKey]) + 8) = 42 := by
    apply readU64_of_u64Byte sPre1 _ 42 (by rw [hAfterEq]; decide)
    intro i hi
    have hByte := serializeTx_ix_byte c1 metas [ownerKey] ix progId (by rw [hTot1]; decide) (i := i) hi
    rw [show sPre1.mem _ = byteArrayRead ix i from hByte]
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hOldVal : sPre1.readU64 (AccountView.dataPtr p0 + 0) = 0 := by
    rw [u64_add_0]
    apply readU64_of_u64Byte sPre1 _ 0 (by rw [hP0Eq]; unfold AccountView.dataPtr; decide)
    intro i hi
    have hByte := serializeTx_data_byte c1 metas [ownerKey] ix progId
      (by intro m hm; have : m = { key := ownerKey, isWritable := true } := by simpa [metas] using hm
          subst this; decide)
      (by rw [hTot1]; decide)
      (k := 0) (by decide)
      (by have h0 : (txAccSpecs c1 metas [ownerKey])[0]'(by rw [hSpecs1]; decide) =
            { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 1, isWritable := 1,
              isExecutable := 0, key := ownerKey, owner := progId, lamports := 1000, dataLen := 8 } := by
            simp [hSpecs1]
          rw [h0])
      (i := i) (by change i < 8; exact hi)
    rw [show sPre1.mem (AccountView.dataPtr p0 + UInt64.ofNat i) =
          byteArrayRead (c1.acctOrEmpty (metas[0]'(by decide)).key).data i from hByte]
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hRun1 : sampleCounterEntry ACC_MEM_LO sPre1 =
      .ok () (sPre1.writeU64 (AccountView.dataPtr p0 + 0) 42) := by
    unfold sampleCounterEntry
    rw [bind_ok_iff]
    refine ⟨(p0, { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [ownerKey]) + 8,
                   len := UInt64.ofNat ix.size },
             afterAccsPtr ACC_MEM_LO (txAccSpecs c1 metas [ownerKey]) + 8 + UInt64.ofNat ix.size),
      sPre1, ?_, ?_⟩
    · unfold Input.parseStrict1
      rw [bind_ok_iff]
      refine ⟨_, sPre1, hParse1, ?_⟩
      rw [bind_ok_iff]
      exact ⟨(), sPre1, hNonDup1, rfl⟩
    · rw [bind_ok_iff]
      refine ⟨(), sPre1, (requireSigner_ok_iff ..).mpr ⟨by rw [hSig1]; decide, rfl⟩, ?_⟩
      rw [bind_ok_iff]
      refine ⟨(), sPre1, (requireWritable_ok_iff ..).mpr ⟨by rw [hWrt1]; decide, rfl⟩, ?_⟩
      rw [bind_ok_iff]
      refine ⟨(), sPre1, (require_ok_iff ..).mpr ⟨by decide, rfl⟩, ?_⟩
      rw [bind_ok_iff]
      refine ⟨42, sPre1, (rawLoadU64_ok_iff ..).mpr ⟨hDelta.symm, rfl⟩, ?_⟩
      rw [bind_ok_iff]
      refine ⟨42, sPre1.writeU64 (AccountView.dataPtr p0 + 0) 42,
        (addU64At_ok_iff ..).mpr ⟨by rw [hOldVal]; decide, by rw [hOldVal]; decide, by rw [hOldVal]; decide, rfl⟩,
        rfl⟩
  have hC2 : c2 = commitTx c1 metas [ownerKey] (sPre1.writeU64 (AccountView.dataPtr p0 + 0) 42) := by
    unfold c2 executeChainTxn
    dsimp only
    change (match sampleCounterEntry ACC_MEM_LO sPre1 with | .ok () sPost => _ | .err _ _ => _) = _
    rw [hRun1]
  have hDlenPost : (sPre1.writeU64 (AccountView.dataPtr p0 + 0) 42).readU64 (p0 + ABI.accDataLenOffset) = 8 := by
    have hDisj : spansDisjoint (AccountView.dataPtr p0 + 0) 8 (p0 + ABI.accDataLenOffset) 8 := by
      rw [hP0Eq]; unfold AccountView.dataPtr spansDisjoint; decide
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by rw [hP0Eq]; unfold AccountView.dataPtr; decide)
          (by rw [hP0Eq]; decide) hDisj]
    unfold ValidAccSlot at hSlot1
    simpa [hSpecs1, sPre1, p0] using hSlot1.2.2.2.2.2.2.2.1
  have hC2AcctEq : c2.accts ownerKey =
      some (readChainAcctFromSlot (sPre1.writeU64 (AccountView.dataPtr p0 + 0) 42) ownerKey p0 false) := by
    rw [hC2]
    have hLamPost : (sPre1.writeU64 (AccountView.dataPtr p0 + 0) 42).readU64
        (p0 + ABI.accLamportsOffset) ≠ 0 := by
      have hDisj : spansDisjoint (AccountView.dataPtr p0 + 0) 8 (p0 + ABI.accLamportsOffset) 8 := by
        rw [hP0Eq]
        unfold AccountView.dataPtr spansDisjoint
        decide
      have hP0DataNW : (AccountView.dataPtr p0 + 0).toNat + 8 ≤ 2 ^ 64 := by
        rw [hP0Eq]
        unfold AccountView.dataPtr
        decide
      have hP0LamNW : (p0 + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
        rw [hP0Eq]
        decide
      rw [readU64_writeU64_disjoint_span _ _ _ _ hP0DataNW hP0LamNW hDisj]
      unfold ValidAccSlot at hSlot1
      have hLamPre : sPre1.readU64 (p0 + ABI.accLamportsOffset) = 1000 := by
        simpa [hSpecs1, sPre1, p0] using hSlot1.2.2.2.2.2.2.1
      rw [hLamPre]
      decide
    simpa [metas, c1, c0, initAcct, Chain.acctOrEmpty, p0] using
      commitTx_single_writable_live c1 { key := ownerKey, isWritable := true } [ownerKey]
        (sPre1.writeU64 (AccountView.dataPtr p0 + 0) 42) rfl (by simpa [metas, p0] using hLamPost)
  have hC2Acct : ∃ a, c2.accts ownerKey = some a ∧ byteArrayReadU64 a.data 0 = 42 := by
    refine ⟨_, hC2AcctEq, ?_⟩
    dsimp only [readChainAcctFromSlot]
    rw [hDlenPost, show (8 : UInt64).toNat = 8 from rfl]
    rw [byteArrayReadU64_readByteArray _ _ 8 0 (by decide) (by rw [hP0Eq]; unfold AccountView.dataPtr; decide)]
    rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl]
    exact SvmState.readU64_writeU64_same sPre1 (AccountView.dataPtr p0 + 0) 42
  -- Prove step 3 (unsigned tx: signers = []) FAILS at requireSigner and reverts atomically (c3 = c2)!
  have hC3 : c3 = c2 := by
    unfold c3 executeChainTxn
    dsimp only
    let a2 := readChainAcctFromSlot (sPre1.writeU64 (AccountView.dataPtr p0 + 0) 42) ownerKey p0 false
    have hA2Len : a2.data.size = 8 := by
      dsimp only [a2, readChainAcctFromSlot]
      rw [hDlenPost]; simp [readByteArray, ByteArray.size]
    have hSpecs2 : txAccSpecs c2 metas [] =
        [{ isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 1,
           isExecutable := 0, key := ownerKey, owner := a2.owner,
           lamports := a2.lamports, dataLen := 8 }] := by
      have hEx : a2.executable = false := rfl
      have hAcct : c2.acctOrEmpty ownerKey = a2 := by
        unfold Chain.acctOrEmpty; rw [hC2AcctEq]
      have hSpecHead :
          (match findKeyIdx ownerKey ([] : List Pubkey).reverse with
            | some j => ({ isDup := true, dupIdx := UInt8.ofNat j } : SerializedAccSpec)
            | none =>
              let a := c2.acctOrEmpty ownerKey
              { isDup := false, dupIdx := ABI.nonDupMarker,
                isSigner := if ([] : List Pubkey).contains ownerKey then 1 else 0,
                isWritable := if metaIsWritable metas ownerKey then 1 else 0,
                isExecutable := if a.executable then 1 else 0,
                key := ownerKey, owner := a.owner, lamports := a.lamports,
                dataLen := UInt64.ofNat a.data.size }) =
          { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 1,
            isExecutable := 0, key := ownerKey, owner := a2.owner,
            lamports := a2.lamports, dataLen := 8 } := by
        rw [hAcct]
        dsimp only
        rw [hEx, hA2Len]
        simp [findKeyIdx, show metaIsWritable metas ownerKey = true by decide]
      unfold txAccSpecs txAccSpecsAux
      dsimp only [metas]
      unfold txAccSpecsAux
      exact congrArg (fun x => [x]) hSpecHead
    have hTot2 : totalAccsBytes (txAccSpecs c2 metas []) = 10344 := by
      rw [hSpecs2]
      change ((8 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat + 0 = 10344
      rw [hStride8]
    have hValid2 : ValidSerializedInput (serializeTx c2 metas [] ix progId)
        ACC_MEM_LO (txAccSpecs c2 metas []) (UInt64.ofNat ix.size) :=
      serializeTx_valid_input c2 metas [] ix progId (by decide)
        (by intro m hm; have : m = { key := ownerKey, isWritable := true } := by simpa [metas] using hm
            subst this; unfold Chain.acctOrEmpty; rw [hC2AcctEq]; change a2.data.size + _ < _; rw [hA2Len]; decide)
        (by rw [hTot2]; decide)
    have hLen2 : (txAccSpecs c2 metas []).length = 1 := by rw [hSpecs2]; rfl
    have hParse2 := hValid2.parse1_valid (by rw [hLen2]; omega)
    have hNonDup2 : AccountView.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c2 metas []) 0)
        Err.invalidAccountData (serializeTx c2 metas [] ix progId) =
        .ok () (serializeTx c2 metas [] ix progId) := by
      apply hValid2.requireNonDup_at (k := 0) (by rw [hLen2]; omega)
      have h0 : (txAccSpecs c2 metas [])[0]'(by rw [hLen2]; omega) =
          { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 1,
            isExecutable := 0, key := ownerKey, owner := a2.owner,
            lamports := a2.lamports, dataLen := 8 } := by
        simp [hSpecs2]
      rw [h0]
    have hSlot2 := hValid2.slotsValid 0 (by rw [hLen2]; omega)
    have hSig2 : (serializeTx c2 metas [] ix progId).readU8
        (accPtr ACC_MEM_LO (txAccSpecs c2 metas []) 0 + ABI.accIsSignerOffset) = 0 := by
      unfold ValidAccSlot at hSlot2
      simpa [hSpecs2] using hSlot2.2.1
    cases hRun2 : sampleCounterEntry ACC_MEM_LO (serializeTx c2 metas [] ix progId) with
    | err _ _ => rfl
    | ok u sPost =>
      exfalso
      cases u
      unfold sampleCounterEntry at hRun2
      rcases (bind_ok_iff ..).mp hRun2 with ⟨res, s1, hPS, hRest⟩
      unfold Input.parseStrict1 at hPS
      rcases (bind_ok_iff ..).mp hPS with ⟨res1, s1a, hP, hND⟩
      rw [hParse2] at hP; cases hP
      rcases (bind_ok_iff ..).mp hND with ⟨_, s1b, hND1, hRet⟩
      rw [hNonDup2] at hND1; cases hND1
      cases hRet
      rcases (bind_ok_iff ..).mp hRest with ⟨_, s2, hReqSig, _⟩
      have hNe0 := ((requireSigner_ok_iff ..).mp hReqSig).1
      exact hNe0 hSig2
  exact ⟨hTr, hC2Acct, hC3⟩

private theorem reaped_txAccSpecs (c1 : Chain) (k : Pubkey) (hNone : c1.accts k = none) :
    txAccSpecs c1 [{ key := k, isWritable := true }] [] =
      [{ isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 1,
         isExecutable := 0, key := k, owner := Pubkey.zero, lamports := 0, dataLen := 0 }] := by
  have hEmpty : c1.acctOrEmpty k =
      { key := k, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty, executable := false } := by
    unfold Chain.acctOrEmpty
    rw [hNone]
  unfold txAccSpecs txAccSpecsAux txAccSpecsAux
  rw [hEmpty]
  simp [findKeyIdx, metaIsWritable]

private theorem reaped_valid_input (c1 : Chain) (k progId : Pubkey) (hNone : c1.accts k = none) :
    ValidSerializedInput
      (serializeTx c1 [{ key := k, isWritable := true }] [] ByteArray.empty progId)
      ACC_MEM_LO (txAccSpecs c1 [{ key := k, isWritable := true }] []) 0 := by
  have hTot1 : totalAccsBytes (txAccSpecs c1 [{ key := k, isWritable := true }] []) = 10336 := by
    rw [reaped_txAccSpecs c1 k hNone]
    have hAdd : (0 + ABI.accStrideRoundAdd).toNat = 10343 := by decide
    change ((0 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat + 0 = 10336
    rw [align8Mask_toNat, hAdd]
  refine serializeTx_valid_input c1 [{ key := k, isWritable := true }] [] ByteArray.empty progId
    (by simp) ?_ (by
      rw [hTot1]
      decide)
  intro m hm
  have hmEq : m = { key := k, isWritable := true } := by simpa using hm
  subst hmEq
  unfold Chain.acctOrEmpty
  rw [hNone]
  change (0 : Nat) + ABI.accStrideRoundAdd.toNat < 2 ^ 64
  rw [show ABI.accStrideRoundAdd.toNat = 10343 by decide]
  decide

private theorem reaped_reserializes_of_none
    (c1 : Chain) (k progId : Pubkey) (hNone : c1.accts k = none) :
    let metas : List TxAccMeta := [{ key := k, isWritable := true }]
    let sNext := serializeTx c1 metas [] ByteArray.empty progId
    let pNext := accPtr ACC_MEM_LO (txAccSpecs c1 metas []) 0
    readPubkey sNext (AccountView.ownerPtr pNext) = Pubkey.zero ∧
    sNext.readU64 (pNext + ABI.accLamportsOffset) = 0 ∧
    sNext.readU64 (pNext + ABI.accDataLenOffset) = 0 := by
  intro metas sNext pNext
  have hSpecs1 := reaped_txAccSpecs c1 k hNone
  have hLt : 0 < (txAccSpecs c1 metas []).length := by
    rw [show metas = _ from rfl, hSpecs1]
    simp
  have hSlot1 := (reaped_valid_input c1 k progId hNone).slotsValid 0 hLt
  simp [ValidAccSlot, hSpecs1] at hSlot1
  exact ⟨hSlot1.2.2.2.2.2.1, hSlot1.2.2.2.2.2.2.1, hSlot1.2.2.2.2.2.2.2.1⟩

/-- **Agave 0-Lamport Reaping + Fresh Re-Serialization (`commitTx_reaped_reserializes_empty`)**:
    For ANY initial chain `c0` (regardless of `k`'s prior owner or data) and ANY `sPost` whose
    post-transaction `lamports = 0` (regardless of `owner`, `dataLen`, or nonzero `data` bytes in
    `sPost`), `commitTx` deletes `k` (`accts k = none`, NOT a permanent tombstone!), AND a
    subsequent `serializeTx` on `c1` serializes `k` as a fresh zeroed System-owned (`Pubkey.zero`)
    0-byte account ready for re-creation. -/
theorem commitTx_reaped_reserializes_empty
    (c0 : Chain) (k : Pubkey) (sPost : SvmState) (progId : Pubkey)
    (hZero : sPost.readU64
      (accPtr ACC_MEM_LO (txAccSpecs c0 [{ key := k, isWritable := true }] []) 0 +
        ABI.accLamportsOffset) = 0) :
    (commitTx c0 [{ key := k, isWritable := true }] [] sPost).accts k = none ∧
    let c1 := commitTx c0 [{ key := k, isWritable := true }] [] sPost
    let metas : List TxAccMeta := [{ key := k, isWritable := true }]
    let sNext := serializeTx c1 metas [] ByteArray.empty progId
    let pNext := accPtr ACC_MEM_LO (txAccSpecs c1 metas []) 0
    readPubkey sNext (AccountView.ownerPtr pNext) = Pubkey.zero ∧
    sNext.readU64 (pNext + ABI.accLamportsOffset) = 0 ∧
    sNext.readU64 (pNext + ABI.accDataLenOffset) = 0 := by
  have hReaped : (commitTx c0 [{ key := k, isWritable := true }] [] sPost).accts k = none :=
    commitTx_single_writable_reaped c0 { key := k, isWritable := true } [] sPost rfl hZero
  exact ⟨hReaped, reaped_reserializes_of_none _ k progId hReaped⟩

/-- **Concrete Reaping Witness (`commitTx_zero_lamports_reaped_witness`)**:
    Instantiates `commitTx_reaped_reserializes_empty` on a concrete `progId`-owned account whose
    post-transaction state writes `MAGIC_CLOSED = 0xDEADBEEF` into data and zeroes `lamports`. -/
theorem commitTx_zero_lamports_reaped_witness :
    let progId : Pubkey := ⟨1, 2, 3, 4⟩
    let k : Pubkey := ⟨10, 20, 30, 40⟩
    let closedAcct : ChainAcct :=
      { key := k, owner := progId, lamports := 1000,
        data := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0], executable := false }
    let c0 : Chain :=
      { accts := fun x => if x == k then some closedAcct else none
        slot := 0
        keysConsistent := by
          intro x a hx
          split at hx
          · rename_i heq
            cases hx
            exact (beq_iff_eq.mp heq).symm
          · cases hx }
    let metas : List TxAccMeta := [{ key := k, isWritable := true }]
    let sPre := serializeTx c0 metas [] ByteArray.empty progId
    let p0 := accPtr ACC_MEM_LO (txAccSpecs c0 metas []) 0
    let sPost := (sPre.writeU64 (p0 + ABI.accLamportsOffset) 0).writeU32
      (AccountView.dataPtr p0) 0xDEADBEEF
    let c1 := commitTx c0 metas [] sPost
    let sNext := serializeTx c1 metas [] ByteArray.empty progId
    let pNext := accPtr ACC_MEM_LO (txAccSpecs c1 metas []) 0
    readPubkey sPost (AccountView.ownerPtr p0) = progId ∧
    sPost.readU32 (AccountView.dataPtr p0) = 0xDEADBEEF ∧
    c1.accts k = none ∧
    readPubkey sNext (AccountView.ownerPtr pNext) = Pubkey.zero ∧
    sNext.readU64 (pNext + ABI.accLamportsOffset) = 0 ∧
    sNext.readU64 (pNext + ABI.accDataLenOffset) = 0 := by
  intro progId k closedAcct c0 metas sPre p0 sPost c1 sNext pNext
  have hSpecs0 : txAccSpecs c0 metas [] =
      [{ isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 1,
         isExecutable := 0, key := k, owner := progId, lamports := 1000, dataLen := 8 }] := rfl
  have hP0Eq : p0 = ACC_MEM_LO + 8 := by
    dsimp only [p0, accPtr]
    rw [hSpecs0]
    decide
  have hTot0 : totalAccsBytes (txAccSpecs c0 metas []) = 10344 := by
    rw [hSpecs0]
    have hAdd : (8 + ABI.accStrideRoundAdd).toNat = 10351 := by decide
    change ((8 + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat + 0 = 10344
    rw [align8Mask_toNat, hAdd]
  have hValid0 : ValidSerializedInput sPre
      ACC_MEM_LO (txAccSpecs c0 metas []) (UInt64.ofNat ByteArray.empty.size) :=
    serializeTx_valid_input c0 metas [] ByteArray.empty progId (by decide)
      (by
        intro m hm
        have : m = { key := k, isWritable := true } := by simpa [metas] using hm
        subst this
        decide)
      (by
        rw [hTot0]
        decide)
  have hLen0 : 0 < (txAccSpecs c0 metas []).length := by
    rw [hSpecs0]
    decide
  have hSlot0 := hValid0.slotsValid 0 hLen0
  simp [ValidAccSlot, hSpecs0] at hSlot0
  have hOwnPre : readPubkey sPre (AccountView.ownerPtr p0) = progId := hSlot0.2.2.2.2.2.1
  dsimp only [sPost, c1, sNext, pNext]
  generalize hsPre : sPre = sv0 at hOwnPre
  let sLam := sv0.writeU64 (p0 + ABI.accLamportsOffset) 0
  let sPostV := sLam.writeU32 (AccountView.dataPtr p0) 0xDEADBEEF
  have hOwnNW : (AccountView.ownerPtr p0).toNat + 32 ≤ 2 ^ 64 := by
    rw [hP0Eq]
    unfold AccountView.ownerPtr
    decide
  have hDataNW : (AccountView.dataPtr p0).toNat + 4 ≤ 2 ^ 64 := by
    rw [hP0Eq]
    unfold AccountView.dataPtr
    decide
  have hLamNW : (p0 + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by
    rw [hP0Eq]
    decide
  have hDisjOwnData : spansDisjoint (AccountView.ownerPtr p0) 32 (AccountView.dataPtr p0) 4 := by
    rw [hP0Eq]
    unfold AccountView.ownerPtr AccountView.dataPtr spansDisjoint
    decide
  have hDisjOwnLam : spansDisjoint (AccountView.ownerPtr p0) 32 (p0 + ABI.accLamportsOffset) 8 := by
    rw [hP0Eq]
    unfold AccountView.ownerPtr spansDisjoint
    decide
  have hDisjLamData : spansDisjoint (p0 + ABI.accLamportsOffset) 8 (AccountView.dataPtr p0) 4 := by
    rw [hP0Eq]
    unfold AccountView.dataPtr spansDisjoint
    decide
  have hOwnPost : readPubkey sPostV (AccountView.ownerPtr p0) = progId := by
    rw [readPubkey_eq_of_memEqRange hOwnNW fun x hx =>
      (mem_writeU32_outside sLam (AccountView.dataPtr p0) x 0xDEADBEEF hDataNW
        (not_inSpan_of_spansDisjoint hDisjOwnData.symm hx)).trans
        (mem_writeU64_outside_span sv0 (p0 + ABI.accLamportsOffset) x 0 hLamNW
          (not_inSpan_of_spansDisjoint hDisjOwnLam.symm hx))]
    exact hOwnPre
  have hMagicPost : sPostV.readU32 (AccountView.dataPtr p0) = 0xDEADBEEF :=
    readU32_writeU32_same sLam (AccountView.dataPtr p0) 0xDEADBEEF
  have hLamZero : sPostV.readU64 (p0 + ABI.accLamportsOffset) = 0 := by
    rw [readU64_eq_of_memEqRange hLamNW fun x hx =>
      mem_writeU32_outside sLam (AccountView.dataPtr p0) x 0xDEADBEEF hDataNW
        (not_inSpan_of_spansDisjoint hDisjLamData.symm hx)]
    exact SvmState.readU64_writeU64_same sv0 (p0 + ABI.accLamportsOffset) 0
  exact ⟨hOwnPost, hMagicPost, commitTx_reaped_reserializes_empty c0 k sPostV progId hLamZero⟩

/-! #### Concrete `#125` Agave Enforcement Rejection Witnesses -/

private def theftProgId : Pubkey := ⟨0xAA, 0, 0, 0⟩
private def victimTokKey : Pubkey := ⟨0xBB, 0, 0, 0⟩
private def roGuardKey : Pubkey := ⟨0xCC, 0, 0, 0⟩
private def progOwnedKey : Pubkey := ⟨0xDD, 0, 0, 0⟩

private def victimTokAcct : ChainAcct :=
  { key := victimTokKey
    owner := splTokenProgId
    lamports := 2039280
    data := ByteArray.mk (Array.replicate 165 0)
    executable := false }

private def roGuardAcct : ChainAcct :=
  { key := roGuardKey
    owner := theftProgId
    lamports := 1000000
    data := ByteArray.mk (Array.replicate 8 0)
    executable := false }

private def progOwnedAcct : ChainAcct :=
  { key := progOwnedKey
    owner := theftProgId
    lamports := 1000000
    data := ByteArray.mk (Array.replicate 8 0)
    executable := false }

private def theftChain : Chain :=
  { accts := fun k =>
      if k == victimTokKey then some victimTokAcct
      else if k == roGuardKey then some roGuardAcct
      else if k == progOwnedKey then some progOwnedAcct
      else none
    slot := 100
    keysConsistent := by
      intro k a ha
      split at ha
      · rename_i h1
        cases ha
        exact (beq_iff_eq.mp h1).symm
      · split at ha
        · rename_i h2
          cases ha
          exact (beq_iff_eq.mp h2).symm
        · split at ha
          · rename_i h3
            cases ha
            exact (beq_iff_eq.mp h3).symm
          · cases ha }

private def theftMetas : List TxAccMeta :=
  [{ key := victimTokKey, isWritable := true }, { key := roGuardKey, isWritable := false }]

private def lamMintMetas : List TxAccMeta :=
  [{ key := progOwnedKey, isWritable := true }, { key := roGuardKey, isWritable := false }]

/-- `#125` reproduction: directly mutates foreign `splTokenProgId`-owned `victimTok` (offset 64)
    AND directly writes into read-only `roGuard` (offset 0) without any CPI. -/
private def illegalTheftEntry (input : Ptr) : SolanaM Unit := do
  let (victimTok, roAcct, _, _) ← Input.parse2 input
  storeU64 (AccountView.dataPtr victimTok) 64 999999
  storeU8 (AccountView.dataPtr roAcct) 0 0xFF

/-- Direct foreign-owned write only (no read-only write). -/
private def illegalForeignOnlyEntry (input : Ptr) : SolanaM Unit := do
  let (victimTok, _, _, _) ← Input.parse2 input
  storeU64 (AccountView.dataPtr victimTok) 64 999999

/-- Direct read-only write only (no foreign write). -/
private def illegalRoOnlyEntry (input : Ptr) : SolanaM Unit := do
  let (_, roAcct, _, _) ← Input.parse2 input
  storeU8 (AccountView.dataPtr roAcct) 0 0xFF

/-- Direct lamport inflation on a `progId`-owned writable account (violating lamport conservation). -/
private def illegalLamportMintEntry (input : Ptr) : SolanaM Unit := do
  let (ownAcct, _, _, _) ← Input.parse2 input
  storeU64 ownAcct ABI.accLamportsOffset 9999999

/-- **Concrete `#125` Agave Enforcement Rejection Theorem (`executeAgaveTxn_rejects_illegal_theft`)**:
    `executeAgaveTxnWithStatus` rejects and atomically rolls back:
    1. `#125`'s exact `illegalTheftEntry` (direct `storeU64` into foreign `splTokenProgId`-owned
       account + `storeU8` into read-only account): `agaveOk = false`, `post = theftChain`, and
       `(post.acctOrEmpty victimTokKey).splAmount = 0`,
    2. `illegalForeignOnlyEntry` (direct foreign-account write alone),
    3. `illegalRoOnlyEntry` (direct read-only account write alone), and
    4. `illegalLamportMintEntry` (direct lamport inflation on a `progId`-owned account). -/
theorem executeAgaveTxn_rejects_illegal_theft :
    let resTheft := executeAgaveTxnWithStatus theftChain theftProgId illegalTheftEntry
      theftMetas [] ByteArray.empty
    let resForeign := executeAgaveTxnWithStatus theftChain theftProgId illegalForeignOnlyEntry
      theftMetas [] ByteArray.empty
    let resRo := executeAgaveTxnWithStatus theftChain theftProgId illegalRoOnlyEntry
      theftMetas [] ByteArray.empty
    let resLam := executeAgaveTxnWithStatus theftChain theftProgId illegalLamportMintEntry
      lamMintMetas [] ByteArray.empty
    resTheft.2 = false ∧ resTheft.1 = theftChain ∧
    (resTheft.1.acctOrEmpty victimTokKey).splAmount = 0 ∧
    resForeign.2 = false ∧ resForeign.1 = theftChain ∧
    resRo.2 = false ∧ resRo.1 = theftChain ∧
    resLam.2 = false ∧ resLam.1 = theftChain := by
  let sPre := serializeAgaveTx theftChain theftMetas [] ByteArray.empty theftProgId
  let slots := agaveSlotSpecs theftChain theftMetas []
  have hAccVictim : theftChain.acctOrEmpty victimTokKey = victimTokAcct := by
    simp [Chain.acctOrEmpty, theftChain]
  have hAccRo : theftChain.acctOrEmpty roGuardKey = roGuardAcct := by
    simp [Chain.acctOrEmpty, theftChain, show roGuardKey ≠ victimTokKey by decide]
  have hAccOwn : theftChain.acctOrEmpty progOwnedKey = progOwnedAcct := by
    simp [Chain.acctOrEmpty, theftChain, show progOwnedKey ≠ victimTokKey by decide,
      show progOwnedKey ≠ roGuardKey by decide]
  have hSzVictim : victimTokAcct.data.size = 165 := by simp [victimTokAcct, ByteArray.size]
  have hSzRo : roGuardAcct.data.size = 8 := by simp [roGuardAcct, ByteArray.size]
  have hSzOwn : progOwnedAcct.data.size = 8 := by simp [progOwnedAcct, ByteArray.size]
  let spVictim : SerializedAccSpec :=
    { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 1,
      isExecutable := 0, key := victimTokKey, owner := splTokenProgId,
      lamports := 2039280, dataLen := 165 }
  let spRo : SerializedAccSpec :=
    { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 0,
      isExecutable := 0, key := roGuardKey, owner := theftProgId,
      lamports := 1000000, dataLen := 8 }
  let spOwn : SerializedAccSpec :=
    { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 1,
      isExecutable := 0, key := progOwnedKey, owner := theftProgId,
      lamports := 1000000, dataLen := 8 }
  have hSpecs : txAccSpecs theftChain theftMetas [] = [spVictim, spRo] := by
    simp only [txAccSpecs, txAccSpecsAux, theftMetas, metaIsWritable,
      List.any_cons, List.any_nil, Bool.or_false,
      show (roGuardKey == victimTokKey) = false by decide,
      show (victimTokKey == roGuardKey) = false by decide,
      beq_self_eq_true, Bool.and_true, Bool.and_false,
      ↓reduceIte, hAccVictim, hAccRo, victimTokAcct, roGuardAcct]
    rfl
  have hTot : totalAccsBytes (txAccSpecs theftChain theftMetas []) = 20848 := by
    rw [hSpecs]
    decide
  have hP0 : accPtr ACC_MEM_LO (txAccSpecs theftChain theftMetas []) 0 = ACC_MEM_LO + 8 := by
    rw [hSpecs]
    decide
  have hP1 : accPtr ACC_MEM_LO (txAccSpecs theftChain theftMetas []) 1 = ACC_MEM_LO + 10512 := by
    rw [hSpecs]
    decide
  have hSlots : slots = [(ACC_MEM_LO + 8, true), (ACC_MEM_LO + 10512, false)] := by
    unfold slots agaveSlotSpecs
    rw [hSpecs]
    decide
  have hValid : ValidSerializedInput sPre ACC_MEM_LO (txAccSpecs theftChain theftMetas [])
      (UInt64.ofNat ByteArray.empty.size) :=
    serializeAgaveTx_valid_input theftChain theftMetas [] ByteArray.empty theftProgId
      (by decide)
      (fun m hm => by
        simp only [theftMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · rw [hAccVictim, hSzVictim]
          decide
        · rw [hAccRo, hSzRo]
          decide)
      (by rw [hTot]
          decide)
  have hParse : Input.parse2 ACC_MEM_LO sPre =
      .ok (ACC_MEM_LO + 8, ACC_MEM_LO + 10512,
        { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs theftChain theftMetas []) + 8,
          len := UInt64.ofNat ByteArray.empty.size },
        afterAccsPtr ACC_MEM_LO (txAccSpecs theftChain theftMetas []) + 8 +
          UInt64.ofNat ByteArray.empty.size) sPre := by
    have hp := hValid.parse2_valid (by rw [hSpecs]
                                       decide)
    simpa only [hP0, hP1] using hp
  let sTheft := (sPre.writeU64 (AccountView.dataPtr (ACC_MEM_LO + 8) + 64) 999999).writeU8
    (AccountView.dataPtr (ACC_MEM_LO + 10512) + 0) 0xFF
  let sForeign := sPre.writeU64 (AccountView.dataPtr (ACC_MEM_LO + 8) + 64) 999999
  let sRo := sPre.writeU8 (AccountView.dataPtr (ACC_MEM_LO + 10512) + 0) 0xFF
  have hRunTheft : illegalTheftEntry ACC_MEM_LO sPre = .ok () sTheft := by
    unfold illegalTheftEntry
    simp only [Bind.bind, SolanaM.bind, hParse, storeU64, rawStoreU64, storeU8, rawStoreU8]
    rfl
  have hRunForeign : illegalForeignOnlyEntry ACC_MEM_LO sPre = .ok () sForeign := by
    unfold illegalForeignOnlyEntry
    simp only [Bind.bind, SolanaM.bind, hParse, storeU64, rawStoreU64]
    rfl
  have hRunRo : illegalRoOnlyEntry ACC_MEM_LO sPre = .ok () sRo := by
    unfold illegalRoOnlyEntry
    simp only [Bind.bind, SolanaM.bind, hParse, storeU8, rawStoreU8]
    rfl
  have hSlot0Valid := hValid.slotsValid 0 (by rw [hSpecs]
                                              decide)
  have hSlot1Valid := hValid.slotsValid 1 (by rw [hSpecs]
                                              decide)
  have hMemPre : sPre.mem = serializeMem theftChain theftMetas [] ByteArray.empty theftProgId := rfl
  have hDlen0 : memReadU64 sPre.mem (ACC_MEM_LO + 8 + 80) = 165 := by
    have hEq : sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs theftChain theftMetas []) 0 +
        ABI.accDataLenOffset) = ((txAccSpecs theftChain theftMetas [])[0]'(by rw [hSpecs]
                                                                              decide)).dataLen := by
      unfold ValidAccSlot at hSlot0Valid
      simp only [hSpecs, List.getElem_cons_zero, spVictim, Bool.false_eq_true, ↓reduceIte] at hSlot0Valid
      simpa [hSpecs, spVictim] using hSlot0Valid.2.2.2.2.2.2.2.1
    rw [memReadU64_eq_readU64, ← hP0]
    simpa [hSpecs, spVictim, ABI.accDataLenOffset] using hEq
  have hDlen1 : memReadU64 sPre.mem (ACC_MEM_LO + 10512 + 80) = 8 := by
    have hEq : sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs theftChain theftMetas []) 1 +
        ABI.accDataLenOffset) = ((txAccSpecs theftChain theftMetas [])[1]'(by rw [hSpecs]
                                                                              decide)).dataLen := by
      unfold ValidAccSlot at hSlot1Valid
      simp only [hSpecs, List.getElem_cons_succ, List.getElem_cons_zero, spRo,
        Bool.false_eq_true, ↓reduceIte] at hSlot1Valid
      simpa [hSpecs, spRo] using hSlot1Valid.2.2.2.2.2.2.2.1
    rw [memReadU64_eq_readU64, ← hP1]
    simpa [hSpecs, spRo, ABI.accDataLenOffset] using hEq
  have hOwnFalse :
      (memReadBytes sPre.mem (ACC_MEM_LO + 8 + 40) 32 == pubkeyToBytes theftProgId) = false := by
    have hByte0 : sPre.mem (ACC_MEM_LO + 8 + 40) = pubkeyByte splTokenProgId 0 := by
      rw [hMemPre]
      unfold serializeMem
      rw [hSpecs, show totalAccsBytes [spVictim, spRo] = 20848 by decide]
      simp only [theftMetas, List.zip_cons_cons, List.zip_nil_right,
        show ¬ (ACC_MEM_LO + 8 + 40).toNat < ACC_MEM_LO.toNat by decide, ↓reduceIte,
        show (ACC_MEM_LO + 8 + 40).toNat - ACC_MEM_LO.toNat = 48 by decide,
        show ¬ (48 : Nat) < 8 by decide, show (48 : Nat) < 8 + 20848 by decide,
        readAccsMem, show (48 - 8 : Nat) < spVictim.stride.toNat by decide, slotByte, spVictim]
      rfl
    have hNe : memReadBytes sPre.mem (ACC_MEM_LO + 8 + 40) 32 ≠ pubkeyToBytes theftProgId := by
      intro hEq
      have hHead := congrArg List.head? hEq
      unfold memReadBytes at hHead
      rw [hByte0] at hHead
      have hNeHead : some (pubkeyByte splTokenProgId 0) ≠ (pubkeyToBytes theftProgId).head? := by
        unfold pubkeyByte splTokenProgId pubkeyToBytes theftProgId u64Byte u64ToLeBytes
        decide
      exact hNeHead hHead
    exact beq_false_of_ne hNe
  have hPreByte64 : sPre.mem (ACC_MEM_LO + 8 + 88 + UInt64.ofNat 64) = 0 := by
    rw [hMemPre]
    unfold serializeMem
    rw [hSpecs, show totalAccsBytes [spVictim, spRo] = 20848 by decide]
    simp only [theftMetas, List.zip_cons_cons, List.zip_nil_right,
      show ¬ (ACC_MEM_LO + 8 + 88 + UInt64.ofNat 64).toNat < ACC_MEM_LO.toNat by decide, ↓reduceIte,
      show (ACC_MEM_LO + 8 + 88 + UInt64.ofNat 64).toNat - ACC_MEM_LO.toNat = 160 by decide,
      show ¬ (160 : Nat) < 8 by decide, show (160 : Nat) < 8 + 20848 by decide,
      readAccsMem, show (160 - 8 : Nat) < spVictim.stride.toNat by decide,
      show (160 - 8 : Nat) = 152 by decide, hAccVictim, slotByte, spVictim, hSzVictim,
      show (152 : Nat) < 88 + 165 by decide, show (152 - 88 : Nat) = 64 by decide,
      Bool.false_eq_true, show (152 == 0) = false by decide, show (152 == 1) = false by decide,
      show (152 == 2) = false by decide, show (152 == 3) = false by decide,
      show ¬ (152 : Nat) < 8 by decide, show ¬ (152 : Nat) < 40 by decide,
      show ¬ (152 : Nat) < 72 by decide, show ¬ (152 : Nat) < 80 by decide,
      show ¬ (152 : Nat) < 88 by decide]
    unfold byteArrayRead
    have h64 : 64 < victimTokAcct.data.size := by
      rw [hSzVictim]
      decide
    simp only [h64, ↓reduceDIte]
    exact Array.getElem_replicate (n := 165) (v := (0 : UInt8)) (i := 64)
      (by rw [Array.size_replicate]
          decide)
  have hPreRo0 : sPre.mem (ACC_MEM_LO + 10512 + 88 + UInt64.ofNat 0) = 0 := by
    rw [hMemPre]
    unfold serializeMem
    rw [hSpecs, show totalAccsBytes [spVictim, spRo] = 20848 by decide]
    simp only [theftMetas, List.zip_cons_cons, List.zip_nil_right,
      show ¬ (ACC_MEM_LO + 10512 + 88 + UInt64.ofNat 0).toNat < ACC_MEM_LO.toNat by decide, ↓reduceIte,
      show (ACC_MEM_LO + 10512 + 88 + UInt64.ofNat 0).toNat - ACC_MEM_LO.toNat = 10600 by decide,
      show ¬ (10600 : Nat) < 8 by decide, show (10600 : Nat) < 8 + 20848 by decide,
      readAccsMem, show ¬ (10600 - 8 : Nat) < spVictim.stride.toNat by decide,
      show (10600 - 8 - spVictim.stride.toNat : Nat) = 88 by decide,
      show (88 : Nat) < spRo.stride.toNat by decide, slotByte, spRo,
      hAccRo, roGuardAcct, byteArrayRead, ByteArray.size, Array.size_replicate,
      show (88 : Nat) < 88 + 8 by decide, show (88 - 88 : Nat) < 8 by decide, ↓reduceDIte]
    change (Array.replicate 8 (0 : UInt8))[0] = 0
    simp
  have hCheckForeignData :
      ∀ sPost : SvmState,
        sPost.cpiBaselineMem.getD sPre.mem = sPre.mem →
        sPre.mem (ACC_MEM_LO + 8 + 88 + UInt64.ofNat 64) ≠
          sPost.mem (ACC_MEM_LO + 8 + 88 + UInt64.ofNat 64) →
        agavePostCheck sPre sPost theftProgId slots = false := by
    intro sPost hBase hByteNe
    unfold agavePostCheck
    rw [hSlots, hBase]
    have hDataFalse :
        memEqRangeBool sPre.mem sPost.mem (ACC_MEM_LO + 8 + 88)
          (memReadU64 sPre.mem (ACC_MEM_LO + 8 + 80)).toNat = false := by
      rw [hDlen0]
      exact memEqRangeBool_false_of_ne (k := 64) (by decide) hByteNe
    unfold cpiDirectDiffValid
    simp only [List.all_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hOwnFalse,
      Bool.not_false, hDataFalse, Bool.and_false, Bool.false_and]
  have hPostForeignByte : sForeign.mem (ACC_MEM_LO + 8 + 88 + UInt64.ofNat 64) = (999999 : UInt64).toUInt8 := by
    unfold sForeign SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
      AccountView.dataPtr ABI.accDataOffset
    simp only [
      show (ACC_MEM_LO + 8 + 88 + UInt64.ofNat 64 == ACC_MEM_LO + 8 + 88 + 64 + 4 + 2 + 1) = false by decide,
      show (ACC_MEM_LO + 8 + 88 + UInt64.ofNat 64 == ACC_MEM_LO + 8 + 88 + 64 + 4 + 2) = false by decide,
      show (ACC_MEM_LO + 8 + 88 + UInt64.ofNat 64 == ACC_MEM_LO + 8 + 88 + 64 + 4 + 1) = false by decide,
      show (ACC_MEM_LO + 8 + 88 + UInt64.ofNat 64 == ACC_MEM_LO + 8 + 88 + 64 + 4) = false by decide,
      show (ACC_MEM_LO + 8 + 88 + UInt64.ofNat 64 == ACC_MEM_LO + 8 + 88 + 64 + 2 + 1) = false by decide,
      show (ACC_MEM_LO + 8 + 88 + UInt64.ofNat 64 == ACC_MEM_LO + 8 + 88 + 64 + 2) = false by decide,
      show (ACC_MEM_LO + 8 + 88 + UInt64.ofNat 64 == ACC_MEM_LO + 8 + 88 + 64 + 1) = false by decide,
      show (ACC_MEM_LO + 8 + 88 + UInt64.ofNat 64 == ACC_MEM_LO + 8 + 88 + 64) = true by decide,
      Bool.false_eq_true, ↓reduceIte]
    decide
  have hPostTheftByte : sTheft.mem (ACC_MEM_LO + 8 + 88 + UInt64.ofNat 64) = (999999 : UInt64).toUInt8 := by
    have hNeAddr : (ACC_MEM_LO + 8 + 88 + UInt64.ofNat 64 ==
        AccountView.dataPtr (ACC_MEM_LO + 10512) + 0) = false := by
      decide
    change (sForeign.writeU8 (AccountView.dataPtr (ACC_MEM_LO + 10512) + 0) 0xFF).mem _ = _
    simp only [SvmState.writeU8, hNeAddr, Bool.false_eq_true, ↓reduceIte]
    exact hPostForeignByte
  have hCheckTheft : agavePostCheck sPre sTheft theftProgId slots = false :=
    hCheckForeignData sTheft rfl (by rw [hPreByte64, hPostTheftByte]
                                     decide)
  have hCheckForeign : agavePostCheck sPre sForeign theftProgId slots = false :=
    hCheckForeignData sForeign rfl (by rw [hPreByte64, hPostForeignByte]
                                       decide)
  have hCheckRo : agavePostCheck sPre sRo theftProgId slots = false := by
    unfold agavePostCheck
    rw [hSlots]
    have hBase : sRo.cpiBaselineMem.getD sPre.mem = sPre.mem := rfl
    rw [hBase]
    have hPostRo : sRo.mem (ACC_MEM_LO + 10512 + 88 + UInt64.ofNat 0) = 0xFF := by
      simp [sRo, SvmState.writeU8, AccountView.dataPtr, ABI.accDataOffset]
    have hRoFalse :
        memEqRangeBool sPre.mem sRo.mem (ACC_MEM_LO + 10512 + 88)
          (memReadU64 sPre.mem (ACC_MEM_LO + 10512 + 80)).toNat = false := by
      rw [hDlen1]
      exact memEqRangeBool_false_of_ne (k := 0) (by decide) (by rw [hPreRo0, hPostRo]
                                                                decide)
    unfold cpiDirectDiffValid
    simp only [List.all_cons, List.all_nil, Bool.not_false, ↓reduceIte, hRoFalse,
      Bool.and_false, Bool.false_and]
  let sPreLam := serializeAgaveTx theftChain lamMintMetas [] ByteArray.empty theftProgId
  let slotsLam := agaveSlotSpecs theftChain lamMintMetas []
  have hSpecsLam : txAccSpecs theftChain lamMintMetas [] = [spOwn, spRo] := by
    simp only [txAccSpecs, txAccSpecsAux, lamMintMetas, metaIsWritable,
      List.any_cons, List.any_nil, Bool.or_false,
      show (roGuardKey == progOwnedKey) = false by decide,
      show (progOwnedKey == roGuardKey) = false by decide,
      beq_self_eq_true, Bool.and_true, Bool.and_false,
      ↓reduceIte, hAccOwn, hAccRo, progOwnedAcct, roGuardAcct]
    rfl
  have hTotLam : totalAccsBytes (txAccSpecs theftChain lamMintMetas []) = 20688 := by
    rw [hSpecsLam]
    decide
  have hP0Lam : accPtr ACC_MEM_LO (txAccSpecs theftChain lamMintMetas []) 0 = ACC_MEM_LO + 8 := by
    rw [hSpecsLam]
    decide
  have hP1Lam : accPtr ACC_MEM_LO (txAccSpecs theftChain lamMintMetas []) 1 = ACC_MEM_LO + 10352 := by
    rw [hSpecsLam]
    decide
  have hSlotsLam : slotsLam = [(ACC_MEM_LO + 8, true), (ACC_MEM_LO + 10352, false)] := by
    unfold slotsLam agaveSlotSpecs
    rw [hSpecsLam]
    decide
  have hValidLam : ValidSerializedInput sPreLam ACC_MEM_LO (txAccSpecs theftChain lamMintMetas [])
      (UInt64.ofNat ByteArray.empty.size) :=
    serializeAgaveTx_valid_input theftChain lamMintMetas [] ByteArray.empty theftProgId
      (by decide)
      (fun m hm => by
        simp only [lamMintMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · rw [hAccOwn, hSzOwn]
          decide
        · rw [hAccRo, hSzRo]
          decide)
      (by rw [hTotLam]
          decide)
  have hParseLam : Input.parse2 ACC_MEM_LO sPreLam =
      .ok (ACC_MEM_LO + 8, ACC_MEM_LO + 10352,
        { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs theftChain lamMintMetas []) + 8,
          len := UInt64.ofNat ByteArray.empty.size },
        afterAccsPtr ACC_MEM_LO (txAccSpecs theftChain lamMintMetas []) + 8 +
          UInt64.ofNat ByteArray.empty.size) sPreLam := by
    have hp := hValidLam.parse2_valid (by rw [hSpecsLam]
                                          decide)
    simpa only [hP0Lam, hP1Lam] using hp
  let sLam := sPreLam.writeU64 (ACC_MEM_LO + 8 + ABI.accLamportsOffset) 9999999
  have hRunLam : illegalLamportMintEntry ACC_MEM_LO sPreLam = .ok () sLam := by
    unfold illegalLamportMintEntry
    simp only [Bind.bind, SolanaM.bind, hParseLam, storeU64, rawStoreU64]
    rfl
  have hLamSlot0Pre : memReadU64 sPreLam.mem (ACC_MEM_LO + 8 + 72) = 1000000 := by
    have hV := hValidLam.slotsValid 0 (by rw [hSpecsLam]
                                          decide)
    unfold ValidAccSlot at hV
    simp only [hSpecsLam, List.getElem_cons_zero, spOwn, Bool.false_eq_true, ↓reduceIte] at hV
    rw [memReadU64_eq_readU64, ← hP0Lam]
    simpa [hSpecsLam, spOwn, ABI.accLamportsOffset] using hV.2.2.2.2.2.2.1
  have hLamSlot1Pre : memReadU64 sPreLam.mem (ACC_MEM_LO + 10352 + 72) = 1000000 := by
    have hV := hValidLam.slotsValid 1 (by rw [hSpecsLam]
                                          decide)
    unfold ValidAccSlot at hV
    simp only [hSpecsLam, List.getElem_cons_succ, List.getElem_cons_zero, spRo,
      Bool.false_eq_true, ↓reduceIte] at hV
    rw [memReadU64_eq_readU64, ← hP1Lam]
    simpa [hSpecsLam, spRo, ABI.accLamportsOffset] using hV.2.2.2.2.2.2.1
  have hLamSlot0Post : memReadU64 sLam.mem (ACC_MEM_LO + 8 + 72) = 9999999 := by
    rw [memReadU64_eq_readU64]
    exact SvmState.readU64_writeU64_same sPreLam (ACC_MEM_LO + 8 + ABI.accLamportsOffset) 9999999
  have hLamSlot1Post : memReadU64 sLam.mem (ACC_MEM_LO + 10352 + 72) = 1000000 := by
    rw [memReadU64_eq_readU64]
    have hDisj : spansDisjoint (ACC_MEM_LO + 8 + ABI.accLamportsOffset) 8 (ACC_MEM_LO + 10352 + 72) 8 := by
      unfold spansDisjoint
      decide
    have hEq := readU64_writeU64_disjoint_span sPreLam
      (ACC_MEM_LO + 8 + ABI.accLamportsOffset) (ACC_MEM_LO + 10352 + 72) 9999999
      (by decide) (by decide) hDisj
    exact hEq.trans hLamSlot1Pre
  have hCheckLam : agavePostCheck sPreLam sLam theftProgId slotsLam = false := by
    unfold agavePostCheck
    rw [hSlotsLam]
    have hSumFalse :
        (sumSlotLamports sLam.mem [(ACC_MEM_LO + 8, true), (ACC_MEM_LO + 10352, false)] ==
         sumSlotLamports sPreLam.mem [(ACC_MEM_LO + 8, true), (ACC_MEM_LO + 10352, false)]) =
        false := by
      unfold sumSlotLamports
      simp only [List.foldl_cons, List.foldl_nil, hLamSlot0Post, hLamSlot1Post,
        hLamSlot0Pre, hLamSlot1Pre]
      decide
    rw [hSumFalse, Bool.and_false]
  have hTheftRes := executeAgaveTxnWithStatus_reject_of_check_false hRunTheft hCheckTheft
  have hForeignRes := executeAgaveTxnWithStatus_reject_of_check_false hRunForeign hCheckForeign
  have hRoRes := executeAgaveTxnWithStatus_reject_of_check_false hRunRo hCheckRo
  have hLamRes := executeAgaveTxnWithStatus_reject_of_check_false hRunLam hCheckLam
  have hVictimAmt : (theftChain.acctOrEmpty victimTokKey).splAmount = 0 := by
    have hAcc : theftChain.acctOrEmpty victimTokKey = victimTokAcct := by
      simp [Chain.acctOrEmpty, theftChain]
    rw [hAcc]
    unfold ChainAcct.splAmount victimTokAcct byteArrayReadU64 byteArrayReadU32 byteArrayRead
    simp only [ByteArray.size, Array.size_replicate]
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hTheftRes]
  · rw [hTheftRes]
  · rw [hTheftRes]
    exact hVictimAmt
  · rw [hForeignRes]
  · rw [hForeignRes]
  · rw [hRoRes]
  · rw [hRoRes]
  · rw [hLamRes]
  · rw [hLamRes]

end LeanSVM.Verify
