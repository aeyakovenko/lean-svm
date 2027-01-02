/-
  LeanSVM.Verify.MessageLayer
  Solana `Message` sanitization, atomic execution of a transaction of several instructions, and
  `AgaveExternalIxStep`: what an instruction of another program may do.
-/
import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.AgaveTxn
import LeanSVM.Verify.TokenRule

namespace LeanSVM.Verify

/-! ### 1. Agave limits, `CompiledIx`, `SolanaMessage` and `SolanaTransaction` -/

/-- Agave network packet payload limit (`PACKET_DATA_SIZE = 1232` bytes). -/
abbrev PACKET_DATA_SIZE : Nat := 1232

/-- Agave maximum permitted account data length (`MAX_PERMITTED_DATA_LENGTH = 10 MiB`). -/
abbrev MAX_PERMITTED_DATA_LENGTH : Nat := 10 * 1024 * 1024

/-- Maximum serialized accounts per legacy sBPF v1 transaction (`255`, matching `0xFF`). -/
abbrev MAX_TX_ACCOUNTS : Nat := 255

/-- A single compiled instruction inside a Solana `Message`. -/
structure CompiledIx where
  programIdIdx : Nat
  acctIdxs     : List Nat
  data         : ByteArray

/-- Solana wire-level transaction message header, account-key table, and compiled instructions. -/
structure SolanaMessage where
  numRequiredSignatures : Nat
  numReadonlySigned     : Nat
  numReadonlyUnsigned   : Nat
  accountKeys           : List Pubkey
  instructions          : List CompiledIx

/-- A complete wire-level Solana transaction (signatures + message + serialized message bytes). -/
structure SolanaTransaction where
  signatures : List ByteArray
  message    : SolanaMessage
  msgBytes   : ByteArray

/-- Whether account-key table index `idx` is a required signer in `msg`. -/
def SolanaMessage.isSignerIndex (msg : SolanaMessage) (idx : Nat) : Bool :=
  decide (idx < msg.numRequiredSignatures)

/-- Agave's rule, from the message header, for which entries of the key table are writable: `idx` is writable if it is
    writable signed `[0, numReq - numRoSigned)` or writable unsigned `[numReq, n - numRoUnsigned)`. -/
def SolanaMessage.isWritableIndex (msg : SolanaMessage) (idx : Nat) : Bool :=
  decide (idx < msg.numRequiredSignatures - msg.numReadonlySigned) ||
  (decide (msg.numRequiredSignatures ≤ idx) &&
   decide (idx < msg.accountKeys.length - msg.numReadonlyUnsigned))

/-- Resolve the invoked program's `Pubkey` for compiled instruction `ix` in `msg`. -/
def ixProgramId (msg : SolanaMessage) (ix : CompiledIx) : Pubkey :=
  msg.accountKeys.getD ix.programIdIdx Pubkey.zero

/-- Translate a compiled instruction's `acctIdxs` into `List TxAccMeta` for `serializeTx`. -/
def toTxAccMetas (msg : SolanaMessage) (ix : CompiledIx) : List TxAccMeta :=
  ix.acctIdxs.map fun idx =>
    { key := msg.accountKeys.getD idx Pubkey.zero
      isWritable := msg.isWritableIndex idx }

/-- Verified transaction signer keys (first `numRequiredSignatures` entries of `accountKeys`). -/
def msgSigners (msg : SolanaMessage) : List Pubkey :=
  msg.accountKeys.take msg.numRequiredSignatures

/-- Persistent chain invariant: every stored account respects `MAX_PERMITTED_DATA_LENGTH = 10 MiB`. -/
def ChainDataBounded (c : Chain) : Prop :=
  ∀ k a, c.accts k = some a → a.data.size ≤ MAX_PERMITTED_DATA_LENGTH

theorem toTxAccMetas_length (msg : SolanaMessage) (ix : CompiledIx) :
    (toTxAccMetas msg ix).length = ix.acctIdxs.length := by
  simp [toTxAccMetas]

theorem msgSigners_length (msg : SolanaMessage)
    (hLe : msg.numRequiredSignatures ≤ msg.accountKeys.length) :
    (msgSigners msg).length = msg.numRequiredSignatures := by
  simp [msgSigners, Nat.min_eq_left hLe]

theorem toTxAccMetas_getElem_key (msg : SolanaMessage) (ix : CompiledIx)
    {i : Nat} (hi : i < ix.acctIdxs.length) (hIdx : ix.acctIdxs[i] < msg.accountKeys.length) :
    ((toTxAccMetas msg ix)[i]'(by rw [toTxAccMetas_length]; exact hi)).key =
      msg.accountKeys[ix.acctIdxs[i]] := by
  simp [toTxAccMetas, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx]

/-! ### 2. Ed25519 signature verification and `SanitizedTx` -/

/-- Abstract Ed25519 signature verifier predicate: `verifySig pk msgBytes sig`. -/
abbrev Ed25519Verifier := Pubkey → ByteArray → ByteArray → Prop

/-- The assumptions about Ed25519:
    1. `offCurve_no_sig`: off-curve PDAs have no Ed25519 secret key and cannot sign.
    2. `unforgeable`: adversaries without `pk`'s secret key (`¬ allowedSigners pk`) cannot forge. -/
structure Ed25519CryptoAssumptions (verifySig : Ed25519Verifier)
    (isOffCurve : IsOffCurvePda) (allowedSigners : Pubkey → Prop) : Prop where
  offCurve_no_sig : ∀ pk msgBytes sig, isOffCurve pk → ¬ verifySig pk msgBytes sig
  unforgeable     : ∀ pk msgBytes sig, ¬ allowedSigners pk → ¬ verifySig pk msgBytes sig

/-- A transaction that Agave accepts: Agave's message-sanitization, Ed25519 verification, packet-size (`1232` B),
    account table (`≤ 255`, no key twice: `AccountLoadedTwice`), and the `10 MiB` data bound. -/
structure SanitizedTx (verifySig : Ed25519Verifier) (msgBytes : ByteArray)
    (c : Chain) (msg : SolanaMessage) (sigs : List ByteArray) : Prop where
  keysNodup      : msg.accountKeys.Nodup
  keysBounded    : msg.accountKeys.length ≤ MAX_TX_ACCOUNTS
  numSigsLeKeys  : msg.numRequiredSignatures ≤ msg.accountKeys.length
  roSignedLeSigs : msg.numReadonlySigned ≤ msg.numRequiredSignatures
  roUnsignedLeUn : msg.numReadonlyUnsigned ≤ msg.accountKeys.length - msg.numRequiredSignatures
  sigsLenEq      : sigs.length = msg.numRequiredSignatures
  sigsValid      : ∀ (i : Nat) (hi : i < msg.numRequiredSignatures),
                     verifySig (msg.accountKeys[i]'(Nat.lt_of_lt_of_le hi numSigsLeKeys))
                               msgBytes (sigs[i]'(by rw [sigsLenEq]; exact hi))
  ixsValid       : ∀ ix ∈ msg.instructions,
                     ix.programIdIdx < msg.accountKeys.length ∧
                     (∀ idx ∈ ix.acctIdxs, idx < msg.accountKeys.length) ∧
                     ix.acctIdxs.length ≤ MAX_TX_ACCOUNTS ∧
                     ix.data.size ≤ PACKET_DATA_SIZE
  chainDataBound : ChainDataBounded c

/-- Convenience wrapper for a bundled `SolanaTransaction`. -/
def SolanaTransaction.Sanitized (verifySig : Ed25519Verifier) (c : Chain)
    (tx : SolanaTransaction) : Prop :=
  SanitizedTx verifySig tx.msgBytes c tx.message tx.signatures

private theorem acctOrEmpty_data_size_le {c : Chain} (hBound : ChainDataBounded c) (k : Pubkey) :
    (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
  unfold Chain.acctOrEmpty
  cases h : c.accts k with
  | none => exact Nat.zero_le _
  | some a => exact hBound k a h

private theorem totalAccsBytes_cons (sp : SerializedAccSpec) (rest : List SerializedAccSpec) :
    totalAccsBytes (sp :: rest) = sp.stride.toNat + totalAccsBytes rest := rfl

private theorem txAccSpecsAux_totalAccsBytes_le (c : Chain) (allMetas : List TxAccMeta)
    (signers : List Pubkey) (hBound : ChainDataBounded c) :
    ∀ (seenRev : List Pubkey) (ms : List TxAccMeta),
      totalAccsBytes (txAccSpecsAux c allMetas signers seenRev ms) ≤
        ms.length * (MAX_PERMITTED_DATA_LENGTH + ABI.accStrideRoundAdd.toNat) := by
  intro seenRev ms
  induction ms generalizing seenRev with
  | nil => simp [txAccSpecsAux, totalAccsBytes, accOffsetNat]
  | cons m rest ih =>
    unfold txAccSpecsAux; dsimp only
    rw [totalAccsBytes_cons, List.length_cons, Nat.succ_mul]
    have hRest := ih (m.key :: seenRev)
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hM : MAX_PERMITTED_DATA_LENGTH = 10 * 1024 * 1024 := rfl
    cases findKeyIdx m.key seenRev.reverse with
    | some _ =>
      change (8 : UInt64).toNat + totalAccsBytes (txAccSpecsAux c allMetas signers (m.key :: seenRev) rest) ≤ _
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [h8]; rw [hR, hM] at hRest ⊢; omega
    | none =>
      have hSz := acctOrEmpty_data_size_le hBound m.key
      have hDlenLt : (c.acctOrEmpty m.key).data.size < 2 ^ 64 := by rw [hM] at hSz; omega
      have hDlenNat : (UInt64.ofNat (c.acctOrEmpty m.key).data.size).toNat =
          (c.acctOrEmpty m.key).data.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hDlenLt]
      have hNW : (UInt64.ofNat (c.acctOrEmpty m.key).data.size).toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
        rw [hDlenNat, hR]; rw [hM] at hSz; omega
      have hBd := (accStride_bounds (UInt64.ofNat (c.acctOrEmpty m.key).data.size) hNW).2
      rw [hDlenNat] at hBd
      change (((UInt64.ofNat (c.acctOrEmpty m.key).data.size) + ABI.accStrideRoundAdd) &&&
        ABI.align8Mask).toNat + totalAccsBytes (txAccSpecsAux c allMetas signers (m.key :: seenRev) rest) ≤ _
      omega

/-- Every compiled instruction of a `SanitizedTx` satisfies the three bounds that `serializeTx_valid_input` requires,
    so a program need not assume `AgaveTxBounds`. -/
theorem sanitizedTx_implies_serializeBounds
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs) {ix : CompiledIx} (hIx : ix ∈ msg.instructions) :
    let metas := toTxAccMetas msg ix
    let signers := msgSigners msg
    metas.length ≤ 255 ∧
    (∀ m ∈ metas, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64) ∧
    ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.data.size + 32 < 2 ^ 64 := by
  obtain ⟨_, _, hAccLen, hDataLen⟩ := hSan.ixsValid ix hIx
  have hMetasLen : (toTxAccMetas msg ix).length ≤ 255 := by rw [toTxAccMetas_length]; exact hAccLen
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hM : MAX_PERMITTED_DATA_LENGTH = 10 * 1024 * 1024 := rfl
  have hP : PACKET_DATA_SIZE = 1232 := rfl
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  refine ⟨hMetasLen, fun m _ => ?_, ?_⟩
  · have hSz := acctOrEmpty_data_size_le hSan.chainDataBound m.key
    rw [hM] at hSz; rw [hR]; omega
  · have hTot := txAccSpecsAux_totalAccsBytes_le c (toTxAccMetas msg ix) (msgSigners msg)
      hSan.chainDataBound [] (toTxAccMetas msg ix)
    change ACC_MEM_LO.toNat + 8 +
      totalAccsBytes (txAccSpecsAux c (toTxAccMetas msg ix) (msgSigners msg) [] (toTxAccMetas msg ix)) +
      8 + ix.data.size + 32 < 2 ^ 64
    have hMul : (toTxAccMetas msg ix).length * (MAX_PERMITTED_DATA_LENGTH + ABI.accStrideRoundAdd.toNat) ≤
        255 * (10 * 1024 * 1024 + 10343) := by rw [hR, hM]; exact Nat.mul_le_mul_right _ hMetasLen
    rw [hP] at hDataLen; rw [hLo]; omega

/-- Every compiled instruction of a `SanitizedTx` gives `ValidSerializedInput`. -/
theorem sanitizedTx_implies_validSerializedInput
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs) {ix : CompiledIx} (hIx : ix ∈ msg.instructions)
    (progId : Pubkey) :
    ValidSerializedInput (serializeTx c (toTxAccMetas msg ix) (msgSigners msg) ix.data progId)
      ACC_MEM_LO (txAccSpecs c (toTxAccMetas msg ix) (msgSigners msg)) (UInt64.ofNat ix.data.size) := by
  obtain ⟨h1, h2, h3⟩ := sanitizedTx_implies_serializeBounds hSan hIx
  exact serializeTx_valid_input c (toTxAccMetas msg ix) (msgSigners msg) ix.data progId h1 h2 h3

/-- From `SanitizedTx` + `Ed25519CryptoAssumptions`, every transaction signer is authorized
    and on the curve (`∀ k ∈ msgSigners msg, allowedSigners k ∧ ¬ isOffCurve k`). -/
theorem sanitizedTx_signers_authorized_and_onCurve
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {isOffCurve : IsOffCurvePda} {allowedSigners : Pubkey → Prop}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig isOffCurve allowedSigners) :
    ∀ k ∈ msgSigners msg, allowedSigners k ∧ ¬ isOffCurve k := by
  intro k hk
  rw [msgSigners, List.mem_iff_getElem] at hk
  obtain ⟨i, hi, hkEq⟩ := hk
  have hiSig : i < msg.numRequiredSignatures := by
    have hLen : (msg.accountKeys.take msg.numRequiredSignatures).length = msg.numRequiredSignatures :=
      msgSigners_length msg hSan.numSigsLeKeys
    omega
  have hiKey : i < msg.accountKeys.length := Nat.lt_of_lt_of_le hiSig hSan.numSigsLeKeys
  have hkKey : msg.accountKeys[i]'hiKey = k := by simpa [List.getElem_take] using hkEq
  have hVer : verifySig k msgBytes (sigs[i]'(by rw [hSan.sigsLenEq]; exact hiSig)) := by
    rw [← hkKey]; exact hSan.sigsValid i hiSig
  exact ⟨Classical.byContradiction fun hNot => hCrypto.unforgeable k msgBytes _ hNot hVer,
         fun hOff => hCrypto.offCurve_no_sig k msgBytes _ hOff hVer⟩

/-- Transaction signers in a `SanitizedTx` have no duplicates (inherited from `accountKeys.Nodup`). -/
theorem sanitizedTx_signers_nodup {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs) :
    (msgSigners msg).Nodup :=
  hSan.keysNodup.sublist (List.take_sublist _ _)

private theorem nodup_getElem_inj {α : Type} :
    ∀ {xs : List α}, xs.Nodup → ∀ {a b : Nat} (ha : a < xs.length) (hb : b < xs.length),
      xs[a]'ha = xs[b]'hb → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | _ :: rest, hnd, a, b, ha, hb, heq => by
    rw [List.nodup_cons] at hnd
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (by simpa using hb : b' < rest.length)) hnd.1
    | succ a' =>
      cases b with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by simpa using ha : a' < rest.length)) hnd.1
      | succ b' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (nodup_getElem_inj hnd.2 (by simpa using ha) (by simpa using hb) heq)

/-- Aliasing: under `accountKeys.Nodup`, two meta slots resolve to the same `Pubkey` iff their indices agree. -/
theorem sanitizedTx_meta_key_eq_iff_idx_eq
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    {ix : CompiledIx} (hIx : ix ∈ msg.instructions)
    {i j : Nat} (hi : i < ix.acctIdxs.length) (hj : j < ix.acctIdxs.length) :
    ((toTxAccMetas msg ix)[i]'(by rw [toTxAccMetas_length]; exact hi)).key =
    ((toTxAccMetas msg ix)[j]'(by rw [toTxAccMetas_length]; exact hj)).key ↔
      ix.acctIdxs[i] = ix.acctIdxs[j] := by
  have hIn := (hSan.ixsValid ix hIx).2.1
  have hiK := hIn _ (List.getElem_mem hi)
  have hjK := hIn _ (List.getElem_mem hj)
  rw [toTxAccMetas_getElem_key msg ix hi hiK, toTxAccMetas_getElem_key msg ix hj hjK]
  exact ⟨nodup_getElem_inj hSan.keysNodup hiK hjK, fun h => by simp [h]⟩

/-! ### 3. An instruction of another program -/

/-- Effective signer validity for any external (non-`progId`) instruction: no signer can be an
    honest non-signing user or a `progId` PDA (`¬ ExternalCannotSign`). -/
def ExternalSignersValid (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
    (signers : List Pubkey) : Prop :=
  ∀ s ∈ signers, ¬ ExternalCannotSign isOffCurve isProgPda allowedSigners s

/-- Every `SanitizedTx` under `Ed25519CryptoAssumptions` yields `ExternalSignersValid`. -/
theorem externalSignersValid_of_sanitizedTx
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig isOffCurve allowedSigners) :
    ExternalSignersValid isOffCurve isProgPda allowedSigners (msgSigners msg) := by
  intro s hs hCannot
  obtain ⟨hAlw, hOnCurve⟩ := sanitizedTx_signers_authorized_and_onCurve hSan hCrypto s hs
  rcases hCannot with ⟨hOff, _⟩ | ⟨_, hNotAlw⟩
  · exact hOnCurve hOff
  · exact hNotAlw hAlw

/-- The runtime rules Agave checks after an instruction of any other program:
    1. `slotMono`: non-decreasing slot (`c.slot ≤ c'.slot`).
    2. `ownerRule`: accounts with `a.owner ≠ extProgId` keep `owner`/`data`/`executable` and
       cannot lose lamports (`a.lamports ≤ lam'`).
    3. `assignZeroInit`: accounts newly assigned to any `targetProg ≠ extProgId` have all-zero data
       (`SystemProgram::Assign` only assigns zeroed accounts).
    4. `splTokenRule`: when `extProgId = splTokenProgId`, governed by `TokenProgramRule` under
       a valid external signer list `ExternalSignersValid`. -/
structure AgaveExternalIxStep (extProgId : Pubkey) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) (c c' : Chain) : Prop where
  slotMono : c.slot.toNat ≤ c'.slot.toNat
  ownerRule : ∀ k a, c.accts k = some a → a.owner ≠ extProgId →
    ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts k = some { a with lamports := lam' }
  assignZeroInit : ∀ targetProg k a', targetProg ≠ extProgId →
    (c.accts k = none ∨ ∃ a, c.accts k = some a ∧ a.owner ≠ targetProg) →
    c'.accts k = some a' → a'.owner = targetProg →
    ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0
  splTokenRule : extProgId = splTokenProgId →
    ∃ signers : List Pubkey,
      ExternalSignersValid isOffCurve isProgPda allowedSigners signers ∧
      (∀ k, TokenProgramRule c.acctOrEmpty (rentExemptMinBalance c.rent 165) signers (c.acctOrEmpty k) (c'.accts k))

/-! ### 4. Atomic execution of a transaction of several instructions -/

/-- Execute one compiled instruction `ix` of `msg` on `c` inside a transaction (`none` on failure). The program's own
    instruction runs with `runAgaveIx`, as in `executeAgaveTxn`, so what Solana refuses at the end of an instruction
    fails here too. Writable accounts are written back with `commitIx`. As in Agave's `TransactionContext`, accounts
    with 0 lamports are not removed here but once at the end, by `execMultiIxTx` with `reapZeroLamportAccounts`. -/
def execCompiledIx (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (hCpi : VerifyCpiHandler)
    (extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain)
    (msg : SolanaMessage) (c : Chain) (ix : CompiledIx) : Option Chain :=
  let pid := ixProgramId msg ix
  let metas := toTxAccMetas msg ix
  let signers := msgSigners msg
  if pid == progId then
    (runAgaveIx c progId entrypoint metas signers
      { serializeAgaveTx c metas signers ix.data progId with cpiHandler := hCpi }).map (commitIx c metas signers)
  else
    extExec pid c metas signers ix.data

/-- An instruction of the program itself that succeeds, with changes that Solana accepts, is written back. -/
theorem execCompiledIx_of_ok {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit} {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain} {msg : SolanaMessage}
    {c : Chain} {ix : CompiledIx} {post : SvmState} (own : ixProgramId msg ix = progId)
    (run : entrypoint ACC_MEM_LO
      { serializeAgaveTx c (toTxAccMetas msg ix) (msgSigners msg) ix.data progId with cpiHandler := hCpi } = .ok () post)
    (checked : agavePostCheck
      { serializeAgaveTx c (toTxAccMetas msg ix) (msgSigners msg) ix.data progId with cpiHandler := hCpi } post progId
      (agaveSlotSpecs c (toTxAccMetas msg ix) (msgSigners msg)) = true)
    (accepted : EndAccepted c (toTxAccMetas msg ix) (msgSigners msg) progId post) :
    execCompiledIx progId entrypoint hCpi extExec msg c ix =
      some (commitIx c (toTxAccMetas msg ix) (msgSigners msg) post) := by
  simp only [execCompiledIx, runAgaveIx, own, beq_self_eq_true, ↓reduceIte, run, checked, accepted, decide_true,
    Bool.and_self, Option.map_some]

/-- Sequential execution of compiled instructions inside a transaction, short-circuiting with `none`
    on any failure. Intermediate states retain 0-lamport accounts (none is removed inside the transaction). -/
def execCompiledIxs (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (hCpi : VerifyCpiHandler)
    (extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain)
    (msg : SolanaMessage) (c : Chain) : List CompiledIx → Option Chain
  | [] => some c
  | ix :: rest =>
    match execCompiledIx progId entrypoint hCpi extExec msg c ix with
    | none => none
    | some c1 => execCompiledIxs progId entrypoint hCpi extExec msg c1 rest

/-- A whole transaction. Runs `[ix₁, ..., ixₘ]` sequentially on `c` using in-transaction write-back (`commitIx`,
    keeping accounts with 0 lamports between instructions). If all succeed, the accounts with 0 lamports are removed
    with `reapZeroLamportAccounts`. If any fails, the result is `c`, unchanged. -/
def execMultiIxTx (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (hCpi : VerifyCpiHandler)
    (extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain)
    (msg : SolanaMessage) (c : Chain) : Chain :=
  match execCompiledIxs progId entrypoint hCpi extExec msg c msg.instructions with
  | some cFinal => reapZeroLamportAccounts cFinal
  | none        => c

/-! ### 5. Witnesses, with no hypotheses, that the definitions above can be satisfied -/

private abbrev demoProgId : Pubkey := ⟨1, 2, 3, 4⟩
private abbrev demoSenderKey : Pubkey := ⟨10, 11, 12, 13⟩
private abbrev demoProgAcctKey : Pubkey := ⟨20, 21, 22, 23⟩
private abbrev demoVaultKey : Pubkey := ⟨30, 31, 32, 33⟩
private abbrev demoOffCurve : IsOffCurvePda := fun k => k = ⟨99, 0, 0, 0⟩

private def mkOneAcctChain (a : ChainAcct) (slot : UInt64) : Chain :=
  { accts := fun k => if k == a.key then some a else none, slot := slot
    keysConsistent := by
      intro k x h; split at h
      · rename_i heq; cases h; exact (beq_iff_eq.mp heq).symm
      · cases h }

private def mkTwoAcctChain (a b : ChainAcct) (slot : UInt64) : Chain :=
  { accts := fun k => if k == a.key then some a else if k == b.key then some b else none, slot := slot
    keysConsistent := by
      intro k x h; split at h
      · rename_i heq; cases h; exact (beq_iff_eq.mp heq).symm
      · split at h
        · rename_i heq; cases h; exact (beq_iff_eq.mp heq).symm
        · cases h }

private def mkDemoSplVaultData (amtByte : UInt8) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 165) fun i =>
    if i.val == 32 then 99 else if i.val == 64 then amtByte else if i.val == 108 then 1 else 0)

private theorem byteArrayRead_mkDemoSplVaultData (amtByte : UInt8) (i : Nat) (hi : i < 165) :
    byteArrayRead (mkDemoSplVaultData amtByte) i =
      if i == 32 then 99 else if i == 64 then amtByte else if i == 108 then 1 else 0 := by
  unfold byteArrayRead mkDemoSplVaultData
  have hsz : (ByteArray.mk (Array.ofFn (n := 165) fun j : Fin 165 =>
      if j.val == 32 then 99 else if j.val == 64 then amtByte else if j.val == 108 then 1 else 0)).size = 165 := by
    simp [ByteArray.size]
  simp only [hsz, hi, ↓reduceDIte]
  exact Array.getElem_ofFn (h := by simp [hi])

private def creditLamportsExtExec (target : Pubkey) (delta : UInt64) :
    Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain :=
  fun pid c _ _ _ =>
    if pid == Pubkey.zero then
      match c.accts target with
      | some a =>
        if a.lamports.toNat + delta.toNat < 2 ^ 64 then
          some { c with
            accts := fun k =>
              if k == target then some { a with key := target, lamports := a.lamports + delta }
              else c.accts k
            keysConsistent := by
              intro k x h; split at h
              · rename_i heq; cases h; exact (beq_iff_eq.mp heq).symm
              · exact c.keysConsistent k x h }
        else none
      | none => none
    else none

/-- A System Program (`Pubkey.zero`) SOL transfer (`1,000,000 → 999,750` 0-byte sender above
    890,880 rent-exempt minimum, `1,000,000 → 1,000,250` 2-byte `progId`-owned account above
    904,800 rent-exempt minimum, slot `0 → 1`) satisfies `AgaveExternalIxStep` and Agave post-tx
    `RentStateTransitionValid`. -/
theorem agaveExternalIxStep_solTransfer_witness :
    let senderPre : ChainAcct :=
      { key := demoSenderKey, owner := Pubkey.zero, lamports := 1000000, data := ByteArray.empty }
    let progPre : ChainAcct :=
      { key := demoProgAcctKey, owner := demoProgId, lamports := 1000000, data := ByteArray.mk #[7, 8] }
    let senderPost : ChainAcct := { senderPre with lamports := 999750 }
    let progPost : ChainAcct := { progPre with lamports := 1000250 }
    let c0 := mkTwoAcctChain senderPre progPre 0
    let c1 := mkTwoAcctChain senderPost progPost 1
    RentStateTransitionValid c0.rent senderPre senderPost ∧
    RentStateTransitionValid c0.rent progPre progPost ∧
    AgaveExternalIxStep Pubkey.zero demoOffCurve demoOffCurve (fun k => k = demoSenderKey) c0 c1 := by
  intro senderPre progPre senderPost progPost c0 c1
  have hStep : AgaveExternalIxStep Pubkey.zero demoOffCurve demoOffCurve (fun k => k = demoSenderKey) c0 c1 := by
    refine ⟨by decide, ?_, ?_, fun hEq => absurd hEq (by decide)⟩
    · intro k a hGet hNotZero
      dsimp only [c0, mkTwoAcctChain, senderPre, progPre] at hGet
      simp only [beq_iff_eq] at hGet
      by_cases h1 : k = demoSenderKey
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hGet
        subst hGet
        exact absurd rfl hNotZero
      · simp only [h1, ↓reduceIte] at hGet
        by_cases h2 : k = demoProgAcctKey
        · simp only [h2, ↓reduceIte, Option.some.injEq] at hGet
          subst hGet
          have hNe : demoProgAcctKey ≠ demoSenderKey := by decide
          exact ⟨1000250, by decide, by
            simp [c1, mkTwoAcctChain, senderPost, progPost, senderPre, progPre, h2, hNe]⟩
        · simp only [h2, ↓reduceIte] at hGet
          cases hGet
    · intro targetProg k a' hTargetNe hWas hPost hOwn'
      dsimp only [c1, mkTwoAcctChain, senderPost, progPost, senderPre, progPre] at hPost
      simp only [beq_iff_eq] at hPost
      by_cases h1 : k = demoSenderKey
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hPost
        subst hPost
        exact absurd hOwn'.symm hTargetNe
      · simp only [h1, ↓reduceIte] at hPost
        by_cases h2 : k = demoProgAcctKey
        · simp only [h2, ↓reduceIte, Option.some.injEq] at hPost
          subst hPost
          rcases hWas with hNone | ⟨_, hGetOld, hOwnNe⟩
          · simp [c0, mkTwoAcctChain, senderPre, progPre, h2] at hNone
          · simp [c0, mkTwoAcctChain, senderPre, progPre, h2] at hGetOld
            subst hGetOld
            exact absurd hOwn' hOwnNe
        · simp only [h2, ↓reduceIte] at hPost
          cases hPost
  have hSenderRent : RentStateTransitionValid c0.rent senderPre senderPost := by
    unfold RentStateTransitionValid rentStateTransitionValid rentExemptMinBalance
    dsimp only [c0, mkTwoAcctChain, senderPre, senderPost]
    simp only [ByteArray.size_empty]
    decide
  have hProgRent : RentStateTransitionValid c0.rent progPre progPost := by
    unfold RentStateTransitionValid rentStateTransitionValid rentExemptMinBalance
    dsimp only [c0, mkTwoAcctChain, progPre, progPost]
    simp only [ByteArray.size]
    decide
  exact ⟨hSenderRent, hProgRent, hStep⟩

/-- A SPL Token v1 permissionless donation (`100 → 150`, `signers = []`) to an off-curve `progId`
    PDA-owned SPL vault satisfies `AgaveExternalIxStep splTokenProgId`. -/
theorem agaveExternalIxStep_splDonation_witness :
    let vaultPre : ChainAcct := { key := demoVaultKey, owner := splTokenProgId, lamports := 2039280, data := mkDemoSplVaultData 100 }
    let vaultPost : ChainAcct := { key := demoVaultKey, owner := splTokenProgId, lamports := 2039280, data := mkDemoSplVaultData 150 }
    let c0 := mkOneAcctChain vaultPre 10
    let c1 := mkOneAcctChain vaultPost 11
    AgaveExternalIxStep splTokenProgId demoOffCurve demoOffCurve (fun _ => False) c0 c1 := by
  intro vaultPre vaultPost c0 c1
  have hSameByte : ∀ i, i < 165 → i ≠ 64 →
      byteArrayRead (mkDemoSplVaultData 150) i = byteArrayRead (mkDemoSplVaultData 100) i := fun i hi hne => by
    rw [byteArrayRead_mkDemoSplVaultData 150 i hi, byteArrayRead_mkDemoSplVaultData 100 i hi]
    simp [beq_false_of_ne hne]
  have hSameU32 : ∀ off, off + 4 ≤ 165 → (∀ j < 4, off + j ≠ 64) →
      byteArrayReadU32 (mkDemoSplVaultData 150) off = byteArrayReadU32 (mkDemoSplVaultData 100) off := fun off ho hne => by
    unfold byteArrayReadU32
    rw [hSameByte off (by omega) (hne 0 (by decide)), hSameByte (off + 1) (by omega) (hne 1 (by decide)),
        hSameByte (off + 2) (by omega) (hne 2 (by decide)), hSameByte (off + 3) (by omega) (hne 3 (by decide))]
  have hSameU64 : ∀ off, off + 8 ≤ 165 → (∀ j < 8, off + j ≠ 64) →
      byteArrayReadU64 (mkDemoSplVaultData 150) off = byteArrayReadU64 (mkDemoSplVaultData 100) off := fun off ho hne => by
    unfold byteArrayReadU64
    rw [hSameU32 off (by omega) (fun j hj => hne j (by omega)),
        hSameU32 (off + 4) (by omega) (fun j hj => by rw [Nat.add_assoc]; exact hne (4 + j) (by omega))]
  have hSamePk : ∀ off, off + 32 ≤ 165 → (∀ j < 32, off + j ≠ 64) →
      byteArrayReadPubkey (mkDemoSplVaultData 150) off = byteArrayReadPubkey (mkDemoSplVaultData 100) off := fun off ho hne => by
    unfold byteArrayReadPubkey
    rw [hSameU64 off (by omega) (fun j hj => hne j (by omega)),
        hSameU64 (off + 8) (by omega) (fun j hj => by rw [Nat.add_assoc]; exact hne (8 + j) (by omega)),
        hSameU64 (off + 16) (by omega) (fun j hj => by rw [Nat.add_assoc]; exact hne (16 + j) (by omega)),
        hSameU64 (off + 24) (by omega) (fun j hj => by rw [Nat.add_assoc]; exact hne (24 + j) (by omega))]
  have hAmtLe : (byteArrayReadU64 (mkDemoSplVaultData 100) 64).toNat ≤ (byteArrayReadU64 (mkDemoSplVaultData 150) 64).toNat := by
    have hVal : ∀ b : UInt8, byteArrayReadU64 (mkDemoSplVaultData b) 64 = b.toUInt32.toUInt64 := fun b => by
      unfold byteArrayReadU64 byteArrayReadU32
      rw [byteArrayRead_mkDemoSplVaultData b 64 (by decide), byteArrayRead_mkDemoSplVaultData b 65 (by decide),
          byteArrayRead_mkDemoSplVaultData b 66 (by decide), byteArrayRead_mkDemoSplVaultData b 67 (by decide),
          byteArrayRead_mkDemoSplVaultData b 68 (by decide), byteArrayRead_mkDemoSplVaultData b 69 (by decide),
          byteArrayRead_mkDemoSplVaultData b 70 (by decide), byteArrayRead_mkDemoSplVaultData b 71 (by decide)]
      simp
    rw [hVal 100, hVal 150]; decide
  have hStep : AgaveExternalIxStep splTokenProgId demoOffCurve demoOffCurve (fun _ => False) c0 c1 := by
    refine ⟨by decide, ?_, ?_, fun _ => ?_⟩
    · intro k a hGet hNotSpl
      dsimp only [c0, mkOneAcctChain, vaultPre] at hGet
      by_cases h1 : (k == demoVaultKey) = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hGet; subst hGet; exact absurd rfl hNotSpl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hGet; cases hGet
    · intro targetProg k a' hTargetNe _ hPost hOwn'
      dsimp only [c1, mkOneAcctChain, vaultPost] at hPost
      by_cases h1 : (k == demoVaultKey) = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hPost; subst hPost; exact absurd hOwn'.symm hTargetNe
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hPost; cases hPost
    · refine ⟨[], (fun _ h => by cases h), fun k => ?_⟩
      by_cases h1 : k = demoVaultKey
      · rw [show c0.acctOrEmpty k = vaultPre by simp [c0, mkOneAcctChain, vaultPre, Chain.acctOrEmpty, h1]]
        refine ⟨fun _ => .inl ⟨vaultPost, by simp [c1, mkOneAcctChain, vaultPost, h1], ?_⟩,
          fun mint => absurd mint.2.1 (by simp [vaultPre, mkDemoSplVaultData, ByteArray.size]),
          fun _ b after mint => ?_⟩
        rotate_left
        · simp [c1, mkOneAcctChain, vaultPost, h1] at after
          subst after
          exact absurd mint.2.1 (by simp [mkDemoSplVaultData, ByteArray.size])
        have state (b : UInt8) : byteArrayRead (mkDemoSplVaultData b) 108 = 1 := by
          rw [byteArrayRead_mkDemoSplVaultData b 108 (by decide)]
          rfl
        have native : byteArrayReadU32 (mkDemoSplVaultData 100) 109 = 0 := by
          unfold byteArrayReadU32
          simp (disch := decide) only [byteArrayRead_mkDemoSplVaultData]
          rfl
        exact ⟨⟨rfl, by simp [vaultPost, mkDemoSplVaultData, ByteArray.size], .inl (state 150)⟩,
          hSamePk 0 (by decide) (fun j hj => by omega), hSamePk 32 (by decide) (fun j hj => by omega),
          hSameU32 72 (by decide) (fun j hj => by omega), hSamePk 76 (by decide) (fun j hj => by omega),
          hSameU32 129 (by decide) (fun j hj => by omega), hSamePk 133 (by decide) (fun j hj => by omega),
          hSameU32 109 (by decide) (fun j hj => by omega), Nat.le_refl _,
          .inl ((state 150).trans (state 100).symm), .inl hAmtLe, fun is => absurd native is⟩
      · have empty : c0.acctOrEmpty k = ⟨k, Pubkey.zero, 0, ByteArray.empty, false⟩ := by
          simp [c0, mkOneAcctChain, vaultPre, Chain.acctOrEmpty, h1]
        have after : c1.accts k = none := by simp [c1, mkOneAcctChain, vaultPost, h1]
        rw [empty, after]
        refine ⟨fun token => absurd token.1 (by decide : Pubkey.zero ≠ splTokenProgId),
          fun mint => absurd mint.1 (by decide : Pubkey.zero ≠ splTokenProgId), fun _ b is => by cases is⟩
  exact hStep

/-- A 2-instruction `SanitizedTx` (ix 0: external +250 lamports; ix 1: target program)
    showing both the commit of success (`1000 → 1250`) and the rollback (`cRollback = c0`). -/
theorem sanitizedTx_multiIx_witness :
    let verifySig : Ed25519Verifier := fun pk _ sig => pk = demoSenderKey ∧ sig = ByteArray.mk #[1]
    let acctPre : ChainAcct := { key := demoSenderKey, owner := demoProgId, lamports := 1000, data := ByteArray.empty }
    let c0 := mkOneAcctChain acctPre 0
    let ix0 : CompiledIx := { programIdIdx := 1, acctIdxs := [0], data := ByteArray.empty }
    let ix1 : CompiledIx := { programIdIdx := 2, acctIdxs := [], data := ByteArray.empty }
    let msg : SolanaMessage :=
      { numRequiredSignatures := 1, numReadonlySigned := 0, numReadonlyUnsigned := 2,
        accountKeys := [demoSenderKey, Pubkey.zero, demoProgId], instructions := [ix0, ix1] }
    let sigs : List ByteArray := [ByteArray.mk #[1]]
    let msgBytes : ByteArray := ByteArray.mk #[42]
    let extExec := creditLamportsExtExec demoSenderKey 250
    let cCommit := execMultiIxTx demoProgId (fun _ => return ()) defaultCpiHandler extExec msg c0
    let cRollback := execMultiIxTx demoProgId (fun _ => SolanaM.fail 1) defaultCpiHandler extExec msg c0
    SanitizedTx verifySig msgBytes c0 msg sigs ∧
    (∃ a, cCommit.accts demoSenderKey = some a ∧ a.lamports = 1250) ∧
    cRollback = c0 := by
  intro verifySig acctPre c0 ix0 ix1 msg sigs msgBytes extExec cCommit cRollback
  have hSan : SanitizedTx verifySig msgBytes c0 msg sigs := by
    refine ⟨?_, by decide, by decide, by decide, by decide, rfl, ?_, ?_, ?_⟩
    · simp only [msg, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
      exact ⟨⟨by decide, by decide⟩, ⟨by decide, ⟨not_false, trivial⟩⟩⟩
    · intro i hi; have hi0 : i = 0 := by change i < 1 at hi; omega
      subst hi0; exact ⟨rfl, rfl⟩
    · intro ix hix
      simp only [msg, List.mem_cons, List.not_mem_nil, or_false] at hix
      rcases hix with rfl | rfl
      · refine ⟨by decide, fun idx hidx => ?_, by decide, by decide⟩
        simp only [ix0, List.mem_cons, List.not_mem_nil, or_false] at hidx; subst hidx; decide
      · exact ⟨by decide, (fun _ h => by cases h), by decide, by decide⟩
    · intro k a hGet; dsimp only [c0, mkOneAcctChain, acctPre] at hGet
      split at hGet
      · cases hGet; exact Nat.zero_le _
      · cases hGet
  have hStep0 : ∀ ep : Ptr → SolanaM Unit,
      execCompiledIx demoProgId ep defaultCpiHandler extExec msg c0 ix0 =
        some { c0 with
          accts := fun k =>
            if k == demoSenderKey then some { acctPre with key := demoSenderKey, lamports := acctPre.lamports + 250 }
            else c0.accts k
          keysConsistent := by
            intro k x h; split at h
            · rename_i heq; cases h; exact (beq_iff_eq.mp heq).symm
            · exact c0.keysConsistent k x h } := fun _ => by
    unfold execCompiledIx extExec creditLamportsExtExec; dsimp only
    have hPid0 : ixProgramId msg ix0 = Pubkey.zero := rfl
    have hNe : (Pubkey.zero == demoProgId) = false := by decide
    have hGet0 : c0.accts demoSenderKey = some acctPre := by simp [c0, mkOneAcctChain, acctPre]
    have hOv0 : acctPre.lamports.toNat + (250 : UInt64).toNat < 2 ^ 64 := by decide
    rw [hPid0, hNe, ite_eq_left (show (Pubkey.zero == Pubkey.zero) = true from rfl)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hGet0]; simp only [hOv0, ↓reduceIte]
  refine ⟨hSan, ?_, ?_⟩
  · dsimp only [cCommit]
    unfold execMultiIxTx
    change ∃ a, (match execCompiledIxs demoProgId (fun _ => return ()) defaultCpiHandler extExec msg c0 [ix0, ix1] with
      | some cFinal => reapZeroLamportAccounts cFinal | none => c0).accts demoSenderKey = some a ∧ a.lamports = 1250
    unfold execCompiledIxs
    rw [hStep0]
    have second (c : Chain) : execCompiledIx demoProgId (fun _ => return ()) defaultCpiHandler extExec msg c ix1 =
        some (commitIx c [] [demoSenderKey] _) :=
      execCompiledIx_of_ok rfl rfl rfl fun _ listed => absurd listed List.not_mem_nil
    dsimp only
    unfold execCompiledIxs
    rw [second]
    change ∃ a, (reapZeroLamportAccounts (commitIx _ [] [demoSenderKey] _)).accts demoSenderKey = some a ∧
      a.lamports = 1250
    refine ⟨{ acctPre with key := demoSenderKey, lamports := acctPre.lamports + 250 }, ?_, by decide⟩
    rw [reapZeroLamportAccounts_accts_some]
    refine ⟨?_, by decide⟩
    rw [commitIx_readOnly_eq _ [] [demoSenderKey] _ rfl]
    simp
  · dsimp only [cRollback]
    unfold execMultiIxTx
    change (match execCompiledIxs demoProgId (fun _ => SolanaM.fail 1) defaultCpiHandler extExec msg c0 [ix0, ix1] with
      | some cFinal => reapZeroLamportAccounts cFinal | none => c0) = c0
    unfold execCompiledIxs
    rw [hStep0]
    unfold execCompiledIxs execCompiledIx
    dsimp only
    have hPid1 : ixProgramId msg ix1 = demoProgId := rfl
    rw [hPid1]
    have failed (c : Chain) (sPre : SvmState) : runAgaveIx c demoProgId (fun _ => SolanaM.fail 1)
        (toTxAccMetas msg ix1) (msgSigners msg) sPre = none := rfl
    simp only [beq_self_eq_true, ↓reduceIte, failed, Option.map_none]

end LeanSVM.Verify
