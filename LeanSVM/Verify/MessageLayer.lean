/-
  LeanSVM.Verify.MessageLayer
  Solana `Message` sanitization, atomic multi-instruction tx refinement (W1), and
  derived `externalTx` from Agave post-instruction checks + SPL Token v1 (W3).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.TokenRule

namespace LeanSVM.Verify

/-! ### 1. Agave Limits, `CompiledIx`, `SolanaMessage`, & `SolanaTransaction` (W1) -/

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

/-- Exact Agave header writability rule for account-key table index `idx`:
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

/-! ### 2. Ed25519 Signature Verification & `SanitizedTx` (W1) -/

/-- Abstract Ed25519 signature verifier predicate: `verifySig pk msgBytes sig`. -/
abbrev Ed25519Verifier := Pubkey → ByteArray → ByteArray → Prop

/-- **Named Ed25519 Cryptographic Assumptions (`Ed25519CryptoAssumptions`)**:
    1. `offCurve_no_sig`: off-curve PDAs have no Ed25519 secret key and cannot sign.
    2. `unforgeable`: adversaries without `pk`'s secret key (`¬ allowedSigners pk`) cannot forge. -/
structure Ed25519CryptoAssumptions (verifySig : Ed25519Verifier)
    (isOffCurve : IsOffCurvePda) (allowedSigners : Pubkey → Prop) : Prop where
  offCurve_no_sig : ∀ pk msgBytes sig, isOffCurve pk → ¬ verifySig pk msgBytes sig
  unforgeable     : ∀ pk msgBytes sig, ¬ allowedSigners pk → ¬ verifySig pk msgBytes sig

/-- **Agave Sanitized Transaction Predicate (`SanitizedTx`)**:
    Captures Agave's message-sanitization, Ed25519 verification, packet-size (`1232` B),
    account-table (`≤ 255`, `Nodup`, LiteSVM T1 `AccountLoadedTwice`), and `10 MiB` data bounds. -/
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

/-- **THEOREM (`sanitizedTx_implies_serializeBounds`, W1)**:
    Every compiled instruction of a `SanitizedTx` automatically satisfies all three bounds
    required by `serializeTx_valid_input` (eliminating `AgaveTxBounds` from user programs!). -/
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

/-- **COROLLARY (`sanitizedTx_implies_validSerializedInput`, W1)**:
    Every compiled instruction of a `SanitizedTx` yields `ValidSerializedInput` automatically. -/
theorem sanitizedTx_implies_validSerializedInput
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs) {ix : CompiledIx} (hIx : ix ∈ msg.instructions)
    (progId : Pubkey) :
    ValidSerializedInput (serializeTx c (toTxAccMetas msg ix) (msgSigners msg) ix.data progId)
      ACC_MEM_LO (txAccSpecs c (toTxAccMetas msg ix) (msgSigners msg)) (UInt64.ofNat ix.data.size) := by
  obtain ⟨h1, h2, h3⟩ := sanitizedTx_implies_serializeBounds hSan hIx
  exact serializeTx_valid_input c (toTxAccMetas msg ix) (msgSigners msg) ix.data progId h1 h2 h3

/-- **THEOREM (`sanitizedTx_signers_authorized_and_onCurve`, W1)**:
    From `SanitizedTx` + `Ed25519CryptoAssumptions`, every transaction signer is authorized
    AND on-curve (`∀ k ∈ msgSigners msg, allowedSigners k ∧ ¬ isOffCurve k`). -/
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

/-- **LiteSVM T1/T2 Aliasing Characterization (`sanitizedTx_meta_key_eq_iff_idx_eq`)**:
    Under `accountKeys.Nodup`, two meta slots resolve to the same `Pubkey` iff their indices agree. -/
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

/-! ### 3. Derived `externalTx` from Agave Post-Instruction Checks + SPL Token v1 (W3) -/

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

/-- **SPL Token v1 Per-Account Authority Rule (`SplTokenV1AcctRule`)**:
    For an initialized 165-byte SPL Token v1 account `a` and effective signer set `signers`,
    SPL Token v1 enforces either: (1) credit/untouched with unchanged metadata and non-decreasing
    `splAmount`, (2) owner-signed mutation (`a.splOwner ∈ signers`), or (3) active-delegate-signed
    debit (`a.splDelegateOpt ≠ 0 ∧ a.splDelegate ∈ signers`). -/
def SplTokenV1AcctRule (signers : List Pubkey) (a : ChainAcct) (post : Option ChainAcct) : Prop :=
  (∃ a', post = some a' ∧
    a'.isInitSplTokenV1 ∧
    a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
    a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
    a.splAmount.toNat ≤ a'.splAmount.toNat) ∨
  (a.splOwner ∈ signers) ∨
  (a.splDelegateOpt ≠ 0 ∧ a.splDelegate ∈ signers)

/-- **The plain form of the token program's rule**: what `TokenAccountRule` says of a token account that nobody can
freeze, with no multisig as authority, not owned by the System program or the incinerator, and whose wrapped SOL, if it
is that, is covered by its lamports (`splTokenV1AcctRuleFull_of_tokenRule`). Either one of the authorities signed, or
the account is initialized, keeps its mint, authorities and wrapped SOL mark, and loses neither tokens nor lamports. -/
def SplTokenV1AcctRuleFull (signers : List Pubkey) (a : ChainAcct) (post : Option ChainAcct) : Prop :=
  (∃ a', post = some a' ∧
    a'.isInitSplTokenV1 ∧
    a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
    a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
    a'.splCloseAuthOpt = a.splCloseAuthOpt ∧ a'.splCloseAuth = a.splCloseAuth ∧
    a.splAmount.toNat ≤ a'.splAmount.toNat ∧
    a.lamports.toNat ≤ a'.lamports.toNat ∧ a'.splIsNative = a.splIsNative) ∨
  (a.splOwner ∈ signers) ∨
  (a.splDelegateOpt ≠ 0 ∧ a.splDelegate ∈ signers) ∨
  (a.splCloseAuthOpt ≠ 0 ∧ a.splCloseAuth ∈ signers)

/-- Whenever `close_authority` is absent (`splCloseAuthOpt = 0`, e.g. `InitializeAccount3`) or
    cannot sign (`ExternalCannotSign`), `SplTokenV1AcctRuleFull` implies `SplTokenV1AcctRule`
    (preserving full backwards compatibility with `AgaveExternalIxStep` and `externalTx`). -/
theorem splTokenV1AcctRuleFull_implies_acctRule
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {signers : List Pubkey} {a : ChainAcct} {post : Option ChainAcct}
    (hSigsValid : ExternalSignersValid isOffCurve isProgPda allowedSigners signers)
    (hNoClose : a.splCloseAuthOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splCloseAuth)
    (hFull : SplTokenV1AcctRuleFull signers a post) :
    SplTokenV1AcctRule signers a post := by
  rcases hFull with ⟨a', hPost, hInit, hMint, hOwn, hDelOpt, hDel, _, _, hAmt, _, _⟩ | hOwnIn | hDelIn | ⟨hClsNz, hClsIn⟩
  · exact Or.inl ⟨a', hPost, hInit, hMint, hOwn, hDelOpt, hDel, hAmt⟩
  · exact Or.inr (Or.inl hOwnIn)
  · exact Or.inr (Or.inr hDelIn)
  · rcases hNoClose with hClsZero | hClsCannot
    · exact absurd hClsZero hClsNz
    · exact absurd hClsCannot (hSigsValid a.splCloseAuth hClsIn)

/-- The plain rule from the whole one, for an account where the difference cannot arise. -/
theorem splTokenV1AcctRuleFull_of_tokenRule {look : Pubkey → ChainAcct} {rentMin : Nat} {signers : List Pubkey}
    {a : ChainAcct} {post : Option ChainAcct} (token : a.isInitSplTokenV1)
    (ordinary : a.splOwner ≠ systemProgId ∧ a.splOwner ≠ incineratorId)
    (single : ∀ k, k = a.splOwner ∨ k = a.splDelegate ∨ k = a.splCloseAuth → ¬ MultisigShaped (look k))
    (noFreeze : byteArrayReadU32 (look a.splMint).data 46 = 0)
    (backed : a.splIsNative ≠ 0 → a.splAmount.toNat + rentMin ≤ a.lamports.toNat)
    (rule : TokenAccountRule look rentMin signers a post) : SplTokenV1AcctRuleFull signers a post := by
  have signed (k : Pubkey) (is : k = a.splOwner ∨ k = a.splDelegate ∨ k = a.splCloseAuth)
      (ok : Authorizes look signers k) : k ∈ signers := ok.resolve_right (single k is)
  rcases rule with ⟨b, after, kept⟩ | owner | ⟨set, delegate⟩ | ⟨set, close⟩ | system | burnt
  · refine .inl ⟨b, after, ?_⟩
    have state : b.splState = 1 := by
      rcases kept.state with same | ⟨-, -, frozen, -⟩
      · exact same.trans token.2.2
      · exact absurd noFreeze frozen
    have amount : a.splAmount.toNat ≤ b.splAmount.toNat := by
      rcases kept.amount with more | ⟨native, least⟩
      · exact more
      · have := backed native
        omega
    exact ⟨⟨kept.still.1, kept.still.2.1, state⟩, kept.mint, kept.owner, kept.delegateOpt, kept.delegate,
      kept.closeOpt, kept.close, amount, kept.lamports, kept.native⟩
  · exact .inr (.inl (signed _ (.inl rfl) owner))
  · exact .inr (.inr (.inl ⟨set, signed _ (.inr (.inl rfl)) delegate⟩))
  · exact .inr (.inr (.inr ⟨set, signed _ (.inr (.inr rfl)) close⟩))
  · exact absurd system ordinary.1
  · exact absurd burnt ordinary.2

/-- No token account of the chain is one where the token program's rule says less than the plain form: see
`splTokenV1AcctRuleFull_of_tokenRule`. The older relations `ChainStep` and `ExtendedChainStep` have the plain form
built in, so they describe only such chains. -/
def TokensPlain (c : Chain) : Prop := ∀ k a, c.accts k = some a → a.isInitSplTokenV1 →
  (a.splOwner ≠ systemProgId ∧ a.splOwner ≠ incineratorId) ∧
  (∀ q, q = a.splOwner ∨ q = a.splDelegate ∨ q = a.splCloseAuth → ¬ MultisigShaped (c.acctOrEmpty q)) ∧
  byteArrayReadU32 (c.acctOrEmpty a.splMint).data 46 = 0 ∧
  (a.splIsNative ≠ 0 → a.splAmount.toNat + rentExemptMinBalance c.rent 165 ≤ a.lamports.toNat)

/-- **Agave Post-Instruction Runtime Rules for ANY External Program (`AgaveExternalIxStep`, W3)**:
    1. `slotMono`: non-decreasing slot (`c.slot ≤ c'.slot`).
    2. `ownerRule`: accounts with `a.owner ≠ extProgId` keep `owner`/`data`/`executable` and
       cannot lose lamports (`a.lamports ≤ lam'`).
    3. `assignZeroInit`: accounts newly assigned to any `targetProg ≠ extProgId` have all-zero data
       (`SystemProgram::Assign` only assigns zeroed accounts).
    4. `assignSigned`: a program's own PDA that is the System program's, or not there, does not come to another
       program. Only the System program could give it away, and only with the signature of the address, which its
       program alone can give. Its `...WithSeed` instructions ask for the base key instead; no such address is a PDA:
       that would be a SHA-256 collision, and they refuse an owner that ends in the PDA marker, which is how the seed
       bytes could be made to spell a PDA. Nothing is said of other addresses: a seed address may lie on the curve.
    5. `splTokenRule`: when `extProgId = splTokenProgId`, governed by `TokenProgramRule` under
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
  assignSigned : ∀ k, (c.acctOrEmpty k).owner = systemProgId → (c'.acctOrEmpty k).owner ≠ systemProgId →
    ¬ (isOffCurve k ∧ isProgPda k)
  splTokenRule : extProgId = splTokenProgId →
    ∃ signers : List Pubkey,
      ExternalSignersValid isOffCurve isProgPda allowedSigners signers ∧
      (∀ k a, c.accts k = some a →
        TokenProgramRule c.acctOrEmpty (rentExemptMinBalance c.rent 165) signers a (c'.accts k))

/-- A step of another program on a chain where the token program's rule comes to the plain one (`TokensPlain`): what
the older relations `ChainStep`, `ExtendedChainStep` and `ProgramAgaveStep` can describe. -/
structure PlainExternalIxStep (extProgId : Pubkey) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners : Pubkey → Prop) (c c' : Chain) : Prop
    extends AgaveExternalIxStep extProgId isOffCurve isProgPda allowedSigners c c' where
  plain : TokensPlain c

/-- The rule of the token program in its plain form, on a chain that is `TokensPlain`. -/
theorem PlainExternalIxStep.plainTokenRule {extProgId : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c c' : Chain}
    (step : PlainExternalIxStep extProgId isOffCurve isProgPda allowedSigners c c')
    (token : extProgId = splTokenProgId) :
    ∃ signers : List Pubkey, ExternalSignersValid isOffCurve isProgPda allowedSigners signers ∧
      ∀ k a, c.accts k = some a → a.isInitSplTokenV1 → SplTokenV1AcctRuleFull signers a (c'.accts k) := by
  obtain ⟨signers, valid, rule⟩ := step.splTokenRule token
  refine ⟨signers, valid, fun k a get init => ?_⟩
  obtain ⟨ordinary, single, noFreeze, backed⟩ := step.plain k a get init
  exact splTokenV1AcctRuleFull_of_tokenRule init ordinary single noFreeze backed
    ((rule k a get).account ⟨init.1, init.2.1, .inl init.2.2⟩)

private theorem agaveExternalIxStep_derives_splAuth
    {extProgId : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} {c c' : Chain}
    (hExt : PlainExternalIxStep extProgId isOffCurve isProgPda allowedSigners c c') :
    ∀ k a, c.accts k = some a → a.isInitSplTokenV1 →
      ExternalCannotSign isOffCurve isProgPda allowedSigners a.splOwner →
      (a.splDelegateOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splDelegate) →
      (a.splCloseAuthOpt = 0 ∨ ExternalCannotSign isOffCurve isProgPda allowedSigners a.splCloseAuth) →
      ∃ a', c'.accts k = some a' ∧ a'.isInitSplTokenV1 ∧
        a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
        a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧
        a'.splCloseAuthOpt = a.splCloseAuthOpt ∧ a'.splCloseAuth = a.splCloseAuth ∧
        a.splAmount.toNat ≤ a'.splAmount.toNat := by
  intro k a hGet hInit hOwnNoSign hDelNoSign hCloseNoSign
  by_cases hSplProg : extProgId = splTokenProgId
  · obtain ⟨signers, hSigsValid, hRule⟩ := hExt.plainTokenRule hSplProg
    rcases hRule k a hGet hInit with
      ⟨a', hPost, hInit', hM, hO, hDO, hD, hCO, hC, hAmt, _, _⟩ | hOwnIn | ⟨hDelNz, hDelIn⟩ | ⟨hClsNz, hClsIn⟩
    · exact ⟨a', hPost, hInit', hM, hO, hDO, hD, hCO, hC, hAmt⟩
    · exact absurd hOwnNoSign (hSigsValid a.splOwner hOwnIn)
    · rcases hDelNoSign with hDelZero | hDelCannot
      · exact absurd hDelZero hDelNz
      · exact absurd hDelCannot (hSigsValid a.splDelegate hDelIn)
    · rcases hCloseNoSign with hClsZero | hClsCannot
      · exact absurd hClsZero hClsNz
      · exact absurd hClsCannot (hSigsValid a.splCloseAuth hClsIn)
  · obtain ⟨lam', _, hPost⟩ := hExt.ownerRule k a hGet (by rw [hInit.1]; exact Ne.symm hSplProg)
    exact ⟨{ a with lamports := lam' }, hPost, hInit, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

/-- **DERIVED THEOREM (`agaveExternalIxStep_implies_extendedChainStep`, W3)**:
    For ANY `extProgId ≠ progId`, `AgaveExternalIxStep` derives `ExtendedChainStep.externalTx`! -/
theorem agaveExternalIxStep_implies_extendedChainStep
    {progId extProgId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c c' : Chain} (hNe : extProgId ≠ progId)
    (hExt : PlainExternalIxStep extProgId isOffCurve isProgPda allowedSigners c c') :
    ExtendedChainStep progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c c' :=
  ExtendedChainStep.externalTx
    (fun k a hGet hOwn => hExt.ownerRule k a hGet (by rw [hOwn]; exact hNe.symm))
    (fun k a' hNone hSome hOwn => hExt.assignZeroInit progId k a' hNe.symm (Or.inl hNone) hSome hOwn)
    (agaveExternalIxStep_derives_splAuth hExt) hExt.slotMono

/-- **DERIVED COROLLARY (`agaveExternalIxStep_implies_chainStep`, W3)**:
    Same derivation directly into base `ChainStep.externalTx`. -/
theorem agaveExternalIxStep_implies_chainStep
    {progId extProgId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {c c' : Chain} (hNe : extProgId ≠ progId)
    (hExt : PlainExternalIxStep extProgId isOffCurve isProgPda allowedSigners c c') :
    ChainStep progId entrypoint isOffCurve isProgPda allowedSigners c c' :=
  ChainStep.externalTx
    (fun k a hGet hOwn => hExt.ownerRule k a hGet (by rw [hOwn]; exact hNe.symm))
    (fun k a' hNone hSome hOwn => hExt.assignZeroInit progId k a' hNe.symm (Or.inl hNone) hSome hOwn)
    (agaveExternalIxStep_derives_splAuth hExt) hExt.slotMono

/-! ### 4. Atomic Multi-Instruction Transaction Execution & Refinement (W1 + W3) -/

theorem ExtendedChainTrace.single {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c0 c1 : Chain}
    (h : ExtendedChainStep progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c0 c1) :
    ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c0 c1 :=
  ExtendedChainTrace.step (ExtendedChainTrace.refl c0) h

theorem ExtendedChainTrace.trans {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {c0 c1 c2 : Chain}
    (h1 : ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c0 c1)
    (h2 : ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c1 c2) :
    ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c0 c2 := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact ExtendedChainTrace.step ih hs

/-- Execute one compiled instruction `ix` of `msg` on `c` inside a transaction (returning `none`
    on failure). Matches Agave's in-transaction `TransactionContext`: writes back writable
    accounts via `commitIx` WITHOUT reaping 0-lamport accounts mid-transaction (0-lamport
    reaping occurs once at end-of-transaction in `execMultiIxTx` via `reapZeroLamportAccounts`). -/
def execCompiledIx (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (hCpi : VerifyCpiHandler)
    (extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain)
    (msg : SolanaMessage) (c : Chain) (ix : CompiledIx) : Option Chain :=
  let pid := ixProgramId msg ix
  let metas := toTxAccMetas msg ix
  let signers := msgSigners msg
  if pid == progId then
    match entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix.data progId hCpi) with
    | .ok () sPost => some (commitIx c metas signers sPost)
    | .err _ _     => none
  else
    extExec pid c metas signers ix.data

/-- Sequential execution of compiled instructions inside a transaction, short-circuiting with `none`
    on any failure. Intermediate states retain 0-lamport accounts (no mid-tx reaping). -/
def execCompiledIxs (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (hCpi : VerifyCpiHandler)
    (extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain)
    (msg : SolanaMessage) (c : Chain) : List CompiledIx → Option Chain
  | [] => some c
  | ix :: rest =>
    match execCompiledIx progId entrypoint hCpi extExec msg c ix with
    | none => none
    | some c1 => execCompiledIxs progId entrypoint hCpi extExec msg c1 rest

/-- **Atomic Multi-Instruction Solana Transaction Execution (`execMultiIxTx`, W1)**:
    Runs `[ix₁, ..., ixₘ]` sequentially on `c` using in-transaction write-back (`commitIx`,
    preserving 0-lamport accounts across instructions of the same transaction), then reaps
    remaining 0-lamport accounts ONCE at end-of-transaction via `reapZeroLamportAccounts`
    if all instructions succeed — or rolls back atomically to `c` unchanged if ANY instruction
    fails! Matches Agave's `TransactionContext` + end-of-transaction accounts-db commit. -/
def execMultiIxTx (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (hCpi : VerifyCpiHandler)
    (extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain)
    (msg : SolanaMessage) (c : Chain) : Chain :=
  match execCompiledIxs progId entrypoint hCpi extExec msg c msg.instructions with
  | some cFinal => reapZeroLamportAccounts cFinal
  | none        => c

/-- **In-Transaction Per-Instruction Step (`InTxStep`)**:
    One-way sound abstraction of per-instruction transitions inside a multi-instruction
    transaction (WITHOUT mid-tx 0-lamport reaping):
    - `targetIx`: target program instruction written back via `executeChainIxWithCpi` (`commitIx`,
      so 0-lamport accounts keep their `owner`, `data`, and `executable` flag in-transaction),
    - `externalIx`: external program `extProgId ≠ progId` obeying `AgaveExternalIxStep`
      (which permits crediting lamports to an existing 0-lamport account via `ownerRule`,
      modeling Agave same-tx revival).
    Refinement from `execCompiledIxs` / `execMultiIxTx` into `InTxTrace` is one-way and
    conditional on `hExtSound` (that `extExec` satisfies `AgaveExternalIxStep`). -/
inductive InTxStep (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop) :
    Chain → Chain → Prop where
  | targetIx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler)
      (hPol : CpiPolicyAgave progId hCpi)
      (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) :
      InTxStep progId entrypoint isOffCurve isProgPda allowedSigners
        c (executeChainIxWithCpi c progId entrypoint metas signers ix hCpi)
  | externalIx {c c' : Chain} (extProgId : Pubkey)
      (hNe : extProgId ≠ progId)
      (hExt : PlainExternalIxStep extProgId isOffCurve isProgPda allowedSigners c c') :
      InTxStep progId entrypoint isOffCurve isProgPda allowedSigners c c'

/-- Reflexive-transitive closure of `InTxStep` (in-transaction instruction trace before
    end-of-transaction `reapZeroLamportAccounts`). -/
inductive InTxTrace (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop) :
    Chain → Chain → Prop where
  | refl (c : Chain) : InTxTrace progId entrypoint isOffCurve isProgPda allowedSigners c c
  | step {c0 c1 c2 : Chain}
      (hPrev : InTxTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 c1)
      (hStep : InTxStep progId entrypoint isOffCurve isProgPda allowedSigners c1 c2) :
      InTxTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 c2

theorem InTxTrace.single {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {c0 c1 : Chain}
    (h : InTxStep progId entrypoint isOffCurve isProgPda allowedSigners c0 c1) :
    InTxTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 c1 :=
  InTxTrace.step (InTxTrace.refl c0) h

theorem InTxTrace.trans {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {c0 c1 c2 : Chain}
    (h1 : InTxTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 c1)
    (h2 : InTxTrace progId entrypoint isOffCurve isProgPda allowedSigners c1 c2) :
    InTxTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 c2 := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact InTxTrace.step ih hs

/-- One-way in-transaction refinement (conditional on `hExtSound`): every succeeding
    `execCompiledIxs` sequence (including sequences with mid-tx 0-lamport accounts and same-tx
    revivals) refines `InTxTrace`. -/
theorem execCompiledIxs_refines_inTxTrace
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {msg : SolanaMessage} (hPol : CpiPolicyAgave progId hCpi)
    (hSign : ∀ k ∈ msgSigners msg, allowedSigners k ∧ ¬ isOffCurve k)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ progId → (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      PlainExternalIxStep extPid isOffCurve isProgPda allowedSigners c1 c2) :
    ∀ (ixs : List CompiledIx) (c cFinal : Chain),
      execCompiledIxs progId entrypoint hCpi extExec msg c ixs = some cFinal →
      InTxTrace progId entrypoint isOffCurve isProgPda allowedSigners c cFinal := by
  intro ixs
  induction ixs with
  | nil =>
    intro c cFinal hEq
    cases hEq
    exact InTxTrace.refl c
  | cons ix rest ih =>
    intro c cFinal hEq
    unfold execCompiledIxs at hEq
    cases hOne : execCompiledIx progId entrypoint hCpi extExec msg c ix with
    | none =>
      rw [hOne] at hEq
      cases hEq
    | some c1 =>
      rw [hOne] at hEq
      have hRest := ih c1 cFinal hEq
      have hStep : InTxStep progId entrypoint isOffCurve isProgPda allowedSigners c c1 := by
        unfold execCompiledIx at hOne
        dsimp only at hOne
        by_cases hPid : (ixProgramId msg ix == progId) = true
        · simp only [hPid, ↓reduceIte] at hOne
          cases hRun : entrypoint ACC_MEM_LO
              (serializeTxWithCpi c (toTxAccMetas msg ix) (msgSigners msg) ix.data progId hCpi) with
          | err _ _ =>
            rw [hRun] at hOne
            cases hOne
          | ok u sPost =>
            cases u
            rw [hRun] at hOne
            cases hOne
            have hExec : executeChainIxWithCpi c progId entrypoint
                (toTxAccMetas msg ix) (msgSigners msg) ix.data hCpi =
                commitIx c (toTxAccMetas msg ix) (msgSigners msg) sPost := by
              unfold executeChainIxWithCpi
              dsimp only
              rw [hRun]
            rw [← hExec]
            exact InTxStep.targetIx c (toTxAccMetas msg ix) (msgSigners msg) ix.data hCpi hPol hSign
        · simp only [hPid, Bool.false_eq_true, ↓reduceIte] at hOne
          have hNe : ixProgramId msg ix ≠ progId := fun heq => hPid (beq_iff_eq.mpr heq)
          exact InTxStep.externalIx (ixProgramId msg ix) hNe
            (hExtSound (ixProgramId msg ix) c (toTxAccMetas msg ix) (msgSigners msg) ix.data c1 hNe hSign hOne)
      exact InTxTrace.trans (InTxTrace.single hStep) hRest

/-- One-way multi-instruction transaction characterization (conditional on `hExtSound`):
    `execMultiIxTx` either rolls back atomically (`= c`) OR commits `reapZeroLamportAccounts cFinal`
    for some `InTxTrace c cFinal`. -/
theorem multiIxTx_refines_inTxTrace
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig isOffCurve allowedSigners)
    (hPol : CpiPolicyAgave progId hCpi)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ progId → (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      PlainExternalIxStep extPid isOffCurve isProgPda allowedSigners c1 c2) :
    execMultiIxTx progId entrypoint hCpi extExec msg c = c ∨
    ∃ cFinal, InTxTrace progId entrypoint isOffCurve isProgPda allowedSigners c cFinal ∧
      execMultiIxTx progId entrypoint hCpi extExec msg c = reapZeroLamportAccounts cFinal := by
  have hSign := sanitizedTx_signers_authorized_and_onCurve hSan hCrypto
  unfold execMultiIxTx
  cases hRun : execCompiledIxs progId entrypoint hCpi extExec msg c msg.instructions with
  | none => exact Or.inl rfl
  | some cFinal =>
    exact Or.inr ⟨cFinal, execCompiledIxs_refines_inTxTrace hPol hSign hExtSound msg.instructions c cFinal hRun, rfl⟩

/-- Transaction-level trace refinement for `execCompiledIxs`: holds when every intermediate
    instruction preserves `LiveChain` (no mid-transaction 0-lamport accounts that could be
    revived before end-of-transaction reaping). For transactions that DO drain an account to 0
    lamports mid-transaction (e.g. `[close, transfer]`), use `execCompiledIxs_refines_inTxTrace`! -/
theorem execCompiledIxs_refines_extendedChainTrace
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {msg : SolanaMessage} (hPol : CpiPolicyAgave progId hCpi)
    (hSign : ∀ k ∈ msgSigners msg, allowedSigners k ∧ ¬ isOffCurve k)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ progId → (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      PlainExternalIxStep extPid isOffCurve isProgPda allowedSigners c1 c2)
    (hLiveStep : ∀ ix ∈ msg.instructions, ∀ c1 c2, LiveChain c1 →
      execCompiledIx progId entrypoint hCpi extExec msg c1 ix = some c2 → LiveChain c2) :
    ∀ (ixs : List CompiledIx) (c cFinal : Chain),
      (∀ ix ∈ ixs, ix ∈ msg.instructions) →
      LiveChain c →
      execCompiledIxs progId entrypoint hCpi extExec msg c ixs = some cFinal →
      ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c cFinal ∧
        LiveChain cFinal := by
  intro ixs
  induction ixs with
  | nil =>
    intro c cFinal _ hLive hEq
    cases hEq
    exact ⟨ExtendedChainTrace.refl c, hLive⟩
  | cons ix rest ih =>
    intro c cFinal hSub hLive hEq
    unfold execCompiledIxs at hEq
    cases hOne : execCompiledIx progId entrypoint hCpi extExec msg c ix with
    | none =>
      rw [hOne] at hEq
      cases hEq
    | some c1 =>
      rw [hOne] at hEq
      have hIxIn : ix ∈ msg.instructions := hSub ix List.mem_cons_self
      have hLive1 : LiveChain c1 := hLiveStep ix hIxIn c c1 hLive hOne
      obtain ⟨hRest, hLiveFinal⟩ := ih c1 cFinal (fun x hx => hSub x (List.mem_cons_of_mem ix hx)) hLive1 hEq
      have hStep : ExtendedChainStep progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c c1 := by
        unfold execCompiledIx at hOne
        dsimp only at hOne
        by_cases hPid : (ixProgramId msg ix == progId) = true
        · simp only [hPid, ↓reduceIte] at hOne
          cases hRun : entrypoint ACC_MEM_LO
              (serializeTxWithCpi c (toTxAccMetas msg ix) (msgSigners msg) ix.data progId hCpi) with
          | err _ _ =>
            rw [hRun] at hOne
            cases hOne
          | ok u sPost =>
            cases u
            rw [hRun] at hOne
            cases hOne
            have hCommitEq : commitIx c (toTxAccMetas msg ix) (msgSigners msg) sPost =
                commitTx c (toTxAccMetas msg ix) (msgSigners msg) sPost :=
              commitIx_eq_commitTx_of_live c (toTxAccMetas msg ix) (msgSigners msg) sPost hLive hLive1
            have hExec : executeChainTxnWithCpi c progId entrypoint
                (toTxAccMetas msg ix) (msgSigners msg) ix.data hCpi =
                commitIx c (toTxAccMetas msg ix) (msgSigners msg) sPost := by
              unfold executeChainTxnWithCpi
              dsimp only
              rw [hRun, hCommitEq]
            rw [← hExec]
            exact ExtendedChainStep.targetTx c (toTxAccMetas msg ix) (msgSigners msg) ix.data hCpi hPol hSign
        · simp only [hPid, Bool.false_eq_true, ↓reduceIte] at hOne
          have hNe : ixProgramId msg ix ≠ progId := fun heq => hPid (beq_iff_eq.mpr heq)
          exact agaveExternalIxStep_implies_extendedChainStep hNe
            (hExtSound (ixProgramId msg ix) c (toTxAccMetas msg ix) (msgSigners msg) ix.data c1 hNe hSign hOne)
      exact ⟨ExtendedChainTrace.trans (ExtendedChainTrace.single hStep) hRest, hLiveFinal⟩

/-- Backwards-compatible `execCompiledIxs_refines_extendedChainTrace` accepting strict `CpiPolicy`. -/
theorem execCompiledIxs_refines_extendedChainTrace_of_cpiPolicy
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {msg : SolanaMessage} (hPol : CpiPolicy progId hCpi)
    (hSign : ∀ k ∈ msgSigners msg, allowedSigners k ∧ ¬ isOffCurve k)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ progId → (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      PlainExternalIxStep extPid isOffCurve isProgPda allowedSigners c1 c2)
    (hLiveStep : ∀ ix ∈ msg.instructions, ∀ c1 c2, LiveChain c1 →
      execCompiledIx progId entrypoint hCpi extExec msg c1 ix = some c2 → LiveChain c2) :
    ∀ (ixs : List CompiledIx) (c cFinal : Chain),
      (∀ ix ∈ ixs, ix ∈ msg.instructions) →
      LiveChain c →
      execCompiledIxs progId entrypoint hCpi extExec msg c ixs = some cFinal →
      ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c cFinal ∧
        LiveChain cFinal :=
  execCompiledIxs_refines_extendedChainTrace (cpiPolicy_implies_cpiPolicyAgave hPol) hSign hExtSound hLiveStep

/-- **Single-Instruction Target Refinement (`singleIxTx_target_refines_extendedChainTrace`)**:
    For a single-instruction target transaction (`msg.instructions = [cix]`, `ixProgramId = progId`),
    end-of-tx reaping `reapZeroLamportAccounts (commitIx ...)` equals `commitTx ...` EVEN WHEN the
    instruction drains accounts to 0 lamports (e.g. account close) — no `hLiveStep` needed! -/
theorem singleIxTx_target_refines_extendedChainTrace
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray} {cix : CompiledIx}
    (hSingle : msg.instructions = [cix])
    (hPid : ixProgramId msg cix = progId)
    (hLive : LiveChain c)
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig isOffCurve allowedSigners)
    (hPol : CpiPolicyAgave progId hCpi) :
    ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas
      c (execMultiIxTx progId entrypoint hCpi extExec msg c) := by
  have hSign := sanitizedTx_signers_authorized_and_onCurve hSan hCrypto
  unfold execMultiIxTx
  rw [hSingle]
  unfold execCompiledIxs execCompiledIx
  simp only [hPid, beq_self_eq_true, ↓reduceIte]
  cases hRun : entrypoint ACC_MEM_LO
      (serializeTxWithCpi c (toTxAccMetas msg cix) (msgSigners msg) cix.data progId hCpi) with
  | err _ _ => exact ExtendedChainTrace.refl c
  | ok u sPost =>
    cases u
    dsimp only [execCompiledIxs]
    rw [reapZeroLamportAccounts_commitIx_eq_commitTx c (toTxAccMetas msg cix) (msgSigners msg) sPost hLive]
    have hExec : executeChainTxnWithCpi c progId entrypoint
        (toTxAccMetas msg cix) (msgSigners msg) cix.data hCpi =
        commitTx c (toTxAccMetas msg cix) (msgSigners msg) sPost := by
      unfold executeChainTxnWithCpi
      dsimp only
      rw [hRun]
    rw [← hExec]
    exact ExtendedChainTrace.single
      (ExtendedChainStep.targetTx c (toTxAccMetas msg cix) (msgSigners msg) cix.data hCpi hPol hSign)

/-- **MASTER W1+W2+W3 REFINEMENT THEOREM (`multiIxTx_refines_extendedChainTrace`)**:
    For ANY `SanitizedTx` under `Ed25519CryptoAssumptions`, `CpiPolicyAgave`, and `LiveChain`
    preservation across intermediate instructions (no mid-tx 0-lamport accounts), BOTH rollback
    (`c' = c`) AND full success (`c₀ → c₁ → ... → cₘ`) of `execMultiIxTx` refine `ExtendedChainTrace`!
    For transactions with mid-tx 0-lamport accounts / same-tx revival, use `multiIxTx_refines_inTxTrace`. -/
theorem multiIxTx_refines_extendedChainTrace
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig isOffCurve allowedSigners)
    (hPol : CpiPolicyAgave progId hCpi)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ progId → (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      PlainExternalIxStep extPid isOffCurve isProgPda allowedSigners c1 c2)
    (hLive : LiveChain c)
    (hLiveStep : ∀ ix ∈ msg.instructions, ∀ c1 c2, LiveChain c1 →
      execCompiledIx progId entrypoint hCpi extExec msg c1 ix = some c2 → LiveChain c2) :
    ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas
      c (execMultiIxTx progId entrypoint hCpi extExec msg c) := by
  have hSign := sanitizedTx_signers_authorized_and_onCurve hSan hCrypto
  unfold execMultiIxTx
  cases hRun : execCompiledIxs progId entrypoint hCpi extExec msg c msg.instructions with
  | none => exact ExtendedChainTrace.refl c
  | some cFinal =>
    dsimp only
    obtain ⟨hTr, hLiveFinal⟩ :=
      execCompiledIxs_refines_extendedChainTrace hPol hSign hExtSound hLiveStep msg.instructions c cFinal
        (fun _ h => h) hLive hRun
    rw [reapZeroLamportAccounts_eq_self_of_live hLiveFinal]
    exact hTr

/-- Backwards-compatible `multiIxTx_refines_extendedChainTrace` accepting strict `CpiPolicy`. -/
theorem multiIxTx_refines_extendedChainTrace_of_cpiPolicy
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig isOffCurve allowedSigners)
    (hPol : CpiPolicy progId hCpi)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ progId → (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      PlainExternalIxStep extPid isOffCurve isProgPda allowedSigners c1 c2)
    (hLive : LiveChain c)
    (hLiveStep : ∀ ix ∈ msg.instructions, ∀ c1 c2, LiveChain c1 →
      execCompiledIx progId entrypoint hCpi extExec msg c1 ix = some c2 → LiveChain c2) :
    ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas
      c (execMultiIxTx progId entrypoint hCpi extExec msg c) :=
  multiIxTx_refines_extendedChainTrace hSan hCrypto (cpiPolicy_implies_cpiPolicyAgave hPol) hExtSound hLive hLiveStep

/-- **Zero-External-Hypothesis Corollary (`multiIxTx_targetOnly_refines_extendedChainTrace`)**:
    Multi-instruction transactions targeting only `progId` (and preserving `LiveChain` mid-tx)
    refine `ExtendedChainTrace` directly. -/
theorem multiIxTx_targetOnly_refines_extendedChainTrace
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {hCpi : VerifyCpiHandler} {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig isOffCurve allowedSigners)
    (hPol : CpiPolicyAgave progId hCpi)
    (hLive : LiveChain c)
    (hLiveStep : ∀ ix ∈ msg.instructions, ∀ c1 c2, LiveChain c1 →
      execCompiledIx progId entrypoint hCpi (fun _ _ _ _ _ => none) msg c1 ix = some c2 → LiveChain c2) :
    ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas
      c (execMultiIxTx progId entrypoint hCpi (fun _ _ _ _ _ => none) msg c) :=
  multiIxTx_refines_extendedChainTrace hSan hCrypto hPol (fun _ _ _ _ _ _ _ _ h => by cases h) hLive hLiveStep

/-- Backwards-compatible `multiIxTx_targetOnly_refines_extendedChainTrace` accepting strict `CpiPolicy`. -/
theorem multiIxTx_targetOnly_refines_extendedChainTrace_of_cpiPolicy
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {hCpi : VerifyCpiHandler} {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig isOffCurve allowedSigners)
    (hPol : CpiPolicy progId hCpi)
    (hLive : LiveChain c)
    (hLiveStep : ∀ ix ∈ msg.instructions, ∀ c1 c2, LiveChain c1 →
      execCompiledIx progId entrypoint hCpi (fun _ _ _ _ _ => none) msg c1 ix = some c2 → LiveChain c2) :
    ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas
      c (execMultiIxTx progId entrypoint hCpi (fun _ _ _ _ _ => none) msg c) :=
  multiIxTx_targetOnly_refines_extendedChainTrace hSan hCrypto (cpiPolicy_implies_cpiPolicyAgave hPol) hLive hLiveStep

/-- Any `ExtendedChainTrace` invariant transfers immediately to atomic `execMultiIxTx`
    when intermediate instructions preserve `LiveChain`. -/
theorem multiIxTx_preserves_of_trace_inv
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {Inv : Chain → Prop}
    (hInvTrace : ∀ c0 cN,
      ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c0 cN →
      Inv c0 → Inv cN)
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig isOffCurve allowedSigners)
    (hPol : CpiPolicyAgave progId hCpi)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ progId → (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      PlainExternalIxStep extPid isOffCurve isProgPda allowedSigners c1 c2)
    (hLive : LiveChain c)
    (hLiveStep : ∀ ix ∈ msg.instructions, ∀ c1 c2, LiveChain c1 →
      execCompiledIx progId entrypoint hCpi extExec msg c1 ix = some c2 → LiveChain c2)
    (hInit : Inv c) :
    Inv (execMultiIxTx progId entrypoint hCpi extExec msg c) :=
  hInvTrace c _ (multiIxTx_refines_extendedChainTrace hSan hCrypto hPol hExtSound hLive hLiveStep) hInit

/-- Backwards-compatible `multiIxTx_preserves_of_trace_inv` accepting strict `CpiPolicy`. -/
theorem multiIxTx_preserves_of_trace_inv_of_cpiPolicy
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {Inv : Chain → Prop}
    (hInvTrace : ∀ c0 cN,
      ExtendedChainTrace progId entrypoint isOffCurve isProgPda allowedSigners allowedInboundPdas c0 cN →
      Inv c0 → Inv cN)
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig isOffCurve allowedSigners)
    (hPol : CpiPolicy progId hCpi)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ progId → (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      PlainExternalIxStep extPid isOffCurve isProgPda allowedSigners c1 c2)
    (hLive : LiveChain c)
    (hLiveStep : ∀ ix ∈ msg.instructions, ∀ c1 c2, LiveChain c1 →
      execCompiledIx progId entrypoint hCpi extExec msg c1 ix = some c2 → LiveChain c2)
    (hInit : Inv c) :
    Inv (execMultiIxTx progId entrypoint hCpi extExec msg c) :=
  multiIxTx_preserves_of_trace_inv hInvTrace hSan hCrypto (cpiPolicy_implies_cpiPolicyAgave hPol) hExtSound
    hLive hLiveStep hInit

/-! ### 5. Concrete 0-Hypothesis Non-Vacuity Witnesses (W1 & W3) -/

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

open Classical in
private noncomputable def creditLamportsExtExec (target : Pubkey) (delta : UInt64) :
    Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain :=
  fun pid c _ _ _ =>
    if pid == Pubkey.zero ∧ TokensPlain c then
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

private theorem creditLamportsExtExec_sound (target : Pubkey) (delta : UInt64)
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {extPid : Pubkey} {c1 c2 : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ixData : ByteArray}
    (hRun : creditLamportsExtExec target delta extPid c1 metas signers ixData = some c2) :
    PlainExternalIxStep extPid isOffCurve isProgPda allowedSigners c1 c2 := by
  unfold creditLamportsExtExec at hRun
  by_cases hZero : (extPid == Pubkey.zero) = true ∧ TokensPlain c1
  · have hPidZero : extPid = Pubkey.zero := beq_iff_eq.mp hZero.1
    have plain := hZero.2
    subst hPidZero; rw [ite_eq_left ⟨beq_self_eq_true _, plain⟩] at hRun
    cases hGet : c1.accts target with
    | none => rw [hGet] at hRun; cases hRun
    | some a0 =>
      rw [hGet] at hRun
      by_cases hOv : a0.lamports.toNat + delta.toNat < 2 ^ 64
      · simp only [hOv, ↓reduceIte, Option.some.injEq] at hRun; subst hRun
        refine ⟨⟨Nat.le_refl _, ?_, ?_, ?_, fun hEq => absurd hEq (by decide : Pubkey.zero ≠ splTokenProgId)⟩, plain⟩
        · intro k a hGetK _
          by_cases hk : (k == target) = true
          · have hkEq : k = target := beq_iff_eq.mp hk
            subst k; rw [hGet] at hGetK; cases hGetK
            have hKeyEq : a0.key = target := c1.keysConsistent target a0 hGet
            refine ⟨a0.lamports + delta, by rw [u64_add_toNat_noWrap hOv]; omega, ?_⟩
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
            cases a0; dsimp only at hKeyEq; subst hKeyEq; rfl
          · exact ⟨a.lamports, Nat.le_refl _, by simp [hk, hGetK]⟩
        · intro targetProg k a' _ hWas hPost hOwn'
          by_cases hk : (k == target) = true
          · have hkEq : k = target := beq_iff_eq.mp hk
            subst k; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hPost; subst hPost
            rcases hWas with hNone | ⟨_, hGetOld, hOwnNe⟩
            · rw [hGet] at hNone; cases hNone
            · rw [hGet] at hGetOld; cases hGetOld; exact absurd hOwn' hOwnNe
          · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hPost
            rcases hWas with hNone | ⟨_, hGetOld, hOwnNe⟩
            · rw [hNone] at hPost; cases hPost
            · rw [hGetOld] at hPost; cases hPost; exact absurd hOwn' hOwnNe
        · intro k own other
          refine absurd (Eq.trans ?_ own) other
          unfold Chain.acctOrEmpty
          by_cases hk : (k == target) = true
          · have hkEq : k = target := beq_iff_eq.mp hk
            subst k
            simp only [beq_self_eq_true, ↓reduceIte, hGet]
          · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      · simp only [hOv, ↓reduceIte] at hRun; cases hRun
  · rw [ite_eq_right hZero] at hRun; cases hRun

/-- **0-Hypothesis W3 Witness 1 (`agaveExternalIxStep_solTransfer_witness`)**:
    System Program (`Pubkey.zero`) SOL transfer (`1,000,000 → 999,750` 0-byte sender above
    890,880 rent-exempt minimum, `1,000,000 → 1,000,250` 2-byte `progId`-owned account above
    904,800 rent-exempt minimum, slot `0 → 1`) satisfies `AgaveExternalIxStep`,
    `ExtendedChainStep.externalTx`, and Agave post-tx `RentStateTransitionValid`. -/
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
    PlainExternalIxStep Pubkey.zero demoOffCurve demoOffCurve (fun k => k = demoSenderKey) c0 c1 ∧
    ExtendedChainStep demoProgId (fun _ => return ()) demoOffCurve demoOffCurve
      (fun k => k = demoSenderKey) (fun _ => False) c0 c1 := by
  intro senderPre progPre senderPost progPost c0 c1
  have hStep : PlainExternalIxStep Pubkey.zero demoOffCurve demoOffCurve (fun k => k = demoSenderKey) c0 c1 := by
    refine ⟨⟨by decide, ?_, ?_, ?_, fun hEq => absurd hEq (by decide)⟩, ?_⟩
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
    · intro k own other
      have hNe : demoProgAcctKey ≠ demoSenderKey := by decide
      by_cases h1 : k = demoSenderKey
      · subst h1
        exact absurd (by simp [Chain.acctOrEmpty, c1, mkTwoAcctChain, senderPost, senderPre, systemProgId]) other
      · by_cases h2 : k = demoProgAcctKey
        · subst h2
          simp only [Chain.acctOrEmpty, c0, mkTwoAcctChain, senderPre, progPre, beq_iff_eq, ite_eq_right hNe, ↓reduceIte] at own
          exact absurd own (by decide)
        · refine absurd ?_ other
          simp [Chain.acctOrEmpty, c1, mkTwoAcctChain, senderPost, progPost, senderPre, progPre, h1, h2,
            systemProgId]
    · intro k a hGet token
      refine absurd token.1 ?_
      dsimp only [c0, mkTwoAcctChain, senderPre, progPre] at hGet
      split at hGet
      · cases hGet; exact (by decide : Pubkey.zero ≠ splTokenProgId)
      · split at hGet
        · cases hGet; exact (by decide : demoProgId ≠ splTokenProgId)
        · cases hGet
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
  exact ⟨hSenderRent, hProgRent, hStep, agaveExternalIxStep_implies_extendedChainStep (by decide) hStep⟩

/-- **0-Hypothesis W3 Witness 2 (`agaveExternalIxStep_splDonation_witness`)**:
    SPL Token v1 permissionless donation (`100 → 150`, `signers = []`) to an off-curve `progId`
    PDA-owned SPL vault satisfies `AgaveExternalIxStep splTokenProgId` and derives `ExtendedChainStep`. -/
theorem agaveExternalIxStep_splDonation_witness :
    let vaultPre : ChainAcct := { key := demoVaultKey, owner := splTokenProgId, lamports := 2039280, data := mkDemoSplVaultData 100 }
    let vaultPost : ChainAcct := { key := demoVaultKey, owner := splTokenProgId, lamports := 2039280, data := mkDemoSplVaultData 150 }
    let c0 := mkOneAcctChain vaultPre 10
    let c1 := mkOneAcctChain vaultPost 11
    PlainExternalIxStep splTokenProgId demoOffCurve demoOffCurve (fun _ => False) c0 c1 ∧
    ExtendedChainStep demoProgId (fun _ => return ()) demoOffCurve demoOffCurve (fun _ => False) (fun _ => False) c0 c1 := by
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
  have only : ∀ q, (c0.acctOrEmpty q).data = mkDemoSplVaultData 100 ∨ (c0.acctOrEmpty q).data = ByteArray.empty := by
    intro q
    by_cases h : q = demoVaultKey
    · exact .inl (by simp [Chain.acctOrEmpty, c0, mkOneAcctChain, vaultPre, h])
    · exact .inr (by simp [Chain.acctOrEmpty, c0, mkOneAcctChain, vaultPre, h])
  have single : ∀ q, ¬ MultisigShaped (c0.acctOrEmpty q) := fun q shaped => by
    have size := shaped.2
    rcases only q with data | data <;> rw [data] at size <;> simp [mkDemoSplVaultData, ByteArray.size] at size
  have noFreeze : ∀ q, byteArrayReadU32 (c0.acctOrEmpty q).data 46 = 0 := fun q => by
    rcases only q with data | data <;> rw [data]
    · unfold byteArrayReadU32
      rw [byteArrayRead_mkDemoSplVaultData 100 46 (by decide), byteArrayRead_mkDemoSplVaultData 100 (46 + 1) (by decide),
        byteArrayRead_mkDemoSplVaultData 100 (46 + 2) (by decide),
        byteArrayRead_mkDemoSplVaultData 100 (46 + 3) (by decide)]
      rfl
    · rfl
  have plain : TokensPlain c0 := by
    intro k a hGet _
    dsimp only [c0, mkOneAcctChain, vaultPre] at hGet
    split at hGet
    · cases hGet
      refine ⟨?_, fun q _ => single q, noFreeze _, fun native => absurd ?_ native⟩
      · have owner : byteArrayReadPubkey (mkDemoSplVaultData 100) 32 = ⟨99, 0, 0, 0⟩ := by
          unfold byteArrayReadPubkey byteArrayReadU64 byteArrayReadU32
          simp (disch := decide) only [byteArrayRead_mkDemoSplVaultData]
          rfl
        change byteArrayReadPubkey (mkDemoSplVaultData 100) 32 ≠ systemProgId ∧
          byteArrayReadPubkey (mkDemoSplVaultData 100) 32 ≠ incineratorId
        rw [owner]
        decide
      · change byteArrayReadU32 (mkDemoSplVaultData 100) 109 = 0
        unfold byteArrayReadU32
        simp (disch := decide) only [byteArrayRead_mkDemoSplVaultData]
        rfl
    · cases hGet
  have hStep : PlainExternalIxStep splTokenProgId demoOffCurve demoOffCurve (fun _ => False) c0 c1 := by
    refine ⟨⟨by decide, ?_, ?_, ?_, fun _ => ?_⟩, plain⟩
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
    · intro k own other
      by_cases h : k = demoVaultKey
      · subst h
        simp [Chain.acctOrEmpty, c0, mkOneAcctChain, vaultPre] at own
        exact absurd own (by decide)
      · exact absurd (by simp [Chain.acctOrEmpty, c1, mkOneAcctChain, vaultPost, h, systemProgId]) other
    · refine ⟨[], (fun _ h => by cases h), fun k a hGet => ?_⟩
      dsimp only [c0, mkOneAcctChain, vaultPre] at hGet; simp only [beq_iff_eq] at hGet
      by_cases h1 : k = demoVaultKey
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hGet; subst hGet
        refine ⟨fun _ => .inl ⟨vaultPost, by simp [c1, mkOneAcctChain, vaultPost, h1], ?_⟩,
          fun mint => absurd mint.2.1 (by simp [mkDemoSplVaultData, ByteArray.size])⟩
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
      · simp only [h1, ↓reduceIte] at hGet; cases hGet
  exact ⟨hStep, agaveExternalIxStep_implies_extendedChainStep (by decide) hStep⟩

/-- **0-Hypothesis W1 Witness (`sanitizedTx_multiIx_witness`)**:
    Concrete 2-instruction `SanitizedTx` (ix 0: external +250 lamports; ix 1: target program)
    proving both full-success commit (`1000 → 1250`) AND atomic rollback (`cRollback = c0`),
    each refining `ExtendedChainTrace`. -/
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
    ExtendedChainTrace demoProgId (fun _ => return ()) demoOffCurve demoOffCurve
      (fun k => k = demoSenderKey) (fun _ => False) c0 cCommit ∧
    (∃ a, cCommit.accts demoSenderKey = some a ∧ a.lamports = 1250) ∧
    ExtendedChainTrace demoProgId (fun _ => SolanaM.fail 1) demoOffCurve demoOffCurve
      (fun k => k = demoSenderKey) (fun _ => False) c0 cRollback ∧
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
  have hCrypto : Ed25519CryptoAssumptions verifySig demoOffCurve (fun k => k = demoSenderKey) :=
    ⟨fun pk _ _ hOff hVer => by rw [hVer.1] at hOff; exact (by decide : demoSenderKey ≠ ⟨99, 0, 0, 0⟩) hOff,
     fun _ _ _ hNotAlw hVer => hNotAlw hVer.1⟩
  have hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ demoProgId → (∀ k ∈ signers, k = demoSenderKey ∧ ¬ demoOffCurve k) →
      extExec extPid c1 metas signers ixData = some c2 →
      PlainExternalIxStep extPid demoOffCurve demoOffCurve (fun k => k = demoSenderKey) c1 c2 :=
    fun _ _ _ _ _ _ _ _ hRun => creditLamportsExtExec_sound demoSenderKey 250 hRun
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
    have plain0 : TokensPlain c0 := by
      intro k a hGet token
      refine absurd token.1 ?_
      dsimp only [c0, mkOneAcctChain, acctPre] at hGet
      split at hGet
      · cases hGet; exact (by decide : demoProgId ≠ splTokenProgId)
      · cases hGet
    unfold execCompiledIx extExec creditLamportsExtExec; dsimp only
    have hPid0 : ixProgramId msg ix0 = Pubkey.zero := rfl
    have hNe : (Pubkey.zero == demoProgId) = false := by decide
    have hGet0 : c0.accts demoSenderKey = some acctPre := by simp [c0, mkOneAcctChain, acctPre]
    have hOv0 : acctPre.lamports.toNat + (250 : UInt64).toNat < 2 ^ 64 := by decide
    rw [hPid0, hNe, ite_eq_left (show (Pubkey.zero == Pubkey.zero) = true ∧ TokensPlain c0 from ⟨rfl, plain0⟩)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hGet0]; simp only [hOv0, ↓reduceIte]
  have hLive0 : LiveChain c0 := by
    intro k a hGet
    dsimp only [c0, mkOneAcctChain, acctPre] at hGet
    split at hGet
    · cases hGet
      decide
    · cases hGet
  have hLiveStepIx0 : ∀ c1 c2, LiveChain c1 →
      extExec Pubkey.zero c1 (toTxAccMetas msg ix0) (msgSigners msg) ix0.data = some c2 →
      LiveChain c2 := by
    intro c1 c2 hL1 hRun
    unfold extExec creditLamportsExtExec at hRun
    by_cases plain : (Pubkey.zero == Pubkey.zero) = true ∧ TokensPlain c1
    case neg => rw [ite_eq_right plain] at hRun; cases hRun
    rw [ite_eq_left plain] at hRun
    cases hG : c1.accts demoSenderKey with
    | none =>
      rw [hG] at hRun
      cases hRun
    | some a0 =>
      rw [hG] at hRun
      by_cases hOv : a0.lamports.toNat + (250 : UInt64).toNat < 2 ^ 64
      · simp only [hOv, ↓reduceIte, Option.some.injEq] at hRun
        subst hRun
        intro k a hGet
        dsimp only at hGet
        by_cases hk : (k == demoSenderKey) = true
        · simp only [hk, ↓reduceIte, Option.some.injEq] at hGet
          subst hGet
          intro hZ
          have hNat := congrArg UInt64.toNat hZ
          rw [u64_add_toNat_noWrap hOv] at hNat
          have hPos : (250 : UInt64).toNat = 250 := rfl
          have hZ0 : (0 : UInt64).toNat = 0 := rfl
          omega
        · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hGet
          exact hL1 k a hGet
      · simp only [hOv, ↓reduceIte] at hRun
        cases hRun
  have hLiveStepCommit : ∀ ix ∈ msg.instructions, ∀ c1 c2, LiveChain c1 →
      execCompiledIx demoProgId (fun _ => return ()) defaultCpiHandler extExec msg c1 ix = some c2 →
      LiveChain c2 := by
    intro ix hIn c1 c2 hL1 hRun
    simp only [msg, List.mem_cons, List.not_mem_nil, or_false] at hIn
    rcases hIn with rfl | rfl
    · unfold execCompiledIx at hRun
      dsimp only at hRun
      have hPid0 : ixProgramId msg ix0 = Pubkey.zero := rfl
      have hNe : (Pubkey.zero == demoProgId) = false := by decide
      rw [hPid0, hNe] at hRun
      simp only [Bool.false_eq_true, ↓reduceIte] at hRun
      exact hLiveStepIx0 c1 c2 hL1 hRun
    · unfold execCompiledIx at hRun
      dsimp only at hRun
      have hPid1 : ixProgramId msg ix1 = demoProgId := rfl
      rw [hPid1] at hRun
      simp only [beq_self_eq_true, ↓reduceIte] at hRun
      change some (commitIx c1 [] (msgSigners msg) _) = some c2 at hRun
      cases hRun
      intro k a hGet
      rw [commitIx_readOnly_eq c1 [] (msgSigners msg) _ rfl] at hGet
      exact hL1 k a hGet
  have hLiveStepRollback : ∀ ix ∈ msg.instructions, ∀ c1 c2, LiveChain c1 →
      execCompiledIx demoProgId (fun _ => SolanaM.fail 1) defaultCpiHandler extExec msg c1 ix = some c2 →
      LiveChain c2 := by
    intro ix hIn c1 c2 hL1 hRun
    simp only [msg, List.mem_cons, List.not_mem_nil, or_false] at hIn
    rcases hIn with rfl | rfl
    · unfold execCompiledIx at hRun
      dsimp only at hRun
      have hPid0 : ixProgramId msg ix0 = Pubkey.zero := rfl
      have hNe : (Pubkey.zero == demoProgId) = false := by decide
      rw [hPid0, hNe] at hRun
      simp only [Bool.false_eq_true, ↓reduceIte] at hRun
      exact hLiveStepIx0 c1 c2 hL1 hRun
    · unfold execCompiledIx at hRun
      dsimp only at hRun
      have hPid1 : ixProgramId msg ix1 = demoProgId := rfl
      rw [hPid1] at hRun
      simp only [beq_self_eq_true, ↓reduceIte, SolanaM.fail] at hRun
      cases hRun
  refine ⟨hSan,
    multiIxTx_refines_extendedChainTrace hSan hCrypto (defaultCpiHandler_satisfies_cpiPolicyAgave demoProgId)
      hExtSound hLive0 hLiveStepCommit,
    ?_,
    multiIxTx_refines_extendedChainTrace_of_cpiPolicy hSan hCrypto (defaultCpiHandler_satisfies_cpiPolicy demoProgId)
      hExtSound hLive0 hLiveStepRollback,
    ?_⟩
  · dsimp only [cCommit]
    unfold execMultiIxTx
    change ∃ a, (match execCompiledIxs demoProgId (fun _ => return ()) defaultCpiHandler extExec msg c0 [ix0, ix1] with
      | some cFinal => reapZeroLamportAccounts cFinal | none => c0).accts demoSenderKey = some a ∧ a.lamports = 1250
    unfold execCompiledIxs
    rw [hStep0]
    unfold execCompiledIxs execCompiledIx
    dsimp only
    have hPid1 : ixProgramId msg ix1 = demoProgId := rfl
    rw [hPid1]
    simp only [beq_self_eq_true, ↓reduceIte]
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
    simp only [beq_self_eq_true, ↓reduceIte, SolanaM.fail]

end LeanSVM.Verify
