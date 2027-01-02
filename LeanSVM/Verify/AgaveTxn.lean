import LeanSVM.Verify.EndAccepted

/-!
# One transaction with the checks of the runtime (lean-svm#125, #180, #209)

`executeAgaveTxn` runs one instruction as a transaction and asks at its end what Solana asks: `agavePostCheck` for
writes to accounts of others, read-only accounts and lamports, `EndAccepted` for owners and lengths.
-/

namespace LeanSVM.Verify

/-- All non-duplicate `(slotPtr, isWritable)` pairs for a serialized transaction. -/
def agaveSlotSpecs (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) :
    List (UInt64 × Bool) :=
  cpiBaselineSlotsOf (txAccSpecs c metas signers)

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
  cpiGrowthFinal (cpiOrigLen sPre.callerSlots) sPost.mem slots &&
  (sumSlotLamports sPost.mem slots == sumSlotLamports sPre.mem slots)

/-- Runs one instruction from `sPre`, and returns the state it leaves if it succeeds and Solana accepts its changes at
    the end: `agavePostCheck` and `EndAccepted`. `sPre` is `serializeAgaveTx`, with any handler for the calls. -/
def runAgaveIx (c : Chain) (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (metas : List TxAccMeta) (signers : List Pubkey) (sPre : SvmState) : Option SvmState :=
  match entrypoint ACC_MEM_LO sPre with
  | .ok () sPost =>
    if agavePostCheck sPre sPost progId (agaveSlotSpecs c metas signers) &&
        decide (EndAccepted c metas signers progId sPost) then some sPost else none
  | .err _ _ => none

/-- Execute one Solana transaction with Agave top-level enforcement, returning `(postChain, ok)`.
    Any read-only write, illegal direct foreign-account write/debit, lamport imbalance, or change of an owner or a
    length that Solana does not allow (`EndAccepted`) rolls back atomically to `(c, false)`. -/
def executeAgaveTxnWithStatus (c : Chain) (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Chain × Bool :=
  match runAgaveIx c progId entrypoint metas signers (serializeAgaveTx c metas signers ix progId) with
  | some sPost => (commitTx c metas signers sPost, true)
  | none => (c, false)

/-- Execute one Solana transaction with Agave top-level enforcement, returning the post `Chain`. -/
def executeAgaveTxn (c : Chain) (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Chain :=
  (executeAgaveTxnWithStatus c progId entrypoint metas signers ix).1

/-- Any execution failing `agavePostCheck` is rejected and rolls back to `(c, false)`. -/
theorem executeAgaveTxnWithStatus_reject_of_check_false
    {c : Chain} {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hRun : entrypoint ACC_MEM_LO (serializeAgaveTx c metas signers ix progId) = .ok () sPost)
    (hFail : agavePostCheck (serializeAgaveTx c metas signers ix progId) sPost progId
      (agaveSlotSpecs c metas signers) = false) :
    executeAgaveTxnWithStatus c progId entrypoint metas signers ix = (c, false) := by
  simp only [executeAgaveTxnWithStatus, runAgaveIx, hRun, hFail, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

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

/-- Atomic invariant preservation for `executeAgaveTxn` (with `agavePostCheck = true` and `EndAccepted` available). -/
theorem executeAgaveTxn_preserves {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {Inv : Chain → Prop} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hInv : Inv c)
    (hOk : ∀ sPost,
      entrypoint ACC_MEM_LO (serializeAgaveTx c metas signers ix progId) = .ok () sPost →
      agavePostCheck (serializeAgaveTx c metas signers ix progId) sPost progId
        (agaveSlotSpecs c metas signers) = true →
      EndAccepted c metas signers progId sPost →
      Inv (commitTx c metas signers sPost)) :
    Inv (executeAgaveTxn c progId entrypoint metas signers ix) := by
  unfold executeAgaveTxn executeAgaveTxnWithStatus runAgaveIx
  cases h : entrypoint ACC_MEM_LO (serializeAgaveTx c metas signers ix progId) with
  | err _ _ => exact hInv
  | ok u sPost =>
    cases u
    dsimp only
    cases hc : agavePostCheck (serializeAgaveTx c metas signers ix progId) sPost progId
        (agaveSlotSpecs c metas signers) with
    | false => exact hInv
    | true =>
      by_cases accepted : EndAccepted c metas signers progId sPost
      · simpa [accepted] using hOk sPost h hc accepted
      · simpa [accepted] using hInv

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
  have hSlot := h.1.1 (slotPtr, false) hMem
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
  have hSlot := h.1.1 (slotPtr, true) hMem
  dsimp only at hSlot
  have hOwnF : (memReadBytes (sPost.cpiBaselineMem.getD sPre.mem) (slotPtr + 40) 32 ==
      pubkeyToBytes progId) = false := beq_false_of_ne hForeign
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hOwnF, Bool.not_false,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSlot
  exact ⟨hSlot.1.1, hSlot.1.2, hSlot.2.1, hSlot.2.2⟩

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

private theorem validAccSlot_hdr {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s input specs ixLen)
    {k : Nat} (hk : k < specs.length) (hnd : (specs[k]'hk).isDup = false) :
    let p := accPtr input specs k
    let sp := specs[k]'hk
    memReadBytes s.mem (p + 40) 32 = pubkeyToBytes sp.owner ∧
    memReadU64 s.mem (p + 72) = sp.lamports ∧
    memReadU64 s.mem (p + 80) = sp.dataLen := by
  have hs := hv.slotsValid k hk
  unfold ValidAccSlot at hs
  rw [hnd] at hs
  simp only [Bool.false_eq_true, ↓reduceIte] at hs
  refine ⟨?_, ?_, ?_⟩
  · rw [memReadBytes_32_eq_pubkeyToBytes_mem]
    exact congrArg pubkeyToBytes hs.2.2.2.2.2.1
  · rw [memReadU64_eq_readU64]
    exact hs.2.2.2.2.2.2.1
  · rw [memReadU64_eq_readU64]
    exact hs.2.2.2.2.2.2.2.1

private theorem mem_writeU64_lo (s : SvmState) (a v : UInt64) :
    (s.writeU64 a v).mem a = v.toUInt32.toUInt16.toUInt8 := by
  have hne (k : UInt64) (hk : k.toNat ≠ 0) : (a == a + k) = false :=
    beq_false_of_ne fun h => hk (by
      have h1 : (a + k).toNat = a.toNat := congrArg UInt64.toNat h.symm
      rw [UInt64.toNat_add] at h1
      have ha := a.toBitVec.isLt
      have hk2 := k.toBitVec.isLt
      change a.toNat < 2 ^ 64 at ha
      change k.toNat < 2 ^ 64 at hk2
      omega)
  have hAdd (x y : UInt64) : a + x + y = a + (x + y) := UInt64.add_assoc a x y
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [hAdd, hne (4 + 2 + 1) (by decide), hne (4 + 2) (by decide), hne (4 + 1) (by decide),
    hne 4 (by decide), hne (2 + 1) (by decide), hne 2 (by decide), hne 1 (by decide),
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

private theorem theftTwoAccSetup {ms : List TxAccMeta} {sp0 sp1 : SerializedAccSpec} {p1 : UInt64}
    (hSpecs : txAccSpecs theftChain ms [] = [sp0, sp1]) (hnd0 : sp0.isDup = false) (hnd1 : sp1.isDup = false)
    (hP1Eq : accPtr ACC_MEM_LO [sp0, sp1] 1 = p1)
    (hData : ∀ m ∈ ms, (theftChain.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hTot : ACC_MEM_LO.toNat + 8 + totalAccsBytes [sp0, sp1] + 8 + 0 + 32 < 2 ^ 64)
    (hLen : ms.length ≤ 255) :
    let sPre := serializeAgaveTx theftChain ms [] ByteArray.empty theftProgId
    let specs := txAccSpecs theftChain ms []
    let p0 := ACC_MEM_LO + 8
    Input.parse2 ACC_MEM_LO sPre = .ok (p0, p1,
      { ptr := afterAccsPtr ACC_MEM_LO specs + 8, len := UInt64.ofNat ByteArray.empty.size },
      afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ByteArray.empty.size) sPre ∧
    (memReadBytes sPre.mem (p0 + 40) 32 = pubkeyToBytes sp0.owner ∧
     memReadU64 sPre.mem (p0 + 72) = sp0.lamports ∧
     memReadU64 sPre.mem (p0 + 80) = sp0.dataLen) ∧
    (memReadBytes sPre.mem (p1 + 40) 32 = pubkeyToBytes sp1.owner ∧
     memReadU64 sPre.mem (p1 + 72) = sp1.lamports ∧
     memReadU64 sPre.mem (p1 + 80) = sp1.dataLen) := by
  have hv := serializeAgaveTx_valid_input theftChain ms [] ByteArray.empty theftProgId hLen hData
    (by simpa [hSpecs] using hTot)
  have hP0 : accPtr ACC_MEM_LO (txAccSpecs theftChain ms []) 0 = ACC_MEM_LO + 8 := by
    rw [hSpecs]
    rfl
  have hP1 : accPtr ACC_MEM_LO (txAccSpecs theftChain ms []) 1 = p1 := by
    rw [hSpecs]
    exact hP1Eq
  have h0 := validAccSlot_hdr hv (k := 0) (by rw [hSpecs]
                                              exact Nat.zero_lt_succ 1)
    (by simp only [hSpecs, List.getElem_cons_zero]
        exact hnd0)
  have h1 := validAccSlot_hdr hv (k := 1) (by rw [hSpecs]
                                              exact Nat.lt_succ_self 1)
    (by simp only [hSpecs, List.getElem_cons_succ, List.getElem_cons_zero]
        exact hnd1)
  have hp := hv.parse2_valid (by rw [hSpecs]
                                 exact Nat.le_refl 2)
  refine ⟨by simpa only [hP0, hP1] using hp, ?_, ?_⟩
  · rw [hP0] at h0
    simpa only [hSpecs, List.getElem_cons_zero] using h0
  · rw [hP1] at h1
    simpa only [hSpecs, List.getElem_cons_succ, List.getElem_cons_zero] using h1

private theorem agavePostCheck_false_of_lam2 {sPre sPost : SvmState} {pid : Pubkey} {p0 p1 : UInt64}
    {w0 w1 : Bool} {a0 a1 b0 b1 : UInt64}
    (h0 : memReadU64 sPost.mem (p0 + 72) = a0) (h1 : memReadU64 sPost.mem (p1 + 72) = a1)
    (h2 : memReadU64 sPre.mem (p0 + 72) = b0) (h3 : memReadU64 sPre.mem (p1 + 72) = b1)
    (hne : a0.toNat + a1.toNat ≠ b0.toNat + b1.toNat) :
    agavePostCheck sPre sPost pid [(p0, w0), (p1, w1)] = false := by
  unfold agavePostCheck sumSlotLamports
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, h0, h1, h2, h3, beq_false_of_ne hne,
    Bool.and_false]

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
  have hV : theftChain.acctOrEmpty victimTokKey = victimTokAcct := by simp [Chain.acctOrEmpty, theftChain]
  have hR : theftChain.acctOrEmpty roGuardKey = roGuardAcct := by
    simp [Chain.acctOrEmpty, theftChain, show roGuardKey ≠ victimTokKey by decide]
  have hO : theftChain.acctOrEmpty progOwnedKey = progOwnedAcct := by
    simp [Chain.acctOrEmpty, theftChain, show progOwnedKey ≠ victimTokKey by decide,
      show progOwnedKey ≠ roGuardKey by decide]
  let spV : SerializedAccSpec :=
    { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 1, isExecutable := 0,
      key := victimTokKey, owner := splTokenProgId, lamports := 2039280, dataLen := 165 }
  let spR : SerializedAccSpec :=
    { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 0, isExecutable := 0,
      key := roGuardKey, owner := theftProgId, lamports := 1000000, dataLen := 8 }
  let spO : SerializedAccSpec :=
    { isDup := false, dupIdx := ABI.nonDupMarker, isSigner := 0, isWritable := 1, isExecutable := 0,
      key := progOwnedKey, owner := theftProgId, lamports := 1000000, dataLen := 8 }
  have hSpecsT : txAccSpecs theftChain theftMetas [] = [spV, spR] := by
    simp only [txAccSpecs, txAccSpecsAux, theftMetas, metaIsWritable, findKeyIdx, List.reverse_nil,
      List.reverse_cons, List.nil_append, List.any_cons, List.any_nil, List.contains_nil,
      Bool.or_false, Bool.and_true, Bool.and_false, beq_self_eq_true, ↓reduceIte,
      show (roGuardKey == victimTokKey) = false by decide,
      show (victimTokKey == roGuardKey) = false by decide,
      hV, hR, victimTokAcct, roGuardAcct, ByteArray.size, Array.size_replicate, spV, spR]
    rfl
  have hSpecsL : txAccSpecs theftChain lamMintMetas [] = [spO, spR] := by
    simp only [txAccSpecs, txAccSpecsAux, lamMintMetas, metaIsWritable, findKeyIdx, List.reverse_nil,
      List.reverse_cons, List.nil_append, List.any_cons, List.any_nil, List.contains_nil,
      Bool.or_false, Bool.and_true, Bool.and_false, beq_self_eq_true, ↓reduceIte,
      show (roGuardKey == progOwnedKey) = false by decide,
      show (progOwnedKey == roGuardKey) = false by decide,
      hO, hR, progOwnedAcct, roGuardAcct, ByteArray.size, Array.size_replicate, spO, spR]
    rfl
  have hDataT : ∀ m ∈ theftMetas, (theftChain.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    intro m hm
    rcases (by simpa [theftMetas] using hm) with rfl | rfl
    · simp [hV, victimTokAcct, ByteArray.size, ABI.accStrideRoundAdd]
    · simp [hR, roGuardAcct, ByteArray.size, ABI.accStrideRoundAdd]
  have hDataL : ∀ m ∈ lamMintMetas,
      (theftChain.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    intro m hm
    rcases (by simpa [lamMintMetas] using hm) with rfl | rfl
    · simp [hO, progOwnedAcct, ByteArray.size, ABI.accStrideRoundAdd]
    · simp [hR, roGuardAcct, ByteArray.size, ABI.accStrideRoundAdd]
  let p0 := ACC_MEM_LO + 8
  let p1T := ACC_MEM_LO + 10512
  let p1L := ACC_MEM_LO + 10352
  have hP1T : accPtr ACC_MEM_LO [spV, spR] 1 = p1T := by decide
  have hP1L : accPtr ACC_MEM_LO [spO, spR] 1 = p1L := by decide
  obtain ⟨hParseT, hHdrV, hHdrR⟩ := theftTwoAccSetup hSpecsT rfl rfl hP1T hDataT (by decide) (by decide)
  obtain ⟨hParseL, hHdrO, hHdrRL⟩ := theftTwoAccSetup hSpecsL rfl rfl hP1L hDataL (by decide) (by decide)
  let sPre := serializeAgaveTx theftChain theftMetas [] ByteArray.empty theftProgId
  let sPreL := serializeAgaveTx theftChain lamMintMetas [] ByteArray.empty theftProgId
  have hSlotsT : agaveSlotSpecs theftChain theftMetas [] = [(p0, true), (p1T, false)] := by
    unfold agaveSlotSpecs
    rw [hSpecsT]
    decide
  have hSlotsL : agaveSlotSpecs theftChain lamMintMetas [] = [(p0, true), (p1L, false)] := by
    unfold agaveSlotSpecs
    rw [hSpecsL]
    decide
  have hOwnNe : (memReadBytes sPre.mem (p0 + 40) 32 == pubkeyToBytes theftProgId) = false := by
    rw [hHdrV.1]
    exact beq_false_of_ne fun h => absurd (pubkeyToBytes_injective h) (by decide)
  have hNoWrapT : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs theftChain theftMetas []) +
      8 + ByteArray.empty.size + 32 < 2 ^ 64 := by
    rw [hSpecsT]
    decide
  have hPreByte {k i n : Nat} (hk : k < theftMetas.length)
      (hnd : ((txAccSpecs theftChain theftMetas [])[k]'(by simpa only [txAccSpecs_length] using hk)).isDup = false)
      (hDataEq : (theftChain.acctOrEmpty (theftMetas[k]'hk).key).data = ByteArray.mk (Array.replicate n 0))
      (hi : i < n) :
      sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO [spV, spR] k) + UInt64.ofNat i) = 0 := by
    have hSz : (theftChain.acctOrEmpty (theftMetas[k]'hk).key).data.size = n := by
      rw [hDataEq]
      simp [ByteArray.size]
    have hb := serializeTx_data_byte theftChain theftMetas [] ByteArray.empty theftProgId hDataT hNoWrapT
      hk hnd (hSz ▸ hi)
    rw [hSpecsT] at hb
    change (serializeTx theftChain theftMetas [] ByteArray.empty theftProgId).mem _ = 0
    rw [hb, hDataEq]
    unfold byteArrayRead
    have hLt : i < (ByteArray.mk (Array.replicate n 0)).size := by
      simp [ByteArray.size, hi]
    simp only [hLt, ↓reduceDIte]
    exact Array.getElem_replicate (by rw [Array.size_replicate]
                                      exact hi)
  have hPre64 : sPre.mem (p0 + 88 + UInt64.ofNat 64) = 0 :=
    hPreByte (k := 0) (i := 64) (n := 165) (by decide)
      (by simp only [hSpecsT, List.getElem_cons_zero]
          rfl) (by simp only [theftMetas, List.getElem_cons_zero, hV]
                   rfl) (by decide)
  have hPreRo : sPre.mem (p1T + 88 + UInt64.ofNat 0) = 0 := by
    rw [← hP1T]
    exact hPreByte (k := 1) (i := 0) (n := 8) (by decide)
      (by simp only [hSpecsT, List.getElem_cons_succ, List.getElem_cons_zero]
          rfl) (by simp only [theftMetas, List.getElem_cons_succ, List.getElem_cons_zero, hR]
                   rfl) (by decide)
  let sFor := sPre.writeU64 (AccountView.dataPtr p0 + 64) 999999
  let sTh := sFor.writeU8 (AccountView.dataPtr p1T + 0) 0xFF
  let sRo := sPre.writeU8 (AccountView.dataPtr p1T + 0) 0xFF
  let sLam := sPreL.writeU64 (p0 + ABI.accLamportsOffset) 9999999
  have hChkFor (sPost : SvmState) (hB : sPost.cpiBaselineMem.getD sPre.mem = sPre.mem)
      (hNe : sPre.mem (p0 + 88 + UInt64.ofNat 64) ≠ sPost.mem (p0 + 88 + UInt64.ofNat 64)) :
      agavePostCheck sPre sPost theftProgId (agaveSlotSpecs theftChain theftMetas []) = false := by
    unfold agavePostCheck cpiDirectDiffValid
    rw [hSlotsT, hB]
    have hF := memEqRangeBool_false_of_ne (m1 := sPre.mem) (m2 := sPost.mem) (base := p0 + 88)
      (n := (memReadU64 sPre.mem (p0 + 80)).toNat) (k := 64) (by rw [hHdrV.2.2]
                                                                 decide) hNe
    simp only [List.all_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hOwnNe,
      Bool.not_false, hF, Bool.and_false, Bool.false_and]
  have hForByte : sFor.mem (p0 + 88 + UInt64.ofNat 64) = (999999 : UInt64).toUInt32.toUInt16.toUInt8 :=
    mem_writeU64_lo sPre (AccountView.dataPtr p0 + 64) 999999
  have hThByte : sTh.mem (p0 + 88 + UInt64.ofNat 64) = (999999 : UInt64).toUInt32.toUInt16.toUInt8 := by
    simp only [sTh, SvmState.writeU8,
      show (p0 + 88 + UInt64.ofNat 64 == AccountView.dataPtr p1T + 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    exact hForByte
  have hResTh := executeAgaveTxnWithStatus_reject_of_check_false
    (by unfold illegalTheftEntry
        dsimp only [Bind.bind, SolanaM.bind]
        rw [hParseT]
        rfl : illegalTheftEntry ACC_MEM_LO sPre = .ok () sTh)
    (hChkFor sTh rfl (by rw [hPre64, hThByte]
                         decide))
  have hResFor := executeAgaveTxnWithStatus_reject_of_check_false
    (by unfold illegalForeignOnlyEntry
        dsimp only [Bind.bind, SolanaM.bind]
        rw [hParseT]
        rfl : illegalForeignOnlyEntry ACC_MEM_LO sPre = .ok () sFor)
    (hChkFor sFor rfl (by rw [hPre64, hForByte]
                          decide))
  have hResRo := executeAgaveTxnWithStatus_reject_of_check_false
    (by unfold illegalRoOnlyEntry
        dsimp only [Bind.bind, SolanaM.bind]
        rw [hParseT]
        rfl : illegalRoOnlyEntry ACC_MEM_LO sPre = .ok () sRo)
    (by unfold agavePostCheck cpiDirectDiffValid
        rw [hSlotsT]
        have hF := memEqRangeBool_false_of_ne (m1 := sPre.mem) (m2 := sRo.mem) (base := p1T + 88)
          (n := (memReadU64 sPre.mem (p1T + 80)).toNat) (k := 0) (by rw [hHdrR.2.2]
                                                                     decide)
          (by rw [hPreRo]
              simp only [sRo, SvmState.writeU8, AccountView.dataPtr, ABI.accDataOffset,
                show (p1T + 88 + UInt64.ofNat 0 == p1T + 88 + 0) = true by decide, ↓reduceIte]
              decide)
        have hB : sRo.cpiBaselineMem.getD sPre.mem = sPre.mem := rfl
        rw [hB]
        simp only [List.all_cons, List.all_nil, Bool.not_false, ↓reduceIte, hF,
          Bool.and_false, Bool.false_and])
  have hResLam := executeAgaveTxnWithStatus_reject_of_check_false
    (by unfold illegalLamportMintEntry
        dsimp only [Bind.bind, SolanaM.bind]
        rw [hParseL]
        rfl : illegalLamportMintEntry ACC_MEM_LO sPreL = .ok () sLam)
    (by rw [hSlotsL]
        have hL0 : memReadU64 sLam.mem (p0 + 72) = 9999999 := by
          rw [memReadU64_eq_readU64]
          exact SvmState.readU64_writeU64_same sPreL (p0 + ABI.accLamportsOffset) 9999999
        have hL1 : memReadU64 sLam.mem (p1L + 72) = 1000000 := by
          have hEq := readU64_writeU64_disjoint_span sPreL (p0 + ABI.accLamportsOffset) (p1L + 72) 9999999
            (by decide) (by decide) (by unfold spansDisjoint
                                        decide)
          rw [memReadU64_eq_readU64, hEq, ← memReadU64_eq_readU64]
          exact hHdrRL.2.1
        exact agavePostCheck_false_of_lam2 hL0 hL1 hHdrO.2.1 hHdrRL.2.1 (by decide))
  have hVictimAmt : (theftChain.acctOrEmpty victimTokKey).splAmount = 0 := by
    have hRb (i : Nat) (hi : i < 165) : byteArrayRead victimTokAcct.data i = 0 := by
      unfold victimTokAcct byteArrayRead
      have hLt : i < (ByteArray.mk (Array.replicate 165 0)).size := by
        simp only [ByteArray.size, Array.size_replicate]
        exact hi
      simp only [hLt, ↓reduceDIte]
      exact Array.getElem_replicate (by rw [Array.size_replicate]
                                        exact hi)
    rw [hV]
    unfold ChainAcct.splAmount byteArrayReadU64 byteArrayReadU32
    simp only [hRb 64 (by decide), hRb 65 (by decide), hRb 66 (by decide), hRb 67 (by decide),
      hRb 68 (by decide), hRb 69 (by decide), hRb 70 (by decide), hRb 71 (by decide)]
    rfl
  simp only [hResTh, hResFor, hResRo, hResLam, hVictimAmt, and_self]

end LeanSVM.Verify
