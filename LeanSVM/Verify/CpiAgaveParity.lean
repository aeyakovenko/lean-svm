/-
  LeanSVM.Verify.CpiAgaveParity
  Kernel-checked Agave `cpi_common` parity regression suite for Issue #80 (and #68 preservation).

  Exercises all 5 CPI divergences from `aeyakovenko/lean-svm#80` on a System Program Transfer(1_000)
  CPI (`[SystemProgram(exec), payer(W,S), payee(W)]`, `payee = 2_000_000`) under `Verify.Harness`:
    0. Control: normal `[payer, payee]` metas & infos succeeds (`payee = 2_001_000`).
    1. Executable meta without `SolAccountInfo` succeeds & preserves meta indices, while privilege
       escalation on an executable meta or a missing non-executable meta still aborts.
    2. Duplicate-meta flag merge (`[payer(W,-), payee(W,-), payer(-,S)]`) succeeds (`2_001_000`).
    3. Unused unpinned `SolAccountInfo` at the tail succeeds, and trailing vs leading duplicate-key
       stack infos preserve Issue #68 stack writeback isolation.
    4. Unused invalid signer-seed groups (`numSeeds > 16`, `seedLen > 32`, on-curve seed `[0x01]`)
       abort while valid off-curve seed `[0x00]` succeeds.
    5. Non-boolean meta flag bytes (`is_writable > 1` or `is_signer > 1`) abort.

  Pure Lean 4 kernel (`by decide`), axioms `[propext, Classical.choice, Quot.sound]`.
-/
import LeanSVM.Verify.Harness
import LeanSVM.Verify.CryptoPda
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.CpiAgaveParity

open LeanSVM Verify Harness

private def callerProgId : Pubkey := testPubkey 0x55
private def payerKey     : Pubkey := testPubkey 1
private def payeeKey     : Pubkey := testPubkey 2
private def extraKey     : Pubkey := testPubkey 99

private def parityAccounts : List HarnessAcc :=
  [ { key := Pubkey.zero, lamports := 1, executable := true },
    { key := payerKey, lamports := 1000000, isSigner := true, isWritable := true },
    { key := payeeKey, lamports := 2000000, isWritable := true } ]

private def sBase          : Ptr := 0x200001000
private def progKeyPtr     : Ptr := sBase
private def ixDataPtr      : Ptr := sBase + 32
private def metasPtr       : Ptr := sBase + 48
private def ixPtr          : Ptr := sBase + 112
private def infosPtr       : Ptr := sBase + 160
private def fakeBufPtr     : Ptr := sBase + 384
private def fakeKeyPtr     : Ptr := sBase + 448
private def seedBytePtr    : Ptr := sBase + 480
private def seedSlicePtr   : Ptr := sBase + 496
private def signerSeedsPtr : Ptr := sBase + 512

private def putU8 (ptr : Ptr) (v : UInt8) : SolanaM Unit := fun s =>
  .ok () { s with mem := fun a => if a == ptr then v else s.mem a }

private def putU32 (ptr : Ptr) (v : UInt32) : SolanaM Unit := fun s =>
  let m' : Ptr → UInt8 := fun a =>
    if (a - ptr).toNat < 4 then (v >>> UInt32.ofNat (8 * (a - ptr).toNat)).toUInt8 else s.mem a
  .ok () { s with mem := m' }

private def putU64 (ptr : Ptr) (v : UInt64) : SolanaM Unit := fun s =>
  let m' : Ptr → UInt8 := fun a =>
    if (a - ptr).toNat < 8 then (v >>> UInt64.ofNat (8 * (a - ptr).toNat)).toUInt8 else s.mem a
  .ok () { s with mem := m' }

private def putPubkey (ptr : Ptr) (pk : Pubkey) : SolanaM Unit := do
  putU64 ptr pk.w0
  putU64 (ptr + 8) pk.w1
  putU64 (ptr + 16) pk.w2
  putU64 (ptr + 24) pk.w3

private def writeMeta (ptr keyPtr : Ptr) (w sg : UInt8) : SolanaM Unit := do
  putU64 ptr keyPtr
  if w != 0 then putU8 (ptr + 8) w
  if sg != 0 then putU8 (ptr + 9) sg

private def writePinnedInfo (infoPtr accPtr : Ptr) (sg w : UInt8) : SolanaM Unit := do
  putU64 infoPtr (accPtr + ABI.accKeyOffset)
  putU64 (infoPtr + 8) (accPtr + ABI.accLamportsOffset)
  putU64 (infoPtr + 24) (accPtr + ABI.accDataOffset)
  putU64 (infoPtr + 32) (accPtr + ABI.accOwnerOffset)
  if sg != 0 then putU8 (infoPtr + 48) sg
  if w != 0 then putU8 (infoPtr + 49) w

private def writeStackInfo (infoPtr keyPtr bufPtr : Ptr) (sg w : UInt8) : SolanaM Unit := do
  putU64 infoPtr keyPtr
  putU64 (infoPtr + 8) bufPtr
  putU64 (infoPtr + 16) 8
  putU64 (infoPtr + 24) (bufPtr + 16)
  putU64 (infoPtr + 32) (bufPtr + 32)
  if sg != 0 then putU8 (infoPtr + 48) sg
  if w != 0 then putU8 (infoPtr + 49) w

private def writeTransferIx (metasLen : UInt64) : SolanaM Unit := do
  putU32 ixDataPtr 2
  putU64 (ixDataPtr + 4) 1000
  putU64 ixPtr progKeyPtr
  putU64 (ixPtr + 8) metasPtr
  putU64 (ixPtr + 16) metasLen
  putU64 (ixPtr + 24) ixDataPtr
  putU64 (ixPtr + 32) 12

private inductive MetaShape where
  | normal | execTail | execHead | execEscalateW | execEscalateS | dupMerge | badFlagW | badFlagS

private inductive InfoShape where
  | normal | missingPayee | extraUnpinned | trailDupStack | leadDupStack

private inductive SeedShape where
  | none | tooMany | seedTooLong | onCurve | offCurve

private structure ParityCfg where
  metas : MetaShape := .normal
  infos : InfoShape := .normal
  seeds : SeedShape := .none

private def writeMetas3 (a0 : Ptr) (w0 s0 : UInt8) (a1 : Ptr) (w1 s1 : UInt8)
    (a2 : Ptr) (w2 s2 : UInt8) : SolanaM UInt64 := do
  writeMeta metasPtr a0 w0 s0
  writeMeta (metasPtr + 16) a1 w1 s1
  writeMeta (metasPtr + 32) a2 w2 s2
  return 3

private def writeMetas (shape : MetaShape) (sysAcc payerAcc payeeAcc : AccountView) :
    SolanaM UInt64 := do
  let kSys := sysAcc + ABI.accKeyOffset
  let kPay := payerAcc + ABI.accKeyOffset
  let kDst := payeeAcc + ABI.accKeyOffset
  match shape with
  | .normal => writeMeta metasPtr kPay 1 1
               writeMeta (metasPtr + 16) kDst 1 0
               return 2
  | .execTail => writeMetas3 kPay 1 1 kDst 1 0 kSys 0 0
  | .execHead => writeMetas3 kSys 0 0 kPay 1 1 kDst 1 0
  | .execEscalateW => writeMetas3 kPay 1 1 kDst 1 0 kSys 1 0
  | .execEscalateS => writeMetas3 kPay 1 1 kDst 1 0 kSys 0 1
  | .dupMerge => writeMetas3 kPay 1 0 kDst 1 0 kPay 0 1
  | .badFlagW => writeMeta metasPtr kPay 1 1
                 writeMeta (metasPtr + 16) kDst 2 0
                 return 2
  | .badFlagS => writeMeta metasPtr kPay 1 2
                 writeMeta (metasPtr + 16) kDst 1 0
                 return 2

private def writeInfos (shape : InfoShape) (payerAcc payeeAcc : AccountView) : SolanaM UInt64 := do
  match shape with
  | .normal =>
    writePinnedInfo infosPtr payerAcc 1 1
    writePinnedInfo (infosPtr + 56) payeeAcc 0 1
    return 2
  | .missingPayee =>
    writePinnedInfo infosPtr payerAcc 1 1
    return 1
  | .extraUnpinned =>
    putPubkey fakeKeyPtr extraKey
    writePinnedInfo infosPtr payerAcc 1 1
    writePinnedInfo (infosPtr + 56) payeeAcc 0 1
    writeStackInfo (infosPtr + 112) fakeKeyPtr fakeBufPtr 0 0
    return 3
  | .trailDupStack =>
    writePinnedInfo infosPtr payerAcc 1 1
    writePinnedInfo (infosPtr + 56) payeeAcc 0 1
    writeStackInfo (infosPtr + 112) (payerAcc + ABI.accKeyOffset) fakeBufPtr 1 1
    return 3
  | .leadDupStack =>
    writeStackInfo infosPtr (payerAcc + ABI.accKeyOffset) fakeBufPtr 1 1
    writePinnedInfo (infosPtr + 56) payerAcc 1 1
    writePinnedInfo (infosPtr + 112) payeeAcc 0 1
    return 3

private def writeSeeds (shape : SeedShape) : SolanaM (Ptr × UInt64) := do
  match shape with
  | .none => return (0, 0)
  | .tooMany =>
    putU64 signerSeedsPtr seedSlicePtr
    putU64 (signerSeedsPtr + 8) 17
    return (signerSeedsPtr, 1)
  | .seedTooLong =>
    putU64 seedSlicePtr seedBytePtr
    putU64 (seedSlicePtr + 8) 33
    putU64 signerSeedsPtr seedSlicePtr
    putU64 (signerSeedsPtr + 8) 1
    return (signerSeedsPtr, 1)
  | .onCurve =>
    putU8 seedBytePtr 1
    putU64 seedSlicePtr seedBytePtr
    putU64 (seedSlicePtr + 8) 1
    putU64 signerSeedsPtr seedSlicePtr
    putU64 (signerSeedsPtr + 8) 1
    return (signerSeedsPtr, 1)
  | .offCurve =>
    putU64 seedSlicePtr seedBytePtr
    putU64 (seedSlicePtr + 8) 1
    putU64 signerSeedsPtr seedSlicePtr
    putU64 (signerSeedsPtr + 8) 1
    return (signerSeedsPtr, 1)

private def parityPrep (cfg : ParityCfg) (input : Ptr) : SolanaM (UInt64 × Ptr × UInt64) := do
  let sysAcc := Input.firstAccount input
  let payerAcc ← AccountView.nextCursor sysAcc
  let payeeAcc ← AccountView.nextCursor payerAcc
  let mLen ← writeMetas cfg.metas sysAcc payerAcc payeeAcc
  writeTransferIx mLen
  let iLen ← writeInfos cfg.infos payerAcc payeeAcc
  let (sPtr, sLen) ← writeSeeds cfg.seeds
  return (iLen, sPtr, sLen)

private def parityProg (cfg : ParityCfg) (input : Ptr) : SolanaM Unit := do
  let (iLen, sPtr, sLen) ← parityPrep cfg input
  let rc ← sysInvokeSignedC ixPtr infosPtr iLen sPtr sLen
  SolanaM.require (rc == 0) Err.customBase

private def mkParityTx (cpiH : VerifyCpiHandler := defaultCpiHandler) : HarnessTx :=
  { programId := callerProgId
    accounts := parityAccounts
    cpiHandler := cpiH }

private def payeeLamportsAfter (cfg : ParityCfg) : Option UInt64 :=
  match (mkParityTx).run (parityProg cfg) with
  | .ok () s => some (readAccLamports s (accPtrAt mkParityTx 2))
  | .err _ _ => none

/-! ### 2. Control & Issue #80 Agave Parity Theorems -/

/-- Control Case 0: standard `[payer, payee]` System Transfer(1_000) sets payee to `2_001_000`. -/
theorem control_normal_transfer_succeeds : payeeLamportsAfter {} = some 2001000 := by decide

/-- Case 1a: executable `SystemProgram` in `metas` without a `SolAccountInfo` succeeds (`2_001_000`). -/
theorem case1_exec_meta_without_info_succeeds :
    payeeLamportsAfter { metas := .execTail } = some 2001000 := by decide

/-- Case 1b: executable meta at index 0 resolves to caller's executable slot, preserving indices. -/
theorem case1_exec_head_preserves_meta_indices :
    let hCheck : VerifyCpiHandler := fun mem inv =>
      match resolveDefaultCpiInfos mem inv, inv.infos with
      | some [i0, i1, i2], [p0, p1] =>
        if memIsZero32 mem i0.keyPtr &&
           memEq32 mem i1.keyPtr p0.keyPtr &&
           memEq32 mem i2.keyPtr p1.keyPtr then (0, mem) else (1, mem)
      | _, _ => (1, mem)
    (mkParityTx hCheck).succeeds (parityProg { metas := .execHead }) = true := by decide

/-- Case 1c: privilege escalation on an executable meta (`is_writable` or `is_signer`) aborts. -/
theorem case1_exec_meta_escalation_rejected :
    (mkParityTx).errCode? (parityProg { metas := .execEscalateW }) = some 1 ∧
    (mkParityTx).errCode? (parityProg { metas := .execEscalateS }) = some 1 := by decide

/-- Case 1d: non-executable meta (`payee`) missing from `SolAccountInfo` is still rejected. -/
theorem case1_nonexec_missing_info_rejected :
    (mkParityTx).errCode? (parityProg { infos := .missingPayee }) = some 1 := by decide

/-- Case 2: duplicate-meta flag merge (`[payer(W,-), payee(W,-), payer(-,S)]`) succeeds (`2_001_000`). -/
theorem case2_dup_meta_flag_merge_succeeds :
    payeeLamportsAfter { metas := .dupMerge } = some 2001000 := by decide

/-- Case 3/5a: trailing unused unpinned `SolAccountInfo` `X` on stack succeeds (`2_001_000`). -/
theorem case3_unused_unpinned_info_succeeds :
    payeeLamportsAfter { infos := .extraUnpinned } = some 2001000 := by decide

/-- Case 3/5b & #68 preservation: trailing duplicate-key stack `SolAccountInfo` succeeds under an
    adversarial `cpiHandler` trying to overwrite the stack buffer, leaving stack untouched. -/
theorem case3_trailing_dup_stack_info_isolated_from_writeback :
    let advHandler : VerifyCpiHandler := fun mem _ =>
      let m1 := memWriteU64 mem fakeBufPtr 0x55
      (0, memWriteU8 m1 (fakeBufPtr + 16) 0xAB)
    (match (mkParityTx advHandler).run (parityProg { infos := .trailDupStack }) with
     | .ok () s => s.readU64 fakeBufPtr == 0 && s.readU8 (fakeBufPtr + 16) == 0
     | .err _ _ => false) = true := by decide

/-- Case 3/5c & #68 preservation: forged FIRST matching stack `SolAccountInfo` is rejected. -/
theorem case3_leading_forged_dup_stack_info_rejected :
    (mkParityTx).errCode? (parityProg { infos := .leadDupStack }) = some 1 := by decide

/-- Case 4a (bounds): unused invalid signer-seed groups (`numSeeds = 17` or `seedLen = 33`) abort. -/
theorem case4a_seed_bounds_rejected :
    (mkParityTx).errCode? (parityProg { seeds := .tooMany }) = some 1 ∧
    (mkParityTx).errCode? (parityProg { seeds := .seedTooLong }) = some 1 := by decide

private def pdaDigest0 : List UInt8 :=
  [85, 225, 103, 41, 42, 135, 7, 23, 236, 145, 217, 60, 219, 212, 176, 37,
   127, 168, 46, 63, 209, 254, 187, 103, 188, 252, 111, 172, 175, 174, 80, 236]

private def pdaDigest1 : List UInt8 :=
  [107, 126, 47, 194, 58, 74, 235, 247, 23, 226, 19, 97, 252, 152, 34, 224,
   137, 196, 31, 216, 101, 144, 225, 54, 185, 59, 215, 86, 61, 113, 136, 148]

private theorem digest0_eq :
    Sha256.hash ([0] ++ pubkeyToBytes callerProgId ++ pdaMarkerBytes) = pdaDigest0 := by
  rw [← sha256_eq_leanSvm_hash]
  decide

private theorem digest1_eq :
    Sha256.hash ([1] ++ pubkeyToBytes callerProgId ++ pdaMarkerBytes) = pdaDigest1 := by
  rw [← sha256_eq_leanSvm_hash]
  decide

private theorem offCurve_digest0 : Ed25519.isOffCurveBytes pdaDigest0 = true := by
  decide

private theorem onCurve_digest1 : Ed25519.isOffCurveBytes pdaDigest1 = false := by
  decide

private def invOf (s : SvmState) : CpiInvocation :=
  decodeCpiInvocation s.mem ixPtr infosPtr 2 signerSeedsPtr 1
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
    s.callerSlots

private theorem parityProg_eval (cfg : ParityCfg) (s0 : SvmState) :
    parityProg cfg ACC_MEM_LO s0 =
      match parityPrep cfg ACC_MEM_LO s0 with
      | .ok x s' =>
        match sysInvokeSignedC ixPtr infosPtr x.1 x.2.1 x.2.2 s' with
        | .ok rc s'' => SolanaM.require (rc == 0) Err.customBase s''
        | .err c s'' => .err c s''
      | .err c s' => .err c s' := by
  unfold parityProg
  dsimp only [Bind.bind, SolanaM.bind]
  cases parityPrep cfg ACC_MEM_LO s0 with
  | err _ _ => simp
  | ok x s' =>
    dsimp only
    cases sysInvokeSignedC ixPtr infosPtr x.1 x.2.1 x.2.2 s' with
    | err _ _ => simp
    | ok _ _ => simp

private theorem seedsValid_1_eq (s : SvmState) (seed : UInt8) (digest : List UInt8)
    (hPid : s.callerProgramId = pubkeyToBytes callerProgId)
    (hNum : memReadU64 s.mem (signerSeedsPtr + 8) = 1)
    (hArr : memReadU64 s.mem signerSeedsPtr ≠ 0)
    (hDec : decodeSignerSeedGroup s.mem (memReadU64 s.mem signerSeedsPtr) 1 = some [seed])
    (hDig : Sha256.hash ([seed] ++ pubkeyToBytes callerProgId ++ pdaMarkerBytes) = digest) :
    cpiSignerSeedsValid s.mem (invOf s) = Ed25519.isOffCurveBytes digest := by
  unfold cpiSignerSeedsValid invOf decodeCpiInvocation
  have hP : (signerSeedsPtr == 0) = false := by decide
  have hA : (memReadU64 s.mem signerSeedsPtr == 0) = false := beq_false_of_ne hArr
  have hPL : ((pubkeyToBytes callerProgId).length != 32) = false := by decide
  dsimp only
  simp only [hP, show ((1 : UInt64) == 0) = false by decide,
    show (1 : UInt64).toNat = 1 from rfl,
    show (decide ((1 : UInt64) > MAX_CPI_SIGNERS)) = false by decide,
    Bool.false_eq_true, ↓reduceIte, cpiSignerSeedsValidLoop,
    hNum, hA, hPid, hPL, show ((1 : UInt64) != 0) = true by decide,
    Bool.true_and, Bool.or_self, hDec, hDig, Bool.and_true]

private def prepState (seeds : SeedShape) : SvmState :=
  match parityPrep { seeds := seeds } ACC_MEM_LO mkParityTx.build.1 with
  | .ok _ s => s
  | .err _ s => s

private theorem prep_eq (seeds : SeedShape)
    (hOk : (match parityPrep { seeds := seeds } ACC_MEM_LO mkParityTx.build.1 with
      | .ok (2, ptr, 1) _ => ptr == signerSeedsPtr
      | _ => false) = true) :
    parityPrep { seeds := seeds } ACC_MEM_LO mkParityTx.build.1 =
      .ok (2, signerSeedsPtr, 1) (prepState seeds) := by
  unfold prepState
  cases h : parityPrep { seeds := seeds } ACC_MEM_LO mkParityTx.build.1 with
  | err _ _ =>
    rw [h] at hOk
    cases hOk
  | ok v s =>
    rw [h] at hOk
    rcases v with ⟨i, ptr, l⟩
    by_cases hi : i = 2
    · by_cases hl : l = 1
      · subst hi
        subst hl
        simp only [beq_iff_eq] at hOk
        subst hOk
        rfl
      · simp [hl] at hOk
    · simp [hi] at hOk

/-- Case 4a (curve check): an unused 1-byte seed `[0x01]` whose SHA-256 PDA lies ON Ed25519
    aborts (`cpiSignerSeedsValid = false`), while `[0x00]` (OFF curve) succeeds (`2_001_000`). -/
theorem case4a_onCurve_seed_rejected_and_offCurve_succeeds :
    (mkParityTx).errCode? (parityProg { seeds := .onCurve }) = some 1 ∧
    payeeLamportsAfter { seeds := .offCurve } = some 2001000 := by
  have hPrepOn := prep_eq .onCurve (by decide)
  have hPrepOff := prep_eq .offCurve (by decide)
  have hSeedsOn : cpiSignerSeedsValid (prepState .onCurve).mem (invOf (prepState .onCurve)) = false := by
    rw [seedsValid_1_eq _ 1 pdaDigest1 (by decide) (by decide) (by decide) (by decide) digest1_eq]
    exact onCurve_digest1
  have hSeedsOff : cpiSignerSeedsValid (prepState .offCurve).mem (invOf (prepState .offCurve)) = true := by
    rw [seedsValid_1_eq _ 0 pdaDigest0 (by decide) (by decide) (by decide) (by decide) digest0_eq]
    exact offCurve_digest0
  have hPrivOn : cpiPrivilegesValid (prepState .onCurve).mem (invOf (prepState .onCurve)) = false := by
    unfold cpiPrivilegesValid
    rw [hSeedsOn]
    rfl
  have hPrivOff : cpiPrivilegesValid (prepState .offCurve).mem (invOf (prepState .offCurve)) = true := by
    unfold cpiPrivilegesValid
    rw [hSeedsOff]
    decide
  have hBuild : mkParityTx.build = (mkParityTx.build.1, ACC_MEM_LO) := rfl
  have hOn : (mkParityTx).errCode? (parityProg { seeds := .onCurve }) = some 1 := by
    unfold HarnessTx.errCode? HarnessTx.run
    rw [hBuild]
    dsimp only
    rw [parityProg_eval, hPrepOn]
    dsimp only
    have hSys : sysInvokeSignedC ixPtr infosPtr 2 signerSeedsPtr 1 (prepState .onCurve) =
        .err 1 (prepState .onCurve) := by
      unfold sysInvokeSignedC
      have hG : (ixPtr == 0 || ((2 : UInt64) != 0 && infosPtr == 0) ||
          decide ((2 : UInt64) > 255)) = false := by decide
      simp only [hG, Bool.false_eq_true, ↓reduceIte]
      have hInv : decodeCpiInvocation (prepState .onCurve).mem ixPtr infosPtr 2 signerSeedsPtr 1
          (prepState .onCurve).callerProgramId (prepState .onCurve).txDataAllocated
          (prepState .onCurve).callerSlotPrivileges (prepState .onCurve).slot
          (prepState .onCurve).epochStartTimestamp (prepState .onCurve).epoch
          (prepState .onCurve).leaderScheduleEpoch (prepState .onCurve).unixTimestamp
          (prepState .onCurve).rent (prepState .onCurve).callerSlots =
          invOf (prepState .onCurve) := rfl
      rw [hInv, hPrivOn]
      rfl
    rw [hSys]
  have hOff : payeeLamportsAfter { seeds := .offCurve } = some 2001000 := by
    unfold payeeLamportsAfter HarnessTx.run
    rw [hBuild]
    dsimp only
    rw [parityProg_eval, hPrepOff]
    dsimp only
    have hInv : decodeCpiInvocation (prepState .offCurve).mem ixPtr infosPtr 2 signerSeedsPtr 1
        (prepState .offCurve).callerProgramId (prepState .offCurve).txDataAllocated
        (prepState .offCurve).callerSlotPrivileges (prepState .offCurve).slot
        (prepState .offCurve).epochStartTimestamp (prepState .offCurve).epoch
        (prepState .offCurve).leaderScheduleEpoch (prepState .offCurve).unixTimestamp
        (prepState .offCurve).rent (prepState .offCurve).callerSlots =
        invOf (prepState .offCurve) := rfl
    unfold sysInvokeSignedC
    dsimp only
    rw [hInv, hPrivOff]
    decide
  exact ⟨hOn, hOff⟩

/-- Case 4b: any `SolAccountMeta` with `is_writable > 1` or `is_signer > 1` aborts. -/
theorem case4b_meta_flag_gt_one_rejected :
    (mkParityTx).errCode? (parityProg { metas := .badFlagW }) = some 1 ∧
    (mkParityTx).errCode? (parityProg { metas := .badFlagS }) = some 1 := by
  decide

private def linkedNoopCallee : SvmProgram := fun _ s => .ok () s

private def linkedParityCpi : VerifyCpiHandler :=
  calleeLinkedProgramCpiHandler Pubkey.zero linkedNoopCallee defaultCpiHandler

/-- P1.1 linked-marshaler regression: `calleeLinkedProgramCpiHandler` resolves executable
    `SystemProgram` metas from `inv.callerSlots` (`execHead` and `execTail`) while still
    rejecting writable/signer escalations on executable metas and missing non-exec metas. -/
theorem case6_linked_marshaler_exec_meta_resolution :
    (mkParityTx linkedParityCpi).succeeds (parityProg { metas := .execHead }) = true ∧
    (mkParityTx linkedParityCpi).succeeds (parityProg { metas := .execTail }) = true ∧
    (mkParityTx linkedParityCpi).errCode? (parityProg { metas := .execEscalateW }) = some 1 ∧
    (mkParityTx linkedParityCpi).errCode? (parityProg { metas := .execEscalateS }) = some 1 ∧
    (mkParityTx linkedParityCpi).errCode? (parityProg { infos := .missingPayee }) = some 1 := by
  decide +kernel

private def reallocParityProg (input : Ptr) : SolanaM Unit := do
  let (iLen, sPtr, sLen) ← parityPrep { metas := .execTail } input
  let sysAcc := Input.firstAccount input
  putU64 (sysAcc + ABI.accDataLenOffset) 16
  let rc ← sysInvokeSignedC ixPtr infosPtr iLen sPtr sLen
  SolanaM.require (rc == 0) Err.customBase

/-- P1.2 `realloc`-stride regression: mutating account 0's `dataLen` byte length (`0 -> 16`) in
    memory after staging does not break serialized slot stride alignment (`callerSlots`
    keeps subsequent `payer`/`payee` slots pinned and executable CPI succeeds with `2_001_000`). -/
theorem case7_realloc_preserves_caller_slot_stride :
    (match (mkParityTx).run reallocParityProg with
     | .ok () s =>
       let slots := decodeCpiCallerSlots s.mem s.callerSlots
       readAccLamports s (accPtrAt mkParityTx 2) == 2001000 &&
       slots.length == 3 &&
       (match slots with
        | [s0, s1, s2] =>
          s0.info.dataLen == 16 &&
          memReadPubkey s.mem s1.info.keyPtr == payerKey &&
          memReadPubkey s.mem s2.info.keyPtr == payeeKey
        | _ => false)
     | .err _ _ => false) = true := by
  decide +kernel

private def prepMetaState (shape : MetaShape) : SvmState :=
  match parityPrep { metas := shape } ACC_MEM_LO mkParityTx.build.1 with
  | .ok _ s => s
  | .err _ s => s

private def invOf3 (s : SvmState) : CpiInvocation :=
  decodeCpiInvocation s.mem ixPtr infosPtr 2 0 0
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
    s.callerSlots

private def dummyMeta : CpiAccountMeta := ⟨0, false, false⟩
private def sEscW : SvmState := prepMetaState .execEscalateW
private def invEscW : CpiInvocation := invOf3 sEscW
private def mEscW : CpiAccountMeta :=
  ((decodeCpiMetas sEscW.mem invEscW.metasPtr invEscW.metasLen.toNat)[2]?).getD dummyMeta
private def sEscS : SvmState := prepMetaState .execEscalateS
private def invEscS : CpiInvocation := invOf3 sEscS
private def mEscS : CpiAccountMeta :=
  ((decodeCpiMetas sEscS.mem invEscS.metasPtr invEscS.metasLen.toNat)[2]?).getD dummyMeta

/-- P1.3 non-vacuity regression: concrete serialized `HarnessTx` states with nonempty
    `inv.callerSlots` (`length = 3`) directly inhabit the hypotheses of both
    `calleeLinkedProgramCpiHandler_rejects_of_writable_escalation` and
    `calleeLinkedProgramCpiHandler_rejects_of_signer_escalation`. -/
theorem case8_nonempty_callerSlots_escalation_rejection_inhabited :
    invEscW.callerSlots ≠ [] ∧
    invEscS.callerSlots ≠ [] ∧
    linkedParityCpi sEscW.mem invEscW = (1, sEscW.mem) ∧
    linkedParityCpi sEscS.mem invEscS = (1, sEscS.mem) := by
  have hNonEmpW : invEscW.callerSlots ≠ [] := by
    intro h
    have hLen : invEscW.callerSlots.length = 3 := by decide +kernel
    rw [h] at hLen
    cases hLen
  have hNonEmpS : invEscS.callerSlots ≠ [] := by
    intro h
    have hLen : invEscS.callerSlots.length = 3 := by decide +kernel
    rw [h] at hLen
    cases hLen
  have hRejW : linkedParityCpi sEscW.mem invEscW = (1, sEscW.mem) := by
    have hProgW : isProgInv Pubkey.zero sEscW.mem invEscW := by
      unfold isProgInv
      decide +kernel
    have hmW : mEscW ∈ decodeCpiMetas sEscW.mem invEscW.metasPtr invEscW.metasLen.toNat := by
      have hSome : ((decodeCpiMetas sEscW.mem invEscW.metasPtr invEscW.metasLen.toNat)[2]?).isSome =
          true := by
        decide +kernel
      cases hG : (decodeCpiMetas sEscW.mem invEscW.metasPtr invEscW.metasLen.toNat)[2]? with
      | none =>
        rw [hG] at hSome
        cases hSome
      | some x =>
        have hEq : mEscW = x := by
          unfold mEscW
          rw [hG]
          rfl
        rw [hEq]
        exact List.mem_of_getElem? hG
    have hmWW : mEscW.isWritable = true := by decide +kernel
    obtain ⟨infoW, hResW⟩ : ∃ info, resolveCpiInfo sEscW.mem invEscW mEscW.pubkeyPtr = some info := by
      cases hR : resolveCpiInfo sEscW.mem invEscW mEscW.pubkeyPtr with
      | none =>
        exfalso
        exact absurd (congrArg Option.isSome hR) (by decide +kernel)
      | some info => exact ⟨info, rfl⟩
    have hInfoRo : (cpiCallerPrivileges invEscW.callerSlotPrivileges sEscW.mem infoW).2 = false := by
      have hAll : (resolveCpiInfo sEscW.mem invEscW mEscW.pubkeyPtr).all
          (fun info => !(cpiCallerPrivileges invEscW.callerSlotPrivileges sEscW.mem info).2) = true := by
        decide +kernel
      rw [hResW] at hAll
      simp only [Option.all_some] at hAll
      cases hB : (cpiCallerPrivileges invEscW.callerSlotPrivileges sEscW.mem infoW).2
      · rfl
      · rw [hB] at hAll
        cases hAll
    have hSlotsW : invEscW.callerSlots = [] ∨
        ∀ cs, cpiCallerSlotLookup sEscW.mem invEscW mEscW.pubkeyPtr = some cs →
          ((cpiCallerPrivileges invEscW.callerSlotPrivileges sEscW.mem cs.info).2 &&
            !cs.isExecutable) = false := by
      right
      intro cs hLk
      have hAll : (cpiCallerSlotLookup sEscW.mem invEscW mEscW.pubkeyPtr).all
          (fun c => !((cpiCallerPrivileges invEscW.callerSlotPrivileges sEscW.mem c.info).2 &&
            !c.isExecutable)) = true := by
        decide +kernel
      rw [hLk] at hAll
      simp only [Option.all_some] at hAll
      cases hB : ((cpiCallerPrivileges invEscW.callerSlotPrivileges sEscW.mem cs.info).2 &&
          !cs.isExecutable)
      · rfl
      · rw [hB] at hAll
        cases hAll
    exact calleeLinkedProgramCpiHandler_rejects_of_writable_escalation Pubkey.zero
      linkedNoopCallee defaultCpiHandler sEscW.mem invEscW hProgW mEscW infoW hmW hResW
      hmWW hInfoRo hSlotsW
  have hRejS : linkedParityCpi sEscS.mem invEscS = (1, sEscS.mem) := by
    have hProgS : isProgInv Pubkey.zero sEscS.mem invEscS := by
      unfold isProgInv
      decide +kernel
    have hmS : mEscS ∈ decodeCpiMetas sEscS.mem invEscS.metasPtr invEscS.metasLen.toNat := by
      have hSome : ((decodeCpiMetas sEscS.mem invEscS.metasPtr invEscS.metasLen.toNat)[2]?).isSome =
          true := by
        decide +kernel
      cases hG : (decodeCpiMetas sEscS.mem invEscS.metasPtr invEscS.metasLen.toNat)[2]? with
      | none =>
        rw [hG] at hSome
        cases hSome
      | some x =>
        have hEq : mEscS = x := by
          unfold mEscS
          rw [hG]
          rfl
        rw [hEq]
        exact List.mem_of_getElem? hG
    have hmSS : mEscS.isSigner = true := by decide +kernel
    obtain ⟨infoS, hResS⟩ : ∃ info, resolveCpiInfo sEscS.mem invEscS mEscS.pubkeyPtr = some info := by
      cases hR : resolveCpiInfo sEscS.mem invEscS mEscS.pubkeyPtr with
      | none =>
        exfalso
        exact absurd (congrArg Option.isSome hR) (by decide +kernel)
      | some info => exact ⟨info, rfl⟩
    have hInfoNonS : (cpiCallerPrivileges invEscS.callerSlotPrivileges sEscS.mem infoS).1 = false := by
      have hAll : (resolveCpiInfo sEscS.mem invEscS mEscS.pubkeyPtr).all
          (fun info => !(cpiCallerPrivileges invEscS.callerSlotPrivileges sEscS.mem info).1) = true := by
        decide +kernel
      rw [hResS] at hAll
      simp only [Option.all_some] at hAll
      cases hB : (cpiCallerPrivileges invEscS.callerSlotPrivileges sEscS.mem infoS).1
      · rfl
      · rw [hB] at hAll
        cases hAll
    have hNoPda : cpiSignedBySeeds sEscS.mem invEscS.callerProgramId infoS.keyPtr
        invEscS.seedsPtr invEscS.seedsLen = false := by
      have hAll : (resolveCpiInfo sEscS.mem invEscS mEscS.pubkeyPtr).all
          (fun info => !cpiSignedBySeeds sEscS.mem invEscS.callerProgramId info.keyPtr
            invEscS.seedsPtr invEscS.seedsLen) = true := by
        decide +kernel
      rw [hResS] at hAll
      simp only [Option.all_some] at hAll
      cases hB : cpiSignedBySeeds sEscS.mem invEscS.callerProgramId infoS.keyPtr
          invEscS.seedsPtr invEscS.seedsLen
      · rfl
      · rw [hB] at hAll
        cases hAll
    have hSlotsS : invEscS.callerSlots = [] ∨
        ∀ cs, cpiCallerSlotLookup sEscS.mem invEscS mEscS.pubkeyPtr = some cs →
          ((cpiCallerPrivileges invEscS.callerSlotPrivileges sEscS.mem cs.info).1 ||
            cpiSignedBySeeds sEscS.mem invEscS.callerProgramId cs.info.keyPtr
              invEscS.seedsPtr invEscS.seedsLen) = false := by
      right
      intro cs hLk
      have hAll : (cpiCallerSlotLookup sEscS.mem invEscS mEscS.pubkeyPtr).all
          (fun c => !((cpiCallerPrivileges invEscS.callerSlotPrivileges sEscS.mem c.info).1 ||
            cpiSignedBySeeds sEscS.mem invEscS.callerProgramId c.info.keyPtr
              invEscS.seedsPtr invEscS.seedsLen)) = true := by
        decide +kernel
      rw [hLk] at hAll
      simp only [Option.all_some] at hAll
      cases hB : ((cpiCallerPrivileges invEscS.callerSlotPrivileges sEscS.mem cs.info).1 ||
          cpiSignedBySeeds sEscS.mem invEscS.callerProgramId cs.info.keyPtr
            invEscS.seedsPtr invEscS.seedsLen)
      · rfl
      · rw [hB] at hAll
        cases hAll
    exact calleeLinkedProgramCpiHandler_rejects_of_signer_escalation Pubkey.zero
      linkedNoopCallee defaultCpiHandler sEscS.mem invEscS hProgS mEscS infoS hmS hResS
      hmSS hInfoNonS hNoPda hSlotsS
  exact ⟨hNonEmpW, hNonEmpS, hRejW, hRejS⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "LeanSVM.Verify.CpiAgaveParity.")

end LeanSVM.Verify.CpiAgaveParity
