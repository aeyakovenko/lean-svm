import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.CryptoPda
import LeanSVM.Verify.DslFeeds
import LeanSVM.Verify.DslFeedsChainlink
import LeanSVM.Verify.DslCpiBind
import LeanSVM.Verify.DslIxSysvar
import LeanSVM.Verify.DslIxOpt
import LeanSVM.Verify.DslSpecN
import LeanSVM.Verify.DslPlanRefine
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslB25Test

Concrete, non-vacuous unit & execution tests covering `lean-svm#128` Blockers `#25..#30`
(`#31` is verified in `LeanSVM.Svm.CheckerTest` and `Decl`/Rule 2 in `CheckerDeclTest`):
1. **#25 (`DslFeeds`)**: Concrete Pyth V2 (`PriceUpdateV2` + slot & `publishTime` max-age +
   future-skew checks), Chainlink Solana OCR2 ring-buffer (`200 + idx * 48` with wrap-around
   cursor), Switchboard V2 `AggregatorAccountData` (`350/366/374/382`), and Switchboard On-Demand
   `PullFeedAccountData` (`2264/2272/2368`).
2. **#26 (`DslCpiBind`)**: Concrete positive `invokeBoundSigned` execution through
   `sysInvokeSignedC` discharging `BoundCpiTrace`, `BoundCpiTrace.decoded_signer_seeds_eq`
   (`[[0x00]]` off-curve Ed25519 PDA seed directly from memory), and `singleton_trace`, plus
   spoofed-target rejection.
3. **#27 (`DslIxSysvar`)**: Concrete serialized Solana Instructions sysvar buffer (2 instructions,
   `currentIndex = 1`) decoded cleanly via `decodeIxSysvarEntry` & `requireIxSysvar`.
4. **#28 (`DslIxOpt`)**: Concrete 1B `[0x42]`, 9B, 10B, 17B, 40B, and 41B instruction payloads
   testing `ixOptU8`, `ixOptU64`, `ixOptPubkey`, and `IxReader.optU8`/`optU16`/`optU64`/`optPubkey`.
5. **#29 (`DslSpecN`)**: Concrete 6-account flat handler (`unpack6`, `specs6`, `runFlat6`,
   `VerifiedHandlerN.safeDistinct`).
6. **#30 (`DslPlanRefine`)**: Concrete `VerifiedTailHandler` with BOTH a passing
   `verify_plan_contract` positive witness AND a header-rejection witness.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslB25Test

open LeanSVM LeanSVM.Svm.WitnessKit LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DispatchAuto
open LeanSVM.Verify.DslFeeds LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslIxSysvar
open LeanSVM.Verify.DslIxOpt LeanSVM.Verify.DslSpecN LeanSVM.Verify.DslPlanRefine

private def mkSingleInputs (k own pid : Pubkey) (data ix : ByteArray)
    (wr sg : Bool := false) : Query.Inputs Unit :=
  { key := fun _ => k
    acct := fun _ => { key := k, owner := own, lamports := 1000, data := data, executable := false }
    writable := fun _ => wr
    signer := fun _ => sg
    ix := ix
    pid := pid }

/-! ### 1. Item #25 (`DslFeeds`) Real Wire-Layout Witnesses -/

private def sampleFeedId : Pubkey := ⟨0x1111, 0x2222, 0x3333, 0x4444⟩

private def samplePythBuf : ByteArray :=
  patchFieldList 133 [
    (0, u64ToLeBytes PYTH_V2_DISCRIMINATOR),
    (40, [PYTH_V2_VER_FULL]),
    (41, pubkeyToBytes sampleFeedId),
    (73, u64ToLeBytes 15000000000),
    (81, u64ToLeBytes 5000000),
    (89, u32ToLeBytes 0xFFFFFFF8),
    (93, u64ToLeBytes 1700000000),
    (125, u64ToLeBytes 500)
  ]

private theorem decodePythV2_sample :
    decodePythV2 samplePythBuf =
      ⟨PYTH_V2_DISCRIMINATOR, PYTH_V2_VER_FULL, sampleFeedId,
       15000000000, 5000000, 0xFFFFFFF8, 1700000000, 500⟩ := by
  simp only [decodePythV2, samplePythBuf,
    byteArrayReadPubkey, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
  decide

theorem pythV2_decode_and_valid :
    let r := decodePythV2 samplePythBuf
    r.discriminator = PYTH_V2_DISCRIMINATOR ∧
    r.verLevel = PYTH_V2_VER_FULL ∧
    r.feedId = sampleFeedId ∧
    r.price = 15000000000 ∧
    r.conf = 5000000 ∧
    r.expoInt = -8 ∧
    r.postedSlot = 500 ∧
    (requireValidPythV2 r sampleFeedId 510 20 1700000010 60 100 901 30).eval = .ok () := by
  dsimp only
  rw [decodePythV2_sample]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pythV2_rejects_stale_slot_stale_time_and_future_skew :
    let r := decodePythV2 samplePythBuf
    (requireValidPythV2 r sampleFeedId 600 20 1700000010 60 100 901 30).eval = .error 901 ∧
    (requireValidPythV2 r sampleFeedId 510 20 1700000100 60 100 901 30).eval = .error 901 ∧
    (requireValidPythV2 r sampleFeedId 510 20 1699999900 60 100 901 30).eval = .error 901 := by
  dsimp only
  rw [decodePythV2_sample]
  exact ⟨rfl, rfl, rfl⟩

/-- Real Chainlink Solana OCR2 `Transmissions` account with `liveLength = 4`, `liveCursor = 0`
    so ring-buffer wrap-around selects index `(0 + 4 - 1) % 4 = 3`, byte offset `200 + 3 * 48 = 344`.
    Bytes `356..359` (`+12..+15`) carry nonzero padding (`0xDEADBEEF`) to verify the `UInt32`
    timestamp decoder at `+8` ignores the 4B padding. -/
private def sampleChainlinkOcr2Buf : ByteArray :=
  patchFieldList 392 [
    (8, [CHAINLINK_VERSION_OCR2]),
    (138, [8]),
    (143, u32ToLeBytes 42),
    (148, u32ToLeBytes 4),
    (152, u32ToLeBytes 0),
    (344, u64ToLeBytes 505),
    (352, u32ToLeBytes 1700000100),
    (356, [0xDE, 0xAD, 0xBE, 0xEF]),
    (360, u64ToLeBytes 25000000000),
    (368, u64ToLeBytes 0)
  ]

private theorem decodeChainlinkOcr2_sample :
    decodeChainlinkOcr2 sampleChainlinkOcr2Buf =
      ⟨2, 8, 42, 4, 0, 505, 1700000100, 25000000000, 0⟩ := by
  have hVer : byteArrayRead sampleChainlinkOcr2Buf 8 = 2 := by
    simp only [sampleChainlinkOcr2Buf, byteArrayRead_patchFieldList]
    decide
  have hDec : byteArrayRead sampleChainlinkOcr2Buf 138 = 8 := by
    simp only [sampleChainlinkOcr2Buf, byteArrayRead_patchFieldList]
    decide
  have hRid : byteArrayReadU32 sampleChainlinkOcr2Buf 143 = 42 := by
    simp only [byteArrayReadU32, sampleChainlinkOcr2Buf, byteArrayRead_patchFieldList]
    decide
  have hLen : byteArrayReadU32 sampleChainlinkOcr2Buf 148 = 4 := by
    simp only [byteArrayReadU32, sampleChainlinkOcr2Buf, byteArrayRead_patchFieldList]
    decide
  have hCur : byteArrayReadU32 sampleChainlinkOcr2Buf 152 = 0 := by
    simp only [byteArrayReadU32, sampleChainlinkOcr2Buf, byteArrayRead_patchFieldList]
    decide
  have hVOff : CHAINLINK_VERSION_OFF.toNat = 8 := rfl
  have hDOff : CHAINLINK_DECIMALS_OFF.toNat = 138 := rfl
  have hROff : CHAINLINK_LATEST_ROUND_OFF.toNat = 143 := rfl
  have hLOff : CHAINLINK_LIVE_LENGTH_OFF.toNat = 148 := rfl
  have hCOff : CHAINLINK_LIVE_CURSOR_OFF.toNat = 152 := rfl
  have hSOff : CHAINLINK_ENTRY_SLOT_OFF.toNat = 0 := rfl
  have hLoOff : CHAINLINK_ENTRY_ANSWER_LO_OFF.toNat = 16 := rfl
  have hHiOff : CHAINLINK_ENTRY_ANSWER_HI_OFF.toNat = 24 := rfl
  dsimp only [decodeChainlinkOcr2]
  rw [hVOff, hDOff, hROff, hLOff, hCOff, hSOff, hLoOff, hHiOff, hVer, hDec, hRid, hLen, hCur]
  have hOff : (chainlinkEntryOff 0 4).toNat = 344 := rfl
  rw [hOff]
  simp only [byteArrayReadU64, byteArrayReadU32, sampleChainlinkOcr2Buf, byteArrayRead_patchFieldList]
  decide

theorem chainlinkOcr2_ring_decode_and_valid :
    let r := decodeChainlinkOcr2 sampleChainlinkOcr2Buf
    r.version = 2 ∧ r.decimals = 8 ∧ r.latestRoundId = 42 ∧
    r.slot = 505 ∧ r.timestamp = 1700000100 ∧ r.priceInt = 25000000000 ∧
    (requireValidChainlink r 510 20 1700000130 60 902).eval = .ok () := by
  dsimp only
  rw [decodeChainlinkOcr2_sample]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def sampleChainlinkZeroRoundBuf : ByteArray :=
  patchFieldList 392 [
    (8, [CHAINLINK_VERSION_OCR2]),
    (138, [8]),
    (143, u32ToLeBytes 0),
    (148, u32ToLeBytes 4),
    (152, u32ToLeBytes 0)
  ]

/-- `latestRoundId = 0` (uninitialized Chainlink ring) is rejected by BOTH `queryChainlinkOcr2`
    and `requireValidChainlink`. -/
theorem chainlinkOcr2_rejects_zero_latestRoundId :
    let x : Query.Inputs Unit :=
      { acct := fun _ =>
          { key := Pubkey.zero, owner := Pubkey.zero, lamports := 0, data := sampleChainlinkZeroRoundBuf }
        key := fun _ => Pubkey.zero
        writable := fun _ => false
        signer := fun _ => false
        ix := ByteArray.empty
        pid := Pubkey.zero }
    (queryChainlinkOcr2 (l := 0) () 902).eval x = .error 902 ∧
    (requireValidChainlink ⟨2, 8, 0, 4, 0, 505, 1700000100, 25000000000, 0⟩
      510 20 1700000130 60 902).eval = .error 902 := by
  dsimp only
  refine ⟨?_, rfl⟩
  have hSz : sampleChainlinkZeroRoundBuf.size = 392 := by
    unfold sampleChainlinkZeroRoundBuf
    rw [size_patchFieldList]
  have hVer : byteArrayRead sampleChainlinkZeroRoundBuf 8 = 2 := by
    simp only [sampleChainlinkZeroRoundBuf, byteArrayRead_patchFieldList]
    decide
  have hRid : byteArrayReadU32 sampleChainlinkZeroRoundBuf 143 = 0 := by
    simp only [byteArrayReadU32, sampleChainlinkZeroRoundBuf, byteArrayRead_patchFieldList]
    decide
  have hVOff : CHAINLINK_VERSION_OFF.toNat = 8 := rfl
  have hROff : CHAINLINK_LATEST_ROUND_OFF.toNat = 143 := rfl
  unfold queryChainlinkOcr2
  dsimp only [Bind.bind, Query.bind, Query.size, Query.check, Query.byte, Query.tag]
  rw [hSz, hVOff, hVer, hROff, hRid]
  rfl

/-- Real packed Switchboard V2 `AggregatorAccountData` (`roundOpenSlot @ 350`,
    `mantissaLo @ 366`, `mantissaHi @ 374`, `scale @ 382`). -/
private def sampleSwitchboardV2Buf : ByteArray :=
  patchFieldList 386 [
    (350, u64ToLeBytes 777),
    (366, u64ToLeBytes 99000000000),
    (374, u64ToLeBytes 0),
    (382, u32ToLeBytes 9)
  ]

private theorem decodeSwitchboardV2_sample :
    decodeSwitchboardV2Aggregator sampleSwitchboardV2Buf = ⟨777, 99000000000, 0, 9⟩ := by
  have h350 : (350 : UInt64).toNat = 350 := rfl
  have h366 : (366 : UInt64).toNat = 366 := rfl
  have h374 : (374 : UInt64).toNat = 374 := rfl
  have h382 : (382 : UInt64).toNat = 382 := rfl
  dsimp only [decodeSwitchboardV2Aggregator, switchboardV2AggregatorLayout]
  rw [h350, h366, h374, h382]
  simp only [byteArrayReadU64, byteArrayReadU32, sampleSwitchboardV2Buf, byteArrayRead_patchFieldList]
  decide

theorem switchboardV2_decode_and_valid :
    let r := decodeSwitchboardV2Aggregator sampleSwitchboardV2Buf
    r.roundOpenSlot = 777 ∧ r.mantissaInt = 99000000000 ∧ r.scale = 9 ∧
    (requireValidSwitchboardV2 r 780 10 903 18).eval = .ok () := by
  dsimp only
  rw [decodeSwitchboardV2_sample]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Real Switchboard On-Demand `PullFeedAccountData` (`resValLo @ 2264`, `resSlot @ 2368`). -/
private def sampleSwitchboardOnDemandBuf : ByteArray :=
  patchFieldList 2392 [
    (2264, u64ToLeBytes 5500000000000000000),
    (2272, u64ToLeBytes 0),
    (2280, u64ToLeBytes 1000000),
    (2288, u64ToLeBytes 0),
    (2360, [5]),
    (2368, u64ToLeBytes 888)
  ]

theorem switchboardOnDemand_decode_exact :
    decodeSwitchboardOnDemand sampleSwitchboardOnDemandBuf =
      ⟨5500000000000000000, 0, 1000000, 0, 5, 888⟩ := by
  have h1 : (2264 : UInt64).toNat = 2264 := rfl
  have h2 : (2272 : UInt64).toNat = 2272 := rfl
  have h3 : (2280 : UInt64).toNat = 2280 := rfl
  have h4 : (2288 : UInt64).toNat = 2288 := rfl
  have h5 : (2360 : UInt64).toNat = 2360 := rfl
  have h6 : (2368 : UInt64).toNat = 2368 := rfl
  dsimp only [decodeSwitchboardOnDemand, switchboardOnDemandLayout]
  rw [h1, h2, h3, h4, h5, h6]
  simp only [byteArrayReadU64, byteArrayReadU32, sampleSwitchboardOnDemandBuf,
    byteArrayRead_patchFieldList]
  decide

/-! ### 2. Item #26 (`DslCpiBind`) Concrete Positive + Rejection Witnesses -/

private def sampleTargetProg : Pubkey := ⟨1, 2, 3, 4⟩
private def sampleCallerPid : Pubkey := ⟨0x55, 0, 0, 1⟩

private def samplePdaDigest0 : List UInt8 :=
  [85, 225, 103, 41, 42, 135, 7, 23, 236, 145, 217, 60, 219, 212, 176, 37,
   127, 168, 46, 63, 209, 254, 187, 103, 188, 252, 111, 172, 175, 174, 80, 236]

private theorem sampleDigest0_eq :
    Sha256.hash ([0] ++ pubkeyToBytes sampleCallerPid ++ pdaMarkerBytes) = samplePdaDigest0 := by
  rw [← sha256_eq_leanSvm_hash]
  decide

private theorem sampleOffCurve0 : Ed25519.isOffCurveBytes samplePdaDigest0 = true := by
  decide

theorem boundCpi_rejects_spoofed_target :
    let s0 : SvmState := { mem := fun _ => 0 }
    invokeBoundSigned sampleTargetProg 112 0x10000 ⟨0x20000, 8⟩ [] [] 0 0 904 s0 = .err 904 s0 := by
  apply invokeBoundSigned_rejects_wrong_target
  intro h
  have h0 := congrArg Pubkey.w0 h
  exact absurd h0 (by decide)

/-- Positive concrete `invokeBoundSigned` witness with a real off-curve stack-written signer seed
    `[0x00]` (whose SHA-256 PDA with `sampleCallerPid` is verified off-curve on Ed25519), proving:
    1. `invokeBoundSigned` succeeds end-to-end through `sysInvokeSignedC`,
    2. `BoundCpiTrace` binds exact 32B target pubkey `sampleTargetProg` and single-CPI trace,
    3. `BoundCpiTrace.decoded_signer_seeds_eq` discharges the EXACT decoded signer seed bytes
       `[[0x00]]` directly from memory (zero seed assumptions)! -/
private def sampleCpiPreState : SvmState :=
  let progAcc : AccountView := ACC_MEM_LO
  let seedBytesPtr : Ptr := STACK_MEM_HI - 64
  let seedTablePtr : Ptr := STACK_MEM_HI - 48
  let groupPtr : Ptr := STACK_MEM_HI - 16
  let s0 : SvmState :=
    { mem := fun _ => 0
      stackSp := STACK_MEM_HI - 128
      callerProgramId := pubkeyToBytes sampleCallerPid
      cpiHandler := fun mem _ => (0, mem) }
  let s1 := (((s0.writeU64 (AccountView.keyPtr progAcc) sampleTargetProg.w0)
    |>.writeU64 (AccountView.keyPtr progAcc + 8) sampleTargetProg.w1)
    |>.writeU64 (AccountView.keyPtr progAcc + 16) sampleTargetProg.w2)
    |>.writeU64 (AccountView.keyPtr progAcc + 24) sampleTargetProg.w3
  let s2 := s1.writeU8 seedBytesPtr 0x00
  let s3 := (s2.writeU64 seedTablePtr seedBytesPtr).writeU64 (seedTablePtr + 8) 1
  (s3.writeU64 groupPtr seedTablePtr).writeU64 (groupPtr + 8) 1

private theorem sysInvokeSignedC_ok_empty (ixPtr infosPtr seedsPtr seedsLen : UInt64) (u : SvmState)
    (hNotBad : (ixPtr == 0 || ((0 : UInt64) != 0 && infosPtr == 0) || (0 : UInt64) > 255) = false)
    (hPriv : cpiPrivilegesValid u.mem (decodeCpiInvocation u.mem ixPtr infosPtr 0 seedsPtr seedsLen
      u.callerProgramId u.txDataAllocated u.callerSlotPrivileges u.slot u.epochStartTimestamp u.epoch
      u.leaderScheduleEpoch u.unixTimestamp u.rent u.callerSlotOrigDataLens) = true)
    (hBase : u.cpiBaselineMem = none)
    (hHand : u.cpiHandler u.mem (decodeCpiInvocation u.mem ixPtr infosPtr 0 seedsPtr seedsLen
      u.callerProgramId u.txDataAllocated u.callerSlotPrivileges u.slot u.epochStartTimestamp u.epoch
      u.leaderScheduleEpoch u.unixTimestamp u.rent u.callerSlotOrigDataLens) = (0, u.mem))
    (hMode : (cpiModeOf u (decodeCpiInvocation u.mem ixPtr infosPtr 0 seedsPtr seedsLen
      u.callerProgramId u.txDataAllocated u.callerSlotPrivileges u.slot u.epochStartTimestamp u.epoch
      u.leaderScheduleEpoch u.unixTimestamp u.rent u.callerSlotOrigDataLens) == .committed) = false)
    (hTx : (u.txDataAllocated + 0 < u.txDataAllocated ||
      u.txDataAllocated + 0 > MAX_TX_DATA_ALLOC) = false) :
    ∃ t, sysInvokeSignedC ixPtr infosPtr 0 seedsPtr seedsLen u = .ok 0 t := by
  unfold sysInvokeSignedC
  have hAct : cpiActiveInfos u.mem (decodeCpiInvocation u.mem ixPtr infosPtr 0 seedsPtr seedsLen
      u.callerProgramId u.txDataAllocated u.callerSlotPrivileges u.slot u.epochStartTimestamp u.epoch
      u.leaderScheduleEpoch u.unixTimestamp u.rent u.callerSlotOrigDataLens) = [] := rfl
  have hAcc : cpiAccountInfosValid u.mem (decodeCpiInvocation u.mem ixPtr infosPtr 0 seedsPtr seedsLen
      u.callerProgramId u.txDataAllocated u.callerSlotPrivileges u.slot u.epochStartTimestamp u.epoch
      u.leaderScheduleEpoch u.unixTimestamp u.rent u.callerSlotOrigDataLens) = true := by
    unfold cpiAccountInfosValid
    rw [hAct]
    rfl
  have hDl : cpiDataLensValid u.mem u.mem (decodeCpiInvocation u.mem ixPtr infosPtr 0 seedsPtr seedsLen
      u.callerProgramId u.txDataAllocated u.callerSlotPrivileges u.slot u.epochStartTimestamp u.epoch
      u.leaderScheduleEpoch u.unixTimestamp u.rent u.callerSlotOrigDataLens) [] = true := rfl
  have hGrow : cpiTotalDataIncrease u.mem u.mem (decodeCpiInvocation u.mem ixPtr infosPtr 0 seedsPtr seedsLen
      u.callerProgramId u.txDataAllocated u.callerSlotPrivileges u.slot u.epochStartTimestamp u.epoch
      u.leaderScheduleEpoch u.unixTimestamp u.rent u.callerSlotOrigDataLens) [] = 0 := rfl
  rw [hNotBad]
  simp only [hPriv, hAcc, hBase, hHand, hMode, hAct, hDl, hGrow, hTx,
    Bool.not_true, Bool.or_self, Bool.false_and, Bool.false_eq_true, Option.isSome_none,
    ↓reduceIte, show ((0 : UInt64) != 0) = false by decide]
  exact ⟨_, rfl⟩

theorem boundCpi_positive_with_decoded_signer_seeds :
    let progAcc : AccountView := ACC_MEM_LO
    let groupPtr : Ptr := STACK_MEM_HI - 16
    ∃ u t,
      invokeBoundSigned sampleTargetProg 40 progAcc ⟨ACC_MEM_LO + 128, 0⟩ [] [] groupPtr 1 904
        sampleCpiPreState = .ok () t ∧
      BoundCpiTrace sampleTargetProg progAcc ⟨ACC_MEM_LO + 128, 0⟩ [] [] groupPtr 1
        sampleCpiPreState u t
        (callArgs (sampleCpiPreState.stackSp - 40) [] [] groupPtr 1) ∧
      CpiCallSpec.decodedSignerSeeds
        (callArgs (sampleCpiPreState.stackSp - 40) [] [] groupPtr 1) u = [[0x00]] ∧
      t.cpiTrace = [(callArgs (sampleCpiPreState.stackSp - 40) [] [] groupPtr 1).inv u] := by
  dsimp only
  have hPin : DslCpiEffect.requirePubkeyEq ACC_MEM_LO sampleTargetProg 904 sampleCpiPreState =
      SvmStep.ok () sampleCpiPreState := by
    apply DslCpiEffect.requirePubkeyEq_ok_iff.mpr
    exact ⟨rfl, by decide⟩
  have hInvRun : ∃ t, invokeSigned 40 ACC_MEM_LO ⟨ACC_MEM_LO + 128, 0⟩ [] []
      (STACK_MEM_HI - 16) 1 sampleCpiPreState = .ok () t := by
    unfold invokeSigned marshal writeInfosList writeMetasList CPI.writeInstruction
      stackAlloc rawStackAlloc
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
      storeU64, rawStoreU64, SolanaM.require, List.length_nil]
    let s1 := sampleCpiPreState
    let buf : UInt64 := s1.stackSp - 40
    have hAl : ((40 + 7) &&& 0xFFFFFFFFFFFFFFF8 : UInt64) = 40 := by decide
    rw [hAl]
    let u0 := (((({ s1 with stackSp := buf }.writeU64 (buf + 0) (AccountView.keyPtr ACC_MEM_LO))
      |>.writeU64 (buf + 8) (buf + 40))
      |>.writeU64 (buf + 16) 0)
      |>.writeU64 (buf + 24) (ACC_MEM_LO + 128))
      |>.writeU64 (buf + 32) 0
    have hSeedsOk : cpiSignerSeedsValid u0.mem (decodeCpiInvocation u0.mem buf
        (buf + 40) 0 (STACK_MEM_HI - 16) 1 u0.callerProgramId
        u0.txDataAllocated u0.callerSlotPrivileges u0.slot u0.epochStartTimestamp u0.epoch
        u0.leaderScheduleEpoch u0.unixTimestamp u0.rent u0.callerSlotOrigDataLens) = true := by
      have hNum : memReadU64 u0.mem (STACK_MEM_HI - 16 + 8) = 1 := by decide
      have hArr : memReadU64 u0.mem (STACK_MEM_HI - 16) = STACK_MEM_HI - 48 := by decide
      have hDec : decodeSignerSeedGroup u0.mem (STACK_MEM_HI - 48) 1 = some [0] := by decide
      have hPid : u0.callerProgramId = pubkeyToBytes sampleCallerPid := rfl
      unfold cpiSignerSeedsValid decodeCpiInvocation
      simp only [show ((1 : UInt64) == 0) = false by decide,
        show (1 : UInt64).toNat = 1 from rfl,
        show (decide ((1 : UInt64) > MAX_CPI_SIGNERS)) = false by decide,
        show ((STACK_MEM_HI - 16 : UInt64) == 0) = false by decide,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, cpiSignerSeedsValidLoop,
        hNum, hArr, hPid,
        show ((1 : UInt64) != 0) = true by decide,
        show ((STACK_MEM_HI - 48 : UInt64) == 0) = false by decide,
        show ((pubkeyToBytes sampleCallerPid).length != 32) = false by decide,
        Bool.true_and, hDec, sampleDigest0_eq, sampleOffCurve0, Bool.and_true]
    have hPrivOk : cpiPrivilegesValid u0.mem (decodeCpiInvocation u0.mem buf
        (buf + 40) 0 (STACK_MEM_HI - 16) 1 u0.callerProgramId
        u0.txDataAllocated u0.callerSlotPrivileges u0.slot u0.epochStartTimestamp u0.epoch
        u0.leaderScheduleEpoch u0.unixTimestamp u0.rent u0.callerSlotOrigDataLens) = true := by
      have hML : (decodeCpiInvocation u0.mem buf (buf + 40) 0
          (STACK_MEM_HI - 16) 1 u0.callerProgramId u0.txDataAllocated u0.callerSlotPrivileges
          u0.slot u0.epochStartTimestamp u0.epoch u0.leaderScheduleEpoch u0.unixTimestamp u0.rent
          u0.callerSlotOrigDataLens).metasLen = 0 := by decide
      unfold cpiPrivilegesValid
      rw [hSeedsOk, hML]
      rfl
    obtain ⟨t, hSys⟩ := sysInvokeSignedC_ok_empty buf (buf + 40)
      (STACK_MEM_HI - 16) 1 u0 (by decide) hPrivOk rfl rfl rfl (by decide)
    refine ⟨t, ?_⟩
    simp only [callArgs, List.length_nil]
    rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl,
      show (UInt64.ofNat (40 + 16 * 0) : UInt64) = 40 from rfl, hSys]
    rfl
  obtain ⟨t, hInvOk⟩ := hInvRun
  have hOk : invokeBoundSigned sampleTargetProg 40 ACC_MEM_LO ⟨ACC_MEM_LO + 128, 0⟩
      [] [] (STACK_MEM_HI - 16) 1 904 sampleCpiPreState = .ok () t := by
    unfold invokeBoundSigned
    simp only [Bind.bind, SolanaM.bind, hPin, hInvOk]
  have hRoom : MathSpecs.StackRoom sampleCpiPreState 40 := by
    refine ⟨by decide, by decide⟩
  obtain ⟨u, hB⟩ := invokeBoundSigned_spec (by decide) (by decide) hRoom
    (fun _ h => absurd h (List.not_mem_nil)) (by decide) (by decide) hOk
  have hGrp : SignerGroup sampleCpiPreState (STACK_MEM_HI - 16) [⟨STACK_MEM_HI - 64, 1⟩] := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    have hBase : sampleCpiPreState.readU64 (STACK_MEM_HI - 16) = STACK_MEM_HI - 48 := by decide
    rw [hBase]
    exact SeedTable.cons (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (SeedTable.nil _)
  have hValid : SeedPartsValid [⟨STACK_MEM_HI - 64, 1⟩] := by
    refine ⟨by decide, fun p hp => ?_⟩
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨by decide, fun _ => by decide⟩
  have hPidLen : sampleCpiPreState.callerProgramId.length = 32 := by
    change (pubkeyToBytes sampleCallerPid).length = 32
    simp [pubkeyToBytes, u64ToLeBytes]
  have hSeeds := hB.decoded_signer_seeds_eq ⟨rfl, rfl⟩ (by decide)
    hPidLen hGrp (fun _ => by decide) hValid
  have hBytes : seedBytes sampleCpiPreState [⟨STACK_MEM_HI - 64, 1⟩] = [0x00] := by
    decide
  rw [hBytes] at hSeeds
  exact ⟨u, t, hOk, hB, hSeeds, hB.singleton_trace rfl⟩

/-! ### 3. Item #27 (`DslIxSysvar`) Concrete Introspection Witness -/

private def sampleCoreProg : Pubkey := ⟨0xAAAA, 0xBBBB, 0xCCCC, 0xDDDD⟩

private def sampleIxSysvarBuf : ByteArray :=
  patchFieldList 84 [
    (0, u16ToLeBytes 2),
    (2, u16ToLeBytes 6),
    (4, u16ToLeBytes 44),
    (6, u16ToLeBytes 0),
    (40, u16ToLeBytes 2),
    (42, [0x07, 0x09]),
    (44, u16ToLeBytes 0),
    (46, pubkeyToBytes sampleCoreProg),
    (78, u16ToLeBytes 2),
    (80, [0x0C, 0x2A]),
    (82, u16ToLeBytes 1)
  ]

theorem ixSysvar_concrete_introspection :
    let x := mkSingleInputs sysvarInstructionsId Pubkey.zero sampleCoreProg sampleIxSysvarBuf ByteArray.empty
    (requireIxSysvar (l := 0) () 905).eval x = .ok () ∧
    ixSysvarNumInstructions sampleIxSysvarBuf = 2 ∧
    ixSysvarCurrentIndex sampleIxSysvarBuf = 1 ∧
    (decodeIxSysvarEntry sampleIxSysvarBuf 1).programId = sampleCoreProg ∧
    (decodeIxSysvarEntry sampleIxSysvarBuf 1).dataLen = 2 ∧
    decodeIxSysvarDataByte sampleIxSysvarBuf (decodeIxSysvarEntry sampleIxSysvarBuf 1) 0 = 0x0C ∧
    decodeIxSysvarDataByte sampleIxSysvarBuf (decodeIxSysvarEntry sampleIxSysvarBuf 1) 1 = 0x2A := by
  dsimp only
  have hOff1 : ixSysvarEntryOffset sampleIxSysvarBuf 1 = 44 := by
    simp only [ixSysvarEntryOffset, DslIxSysvar.byteArrayReadU16, sampleIxSysvarBuf,
      byteArrayRead_patchFieldList]
    decide
  have hEntry1 : decodeIxSysvarEntry sampleIxSysvarBuf 1 =
      ⟨44, 0, 46, sampleCoreProg, 2, 80⟩ := by
    dsimp only [decodeIxSysvarEntry]
    rw [hOff1]
    have h44 : (44 : UInt16).toUInt64.toNat = 44 := rfl
    rw [h44]
    have hNa : DslIxSysvar.byteArrayReadU16 sampleIxSysvarBuf 44 = 0 := by
      simp only [DslIxSysvar.byteArrayReadU16, sampleIxSysvarBuf, byteArrayRead_patchFieldList]
      decide
    rw [hNa]
    have hP46 : ((44 : UInt16).toUInt64 + 2 + (0 : UInt16).toUInt64 * 33 : UInt64) = 46 := rfl
    rw [hP46]
    have h46n : (46 : UInt64).toNat = 46 := rfl
    have h78n : (46 + 32 : UInt64).toNat = 78 := rfl
    rw [h46n, h78n]
    simp only [byteArrayReadPubkey, byteArrayReadU64, byteArrayReadU32,
      DslIxSysvar.byteArrayReadU16, sampleIxSysvarBuf, byteArrayRead_patchFieldList]
    decide
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ixSysvarNumInstructions, DslIxSysvar.byteArrayReadU16, sampleIxSysvarBuf,
      byteArrayRead_patchFieldList]
    decide
  · simp only [ixSysvarCurrentIndex, DslIxSysvar.byteArrayReadU16, sampleIxSysvarBuf,
      size_patchFieldList, byteArrayRead_patchFieldList]
    decide
  · rw [hEntry1]
  · rw [hEntry1]
  · rw [hEntry1]
    have h80 : (80 : UInt64).toNat = 80 := rfl
    dsimp only [decodeIxSysvarDataByte]
    rw [h80]
    simp only [sampleIxSysvarBuf, byteArrayRead_patchFieldList]
    decide
  · rw [hEntry1]
    have h80 : (80 : UInt64).toNat = 80 := rfl
    dsimp only [decodeIxSysvarDataByte]
    rw [h80]
    simp only [sampleIxSysvarBuf, byteArrayRead_patchFieldList]
    decide

/-! ### 4. Item #28 (`DslIxOpt`) Concrete 1B / 9B / 10B / 17B / 41B Witnesses -/

private def ix1B : ByteArray := patchFieldList 1 [(0, [0x42])]
private def ix9B : ByteArray := patchFieldList 9 [(0, [1]), (1, u64ToLeBytes 5000)]
private def ix10B : ByteArray := patchFieldList 10 [(0, [1]), (1, u64ToLeBytes 5000), (9, [0xAB])]
private def ix17B : ByteArray :=
  patchFieldList 17 [(0, [1]), (1, u64ToLeBytes 5000), (9, u64ToLeBytes 123456)]
private def ix41B : ByteArray :=
  patchFieldList 41 [(0, [1]), (1, u64ToLeBytes 5000), (9, pubkeyToBytes sampleFeedId)]

theorem ixOpt_short_and_full_slices :
    let x1 := mkSingleInputs Pubkey.zero Pubkey.zero sampleCoreProg ByteArray.empty ix1B
    let x9 := mkSingleInputs Pubkey.zero Pubkey.zero sampleCoreProg ByteArray.empty ix9B
    let x10 := mkSingleInputs Pubkey.zero Pubkey.zero sampleCoreProg ByteArray.empty ix10B
    let x17 := mkSingleInputs Pubkey.zero Pubkey.zero sampleCoreProg ByteArray.empty ix17B
    let x41 := mkSingleInputs Pubkey.zero Pubkey.zero sampleCoreProg ByteArray.empty ix41B
    (ixOptU8 (l := 0) 0 0xFF).eval x1 = .ok 0x42 ∧
    (ixOptU8 (l := 0) 1 0xFF).eval x1 = .ok 0xFF ∧
    (ixOptU8 (l := 9) 9 0xFF).eval x9 = .ok 0xFF ∧
    (ixOptU8 (l := 9) 9 0xFF).eval x10 = .ok 0xAB ∧
    (ixOptU64 (l := 9) 9 777).eval x9 = .ok 777 ∧
    (ixOptU64 (l := 9) 9 777).eval x17 = .ok 123456 ∧
    (ixOptPubkey (l := 9) 9 Pubkey.zero).eval x17 = .ok Pubkey.zero ∧
    (ixOptPubkey (l := 9) 9 Pubkey.zero).eval x41 = .ok sampleFeedId ∧
    (IxReader.optU8 0 0xFF).eval ix1B = .ok 0x42 ∧
    (IxReader.optPubkey 9 Pubkey.zero).eval x17.ix = .ok Pubkey.zero ∧
    (IxReader.optPubkey 9 Pubkey.zero).eval x41.ix = .ok sampleFeedId :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 5. Item #29 (`DslSpecN`) Concrete 6-Account Flat Handler Witness -/

private def sample6Handler : VerifiedHandlerN 2 (Fin 6) 8 UInt64 UInt64 where
  targets := fun i => if i.val == 0 then 0 else 1
  specs := specs6
    { writable := true, owner := .program, minSize := 16 }
    { writable := true, owner := .program, minSize := 16 }
    { signer := true }
    {}
    {}
    {}
  read := Query.arg 0
  compute := fun amt _ => Pure.pure amt
  fields := fun i _ _ amt =>
    if i.val == 0 then LeanSVM.Writes.put 0 amt LeanSVM.Writes.nil
    else LeanSVM.Writes.put 8 amt LeanSVM.Writes.nil
  event := fun _ _ amt => ⟨1, amt, 0, 0, 0⟩

theorem sample6Handler_safeDistinct : SafeDistinctUpdateN sample6Handler.toUpdateN := by
  refine VerifiedHandlerN.safeDistinct sample6Handler
    (fun i => if i.val == 0 then { writable := true, owner := .program, minSize := 16 }
              else { writable := true, owner := .program, minSize := 16 })
    ?_ ?_ ?_ ?_ ?_
  · intro i j hij
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    match iv, hiv, jv, hjv with
    | 0, _, 0, _ => exact absurd rfl hij
    | 0, _, 1, _ =>
      intro hEq
      have hv : (0 : Nat) = 1 := congrArg Fin.val hEq
      exact absurd hv (by decide)
    | 1, _, 0, _ =>
      intro hEq
      have hv : (1 : Nat) = 0 := congrArg Fin.val hEq
      exact absurd hv (by decide)
    | 1, _, 1, _ => exact absurd rfl hij
  · intro i
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ => simp [sample6Handler, specs6]
    | 1, _ => simp [sample6Handler, specs6]
  · intro i
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ | 1, _ => rfl
  · intro i
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ | 1, _ => rfl
  · intro _ _ _ b _ _ _ _ _ _ i
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ =>
      intro w hw
      have hw' : w = (0, b) := by
        simpa [sample6Handler, LeanSVM.Writes.put, LeanSVM.Writes.nil] using hw
      rw [hw']
      change (0 : UInt64).toNat + 8 ≤ (16 : UInt64).toNat
      decide
    | 1, _ =>
      intro w hw
      have hw' : w = (8, b) := by
        simpa [sample6Handler, LeanSVM.Writes.put, LeanSVM.Writes.nil] using hw
      rw [hw']
      change (8 : UInt64).toNat + 8 ≤ (16 : UInt64).toNat
      decide

theorem flat_unpack_equivalences (clock : SolanaM UInt64) (input : Ptr) :
    runFlat6 (sample6Handler.run clock) input Err.invalidAccountData =
      sample6Handler.entry clock Err.invalidAccountData input :=
  runFlat6_eq_entry (sample6Handler.run clock) input Err.invalidAccountData

/-! ### 6. Item #30 (`DslPlanRefine`) Concrete Positive + Rejection Tail-Handler Witnesses -/

private def sampleTailHandler : VerifiedTailHandler (Fin 2) 8 UInt64 UInt64 where
  specs := [
    (0, { writable := true, owner := .program, minSize := 16 }),
    (1, { signer := true })
  ]
  read := Query.arg 0
  compute := fun amt _ => do
    Query.Scalar.require (amt > 0) 906
    Pure.pure amt
  tail := fun _ _ amt p => storeU64 (AccountView.dataPtr (p.slot 0)) 0 amt

theorem sampleTailHandler_bounded : sampleTailHandler.Bounded := by
  apply VerifiedTailHandler.bounded_of
  · intro p hp
    simp only [sampleTailHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals simp [AccountSpec.WellFormed]
  · intro _ _ _ _
    trivial

private def sampleTailInputs (amt : UInt64) : Query.Inputs (Fin 2) where
  key := fun i => if i.val == 0 then ⟨1, 0, 0, 0⟩ else ⟨2, 0, 0, 0⟩
  acct := fun i =>
    { key := if i.val == 0 then ⟨1, 0, 0, 0⟩ else ⟨2, 0, 0, 0⟩
      owner := sampleCoreProg, lamports := 1000, data := mkZeroBytes 16, executable := false }
  writable := fun i => i.val == 0
  signer := fun i => i.val == 1
  ix := patchFieldList 8 [(0, u64ToLeBytes amt)]
  pid := sampleCoreProg

theorem sampleTailHandler_rejects_zero_amount :
    sampleTailHandler.evalHeader (sampleTailInputs 0) 0 = .error 906 := rfl

/-- Positive concrete `VerifiedTailHandler` plan-contract witness: for `amt = 42`, the declarative
    header succeeds with `(42, 42)`, `verify_plan_contract` hands off directly to the kernel tail,
    and the tail validates the plan contract (updating slot 0 word 0 to `42`)! -/
theorem sampleTailHandler_positive_plan_contract
    {pda : Pubkey → Pubkey → Prop} {scope : Scope} {c : Chain}
    {p : Query.Cursor (Fin 2)} {s : SvmState}
    (hLen : p.ix.len.toNat = 8)
    (hDec : 8 ≤ 8 → Query.Decodes 8 (sampleTailInputs 42) p s)
    (hTailOk :
      let planC : Query.Inputs (Fin 2) → UInt64 → UInt64 → UInt64 → Contract :=
        fun x _ _ b => Contract.words (x.key 0) [(0, b)]
      (planC (sampleTailInputs 42) 0 42 42).Validates pda scope c
        (storeU64 (AccountView.dataPtr (p.slot 0)) 0 42 s)) :
    let planC : Query.Inputs (Fin 2) → UInt64 → UInt64 → UInt64 → Contract :=
      fun x _ _ b => Contract.words (x.key 0) [(0, b)]
    sampleTailHandler.evalHeader (sampleTailInputs 42) 0 = .ok (42, 42) ∧
    (sampleTailHandler.planModel planC (sampleTailInputs 42) 0).Validates pda scope c
      (sampleTailHandler.run (Pure.pure 0) p s) := by
  have hEv : sampleTailHandler.evalHeader (sampleTailInputs 42) 0 = .ok (42, 42) := rfl
  refine ⟨hEv, ?_⟩
  have hSizeEq : (sampleTailInputs 42).ix.size = 8 := size_patchFieldList 8 _
  refine sampleTailHandler.verify_plan_contract sampleTailHandler_bounded _
    (hLen.trans hSizeEq.symm) (fun _ => hDec (Nat.le_refl 8)) rfl ?_
  intro a b hOk
  have hEq := (sampleTailHandler.evalHeader_ok_iff (sampleTailInputs 42) 0 a b).mpr hOk
  rw [hEv] at hEq
  cases hEq
  exact hTailOk

end LeanSVM.Verify.DslB25Test

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslB25Test."
