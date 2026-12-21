import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.DslFeeds
import LeanSVM.Verify.DslCpiBind
import LeanSVM.Verify.DslIxSysvar
import LeanSVM.Verify.DslIxOpt
import LeanSVM.Verify.DslSpecN
import LeanSVM.Verify.DslPlanRefine
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslB25Test

Concrete, non-vacuous unit & execution tests covering `lean-svm#128` Blockers `#25..#30`
(`#31` is verified in `LeanSVM.Svm.CheckerTest`):
1. **#25 (`DslFeeds`)**: Concrete Pyth V2 (`PriceUpdateV2`), Chainlink, and Switchboard `ByteArray`
   decoders + positive validity and stale-slot rejection witnesses.
2. **#26 (`DslCpiBind`)**: Concrete `invokeBoundSigned_rejects_wrong_target` witness proving
   mismatched 32B target pubkey rejects before invoking any CPI.
3. **#27 (`DslIxSysvar`)**: Concrete serialized Solana Instructions sysvar buffer (2 instructions,
   `currentIndex = 1`) decoded cleanly via `decodeIxSysvarEntry` & `requireIxSysvar`.
4. **#28 (`DslIxOpt`)**: Concrete 9-byte vs 10-byte vs 17-byte Deposit/Withdraw instruction payloads
   decoded via `ixOptU64`, `ixOptU8`, and `IxReader.optU8`/`IxReader.optU64` (present & defaulted).
5. **#29 (`DslSpecN`)**: Concrete 6-account flat handler using `unpack6`, `specs6`, `runFlat6`, and
   `VerifiedHandlerN.safeDistinct`.
6. **#30 (`DslPlanRefine`)**: Concrete `VerifiedTailHandler` pairing a declarative DSL header with
   a hand-written kernel tail (`storeU64`), proving exact header-failure rejection and boundedness.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslB25Test

open LeanSVM LeanSVM.Svm.WitnessKit LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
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

/-! ### 1. Item #25 (`DslFeeds`) Concrete Witnesses -/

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
    (requireValidPythV2 r sampleFeedId 510 20 100 901).eval = .ok () := by
  dsimp only
  rw [decodePythV2_sample]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pythV2_rejects_stale_slot :
    let r := decodePythV2 samplePythBuf
    (requireValidPythV2 r sampleFeedId 600 20 100 901).eval = .error 901 := by
  dsimp only
  rw [decodePythV2_sample]
  rfl

private def sampleChainlinkBuf : ByteArray :=
  patchFieldList 232 [
    (138, [8]),
    (192, u64ToLeBytes 42),
    (200, u64ToLeBytes 1700000100),
    (216, u64ToLeBytes 25000000000),
    (224, u64ToLeBytes 0)
  ]

private theorem decodeChainlink_sample :
    decodeChainlink sampleChainlinkBuf = ⟨42, 1700000100, 25000000000, 0, 8⟩ := by
  have h192 : (192 : UInt64).toNat = 192 := rfl
  have h200 : (200 : UInt64).toNat = 200 := rfl
  have h216 : (216 : UInt64).toNat = 216 := rfl
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have h138 : (138 : UInt64).toNat = 138 := rfl
  dsimp only [decodeChainlink, chainlinkDefaultLayout]
  rw [h192, h200, h216, h224, h138]
  simp only [sampleChainlinkBuf, byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
  decide

theorem chainlink_decode_and_valid :
    let r := decodeChainlink sampleChainlinkBuf
    r.round = 42 ∧ r.timestamp = 1700000100 ∧ r.decimals = 8 ∧
    r.priceInt = 25000000000 ∧
    (requireValidChainlink r 1700000130 60 902).eval = .ok () := by
  dsimp only
  rw [decodeChainlink_sample]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def sampleSwitchboardBuf : ByteArray :=
  patchFieldList 36 [
    (8, u64ToLeBytes 99000000000),
    (16, u64ToLeBytes 0),
    (24, u32ToLeBytes 9),
    (28, u64ToLeBytes 777)
  ]

private theorem decodeSwitchboard_sample :
    decodeSwitchboard sampleSwitchboardBuf = ⟨99000000000, 0, 9, 777⟩ := by
  simp only [decodeSwitchboard, sampleSwitchboardBuf,
    byteArrayReadU64, byteArrayReadU32, byteArrayRead_patchFieldList]
  decide

theorem switchboard_decode_and_valid :
    let r := decodeSwitchboard sampleSwitchboardBuf
    r.mantissaInt = 99000000000 ∧ r.scale = 9 ∧ r.slot = 777 ∧
    (requireValidSwitchboard r 780 10 903 18).eval = .ok () := by
  dsimp only
  rw [decodeSwitchboard_sample]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### 2. Item #26 (`DslCpiBind`) Concrete Wrong-Target Rejection Witness -/

theorem boundCpi_rejects_spoofed_target :
    let targetProg : Pubkey := ⟨1, 2, 3, 4⟩
    let s0 : SvmState := { mem := fun _ => 0 }
    invokeBoundSigned targetProg 112 0x10000 ⟨0x20000, 8⟩ [] [] 0 0 904 s0 = .err 904 s0 := by
  apply invokeBoundSigned_rejects_wrong_target
  intro h
  have h0 := congrArg Pubkey.w0 h
  exact absurd h0 (by decide)

/-! ### 3. Item #27 (`DslIxSysvar`) Concrete Introspection Witness -/

private def sampleCoreProg : Pubkey := ⟨0xAAAA, 0xBBBB, 0xCCCC, 0xDDDD⟩

/-- Minimal valid 2-instruction Instructions sysvar buffer (`numInstructions = 2`, `currentIndex = 1`). -/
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

/-! ### 4. Item #28 (`DslIxOpt`) Concrete 9B vs 10B vs 17B Deposit/Withdraw Witnesses -/

private def ix9B : ByteArray :=
  patchFieldList 9 [(0, [1]), (1, u64ToLeBytes 5000)]

private def ix17B : ByteArray :=
  patchFieldList 17 [(0, [1]), (1, u64ToLeBytes 5000), (9, u64ToLeBytes 123456)]

private def ix10B : ByteArray :=
  patchFieldList 10 [(0, [1]), (1, u64ToLeBytes 5000), (9, [0xAB])]

private def ix1B : ByteArray :=
  patchFieldList 1 [(0, [0x42])]

theorem ixOpt_9B_uses_defaults_and_17B_reads_trailing :
    let x9 := mkSingleInputs Pubkey.zero Pubkey.zero sampleCoreProg ByteArray.empty ix9B
    let x17 := mkSingleInputs Pubkey.zero Pubkey.zero sampleCoreProg ByteArray.empty ix17B
    let x10 := mkSingleInputs Pubkey.zero Pubkey.zero sampleCoreProg ByteArray.empty ix10B
    (ixOptU64 (l := 9) 9 777).eval x9 = .ok 777 ∧
    (ixOptU64 (l := 9) 9 777).eval x17 = .ok 123456 ∧
    (ixOptU8 (l := 9) 9 0xFF).eval x9 = .ok 0xFF ∧
    (ixOptU8 (l := 9) 9 0xFF).eval x10 = .ok 0xAB ∧
    (IxReader.optU8 0 0xFF).eval ix1B = .ok 0x42 ∧
    (IxReader.optU8 1 0xFF).eval ix1B = .ok 0xFF ∧
    (IxReader.optU64 9 777).eval ix9B = .ok 777 ∧
    (IxReader.optU64 9 777).eval ix17B = .ok 123456 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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

/-! ### 6. Item #30 (`DslPlanRefine`) Concrete Hybrid Tail-Handler Witness -/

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

theorem sampleTailHandler_rejects_zero_amount :
    let x : Query.Inputs (Fin 2) :=
      { key := fun i => if i.val == 0 then ⟨1, 0, 0, 0⟩ else ⟨2, 0, 0, 0⟩
        acct := fun i =>
          { key := if i.val == 0 then ⟨1, 0, 0, 0⟩ else ⟨2, 0, 0, 0⟩
            owner := sampleCoreProg, lamports := 1000, data := mkZeroBytes 16, executable := false }
        writable := fun i => i.val == 0
        signer := fun i => i.val == 1
        ix := mkZeroBytes 8
        pid := sampleCoreProg }
    sampleTailHandler.evalHeader x 0 = .error 906 := rfl

end LeanSVM.Verify.DslB25Test

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslB25Test."
