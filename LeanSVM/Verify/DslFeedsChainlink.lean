import LeanSVM.Verify.DslFeeds
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslFeedsChainlink

Chainlink Solana OCR2 `Transmissions` ring-buffer decoder (part of `lean-svm#128` Item `#25`),
matching both Solana Chainlink Store and `Percolator/OracleAdapter.lean` exact wire offsets:
- `headerTotal = 200` (8B Anchor discriminator + 192B header), `entrySize = 48` (`sizeof(Transmission)`)
- `version == 2` (`@ 8`), `decimals` (`@ 138`), `latestRoundId` u32 (`@ 143`, must be `≠ 0`),
  `liveLength` u32 (`@ 148`, must be `> 0`), `liveCursor` u32 (`@ 152`)
- Latest ring-buffer entry index `(liveCursor + liveLength - 1) % liveLength`, byte offset
  `200 + idx * 48`, reading `slot` u64 (`+0`), `timestamp` u32 (`+8`, widened to `UInt64`,
  ignoring the 4B padding at `+12..+15`), `answer` i128 (`+16/+24`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslFeeds

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.AccountView

abbrev CHAINLINK_HEADER_TOTAL        : UInt64 := 200
abbrev CHAINLINK_ENTRY_SIZE          : UInt64 := 48
abbrev CHAINLINK_VERSION_OFF         : UInt64 := 8
abbrev CHAINLINK_VERSION_OCR2        : UInt8  := 2
abbrev CHAINLINK_DECIMALS_OFF        : UInt64 := 138
abbrev CHAINLINK_LATEST_ROUND_OFF    : UInt64 := 143
abbrev CHAINLINK_LIVE_LENGTH_OFF     : UInt64 := 148
abbrev CHAINLINK_LIVE_CURSOR_OFF     : UInt64 := 152
abbrev CHAINLINK_ENTRY_SLOT_OFF      : UInt64 := 0
abbrev CHAINLINK_ENTRY_TIMESTAMP_OFF : UInt64 := 8
abbrev CHAINLINK_ENTRY_ANSWER_LO_OFF : UInt64 := 16
abbrev CHAINLINK_ENTRY_ANSWER_HI_OFF : UInt64 := 24

/-- Latest ring-buffer transmission index `(liveCursor + liveLength - 1) % liveLength`. -/
@[inline] def chainlinkRingIndex (liveCursor liveLength : UInt32) : UInt64 :=
  (liveCursor.toUInt64 + liveLength.toUInt64 - 1) % liveLength.toUInt64

theorem chainlinkRingIndex_lt {liveCursor liveLength : UInt32} (hPos : 0 < liveLength.toNat) :
    (chainlinkRingIndex liveCursor liveLength).toNat < liveLength.toNat := by
  unfold chainlinkRingIndex
  rw [UInt64.toNat_mod, UInt32.toNat_toUInt64]
  exact Nat.mod_lt _ hPos

/-- Byte offset of the latest 48B `Transmission` entry inside the Chainlink OCR2 account. -/
@[inline] def chainlinkEntryOff (liveCursor liveLength : UInt32) : UInt64 :=
  CHAINLINK_HEADER_TOTAL + chainlinkRingIndex liveCursor liveLength * CHAINLINK_ENTRY_SIZE

private theorem cl_add_const_toNat {a c : UInt64} (h : a.toNat + c.toNat < 2 ^ 64) :
    (a + c).toNat = a.toNat + c.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

private theorem cl_fits_sub {ι : Type} {x : Query.Inputs ι} {i : ι} {off : UInt64} {w minSz : Nat}
    (hMin : minSz ≤ (UInt64.ofNat (x.acct i).data.size).toNat)
    (hBound : off.toNat + w ≤ minSz) : Fits x i off w := by
  unfold Fits AccountRegion.fits
  omega

private theorem cl_loadU8 {s : SvmState} {acc : AccountView} {ba : ByteArray}
    (hm : ViewDataMatches s acc ba) {off : UInt64}
    (hFit : off.toNat + 1 ≤ (UInt64.ofNat ba.size).toNat) :
    loadU8 (AccountView.dataPtr acc) off s = .ok (byteArrayRead ba off.toNat) s := by
  simp only [loadU8, rawLoadU8]
  exact congrArg (fun v => SvmStep.ok v s) (rb_u8_of_mem hm.byteEq hFit).symm

private theorem cl_loadU32 {s : SvmState} {acc : AccountView} {ba : ByteArray}
    (hm : ViewDataMatches s acc ba) {off : UInt64}
    (hFit : off.toNat + 4 ≤ (UInt64.ofNat ba.size).toNat) :
    loadU32 (AccountView.dataPtr acc) off s = .ok (byteArrayReadU32 ba off.toNat) s := by
  simp only [loadU32, rawLoadU32]
  exact congrArg (fun v => SvmStep.ok v s) (rb_u32_of_mem hm.byteEq hm.span hFit).symm

private theorem cl_loadU64 {s : SvmState} {acc : AccountView} {ba : ByteArray}
    (hm : ViewDataMatches s acc ba) {off : UInt64}
    (hFit : off.toNat + 8 ≤ (UInt64.ofNat ba.size).toNat) :
    loadU64 (AccountView.dataPtr acc) off s = .ok (byteArrayReadU64 ba off.toNat) s := by
  simp only [loadU64, rawLoadU64]
  exact congrArg (fun v => SvmStep.ok v s) (rb_u64_of_mem hm.byteEq hm.span hFit).symm

private theorem chainlinkEntryOff_adds {cur len : UInt32} (hPos : 0 < len.toNat) :
    let off := chainlinkEntryOff cur len
    (off + CHAINLINK_ENTRY_SIZE).toNat = off.toNat + 48 ∧
    (off + CHAINLINK_ENTRY_SLOT_OFF).toNat = off.toNat + CHAINLINK_ENTRY_SLOT_OFF.toNat ∧
    (off + CHAINLINK_ENTRY_TIMESTAMP_OFF).toNat = off.toNat + CHAINLINK_ENTRY_TIMESTAMP_OFF.toNat ∧
    (off + CHAINLINK_ENTRY_ANSWER_LO_OFF).toNat = off.toNat + CHAINLINK_ENTRY_ANSWER_LO_OFF.toNat ∧
    (off + CHAINLINK_ENTRY_ANSWER_HI_OFF).toNat = off.toNat + CHAINLINK_ENTRY_ANSWER_HI_OFF.toNat := by
  have hIdxLt : (chainlinkRingIndex cur len).toNat < 2 ^ 32 :=
    Nat.lt_trans (chainlinkRingIndex_lt hPos) len.toNat_lt
  have hMul : (chainlinkRingIndex cur len * CHAINLINK_ENTRY_SIZE).toNat =
      (chainlinkRingIndex cur len).toNat * 48 := by
    rw [UInt64.toNat_mul, show CHAINLINK_ENTRY_SIZE.toNat = 48 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hOffN : (chainlinkEntryOff cur len).toNat = 200 + (chainlinkRingIndex cur len).toNat * 48 := by
    unfold chainlinkEntryOff
    rw [UInt64.toNat_add, show CHAINLINK_HEADER_TOTAL.toNat = 200 from rfl, hMul,
      Nat.mod_eq_of_lt (by omega)]
  have h48 : CHAINLINK_ENTRY_SIZE.toNat = 48 := rfl
  have h0 : CHAINLINK_ENTRY_SLOT_OFF.toNat = 0 := rfl
  have h8 : CHAINLINK_ENTRY_TIMESTAMP_OFF.toNat = 8 := rfl
  have h16 : CHAINLINK_ENTRY_ANSWER_LO_OFF.toNat = 16 := rfl
  have h24 : CHAINLINK_ENTRY_ANSWER_HI_OFF.toNat = 24 := rfl
  refine ⟨cl_add_const_toNat (by omega), cl_add_const_toNat (by omega), cl_add_const_toNat (by omega),
    cl_add_const_toNat (by omega), cl_add_const_toNat (by omega)⟩

/-- Decoded Chainlink Solana OCR2 `Transmissions` reading (header + latest ring transmission). -/
structure ChainlinkReading where
  version       : UInt8
  decimals      : UInt8
  latestRoundId : UInt32
  liveLength    : UInt32
  liveCursor    : UInt32
  slot          : UInt64
  timestamp     : UInt64
  priceLo       : UInt64
  priceHi       : UInt64
  deriving DecidableEq, Repr

def ChainlinkReading.priceInt (r : ChainlinkReading) : Int := u128ToI128 r.priceLo r.priceHi

/-- Pure `ByteArray` decoder for Chainlink Solana OCR2 `Transmissions` (ring-buffer aware). -/
def decodeChainlinkOcr2 (ba : ByteArray) : ChainlinkReading :=
  let ver := byteArrayRead ba CHAINLINK_VERSION_OFF.toNat
  let dec := byteArrayRead ba CHAINLINK_DECIMALS_OFF.toNat
  let rId := byteArrayReadU32 ba CHAINLINK_LATEST_ROUND_OFF.toNat
  let len := byteArrayReadU32 ba CHAINLINK_LIVE_LENGTH_OFF.toNat
  let cur := byteArrayReadU32 ba CHAINLINK_LIVE_CURSOR_OFF.toNat
  let off := (chainlinkEntryOff cur len).toNat
  { version := ver, decimals := dec, latestRoundId := rId, liveLength := len, liveCursor := cur,
    slot := byteArrayReadU64 ba (off + CHAINLINK_ENTRY_SLOT_OFF.toNat),
    timestamp := (byteArrayReadU32 ba (off + CHAINLINK_ENTRY_TIMESTAMP_OFF.toNat)).toUInt64,
    priceLo := byteArrayReadU64 ba (off + CHAINLINK_ENTRY_ANSWER_LO_OFF.toNat),
    priceHi := byteArrayReadU64 ba (off + CHAINLINK_ENTRY_ANSWER_HI_OFF.toNat) }

def ChainlinkOcr2Fits (ba : ByteArray) : Prop :=
  let sz := (UInt64.ofNat ba.size).toNat
  let ver := byteArrayRead ba CHAINLINK_VERSION_OFF.toNat
  let rId := byteArrayReadU32 ba CHAINLINK_LATEST_ROUND_OFF.toNat
  let len := byteArrayReadU32 ba CHAINLINK_LIVE_LENGTH_OFF.toNat
  let cur := byteArrayReadU32 ba CHAINLINK_LIVE_CURSOR_OFF.toNat
  200 ≤ sz ∧ ver = CHAINLINK_VERSION_OCR2 ∧ rId ≠ 0 ∧ 0 < len.toNat ∧
  (chainlinkEntryOff cur len).toNat + 48 ≤ sz

@[inline] def readChainlinkOcr2View (acc : AccountView) : SolanaM ChainlinkReading := do
  let base := AccountView.dataPtr acc
  let ver ← loadU8 base CHAINLINK_VERSION_OFF
  let dec ← loadU8 base CHAINLINK_DECIMALS_OFF
  let rId ← loadU32 base CHAINLINK_LATEST_ROUND_OFF
  let len ← loadU32 base CHAINLINK_LIVE_LENGTH_OFF
  let cur ← loadU32 base CHAINLINK_LIVE_CURSOR_OFF
  let off := chainlinkEntryOff cur len
  let slot ← loadU64 base (off + CHAINLINK_ENTRY_SLOT_OFF)
  let ts ← loadU32 base (off + CHAINLINK_ENTRY_TIMESTAMP_OFF)
  let pLo ← loadU64 base (off + CHAINLINK_ENTRY_ANSWER_LO_OFF)
  let pHi ← loadU64 base (off + CHAINLINK_ENTRY_ANSWER_HI_OFF)
  Pure.pure ⟨ver, dec, rId, len, cur, slot, ts.toUInt64, pLo, pHi⟩

theorem readChainlinkOcr2View_eq_decode {s : SvmState} {acc : AccountView} {ba : ByteArray}
    (hm : ViewDataMatches s acc ba) (hFits : ChainlinkOcr2Fits ba) :
    readChainlinkOcr2View acc s = .ok (decodeChainlinkOcr2 ba) s := by
  rcases hFits with ⟨h200, _, _, hLenPos, hEntryFits⟩
  obtain ⟨_, hA0, hA8, hA16, hA24⟩ := chainlinkEntryOff_adds
    (cur := byteArrayReadU32 ba CHAINLINK_LIVE_CURSOR_OFF.toNat) hLenPos
  have hv := cl_loadU8 hm (off := CHAINLINK_VERSION_OFF) (by
    have : CHAINLINK_VERSION_OFF.toNat = 8 := rfl
    omega)
  have hd := cl_loadU8 hm (off := CHAINLINK_DECIMALS_OFF) (by
    have : CHAINLINK_DECIMALS_OFF.toNat = 138 := rfl
    omega)
  have hr := cl_loadU32 hm (off := CHAINLINK_LATEST_ROUND_OFF) (by
    have : CHAINLINK_LATEST_ROUND_OFF.toNat = 143 := rfl
    omega)
  have hl := cl_loadU32 hm (off := CHAINLINK_LIVE_LENGTH_OFF) (by
    have : CHAINLINK_LIVE_LENGTH_OFF.toNat = 148 := rfl
    omega)
  have hc := cl_loadU32 hm (off := CHAINLINK_LIVE_CURSOR_OFF) (by
    have : CHAINLINK_LIVE_CURSOR_OFF.toNat = 152 := rfl
    omega)
  have hS := cl_loadU64 hm (off := chainlinkEntryOff
      (byteArrayReadU32 ba CHAINLINK_LIVE_CURSOR_OFF.toNat)
      (byteArrayReadU32 ba CHAINLINK_LIVE_LENGTH_OFF.toNat) + CHAINLINK_ENTRY_SLOT_OFF) (by
    have : CHAINLINK_ENTRY_SLOT_OFF.toNat = 0 := rfl
    rw [hA0]
    omega)
  have hT := cl_loadU32 hm (off := chainlinkEntryOff
      (byteArrayReadU32 ba CHAINLINK_LIVE_CURSOR_OFF.toNat)
      (byteArrayReadU32 ba CHAINLINK_LIVE_LENGTH_OFF.toNat) + CHAINLINK_ENTRY_TIMESTAMP_OFF) (by
    have : CHAINLINK_ENTRY_TIMESTAMP_OFF.toNat = 8 := rfl
    rw [hA8]
    omega)
  have hLo := cl_loadU64 hm (off := chainlinkEntryOff
      (byteArrayReadU32 ba CHAINLINK_LIVE_CURSOR_OFF.toNat)
      (byteArrayReadU32 ba CHAINLINK_LIVE_LENGTH_OFF.toNat) + CHAINLINK_ENTRY_ANSWER_LO_OFF) (by
    have : CHAINLINK_ENTRY_ANSWER_LO_OFF.toNat = 16 := rfl
    rw [hA16]
    omega)
  have hHi := cl_loadU64 hm (off := chainlinkEntryOff
      (byteArrayReadU32 ba CHAINLINK_LIVE_CURSOR_OFF.toNat)
      (byteArrayReadU32 ba CHAINLINK_LIVE_LENGTH_OFF.toNat) + CHAINLINK_ENTRY_ANSWER_HI_OFF) (by
    have : CHAINLINK_ENTRY_ANSWER_HI_OFF.toNat = 24 := rfl
    rw [hA24]
    omega)
  rw [hA0] at hS
  rw [hA8] at hT
  rw [hA16] at hLo
  rw [hA24] at hHi
  unfold readChainlinkOcr2View decodeChainlinkOcr2
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hv, hd, hr, hl, hc, hS, hT, hLo, hHi]

@[inline] def queryChainlinkOcr2 {ι : Type} {l : Nat} (i : ι)
    (err : UInt64 := Err.invalidAccountData) : Query ι l ChainlinkReading := do
  let sz ← Query.size i
  Query.check (CHAINLINK_HEADER_TOTAL <= sz) err
  let ver ← Query.byte i CHAINLINK_VERSION_OFF
  Query.check (ver == CHAINLINK_VERSION_OCR2) err
  let dec ← Query.byte i CHAINLINK_DECIMALS_OFF
  let rId ← Query.tag i CHAINLINK_LATEST_ROUND_OFF
  Query.check (rId != 0) err
  let len ← Query.tag i CHAINLINK_LIVE_LENGTH_OFF
  Query.check (0 < len) err
  let cur ← Query.tag i CHAINLINK_LIVE_CURSOR_OFF
  let off := chainlinkEntryOff cur len
  Query.check (off + CHAINLINK_ENTRY_SIZE <= sz) err
  let slot ← Query.word i (off + CHAINLINK_ENTRY_SLOT_OFF)
  let ts ← Query.tag i (off + CHAINLINK_ENTRY_TIMESTAMP_OFF)
  let pLo ← Query.word i (off + CHAINLINK_ENTRY_ANSWER_LO_OFF)
  let pHi ← Query.word i (off + CHAINLINK_ENTRY_ANSWER_HI_OFF)
  Pure.pure ⟨ver, dec, rId, len, cur, slot, ts.toUInt64, pLo, pHi⟩

theorem queryChainlinkOcr2_bounded {ι : Type} {l : Nat} (i : ι) (err : UInt64) (x : Query.Inputs ι) :
    (queryChainlinkOcr2 (l := l) i err).bounded x := by
  have hV : CHAINLINK_VERSION_OFF.toNat = 8 := rfl
  have hD : CHAINLINK_DECIMALS_OFF.toNat = 138 := rfl
  have hR : CHAINLINK_LATEST_ROUND_OFF.toNat = 143 := rfl
  have hL : CHAINLINK_LIVE_LENGTH_OFF.toNat = 148 := rfl
  have hC : CHAINLINK_LIVE_CURSOR_OFF.toNat = 152 := rfl
  refine ⟨trivial, fun sz hSz => ⟨trivial, fun _ hCk1 => ?_⟩⟩
  simp only [Query.size, Except.ok.injEq] at hSz
  subst hSz
  simp only [Query.check] at hCk1
  split at hCk1
  · rename_i h200
    have hSz200 : 200 ≤ (UInt64.ofNat (x.acct i).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp h200)
    refine ⟨cl_fits_sub hSz200 (by omega), fun _ _ => ⟨trivial, fun _ _ =>
      ⟨cl_fits_sub hSz200 (by omega), fun _ _ => ⟨cl_fits_sub hSz200 (by omega), fun _ _ =>
      ⟨trivial, fun _ _ => ⟨cl_fits_sub hSz200 (by omega), fun len _ => ⟨trivial, fun _ hCk2 => ?_⟩⟩⟩⟩⟩⟩⟩
    simp only [Query.check] at hCk2
    split at hCk2
    · rename_i hLenPos
      have hPos : 0 < len.toNat := by simpa [UInt32.lt_iff_toNat_lt] using hLenPos
      refine ⟨cl_fits_sub hSz200 (by omega), fun cur _ => ⟨trivial, fun _ hCk3 => ?_⟩⟩
      simp only [Query.check] at hCk3
      split at hCk3
      · rename_i hEntry
        obtain ⟨hOff48, hA0, hA8, hA16, hA24⟩ := chainlinkEntryOff_adds (cur := cur) hPos
        have hSzE : (chainlinkEntryOff cur len).toNat + 48 ≤
            (UInt64.ofNat (x.acct i).data.size).toNat := by
          have h' := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp hEntry)
          rwa [hOff48] at h'
        have h0 : CHAINLINK_ENTRY_SLOT_OFF.toNat = 0 := rfl
        have h8 : CHAINLINK_ENTRY_TIMESTAMP_OFF.toNat = 8 := rfl
        have h16 : CHAINLINK_ENTRY_ANSWER_LO_OFF.toNat = 16 := rfl
        have h24 : CHAINLINK_ENTRY_ANSWER_HI_OFF.toNat = 24 := rfl
        refine ⟨cl_fits_sub hSzE (by omega), fun _ _ => ⟨cl_fits_sub hSzE (by omega), fun _ _ =>
          ⟨cl_fits_sub hSzE (by omega), fun _ _ => ⟨cl_fits_sub hSzE (by omega), fun _ _ => trivial⟩⟩⟩⟩
      · cases hCk3
    · cases hCk2
  · cases hCk1

theorem queryChainlinkOcr2_eval_ok_iff {ι : Type} {l : Nat} (i : ι) (err : UInt64)
    (x : Query.Inputs ι) (r : ChainlinkReading) :
    (queryChainlinkOcr2 (l := l) i err).eval x = .ok r ↔
      ChainlinkOcr2Fits (x.acct i).data ∧ r = decodeChainlinkOcr2 (x.acct i).data := by
  have hCkEq : ∀ (b : Bool) (u : Unit), (if b = true then Except.ok () else Except.error err) = .ok u ↔
      b = true := by
    intro b u
    cases u
    cases b
    · simp
    · simp
  unfold queryChainlinkOcr2 ChainlinkOcr2Fits decodeChainlinkOcr2
  simp only [Query.query_bind, Query.size, Query.check, Query.byte, Query.tag, Query.word,
    Pure.pure, Query.pure, Except.ok.injEq]
  constructor
  · rintro ⟨_, rfl, _, h1, _, rfl, _, h2, _, rfl, _, rfl, _, hRid, _, rfl, _, h3, _, rfl, _, h4,
      _, rfl, _, rfl, _, rfl, _, rfl, hR⟩
    rw [hCkEq] at h1 h2 hRid h3 h4
    have hSz200 : 200 ≤ (UInt64.ofNat (x.acct i).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp h1)
    have hVer := beq_iff_eq.mp h2
    have hRidNe : byteArrayReadU32 (x.acct i).data CHAINLINK_LATEST_ROUND_OFF.toNat ≠ 0 := by
      simpa [bne_iff_ne] using hRid
    have hPos : 0 < (byteArrayReadU32 (x.acct i).data CHAINLINK_LIVE_LENGTH_OFF.toNat).toNat := by
      simpa [UInt32.lt_iff_toNat_lt] using h3
    obtain ⟨hOff48, hA0, hA8, hA16, hA24⟩ := chainlinkEntryOff_adds
      (cur := byteArrayReadU32 (x.acct i).data CHAINLINK_LIVE_CURSOR_OFF.toNat) hPos
    have hSzE : (chainlinkEntryOff (byteArrayReadU32 (x.acct i).data CHAINLINK_LIVE_CURSOR_OFF.toNat)
        (byteArrayReadU32 (x.acct i).data CHAINLINK_LIVE_LENGTH_OFF.toNat)).toNat + 48 ≤
        (UInt64.ofNat (x.acct i).data.size).toNat := by
      have h' := UInt64.le_iff_toNat_le.mp (decide_eq_true_eq.mp h4)
      rwa [hOff48] at h'
    rw [hA0, hA8, hA16, hA24] at hR
    exact ⟨⟨hSz200, hVer, hRidNe, hPos, hSzE⟩, hR.symm⟩
  · rintro ⟨⟨hSz200, hVer, hRidNe, hPos, hSzE⟩, rfl⟩
    obtain ⟨hOff48, hA0, hA8, hA16, hA24⟩ := chainlinkEntryOff_adds
      (cur := byteArrayReadU32 (x.acct i).data CHAINLINK_LIVE_CURSOR_OFF.toNat) hPos
    refine ⟨_, rfl, (), (hCkEq _ ()).mpr (decide_eq_true (UInt64.le_iff_toNat_le.mpr hSz200)),
      _, rfl, (), (hCkEq _ ()).mpr (beq_iff_eq.mpr hVer),
      _, rfl, _, rfl, (), (hCkEq _ ()).mpr (by simpa [bne_iff_ne] using hRidNe),
      _, rfl, (), (hCkEq _ ()).mpr (by simpa [UInt32.lt_iff_toNat_lt] using hPos),
      _, rfl, (), (hCkEq _ ()).mpr (by
        rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, hOff48]
        exact hSzE),
      _, rfl, _, rfl, _, rfl, _, rfl, ?_⟩
    rw [hA0, hA8, hA16, hA24]

def ChainlinkValid (r : ChainlinkReading) (currentSlot maxAgeSlots currentTime maxAgeSec : UInt64) : Prop :=
  r.latestRoundId ≠ 0 ∧ 0 < r.priceInt ∧ FeedFreshSlot currentSlot r.slot maxAgeSlots ∧
  FeedFreshTime currentTime r.timestamp maxAgeSec

@[inline] def requireValidChainlink (r : ChainlinkReading)
    (currentSlot maxAgeSlots currentTime maxAgeSec err : UInt64) : Query.Scalar Unit := do
  Query.Scalar.require (r.latestRoundId != 0) err
  Query.Scalar.require (isPosI128 r.priceLo r.priceHi) err
  requireFreshSlot currentSlot r.slot maxAgeSlots err
  requireFreshTime currentTime r.timestamp maxAgeSec err

theorem requireValidChainlink_eval_ok_iff (r : ChainlinkReading)
    (currentSlot maxAgeSlots currentTime maxAgeSec err : UInt64) :
    (requireValidChainlink r currentSlot maxAgeSlots currentTime maxAgeSec err).eval = .ok () ↔
      ChainlinkValid r currentSlot maxAgeSlots currentTime maxAgeSec := by
  unfold requireValidChainlink ChainlinkValid ChainlinkReading.priceInt
  simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_require, bne_iff_ne, isPosI128_iff,
    requireFreshSlot_eval_ok_iff, requireFreshTime_eval_ok_iff]
  exact ⟨fun ⟨_, hR, _, hP, _, hS, hT⟩ => ⟨hR, hP, hS, hT⟩,
    fun ⟨hR, hP, hS, hT⟩ => ⟨(), hR, (), hP, (), hS, hT⟩⟩

end LeanSVM.Verify.DslFeeds

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslFeeds."
