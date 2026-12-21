import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslFeeds

Deliverable for `lean-svm#128` Item `#25` — Typed External-Feed Decoders for real Solana wire layouts:
1. **Pyth V2 (`PriceUpdateV2`, `VerificationLevel::Full`, 133B)**: Anchor discriminator
   (`0xcdf47e9d6323f122`), `verLevel` (`@ 40`), 32B `feedId` (`@ 41`), `price` i64 (`@ 73`),
   `conf` u64 (`@ 81`), `expo` i32 (`@ 89`), `publishTime` i64 (`@ 93`), `postedSlot` u64 (`@ 125`),
   with BOTH `postedSlot` freshness AND `publishTime` max-age + future-skew freshness + bps conf guard.
2. **Chainlink Solana OCR2 `Transmissions` (ring-buffer)**: `version == 2` (`@ 8`), `decimals`
   (`@ 138`), `latestRoundId` u32 (`@ 143`), `liveLength` u32 (`@ 148`), `liveCursor` u32 (`@ 152`),
   48B `Transmission` ring starting at `headerTotal = 200` with latest entry index
   `(liveCursor + liveLength - 1) % liveLength`, reading `slot` (`+0`), `timestamp` (`+8`),
   `answer` i128 (`+16/+24`).
3. **Switchboard V2 `AggregatorAccountData` (packed, 386B+)** (`roundOpenSlot @ 350`,
   `mantissaLo @ 366`, `mantissaHi @ 374`, `scale @ 382`) AND **Switchboard On-Demand
   `PullFeedAccountData` (2392B+, `PRECISION = 18`)** (`resValLo @ 2264`, `resValHi @ 2272`,
   `resStdLo @ 2280`, `resStdHi @ 2288`, `numSamples @ 2360`, `resSlot @ 2368`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslFeeds

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.AccountView

/-! ### 1. Signed Two's-Complement Helpers & Freshness/Confidence Predicates -/

def u64ToI64 (w : UInt64) : Int :=
  if w.toNat < 2 ^ 63 then (w.toNat : Int) else (w.toNat : Int) - (2 ^ 64 : Int)

def u32ToI32 (w : UInt32) : Int :=
  if w.toNat < 2 ^ 31 then (w.toNat : Int) else (w.toNat : Int) - (2 ^ 32 : Int)

def u128ToI128 (lo hi : UInt64) : Int :=
  let raw : Nat := lo.toNat + hi.toNat * 2 ^ 64
  if hi.toNat < 2 ^ 63 then (raw : Int) else (raw : Int) - (2 ^ 128 : Int)

@[inline] def isPosI64 (w : UInt64) : Bool := 0 < w && w < 0x8000000000000000
@[inline] def isNonNegI64 (w : UInt64) : Bool := w < 0x8000000000000000
@[inline] def isPosI128 (lo hi : UInt64) : Bool :=
  hi < 0x8000000000000000 && (hi != 0 || lo != 0)

theorem isNonNegI64_iff (w : UInt64) : isNonNegI64 w = true ↔ 0 ≤ u64ToI64 w := by
  have hSign : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
  have hLt : w.toNat < 2 ^ 64 := w.toNat_lt
  unfold isNonNegI64 u64ToI64
  simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hSign]
  split
  · rename_i h
    exact ⟨fun _ => Int.natCast_nonneg _, fun _ => h⟩
  · rename_i h
    exact ⟨fun hLt' => absurd hLt' h, fun hGe => by omega⟩

theorem isPosI64_iff (w : UInt64) : isPosI64 w = true ↔ 0 < u64ToI64 w := by
  have hSign : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
  have hZero : (0 : UInt64).toNat = 0 := rfl
  have hLt : w.toNat < 2 ^ 64 := w.toNat_lt
  unfold isPosI64 u64ToI64
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hSign, hZero]
  split
  · omega
  · omega

theorem isPosI128_iff (lo hi : UInt64) : isPosI128 lo hi = true ↔ 0 < u128ToI128 lo hi := by
  have hSign : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
  have hLoLt : lo.toNat < 2 ^ 64 := lo.toNat_lt
  have hHiLt : hi.toNat < 2 ^ 64 := hi.toNat_lt
  unfold isPosI128 u128ToI128
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
    bne_iff_ne, hSign]
  have hNe0 : ∀ x : UInt64, x ≠ 0 ↔ 0 < x.toNat := fun x =>
    ⟨fun h => Nat.pos_of_ne_zero (fun hz => h (UInt64.toNat_inj.mp hz)),
     fun h hz => by
       rw [hz] at h
       exact Nat.lt_irrefl 0 h⟩
  simp only [hNe0]
  split
  · omega
  · omega

/-- Slot freshness: `feedSlot ≤ currentSlot` and `currentSlot - feedSlot ≤ maxAgeSlots`. -/
def FeedFreshSlot (currentSlot feedSlot maxAgeSlots : UInt64) : Prop :=
  feedSlot.toNat ≤ currentSlot.toNat ∧ currentSlot.toNat - feedSlot.toNat ≤ maxAgeSlots.toNat

@[inline] def requireFreshSlot (currentSlot feedSlot maxAgeSlots err : UInt64) : Query.Scalar Unit :=
  Query.Scalar.require (feedSlot <= currentSlot && currentSlot - feedSlot <= maxAgeSlots) err

theorem requireFreshSlot_eval_ok_iff (currentSlot feedSlot maxAgeSlots err : UInt64) {u : Unit} :
    (requireFreshSlot currentSlot feedSlot maxAgeSlots err).eval = .ok u ↔
      FeedFreshSlot currentSlot feedSlot maxAgeSlots := by
  cases u
  rw [requireFreshSlot, Query.Scalar.eval_ok_require]
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, FeedFreshSlot]
  constructor
  · rintro ⟨hLe, hAge⟩
    rw [UInt64.toNat_sub_of_le currentSlot feedSlot (UInt64.le_iff_toNat_le.mpr hLe)] at hAge
    exact ⟨hLe, hAge⟩
  · rintro ⟨hLe, hAge⟩
    refine ⟨hLe, ?_⟩
    rw [UInt64.toNat_sub_of_le currentSlot feedSlot (UInt64.le_iff_toNat_le.mpr hLe)]
    exact hAge

/-- Two-sided timestamp freshness with both max-age AND future-skew bounds (default 30s skew). -/
def FeedFreshTimeSkew (currentTime publishTime maxAgeSec maxFutureSkewSec : UInt64) : Prop :=
  0 ≤ u64ToI64 currentTime ∧ 0 ≤ u64ToI64 publishTime ∧
  currentTime.toNat ≤ publishTime.toNat + maxAgeSec.toNat ∧
  publishTime.toNat ≤ currentTime.toNat + maxFutureSkewSec.toNat

/-- One-sided timestamp freshness (`maxFutureSkewSec = 0`). -/
def FeedFreshTime (currentTime publishTime maxAgeSec : UInt64) : Prop :=
  FeedFreshTimeSkew currentTime publishTime maxAgeSec 0

@[inline] def requireFreshTimeSkew (currentTime publishTime maxAgeSec err : UInt64)
    (maxFutureSkewSec : UInt64 := 30) : Query.Scalar Unit :=
  Query.Scalar.require
    (isNonNegI64 currentTime && isNonNegI64 publishTime &&
     (if publishTime <= currentTime then currentTime - publishTime <= maxAgeSec
      else publishTime - currentTime <= maxFutureSkewSec)) err

@[inline] def requireFreshTime (currentTime publishTime maxAgeSec err : UInt64) : Query.Scalar Unit :=
  requireFreshTimeSkew currentTime publishTime maxAgeSec err 0

theorem requireFreshTimeSkew_eval_ok_iff (currentTime publishTime maxAgeSec err maxFutureSkewSec : UInt64)
    {u : Unit} :
    (requireFreshTimeSkew currentTime publishTime maxAgeSec err maxFutureSkewSec).eval = .ok u ↔
      FeedFreshTimeSkew currentTime publishTime maxAgeSec maxFutureSkewSec := by
  cases u
  rw [requireFreshTimeSkew, Query.Scalar.eval_ok_require]
  simp only [Bool.and_eq_true, isNonNegI64_iff, FeedFreshTimeSkew, and_assoc]
  by_cases hLe : publishTime ≤ currentTime
  · have hLeN : publishTime.toNat ≤ currentTime.toNat := UInt64.le_iff_toNat_le.mp hLe
    simp only [hLe, ↓reduceIte, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.toNat_sub_of_le currentTime publishTime hLe]
    exact ⟨fun ⟨h1, h2, hAge⟩ => ⟨h1, h2, by omega, by omega⟩, fun ⟨h1, h2, hAge, _⟩ => ⟨h1, h2, by omega⟩⟩
  · have hGt : currentTime ≤ publishTime :=
      UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_ge (fun h => hLe (UInt64.le_iff_toNat_le.mpr h)))
    have hGtN : currentTime.toNat < publishTime.toNat :=
      Nat.lt_of_not_ge (fun h => hLe (UInt64.le_iff_toNat_le.mpr h))
    simp only [hLe, ↓reduceIte, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.toNat_sub_of_le publishTime currentTime hGt]
    exact ⟨fun ⟨h1, h2, hSkew⟩ => ⟨h1, h2, by omega, by omega⟩, fun ⟨h1, h2, _, hSkew⟩ => ⟨h1, h2, by omega⟩⟩

theorem requireFreshTime_eval_ok_iff (currentTime publishTime maxAgeSec err : UInt64) {u : Unit} :
    (requireFreshTime currentTime publishTime maxAgeSec err).eval = .ok u ↔
      FeedFreshTime currentTime publishTime maxAgeSec :=
  requireFreshTimeSkew_eval_ok_iff currentTime publishTime maxAgeSec err 0

/-- Confidence bound in bps: `price > 0` (as signed i64) and `conf ≤ floor(price * maxConfBps / 10_000)`. -/
def PythConfBpsOk (price conf maxConfBps : UInt64) : Prop :=
  0 < u64ToI64 price ∧ conf.toNat ≤ price.toNat * maxConfBps.toNat / BPS_DENOM.toNat

@[inline] def requirePythConfBps (price conf maxConfBps err : UInt64) : Query.Scalar Unit := do
  Query.Scalar.require (isPosI64 price) err
  let maxConf ← bpsFloor price maxConfBps
  Query.Scalar.require (conf <= maxConf) err

theorem requirePythConfBps_eval_ok_iff (price conf maxConfBps err : UInt64) {u : Unit} :
    (requirePythConfBps price conf maxConfBps err).eval = .ok u ↔
      PythConfBpsOk price conf maxConfBps ∧
        price.toNat * maxConfBps.toNat / BPS_DENOM.toNat < 2 ^ 64 := by
  cases u
  have hBps : BPS_DENOM ≠ 0 := by decide
  have hScale : BPS_SCALE = BPS_DENOM := rfl
  unfold requirePythConfBps bpsFloor mulDivFloor
  rw [Query.Scalar.eval_ok_bind]
  simp only [Query.Scalar.eval_ok_require, isPosI64_iff, Query.Scalar.eval_ok_bind, hScale]
  constructor
  · rintro ⟨_, hPos, maxConf, hMd, hLe⟩
    simp only [Query.Scalar.mulDiv, hBps, ne_eq, not_false_eq_true, true_and] at hMd
    split at hMd
    · rename_i hFit
      cases hMd
      simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hFit] at hLe
      exact ⟨⟨hPos, hLe⟩, hFit⟩
    · cases hMd
  · rintro ⟨⟨hPos, hLe⟩, hFit⟩
    refine ⟨(), hPos, UInt64.ofNat (price.toNat * maxConfBps.toNat / BPS_DENOM.toNat), ?_, ?_⟩
    · simp only [Query.Scalar.mulDiv, hBps, ne_eq, not_false_eq_true, true_and, hFit, ↓reduceIte]
    · simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hFit]
      exact hLe

/-! ### 2. Private `Fits` & `SvmState` Readback Helpers -/

private theorem fits_sub {ι : Type} {x : Query.Inputs ι} {i : ι} {off : UInt64} {w minSz : Nat}
    (hMin : minSz ≤ (UInt64.ofNat (x.acct i).data.size).toNat)
    (hBound : off.toNat + w ≤ minSz) : Fits x i off w := by
  unfold Fits AccountRegion.fits
  omega

private theorem add_const_toNat {a c : UInt64} (h : a.toNat + c.toNat < 2 ^ 64) :
    (a + c).toNat = a.toNat + c.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

/-- Memory agreement between an `AccountView`'s data buffer in `SvmState` and a `ByteArray`. -/
structure ViewDataMatches (s : SvmState) (acc : AccountView) (ba : ByteArray) : Prop where
  span : SpanValid (AccountView.dataPtr acc) (UInt64.ofNat ba.size)
  byteEq : ∀ k, k < (UInt64.ofNat ba.size).toNat →
    byteArrayRead ba k = s.mem (AccountView.dataPtr acc + UInt64.ofNat k)

private theorem view_loadU8 {s : SvmState} {acc : AccountView} {ba : ByteArray}
    (hm : ViewDataMatches s acc ba) {off : UInt64}
    (hFit : off.toNat + 1 ≤ (UInt64.ofNat ba.size).toNat) :
    loadU8 (AccountView.dataPtr acc) off s = .ok (byteArrayRead ba off.toNat) s := by
  simp only [loadU8, rawLoadU8]
  exact congrArg (fun v => SvmStep.ok v s) (rb_u8_of_mem hm.byteEq hFit).symm

private theorem view_loadU32 {s : SvmState} {acc : AccountView} {ba : ByteArray}
    (hm : ViewDataMatches s acc ba) {off : UInt64}
    (hFit : off.toNat + 4 ≤ (UInt64.ofNat ba.size).toNat) :
    loadU32 (AccountView.dataPtr acc) off s = .ok (byteArrayReadU32 ba off.toNat) s := by
  simp only [loadU32, rawLoadU32]
  exact congrArg (fun v => SvmStep.ok v s) (rb_u32_of_mem hm.byteEq hm.span hFit).symm

private theorem view_loadU64 {s : SvmState} {acc : AccountView} {ba : ByteArray}
    (hm : ViewDataMatches s acc ba) {off : UInt64}
    (hFit : off.toNat + 8 ≤ (UInt64.ofNat ba.size).toNat) :
    loadU64 (AccountView.dataPtr acc) off s = .ok (byteArrayReadU64 ba off.toNat) s := by
  simp only [loadU64, rawLoadU64]
  exact congrArg (fun v => SvmStep.ok v s) (rb_u64_of_mem hm.byteEq hm.span hFit).symm

/-! ### 3. Pyth V2 (`PriceUpdateV2`, `VerificationLevel::Full`, 133B) -/

abbrev PYTH_V2_DISCRIMINATOR : UInt64 := 0xcdf47e9d6323f122
abbrev PYTH_V2_VER_FULL : UInt8 := 1

structure PythV2Layout where
  discOff        : UInt64 := 0
  verLevelOff    : UInt64 := 40
  feedIdOff      : UInt64 := 41
  priceOff       : UInt64 := 73
  confOff        : UInt64 := 81
  expoOff        : UInt64 := 89
  publishTimeOff : UInt64 := 93
  postedSlotOff  : UInt64 := 125
  minSize        : Nat := 133

def PythV2Layout.WellFormed (L : PythV2Layout) : Prop :=
  L.discOff.toNat + 8 ≤ L.minSize ∧ L.verLevelOff.toNat + 1 ≤ L.minSize ∧
  L.feedIdOff.toNat + 32 ≤ L.minSize ∧ L.priceOff.toNat + 8 ≤ L.minSize ∧
  L.confOff.toNat + 8 ≤ L.minSize ∧ L.expoOff.toNat + 4 ≤ L.minSize ∧
  L.publishTimeOff.toNat + 8 ≤ L.minSize ∧ L.postedSlotOff.toNat + 8 ≤ L.minSize

abbrev pythV2FullLayout : PythV2Layout := {}

theorem pythV2FullLayout_wf : pythV2FullLayout.WellFormed := by
  unfold PythV2Layout.WellFormed pythV2FullLayout
  decide

structure PythV2Reading where
  discriminator : UInt64
  verLevel      : UInt8
  feedId        : Pubkey
  price         : UInt64
  conf          : UInt64
  expo          : UInt32
  publishTime   : UInt64
  postedSlot    : UInt64
  deriving DecidableEq, Repr

def PythV2Reading.priceInt (r : PythV2Reading) : Int := u64ToI64 r.price
def PythV2Reading.expoInt (r : PythV2Reading) : Int := u32ToI32 r.expo
def PythV2Reading.publishTimeInt (r : PythV2Reading) : Int := u64ToI64 r.publishTime

def decodePythV2 (ba : ByteArray) (L : PythV2Layout := pythV2FullLayout) : PythV2Reading where
  discriminator := byteArrayReadU64 ba L.discOff.toNat
  verLevel      := byteArrayRead ba L.verLevelOff.toNat
  feedId        := byteArrayReadPubkey ba L.feedIdOff.toNat
  price         := byteArrayReadU64 ba L.priceOff.toNat
  conf          := byteArrayReadU64 ba L.confOff.toNat
  expo          := byteArrayReadU32 ba L.expoOff.toNat
  publishTime   := byteArrayReadU64 ba L.publishTimeOff.toNat
  postedSlot    := byteArrayReadU64 ba L.postedSlotOff.toNat

@[inline] def readPythV2View (acc : AccountView) (L : PythV2Layout := pythV2FullLayout) :
    SolanaM PythV2Reading := do
  let base := AccountView.dataPtr acc
  let disc ← loadU64 base L.discOff
  let ver ← loadU8 base L.verLevelOff
  let f0 ← loadU64 base L.feedIdOff
  let f1 ← loadU64 base (L.feedIdOff + 8)
  let f2 ← loadU64 base (L.feedIdOff + 16)
  let f3 ← loadU64 base (L.feedIdOff + 24)
  let price ← loadU64 base L.priceOff
  let conf ← loadU64 base L.confOff
  let expo ← loadU32 base L.expoOff
  let pubTime ← loadU64 base L.publishTimeOff
  let slot ← loadU64 base L.postedSlotOff
  Pure.pure ⟨disc, ver, ⟨f0, f1, f2, f3⟩, price, conf, expo, pubTime, slot⟩

theorem readPythV2View_eq_decode {s : SvmState} {acc : AccountView} {ba : ByteArray}
    {L : PythV2Layout} (hm : ViewDataMatches s acc ba) (hwf : L.WellFormed)
    (hLen : L.minSize ≤ (UInt64.ofNat ba.size).toNat) :
    readPythV2View acc L s = .ok (decodePythV2 ba L) s := by
  rcases hwf with ⟨hD, hV, hF, hP, hC, hE, hT, hS⟩
  have hLim : (UInt64.ofNat ba.size).toNat < 2 ^ 64 := (UInt64.ofNat ba.size).toNat_lt
  have hA8 := add_const_toNat (a := L.feedIdOff) (c := 8) (by
    have : (8 : UInt64).toNat = 8 := rfl
    omega)
  have hA16 := add_const_toNat (a := L.feedIdOff) (c := 16) (by
    have : (16 : UInt64).toNat = 16 := rfl
    omega)
  have hA24 := add_const_toNat (a := L.feedIdOff) (c := 24) (by
    have : (24 : UInt64).toNat = 24 := rfl
    omega)
  have h1 := view_loadU64 hm (off := L.discOff) (Nat.le_trans hD hLen)
  have h2 := view_loadU8 hm (off := L.verLevelOff) (Nat.le_trans hV hLen)
  have hf0 := view_loadU64 hm (off := L.feedIdOff) (by omega)
  have hf1 := view_loadU64 hm (off := L.feedIdOff + 8) (by
    have : (8 : UInt64).toNat = 8 := rfl
    rw [hA8]
    omega)
  have hf2 := view_loadU64 hm (off := L.feedIdOff + 16) (by
    have : (16 : UInt64).toNat = 16 := rfl
    rw [hA16]
    omega)
  have hf3 := view_loadU64 hm (off := L.feedIdOff + 24) (by
    have : (24 : UInt64).toNat = 24 := rfl
    rw [hA24]
    omega)
  have h4 := view_loadU64 hm (off := L.priceOff) (Nat.le_trans hP hLen)
  have h5 := view_loadU64 hm (off := L.confOff) (Nat.le_trans hC hLen)
  have h6 := view_loadU32 hm (off := L.expoOff) (Nat.le_trans hE hLen)
  have h7 := view_loadU64 hm (off := L.publishTimeOff) (Nat.le_trans hT hLen)
  have h8 := view_loadU64 hm (off := L.postedSlotOff) (Nat.le_trans hS hLen)
  rw [hA8] at hf1
  rw [hA16] at hf2
  rw [hA24] at hf3
  unfold readPythV2View decodePythV2
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
    h1, h2, hf0, hf1, hf2, hf3, h4, h5, h6, h7, h8, byteArrayReadPubkey]
  rfl

@[inline] def queryPythV2 {ι : Type} {l : Nat} (i : ι) (L : PythV2Layout := pythV2FullLayout) :
    Query ι l PythV2Reading := do
  let disc ← Query.word i L.discOff
  let ver ← Query.byte i L.verLevelOff
  let feedId ← pubkeyField i L.feedIdOff
  let price ← Query.word i L.priceOff
  let conf ← Query.word i L.confOff
  let expo ← Query.tag i L.expoOff
  let pubTime ← Query.word i L.publishTimeOff
  let slot ← Query.word i L.postedSlotOff
  Pure.pure ⟨disc, ver, feedId, price, conf, expo, pubTime, slot⟩

theorem queryPythV2_eval {ι : Type} {l : Nat} (i : ι) (L : PythV2Layout) (x : Query.Inputs ι) :
    (queryPythV2 (l := l) i L).eval x = .ok (decodePythV2 (x.acct i).data L) := rfl

theorem queryPythV2_bounded {ι : Type} {l : Nat} (i : ι) {L : PythV2Layout}
    (hwf : L.WellFormed) {x : Query.Inputs ι}
    (hLen : L.minSize ≤ (UInt64.ofNat (x.acct i).data.size).toNat) :
    (queryPythV2 (l := l) i L).bounded x := by
  rcases hwf with ⟨hD, hV, hF, hP, hC, hE, hT, hS⟩
  refine ⟨fits_sub hLen hD, fun _ _ => ⟨fits_sub hLen hV, fun _ _ => ⟨fits_sub hLen hF, fun _ _ =>
    ⟨fits_sub hLen hP, fun _ _ => ⟨fits_sub hLen hC, fun _ _ => ⟨fits_sub hLen hE, fun _ _ =>
    ⟨fits_sub hLen hT, fun _ _ => ⟨fits_sub hLen hS, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩

/-- Pyth V2 validity enforcing discriminator, `Full` verLevel, expected feedId, positive price,
    `postedSlot` freshness, `publishTime` max-age + future-skew freshness, and bps confidence bound. -/
def PythV2Valid (r : PythV2Reading) (expectedFeedId : Pubkey)
    (currentSlot maxAgeSlots currentTime maxAgeSec maxConfBps : UInt64)
    (maxFutureSkewSec : UInt64 := 30) (expectedDisc : UInt64 := PYTH_V2_DISCRIMINATOR) : Prop :=
  r.discriminator = expectedDisc ∧ r.verLevel = PYTH_V2_VER_FULL ∧ r.feedId = expectedFeedId ∧
  0 < r.priceInt ∧ FeedFreshSlot currentSlot r.postedSlot maxAgeSlots ∧
  FeedFreshTimeSkew currentTime r.publishTime maxAgeSec maxFutureSkewSec ∧
  PythConfBpsOk r.price r.conf maxConfBps

@[inline] def requireValidPythV2 (r : PythV2Reading) (expectedFeedId : Pubkey)
    (currentSlot maxAgeSlots currentTime maxAgeSec maxConfBps err : UInt64)
    (maxFutureSkewSec : UInt64 := 30) (expectedDisc : UInt64 := PYTH_V2_DISCRIMINATOR) :
    Query.Scalar Unit := do
  Query.Scalar.require (r.discriminator == expectedDisc) err
  Query.Scalar.require (r.verLevel == PYTH_V2_VER_FULL) err
  Query.Scalar.require (pubkeyEq4 r.feedId expectedFeedId) err
  requireFreshSlot currentSlot r.postedSlot maxAgeSlots err
  requireFreshTimeSkew currentTime r.publishTime maxAgeSec err maxFutureSkewSec
  requirePythConfBps r.price r.conf maxConfBps err

theorem requireValidPythV2_eval_ok_iff (r : PythV2Reading) (expectedFeedId : Pubkey)
    (currentSlot maxAgeSlots currentTime maxAgeSec maxConfBps err maxFutureSkewSec expectedDisc : UInt64) :
    (requireValidPythV2 r expectedFeedId currentSlot maxAgeSlots currentTime maxAgeSec
        maxConfBps err maxFutureSkewSec expectedDisc).eval = .ok () ↔
      PythV2Valid r expectedFeedId currentSlot maxAgeSlots currentTime maxAgeSec
          maxConfBps maxFutureSkewSec expectedDisc ∧
        r.price.toNat * maxConfBps.toNat / BPS_DENOM.toNat < 2 ^ 64 := by
  unfold requireValidPythV2 PythV2Valid PythV2Reading.priceInt
  simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_require, beq_iff_eq,
    pubkeyEq4_eq_true_iff, requireFreshSlot_eval_ok_iff, requireFreshTimeSkew_eval_ok_iff,
    requirePythConfBps_eval_ok_iff]
  exact ⟨fun ⟨_, hD, _, hV, _, hF, _, hS, _, hT, hC, hFit⟩ => ⟨⟨hD, hV, hF, hC.1, hS, hT, hC⟩, hFit⟩,
    fun ⟨⟨hD, hV, hF, _, hS, hT, hC⟩, hFit⟩ => ⟨(), hD, (), hV, (), hF, (), hS, (), hT, hC, hFit⟩⟩

/-! ### 4. Switchboard V2 `AggregatorAccountData` (Packed) & On-Demand `PullFeedAccountData` -/

/-- Packed Switchboard V2 `AggregatorAccountData` (`roundOpenSlot @ 350`, `mantissaLo @ 366`,
    `mantissaHi @ 374`, `scale @ 382`, `minSize = 386`). -/
structure SwitchboardV2AggregatorLayout where
  roundOpenSlotOff : UInt64 := 350
  mantissaLoOff    : UInt64 := 366
  mantissaHiOff    : UInt64 := 374
  scaleOff         : UInt64 := 382
  minSize          : Nat := 386

def SwitchboardV2AggregatorLayout.WellFormed (L : SwitchboardV2AggregatorLayout) : Prop :=
  L.roundOpenSlotOff.toNat + 8 ≤ L.minSize ∧ L.mantissaLoOff.toNat + 8 ≤ L.minSize ∧
  L.mantissaHiOff.toNat + 8 ≤ L.minSize ∧ L.scaleOff.toNat + 4 ≤ L.minSize

abbrev switchboardV2AggregatorLayout : SwitchboardV2AggregatorLayout := {}

theorem switchboardV2AggregatorLayout_wf : switchboardV2AggregatorLayout.WellFormed := by
  unfold SwitchboardV2AggregatorLayout.WellFormed switchboardV2AggregatorLayout
  decide

structure SwitchboardV2Reading where
  roundOpenSlot : UInt64
  mantissaLo    : UInt64
  mantissaHi    : UInt64
  scale         : UInt32
  deriving DecidableEq, Repr

def SwitchboardV2Reading.mantissaInt (r : SwitchboardV2Reading) : Int :=
  u128ToI128 r.mantissaLo r.mantissaHi

abbrev SwitchboardV2AggregatorReading := SwitchboardV2Reading

def decodeSwitchboardV2Aggregator (ba : ByteArray)
    (L : SwitchboardV2AggregatorLayout := switchboardV2AggregatorLayout) : SwitchboardV2Reading where
  roundOpenSlot := byteArrayReadU64 ba L.roundOpenSlotOff.toNat
  mantissaLo    := byteArrayReadU64 ba L.mantissaLoOff.toNat
  mantissaHi    := byteArrayReadU64 ba L.mantissaHiOff.toNat
  scale         := byteArrayReadU32 ba L.scaleOff.toNat

@[inline] def readSwitchboardV2AggregatorView (acc : AccountView)
    (L : SwitchboardV2AggregatorLayout := switchboardV2AggregatorLayout) :
    SolanaM SwitchboardV2Reading := do
  let base := AccountView.dataPtr acc
  let slot ← loadU64 base L.roundOpenSlotOff
  let mLo ← loadU64 base L.mantissaLoOff
  let mHi ← loadU64 base L.mantissaHiOff
  let scale ← loadU32 base L.scaleOff
  Pure.pure ⟨slot, mLo, mHi, scale⟩

theorem readSwitchboardV2AggregatorView_eq_decode {s : SvmState} {acc : AccountView} {ba : ByteArray}
    {L : SwitchboardV2AggregatorLayout} (hm : ViewDataMatches s acc ba) (hwf : L.WellFormed)
    (hLen : L.minSize ≤ (UInt64.ofNat ba.size).toNat) :
    readSwitchboardV2AggregatorView acc L s = .ok (decodeSwitchboardV2Aggregator ba L) s := by
  rcases hwf with ⟨hSl, hLo, hHi, hSc⟩
  have h1 := view_loadU64 hm (off := L.roundOpenSlotOff) (Nat.le_trans hSl hLen)
  have h2 := view_loadU64 hm (off := L.mantissaLoOff) (Nat.le_trans hLo hLen)
  have h3 := view_loadU64 hm (off := L.mantissaHiOff) (Nat.le_trans hHi hLen)
  have h4 := view_loadU32 hm (off := L.scaleOff) (Nat.le_trans hSc hLen)
  unfold readSwitchboardV2AggregatorView decodeSwitchboardV2Aggregator
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, h1, h2, h3, h4]

@[inline] def querySwitchboardV2Aggregator {ι : Type} {l : Nat} (i : ι)
    (L : SwitchboardV2AggregatorLayout := switchboardV2AggregatorLayout) :
    Query ι l SwitchboardV2Reading := do
  let slot ← Query.word i L.roundOpenSlotOff
  let mLo ← Query.word i L.mantissaLoOff
  let mHi ← Query.word i L.mantissaHiOff
  let scale ← Query.tag i L.scaleOff
  Pure.pure ⟨slot, mLo, mHi, scale⟩

theorem querySwitchboardV2Aggregator_eval {ι : Type} {l : Nat} (i : ι)
    (L : SwitchboardV2AggregatorLayout) (x : Query.Inputs ι) :
    (querySwitchboardV2Aggregator (l := l) i L).eval x =
      .ok (decodeSwitchboardV2Aggregator (x.acct i).data L) := rfl

theorem querySwitchboardV2Aggregator_bounded {ι : Type} {l : Nat} (i : ι)
    {L : SwitchboardV2AggregatorLayout} (hwf : L.WellFormed) {x : Query.Inputs ι}
    (hLen : L.minSize ≤ (UInt64.ofNat (x.acct i).data.size).toNat) :
    (querySwitchboardV2Aggregator (l := l) i L).bounded x := by
  rcases hwf with ⟨hSl, hLo, hHi, hSc⟩
  refine ⟨fits_sub hLen hSl, fun _ _ => ⟨fits_sub hLen hLo, fun _ _ =>
    ⟨fits_sub hLen hHi, fun _ _ => ⟨fits_sub hLen hSc, fun _ _ => trivial⟩⟩⟩⟩

def SwitchboardV2Valid (r : SwitchboardV2Reading) (currentSlot maxAgeSlots : UInt64)
    (maxScale : UInt32 := 18) : Prop :=
  0 < r.mantissaInt ∧ r.scale ≤ maxScale ∧ FeedFreshSlot currentSlot r.roundOpenSlot maxAgeSlots

@[inline] def requireValidSwitchboardV2 (r : SwitchboardV2Reading)
    (currentSlot maxAgeSlots err : UInt64) (maxScale : UInt32 := 18) : Query.Scalar Unit := do
  Query.Scalar.require (isPosI128 r.mantissaLo r.mantissaHi) err
  Query.Scalar.require (r.scale <= maxScale) err
  requireFreshSlot currentSlot r.roundOpenSlot maxAgeSlots err

theorem requireValidSwitchboardV2_eval_ok_iff (r : SwitchboardV2Reading)
    (currentSlot maxAgeSlots err : UInt64) (maxScale : UInt32) :
    (requireValidSwitchboardV2 r currentSlot maxAgeSlots err maxScale).eval = .ok () ↔
      SwitchboardV2Valid r currentSlot maxAgeSlots maxScale := by
  unfold requireValidSwitchboardV2 SwitchboardV2Valid SwitchboardV2Reading.mantissaInt
  simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_require, isPosI128_iff,
    decide_eq_true_eq, requireFreshSlot_eval_ok_iff]
  exact ⟨fun ⟨_, hM, _, hS, hF⟩ => ⟨hM, hS, hF⟩, fun ⟨hM, hS, hF⟩ => ⟨(), hM, (), hS, hF⟩⟩

/-- Official Switchboard On-Demand `PullFeedAccountData` layout (`PRECISION = 18`, `CurrentResult`
    at byte 2264, `minSize = 2392`, matching `Percolator/OracleAdapter.lean`). -/
structure SwitchboardOnDemandLayout where
  resValLoOff   : UInt64 := 2264
  resValHiOff   : UInt64 := 2272
  resStdLoOff   : UInt64 := 2280
  resStdHiOff   : UInt64 := 2288
  numSamplesOff : UInt64 := 2360
  resSlotOff    : UInt64 := 2368
  minSize       : Nat := 2392

def SwitchboardOnDemandLayout.WellFormed (L : SwitchboardOnDemandLayout) : Prop :=
  L.resValLoOff.toNat + 8 ≤ L.minSize ∧ L.resValHiOff.toNat + 8 ≤ L.minSize ∧
  L.resStdLoOff.toNat + 8 ≤ L.minSize ∧ L.resStdHiOff.toNat + 8 ≤ L.minSize ∧
  L.numSamplesOff.toNat + 1 ≤ L.minSize ∧ L.resSlotOff.toNat + 8 ≤ L.minSize

abbrev switchboardOnDemandLayout : SwitchboardOnDemandLayout := {}

theorem switchboardOnDemandLayout_wf : switchboardOnDemandLayout.WellFormed := by
  unfold SwitchboardOnDemandLayout.WellFormed switchboardOnDemandLayout
  decide

structure SwitchboardOnDemandReading where
  valLo      : UInt64
  valHi      : UInt64
  stdLo      : UInt64
  stdHi      : UInt64
  numSamples : UInt8
  slot       : UInt64
  deriving DecidableEq, Repr

def SwitchboardOnDemandReading.valueInt (r : SwitchboardOnDemandReading) : Int :=
  u128ToI128 r.valLo r.valHi

def decodeSwitchboardOnDemand (ba : ByteArray)
    (L : SwitchboardOnDemandLayout := switchboardOnDemandLayout) : SwitchboardOnDemandReading where
  valLo := byteArrayReadU64 ba L.resValLoOff.toNat
  valHi := byteArrayReadU64 ba L.resValHiOff.toNat
  stdLo := byteArrayReadU64 ba L.resStdLoOff.toNat
  stdHi := byteArrayReadU64 ba L.resStdHiOff.toNat
  numSamples := byteArrayRead ba L.numSamplesOff.toNat
  slot := byteArrayReadU64 ba L.resSlotOff.toNat

@[inline] def querySwitchboardOnDemand {ι : Type} {l : Nat} (i : ι)
    (L : SwitchboardOnDemandLayout := switchboardOnDemandLayout) :
    Query ι l SwitchboardOnDemandReading := do
  let vLo ← Query.word i L.resValLoOff
  let vHi ← Query.word i L.resValHiOff
  let sLo ← Query.word i L.resStdLoOff
  let sHi ← Query.word i L.resStdHiOff
  let nSamp ← Query.byte i L.numSamplesOff
  let slot ← Query.word i L.resSlotOff
  Pure.pure ⟨vLo, vHi, sLo, sHi, nSamp, slot⟩

theorem querySwitchboardOnDemand_eval {ι : Type} {l : Nat} (i : ι)
    (L : SwitchboardOnDemandLayout) (x : Query.Inputs ι) :
    (querySwitchboardOnDemand (l := l) i L).eval x =
      .ok (decodeSwitchboardOnDemand (x.acct i).data L) := rfl

theorem querySwitchboardOnDemand_bounded {ι : Type} {l : Nat} (i : ι)
    {L : SwitchboardOnDemandLayout} (hwf : L.WellFormed) {x : Query.Inputs ι}
    (hLen : L.minSize ≤ (UInt64.ofNat (x.acct i).data.size).toNat) :
    (querySwitchboardOnDemand (l := l) i L).bounded x := by
  rcases hwf with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨fits_sub hLen h1, fun _ _ => ⟨fits_sub hLen h2, fun _ _ =>
    ⟨fits_sub hLen h3, fun _ _ => ⟨fits_sub hLen h4, fun _ _ =>
    ⟨fits_sub hLen h5, fun _ _ => ⟨fits_sub hLen h6, fun _ _ => trivial⟩⟩⟩⟩⟩⟩

end LeanSVM.Verify.DslFeeds

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslFeeds."
