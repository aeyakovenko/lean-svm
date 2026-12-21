import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslFeeds

Deliverable for `lean-svm#128` Item `#25` — Typed External-Feed Decoders for:
1. **Pyth V2 (`PriceUpdateV2`)**: discriminator/magic, `verLevel : UInt8`, `feedId : Pubkey` (32B),
   `price : UInt64` (i64 two's complement), `conf : UInt64`, `expo : UInt32` (i32 two's complement),
   `publishTime : UInt64` (i64), `postedSlot : UInt64`.
2. **Chainlink OCR2**: `round : UInt64`, `priceLo : UInt64`, `priceHi : UInt64` (i128 / i64),
   `timestamp : UInt64`, `decimals : UInt8`.
3. **Switchboard**: `mantissaLo : UInt64`, `mantissaHi : UInt64` (i128), `scale : UInt32`,
   `slot : UInt64`.

Every feed provides:
- Pure `ByteArray` decoder (`decodePythV2`, `decodeChainlink`, `decodeSwitchboard`),
- Direct `AccountView` (`SolanaM`) reader + exact `SvmState` ↔ `ByteArray` spec lemmas,
- Declarative `Query` reader + `bounded` + `eval_eq` theorems,
- Signed two's-complement conversion lemmas + freshness (`FeedFreshSlot`, `FeedFreshTime`) and
  confidence (`PythConfBpsOk`) predicates and `Query.Scalar` / `Query` guard combinators.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslFeeds

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.AccountView

/-! ### 1. Signed Two's-Complement Helpers & Freshness/Confidence Predicates -/

/-- Interpret a 64-bit little-endian word as a signed 64-bit two's-complement integer. -/
def u64ToI64 (w : UInt64) : Int :=
  if w.toNat < 2 ^ 63 then (w.toNat : Int) else (w.toNat : Int) - (2 ^ 64 : Int)

/-- Interpret a 32-bit little-endian word as a signed 32-bit two's-complement integer. -/
def u32ToI32 (w : UInt32) : Int :=
  if w.toNat < 2 ^ 31 then (w.toNat : Int) else (w.toNat : Int) - (2 ^ 32 : Int)

/-- Interpret a `(lo, hi)` pair of 64-bit words as a signed 128-bit two's-complement integer. -/
def u128ToI128 (lo hi : UInt64) : Int :=
  let raw : Nat := lo.toNat + hi.toNat * 2 ^ 64
  if hi.toNat < 2 ^ 63 then (raw : Int) else (raw : Int) - (2 ^ 128 : Int)

/-- Branchless BPF check that a two's-complement `i64` word is strictly positive (`> 0`). -/
@[inline] def isPosI64 (w : UInt64) : Bool :=
  0 < w && w < 0x8000000000000000

/-- Branchless BPF check that a two's-complement `i64` word is non-negative (`≥ 0`). -/
@[inline] def isNonNegI64 (w : UInt64) : Bool :=
  w < 0x8000000000000000

/-- Branchless BPF check that a two's-complement `i128` `(lo, hi)` is strictly positive (`> 0`). -/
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
    constructor
    · intro hLt'
      exact absurd hLt' h
    · intro hGe
      omega

theorem isPosI64_iff (w : UInt64) : isPosI64 w = true ↔ 0 < u64ToI64 w := by
  have hSign : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
  have hZero : (0 : UInt64).toNat = 0 := rfl
  have hLt : w.toNat < 2 ^ 64 := w.toNat_lt
  unfold isPosI64 u64ToI64
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hSign, hZero]
  split
  · rename_i h
    omega
  · rename_i h
    omega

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
  · rename_i h
    omega
  · rename_i h
    omega

/-- Slot freshness predicate: `feedSlot ≤ currentSlot` and `currentSlot - feedSlot ≤ maxAgeSlots`. -/
def FeedFreshSlot (currentSlot feedSlot maxAgeSlots : UInt64) : Prop :=
  feedSlot.toNat ≤ currentSlot.toNat ∧ currentSlot.toNat - feedSlot.toNat ≤ maxAgeSlots.toNat

/-- Declarative `Scalar` guard enforcing `FeedFreshSlot`. -/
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

/-- Timestamp freshness predicate for non-negative `i64` Unix timestamps. -/
def FeedFreshTime (currentTime publishTime maxAgeSec : UInt64) : Prop :=
  0 ≤ u64ToI64 currentTime ∧ 0 ≤ u64ToI64 publishTime ∧
  publishTime.toNat ≤ currentTime.toNat ∧ currentTime.toNat - publishTime.toNat ≤ maxAgeSec.toNat

/-- Declarative `Scalar` guard enforcing `FeedFreshTime`. -/
@[inline] def requireFreshTime (currentTime publishTime maxAgeSec err : UInt64) : Query.Scalar Unit :=
  Query.Scalar.require
    (isNonNegI64 currentTime && isNonNegI64 publishTime &&
     publishTime <= currentTime && currentTime - publishTime <= maxAgeSec) err

theorem requireFreshTime_eval_ok_iff (currentTime publishTime maxAgeSec err : UInt64) {u : Unit} :
    (requireFreshTime currentTime publishTime maxAgeSec err).eval = .ok u ↔
      FeedFreshTime currentTime publishTime maxAgeSec := by
  cases u
  rw [requireFreshTime, Query.Scalar.eval_ok_require]
  simp only [Bool.and_eq_true, isNonNegI64_iff, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    FeedFreshTime, and_assoc]
  constructor
  · rintro ⟨h1, h2, hLe, hAge⟩
    rw [UInt64.toNat_sub_of_le currentTime publishTime (UInt64.le_iff_toNat_le.mpr hLe)] at hAge
    exact ⟨h1, h2, hLe, hAge⟩
  · rintro ⟨h1, h2, hLe, hAge⟩
    refine ⟨h1, h2, hLe, ?_⟩
    rw [UInt64.toNat_sub_of_le currentTime publishTime (UInt64.le_iff_toNat_le.mpr hLe)]
    exact hAge

/-- Confidence-interval bound in basis points: `price > 0` (as signed i64) and
    `conf ≤ floor(price * maxConfBps / 10_000)`. -/
def PythConfBpsOk (price conf maxConfBps : UInt64) : Prop :=
  0 < u64ToI64 price ∧ conf.toNat ≤ price.toNat * maxConfBps.toNat / BPS_DENOM.toNat

/-- Declarative `Scalar` guard enforcing `PythConfBpsOk` via overflow-safe `bpsFloor`. -/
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

private theorem fits_of_minSize {ι : Type} {x : Query.Inputs ι} {i : ι} {off : UInt64}
    {w minSz : Nat} (hMin : minSz ≤ (x.acct i).data.size) (hSmall : (x.acct i).data.size < 2 ^ 64)
    (hBound : off.toNat + w ≤ minSz) : Fits x i off w := by
  unfold Fits AccountRegion.fits
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSmall]
  omega

private theorem fits_sub {ι : Type} {x : Query.Inputs ι} {i : ι} {off : UInt64} {w minSz : Nat}
    (hMin : minSz ≤ (UInt64.ofNat (x.acct i).data.size).toNat)
    (hBound : off.toNat + w ≤ minSz) : Fits x i off w := by
  unfold Fits AccountRegion.fits
  omega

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

private theorem view_loadPubkey {s : SvmState} {acc : AccountView} {ba : ByteArray}
    (hm : ViewDataMatches s acc ba) {off : UInt64}
    (hFit : off.toNat + 32 ≤ (UInt64.ofNat ba.size).toNat) :
    (do
      let base := AccountView.dataPtr acc
      let w0 ← loadU64 base off
      let w1 ← loadU64 base (off + 8)
      let w2 ← loadU64 base (off + 16)
      let w3 ← loadU64 base (off + 24)
      Pure.pure (Pubkey.mk w0 w1 w2 w3)) s =
    .ok (byteArrayReadPubkey ba off.toNat) s := by
  have hLim : (UInt64.ofNat ba.size).toNat < 2 ^ 64 := (UInt64.ofNat ba.size).toNat_lt
  have hA8 : (off + 8).toNat = off.toNat + 8 := by
    rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hA16 : (off + 16).toNat = off.toNat + 16 := by
    rw [UInt64.toNat_add, show (16 : UInt64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hA24 : (off + 24).toNat = off.toNat + 24 := by
    rw [UInt64.toNat_add, show (24 : UInt64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hw0 := view_loadU64 hm (off := off) (by omega)
  have hw1 := view_loadU64 hm (off := off + 8) (by
    rw [hA8]
    omega)
  have hw2 := view_loadU64 hm (off := off + 16) (by
    rw [hA16]
    omega)
  have hw3 := view_loadU64 hm (off := off + 24) (by
    rw [hA24]
    omega)
  rw [hA8] at hw1
  rw [hA16] at hw2
  rw [hA24] at hw3
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hw0, hw1, hw2, hw3,
    byteArrayReadPubkey]

/-! ### 3. Pyth V2 (`PriceUpdateV2`) Typed Decoder -/

/-- Canonical Anchor discriminator for Pyth V2 `PriceUpdateV2` (`[34, 241, 35, 99, 157, 126, 244, 205]` LE). -/
abbrev PYTH_V2_DISCRIMINATOR : UInt64 := 0xcdf47e9d6323f122

/-- `VerificationLevel::Full` tag in Pyth V2 `PriceUpdateV2`. -/
abbrev PYTH_V2_VER_FULL : UInt8 := 1

/-- Byte layout for Pyth V2 `PriceUpdateV2` (defaulting to standard `VerificationLevel::Full` = 133B). -/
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

/-- Well-formedness: every field in `PythV2Layout` lies strictly within `minSize`. -/
def PythV2Layout.WellFormed (L : PythV2Layout) : Prop :=
  L.discOff.toNat + 8 ≤ L.minSize ∧
  L.verLevelOff.toNat + 1 ≤ L.minSize ∧
  L.feedIdOff.toNat + 32 ≤ L.minSize ∧
  L.priceOff.toNat + 8 ≤ L.minSize ∧
  L.confOff.toNat + 8 ≤ L.minSize ∧
  L.expoOff.toNat + 4 ≤ L.minSize ∧
  L.publishTimeOff.toNat + 8 ≤ L.minSize ∧
  L.postedSlotOff.toNat + 8 ≤ L.minSize

/-- Default `VerificationLevel::Full` `PriceUpdateV2` layout (133 bytes). -/
abbrev pythV2FullLayout : PythV2Layout := {}

theorem pythV2FullLayout_wf : pythV2FullLayout.WellFormed := by
  unfold PythV2Layout.WellFormed pythV2FullLayout
  decide

/-- Decoded Pyth V2 `PriceUpdateV2` fields. -/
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

/-- Signed `i64` price projection of a `PythV2Reading`. -/
def PythV2Reading.priceInt (r : PythV2Reading) : Int := u64ToI64 r.price

/-- Signed `i32` exponent projection of a `PythV2Reading`. -/
def PythV2Reading.expoInt (r : PythV2Reading) : Int := u32ToI32 r.expo

/-- Signed `i64` publish timestamp projection of a `PythV2Reading`. -/
def PythV2Reading.publishTimeInt (r : PythV2Reading) : Int := u64ToI64 r.publishTime

/-- Pure `ByteArray` decoder for Pyth V2 `PriceUpdateV2`. -/
def decodePythV2 (ba : ByteArray) (L : PythV2Layout := pythV2FullLayout) : PythV2Reading where
  discriminator := byteArrayReadU64 ba L.discOff.toNat
  verLevel      := byteArrayRead ba L.verLevelOff.toNat
  feedId        := byteArrayReadPubkey ba L.feedIdOff.toNat
  price         := byteArrayReadU64 ba L.priceOff.toNat
  conf          := byteArrayReadU64 ba L.confOff.toNat
  expo          := byteArrayReadU32 ba L.expoOff.toNat
  publishTime   := byteArrayReadU64 ba L.publishTimeOff.toNat
  postedSlot    := byteArrayReadU64 ba L.postedSlotOff.toNat

/-- Direct `AccountView` reader for Pyth V2 `PriceUpdateV2` (zero heap allocation). -/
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

/-- Exact `SvmState` ↔ `ByteArray` spec lemma for `readPythV2View`. -/
theorem readPythV2View_eq_decode {s : SvmState} {acc : AccountView} {ba : ByteArray}
    {L : PythV2Layout} (hm : ViewDataMatches s acc ba) (hwf : L.WellFormed)
    (hLen : L.minSize ≤ (UInt64.ofNat ba.size).toNat) :
    readPythV2View acc L s = .ok (decodePythV2 ba L) s := by
  rcases hwf with ⟨hD, hV, hF, hP, hC, hE, hT, hS⟩
  have h1 := view_loadU64 hm (off := L.discOff) (Nat.le_trans hD hLen)
  have h2 := view_loadU8 hm (off := L.verLevelOff) (Nat.le_trans hV hLen)
  have h3 := view_loadPubkey hm (off := L.feedIdOff) (Nat.le_trans hF hLen)
  have h4 := view_loadU64 hm (off := L.priceOff) (Nat.le_trans hP hLen)
  have h5 := view_loadU64 hm (off := L.confOff) (Nat.le_trans hC hLen)
  have h6 := view_loadU32 hm (off := L.expoOff) (Nat.le_trans hE hLen)
  have h7 := view_loadU64 hm (off := L.publishTimeOff) (Nat.le_trans hT hLen)
  have h8 := view_loadU64 hm (off := L.postedSlotOff) (Nat.le_trans hS hLen)
  unfold readPythV2View decodePythV2
  have hLim : (UInt64.ofNat ba.size).toNat < 2 ^ 64 := (UInt64.ofNat ba.size).toNat_lt
  have hA8 : (L.feedIdOff + 8).toNat = L.feedIdOff.toNat + 8 := by
    rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hA16 : (L.feedIdOff + 16).toNat = L.feedIdOff.toNat + 16 := by
    rw [UInt64.toNat_add, show (16 : UInt64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hA24 : (L.feedIdOff + 24).toNat = L.feedIdOff.toNat + 24 := by
    rw [UInt64.toNat_add, show (24 : UInt64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hf0 := view_loadU64 hm (off := L.feedIdOff) (by omega)
  have hf1 := view_loadU64 hm (off := L.feedIdOff + 8) (by
    rw [hA8]
    omega)
  have hf2 := view_loadU64 hm (off := L.feedIdOff + 16) (by
    rw [hA16]
    omega)
  have hf3 := view_loadU64 hm (off := L.feedIdOff + 24) (by
    rw [hA24]
    omega)
  rw [hA8] at hf1
  rw [hA16] at hf2
  rw [hA24] at hf3
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
    h1, h2, hf0, hf1, hf2, hf3, h4, h5, h6, h7, h8, byteArrayReadPubkey]

/-- Declarative `Query` decoder for Pyth V2 `PriceUpdateV2`. -/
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

/-- Checked Pyth V2 validity predicate (discriminator, full verification level, expected feedId,
    positive price, slot freshness, and bps confidence bound). -/
def PythV2Valid (r : PythV2Reading) (expectedFeedId : Pubkey) (currentSlot maxAgeSlots maxConfBps : UInt64)
    (expectedDisc : UInt64 := PYTH_V2_DISCRIMINATOR) : Prop :=
  r.discriminator = expectedDisc ∧
  r.verLevel = PYTH_V2_VER_FULL ∧
  r.feedId = expectedFeedId ∧
  0 < r.priceInt ∧
  FeedFreshSlot currentSlot r.postedSlot maxAgeSlots ∧
  PythConfBpsOk r.price r.conf maxConfBps

/-- Declarative `Query.Scalar` validator for a decoded `PythV2Reading`. -/
@[inline] def requireValidPythV2 (r : PythV2Reading) (expectedFeedId : Pubkey)
    (currentSlot maxAgeSlots maxConfBps err : UInt64)
    (expectedDisc : UInt64 := PYTH_V2_DISCRIMINATOR) : Query.Scalar Unit := do
  Query.Scalar.require (r.discriminator == expectedDisc) err
  Query.Scalar.require (r.verLevel == PYTH_V2_VER_FULL) err
  Query.Scalar.require (pubkeyEq4 r.feedId expectedFeedId) err
  requireFreshSlot currentSlot r.postedSlot maxAgeSlots err
  requirePythConfBps r.price r.conf maxConfBps err

theorem requireValidPythV2_eval_ok_iff (r : PythV2Reading) (expectedFeedId : Pubkey)
    (currentSlot maxAgeSlots maxConfBps err expectedDisc : UInt64) :
    (requireValidPythV2 r expectedFeedId currentSlot maxAgeSlots maxConfBps err expectedDisc).eval = .ok () ↔
      PythV2Valid r expectedFeedId currentSlot maxAgeSlots maxConfBps expectedDisc ∧
        r.price.toNat * maxConfBps.toNat / BPS_DENOM.toNat < 2 ^ 64 := by
  unfold requireValidPythV2 PythV2Valid PythV2Reading.priceInt
  simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_require, beq_iff_eq,
    pubkeyEq4_eq_true_iff, requireFreshSlot_eval_ok_iff, requirePythConfBps_eval_ok_iff]
  constructor
  · rintro ⟨_, hDisc, _, hVer, _, hFeed, _, hFresh, hConf, hFit⟩
    exact ⟨⟨hDisc, hVer, hFeed, hConf.1, hFresh, hConf⟩, hFit⟩
  · rintro ⟨⟨hDisc, hVer, hFeed, _, hFresh, hConf⟩, hFit⟩
    exact ⟨(), hDisc, (), hVer, (), hFeed, (), hFresh, hConf, hFit⟩

/-! ### 4. Chainlink OCR2 Typed Decoder -/

/-- Byte layout for a Chainlink Solana OCR2 transmission / feed account.
    Default offsets match a 48-byte `Transmission` record (`slot`, `timestamp`, `padding`, `answer:i128`)
    at a chosen record offset `recOff` (default `192`, the first ring-buffer entry in `Transmissions`),
    with `decimals` at header offset `138`. -/
structure ChainlinkLayout where
  roundOff     : UInt64 := 192
  timestampOff : UInt64 := 200
  priceLoOff   : UInt64 := 216
  priceHiOff   : UInt64 := 224
  decimalsOff  : UInt64 := 138
  minSize      : Nat := 232

def ChainlinkLayout.WellFormed (L : ChainlinkLayout) : Prop :=
  L.roundOff.toNat + 8 ≤ L.minSize ∧
  L.timestampOff.toNat + 8 ≤ L.minSize ∧
  L.priceLoOff.toNat + 8 ≤ L.minSize ∧
  L.priceHiOff.toNat + 8 ≤ L.minSize ∧
  L.decimalsOff.toNat + 1 ≤ L.minSize

abbrev chainlinkDefaultLayout : ChainlinkLayout := {}

theorem chainlinkDefaultLayout_wf : chainlinkDefaultLayout.WellFormed := by
  unfold ChainlinkLayout.WellFormed chainlinkDefaultLayout
  decide

/-- Decoded Chainlink OCR2 round/price/timestamp reading. -/
structure ChainlinkReading where
  round     : UInt64
  timestamp : UInt64
  priceLo   : UInt64
  priceHi   : UInt64
  decimals  : UInt8
  deriving DecidableEq, Repr

/-- Signed `i128` price projection of a `ChainlinkReading`. -/
def ChainlinkReading.priceInt (r : ChainlinkReading) : Int := u128ToI128 r.priceLo r.priceHi

/-- Pure `ByteArray` decoder for Chainlink OCR2. -/
def decodeChainlink (ba : ByteArray) (L : ChainlinkLayout := chainlinkDefaultLayout) : ChainlinkReading where
  round     := byteArrayReadU64 ba L.roundOff.toNat
  timestamp := byteArrayReadU64 ba L.timestampOff.toNat
  priceLo   := byteArrayReadU64 ba L.priceLoOff.toNat
  priceHi   := byteArrayReadU64 ba L.priceHiOff.toNat
  decimals  := byteArrayRead ba L.decimalsOff.toNat

/-- Direct `AccountView` reader for Chainlink OCR2. -/
@[inline] def readChainlinkView (acc : AccountView) (L : ChainlinkLayout := chainlinkDefaultLayout) :
    SolanaM ChainlinkReading := do
  let base := AccountView.dataPtr acc
  let round ← loadU64 base L.roundOff
  let ts ← loadU64 base L.timestampOff
  let pLo ← loadU64 base L.priceLoOff
  let pHi ← loadU64 base L.priceHiOff
  let dec ← loadU8 base L.decimalsOff
  Pure.pure ⟨round, ts, pLo, pHi, dec⟩

/-- Exact `SvmState` ↔ `ByteArray` spec lemma for `readChainlinkView`. -/
theorem readChainlinkView_eq_decode {s : SvmState} {acc : AccountView} {ba : ByteArray}
    {L : ChainlinkLayout} (hm : ViewDataMatches s acc ba) (hwf : L.WellFormed)
    (hLen : L.minSize ≤ (UInt64.ofNat ba.size).toNat) :
    readChainlinkView acc L s = .ok (decodeChainlink ba L) s := by
  rcases hwf with ⟨hR, hT, hLo, hHi, hD⟩
  have h1 := view_loadU64 hm (off := L.roundOff) (Nat.le_trans hR hLen)
  have h2 := view_loadU64 hm (off := L.timestampOff) (Nat.le_trans hT hLen)
  have h3 := view_loadU64 hm (off := L.priceLoOff) (Nat.le_trans hLo hLen)
  have h4 := view_loadU64 hm (off := L.priceHiOff) (Nat.le_trans hHi hLen)
  have h5 := view_loadU8 hm (off := L.decimalsOff) (Nat.le_trans hD hLen)
  unfold readChainlinkView decodeChainlink
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, h1, h2, h3, h4, h5]

/-- Declarative `Query` decoder for Chainlink OCR2. -/
@[inline] def queryChainlink {ι : Type} {l : Nat} (i : ι)
    (L : ChainlinkLayout := chainlinkDefaultLayout) : Query ι l ChainlinkReading := do
  let round ← Query.word i L.roundOff
  let ts ← Query.word i L.timestampOff
  let pLo ← Query.word i L.priceLoOff
  let pHi ← Query.word i L.priceHiOff
  let dec ← Query.byte i L.decimalsOff
  Pure.pure ⟨round, ts, pLo, pHi, dec⟩

theorem queryChainlink_eval {ι : Type} {l : Nat} (i : ι) (L : ChainlinkLayout) (x : Query.Inputs ι) :
    (queryChainlink (l := l) i L).eval x = .ok (decodeChainlink (x.acct i).data L) := rfl

theorem queryChainlink_bounded {ι : Type} {l : Nat} (i : ι) {L : ChainlinkLayout}
    (hwf : L.WellFormed) {x : Query.Inputs ι}
    (hLen : L.minSize ≤ (UInt64.ofNat (x.acct i).data.size).toNat) :
    (queryChainlink (l := l) i L).bounded x := by
  rcases hwf with ⟨hR, hT, hLo, hHi, hD⟩
  refine ⟨fits_sub hLen hR, fun _ _ => ⟨fits_sub hLen hT, fun _ _ =>
    ⟨fits_sub hLen hLo, fun _ _ => ⟨fits_sub hLen hHi, fun _ _ =>
    ⟨fits_sub hLen hD, fun _ _ => trivial⟩⟩⟩⟩⟩

/-- Checked Chainlink validity predicate (positive i128 price + fresh timestamp). -/
def ChainlinkValid (r : ChainlinkReading) (currentTime maxAgeSec : UInt64) : Prop :=
  0 < r.priceInt ∧ FeedFreshTime currentTime r.timestamp maxAgeSec

@[inline] def requireValidChainlink (r : ChainlinkReading) (currentTime maxAgeSec err : UInt64) :
    Query.Scalar Unit := do
  Query.Scalar.require (isPosI128 r.priceLo r.priceHi) err
  requireFreshTime currentTime r.timestamp maxAgeSec err

theorem requireValidChainlink_eval_ok_iff (r : ChainlinkReading) (currentTime maxAgeSec err : UInt64) :
    (requireValidChainlink r currentTime maxAgeSec err).eval = .ok () ↔
      ChainlinkValid r currentTime maxAgeSec := by
  unfold requireValidChainlink ChainlinkValid ChainlinkReading.priceInt
  simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_require, isPosI128_iff,
    requireFreshTime_eval_ok_iff]
  exact ⟨fun ⟨_, hP, hF⟩ => ⟨hP, hF⟩, fun ⟨hP, hF⟩ => ⟨(), hP, hF⟩⟩

/-! ### 5. Switchboard Typed Decoder -/

/-- Byte layout for a Switchboard feed result (`mantissa : i128`, `scale : u32`, `slot : u64`).
    Default offsets match a compact 32-byte `SwitchboardDecimal + slot` block starting at offset 8
    (after an 8-byte Anchor discriminator). -/
structure SwitchboardLayout where
  mantissaLoOff : UInt64 := 8
  mantissaHiOff : UInt64 := 16
  scaleOff      : UInt64 := 24
  slotOff       : UInt64 := 28
  minSize       : Nat := 36

def SwitchboardLayout.WellFormed (L : SwitchboardLayout) : Prop :=
  L.mantissaLoOff.toNat + 8 ≤ L.minSize ∧
  L.mantissaHiOff.toNat + 8 ≤ L.minSize ∧
  L.scaleOff.toNat + 4 ≤ L.minSize ∧
  L.slotOff.toNat + 8 ≤ L.minSize

abbrev switchboardDefaultLayout : SwitchboardLayout := {}

theorem switchboardDefaultLayout_wf : switchboardDefaultLayout.WellFormed := by
  unfold SwitchboardLayout.WellFormed switchboardDefaultLayout
  decide

/-- Decoded Switchboard reading (`mantissa : i128`, `scale : u32`, `slot : u64`). -/
structure SwitchboardReading where
  mantissaLo : UInt64
  mantissaHi : UInt64
  scale      : UInt32
  slot       : UInt64
  deriving DecidableEq, Repr

/-- Signed `i128` mantissa projection of a `SwitchboardReading`. -/
def SwitchboardReading.mantissaInt (r : SwitchboardReading) : Int :=
  u128ToI128 r.mantissaLo r.mantissaHi

/-- Pure `ByteArray` decoder for Switchboard. -/
def decodeSwitchboard (ba : ByteArray) (L : SwitchboardLayout := switchboardDefaultLayout) :
    SwitchboardReading where
  mantissaLo := byteArrayReadU64 ba L.mantissaLoOff.toNat
  mantissaHi := byteArrayReadU64 ba L.mantissaHiOff.toNat
  scale      := byteArrayReadU32 ba L.scaleOff.toNat
  slot       := byteArrayReadU64 ba L.slotOff.toNat

/-- Direct `AccountView` reader for Switchboard. -/
@[inline] def readSwitchboardView (acc : AccountView)
    (L : SwitchboardLayout := switchboardDefaultLayout) : SolanaM SwitchboardReading := do
  let base := AccountView.dataPtr acc
  let mLo ← loadU64 base L.mantissaLoOff
  let mHi ← loadU64 base L.mantissaHiOff
  let scale ← loadU32 base L.scaleOff
  let slot ← loadU64 base L.slotOff
  Pure.pure ⟨mLo, mHi, scale, slot⟩

/-- Exact `SvmState` ↔ `ByteArray` spec lemma for `readSwitchboardView`. -/
theorem readSwitchboardView_eq_decode {s : SvmState} {acc : AccountView} {ba : ByteArray}
    {L : SwitchboardLayout} (hm : ViewDataMatches s acc ba) (hwf : L.WellFormed)
    (hLen : L.minSize ≤ (UInt64.ofNat ba.size).toNat) :
    readSwitchboardView acc L s = .ok (decodeSwitchboard ba L) s := by
  rcases hwf with ⟨hLo, hHi, hSc, hSl⟩
  have h1 := view_loadU64 hm (off := L.mantissaLoOff) (Nat.le_trans hLo hLen)
  have h2 := view_loadU64 hm (off := L.mantissaHiOff) (Nat.le_trans hHi hLen)
  have h3 := view_loadU32 hm (off := L.scaleOff) (Nat.le_trans hSc hLen)
  have h4 := view_loadU64 hm (off := L.slotOff) (Nat.le_trans hSl hLen)
  unfold readSwitchboardView decodeSwitchboard
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, h1, h2, h3, h4]

/-- Declarative `Query` decoder for Switchboard. -/
@[inline] def querySwitchboard {ι : Type} {l : Nat} (i : ι)
    (L : SwitchboardLayout := switchboardDefaultLayout) : Query ι l SwitchboardReading := do
  let mLo ← Query.word i L.mantissaLoOff
  let mHi ← Query.word i L.mantissaHiOff
  let scale ← Query.tag i L.scaleOff
  let slot ← Query.word i L.slotOff
  Pure.pure ⟨mLo, mHi, scale, slot⟩

theorem querySwitchboard_eval {ι : Type} {l : Nat} (i : ι) (L : SwitchboardLayout) (x : Query.Inputs ι) :
    (querySwitchboard (l := l) i L).eval x = .ok (decodeSwitchboard (x.acct i).data L) := rfl

theorem querySwitchboard_bounded {ι : Type} {l : Nat} (i : ι) {L : SwitchboardLayout}
    (hwf : L.WellFormed) {x : Query.Inputs ι}
    (hLen : L.minSize ≤ (UInt64.ofNat (x.acct i).data.size).toNat) :
    (querySwitchboard (l := l) i L).bounded x := by
  rcases hwf with ⟨hLo, hHi, hSc, hSl⟩
  refine ⟨fits_sub hLen hLo, fun _ _ => ⟨fits_sub hLen hHi, fun _ _ =>
    ⟨fits_sub hLen hSc, fun _ _ => ⟨fits_sub hLen hSl, fun _ _ => trivial⟩⟩⟩⟩

/-- Checked Switchboard validity predicate (positive mantissa, bounded scale, fresh slot). -/
def SwitchboardValid (r : SwitchboardReading) (currentSlot maxAgeSlots : UInt64)
    (maxScale : UInt32 := 18) : Prop :=
  0 < r.mantissaInt ∧ r.scale ≤ maxScale ∧ FeedFreshSlot currentSlot r.slot maxAgeSlots

@[inline] def requireValidSwitchboard (r : SwitchboardReading) (currentSlot maxAgeSlots err : UInt64)
    (maxScale : UInt32 := 18) : Query.Scalar Unit := do
  Query.Scalar.require (isPosI128 r.mantissaLo r.mantissaHi) err
  Query.Scalar.require (r.scale <= maxScale) err
  requireFreshSlot currentSlot r.slot maxAgeSlots err

theorem requireValidSwitchboard_eval_ok_iff (r : SwitchboardReading)
    (currentSlot maxAgeSlots err : UInt64) (maxScale : UInt32) :
    (requireValidSwitchboard r currentSlot maxAgeSlots err maxScale).eval = .ok () ↔
      SwitchboardValid r currentSlot maxAgeSlots maxScale := by
  unfold requireValidSwitchboard SwitchboardValid SwitchboardReading.mantissaInt
  simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_require, isPosI128_iff,
    decide_eq_true_eq, requireFreshSlot_eval_ok_iff]
  exact ⟨fun ⟨_, hM, _, hS, hF⟩ => ⟨hM, hS, hF⟩, fun ⟨hM, hS, hF⟩ => ⟨(), hM, (), hS, hF⟩⟩

end LeanSVM.Verify.DslFeeds

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslFeeds."
