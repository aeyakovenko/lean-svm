import LeanSVM.Verify.DslArith

/-!
# LeanSVM.Verify.DslArithU128Core

Core 128-bit unsigned arithmetic combinators (`lean-svm#146`):
- `mulHi64` / `mulHi`: exact high 64 bits `⌊a * b / 2^64⌋` (0 heap, 0 loops).
- `divU128` / `divU128Floor` / `divU128Ceil`: exact 128÷64 floor and ceiling division backed by
  `LeanSVM.Math.div128` with wrapping-product remainder detection (0 heap, 0 loops).
- `mulDiv64Sat` / `mulDiv64CeilSat`: saturating 128-bit multiply-divide clamping overflow at
  `2^64 - 1`.

Pure Lean 4 kernel proofs, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslArithU128

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith

theorem u64_ne_zero_iff_pos (x : UInt64) : x ≠ 0 ↔ 0 < x.toNat := by
  constructor
  · intro hne
    have hz : x.toNat ≠ 0 := fun h => hne (UInt64.toNat_inj.mp h)
    omega
  · intro hpos hz
    subst hz
    simp at hpos

private theorem u64_and_mask32_toNat (x : UInt64) :
    (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]
  change x.toNat &&& (2 ^ 32 - 1) = x.toNat % 2 ^ 32
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

private theorem u64_rsh32_toNat (x : UInt64) :
    (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow]

private theorem mul_split_nat (ah al bh bl B : Nat) :
    (ah * B + al) * (bh * B + bl) =
      ah * bh * (B * B) + (al * bh + ah * bl) * B + al * bl := by
  simp only [Nat.add_mul, Nat.mul_add]
  have t1 : ah * B * (bh * B) = ah * bh * (B * B) := by
    rw [Nat.mul_assoc ah, Nat.mul_left_comm B, ← Nat.mul_assoc]
  have t2 : ah * B * bl = ah * bl * B := by
    rw [Nat.mul_assoc, Nat.mul_comm B, ← Nat.mul_assoc]
  have t3 : al * (bh * B) = al * bh * B := by
    rw [← Nat.mul_assoc]
  rw [t1, t2, t3]
  omega

private theorem add7_reassoc (a b c d e f g : Nat) :
    a + b + c + (d + e + f) + g = a + (b + e) + (c + f) + (d + g) := by
  omega

private theorem mul_le_max32_sq {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
  Nat.mul_le_mul (Nat.le_sub_one_of_lt hx) (Nat.le_sub_one_of_lt hy)

private theorem mul_lt_2p64_of_lt_2p32 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    x * y < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (mul_le_max32_sq hx hy) (by decide)

/-! ### 1. Exact 64×64 High-Word Product (`mulHi64` / `mulHi`) -/

/-- Exact high 64 bits `⌊(a * b) / 2^64⌋` computed via 32-bit partial products (0 heap, 0 loops). -/
@[inline] def mulHi64 (a b : UInt64) : UInt64 :=
  let mask32 : UInt64 := 0xFFFFFFFF
  let aLo := a &&& mask32
  let aHi := a >>> 32
  let bLo := b &&& mask32
  let bHi := b >>> 32
  let p0 := aLo * bLo
  let p1 := aLo * bHi
  let p2 := aHi * bLo
  let p3 := aHi * bHi
  let mid := (p0 >>> 32) + (p1 &&& mask32) + (p2 &&& mask32)
  p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)

/-- Exact 128-bit product identity: `(mulHi64 a b) * 2^64 + (a * b) = a * b` in `Nat`. -/
theorem mulHi64_mul_exact (a b : UInt64) :
    (mulHi64 a b).toNat * 2 ^ 64 + (a * b).toNat = a.toNat * b.toNat := by
  unfold mulHi64
  dsimp only
  let mask32 : UInt64 := 0xFFFFFFFF
  have haLo : (a &&& mask32).toNat = a.toNat % 2 ^ 32 := u64_and_mask32_toNat a
  have haHi : (a >>> 32).toNat = a.toNat / 2 ^ 32 := u64_rsh32_toNat a
  have hbLo : (b &&& mask32).toNat = b.toNat % 2 ^ 32 := u64_and_mask32_toNat b
  have hbHi : (b >>> 32).toNat = b.toNat / 2 ^ 32 := u64_rsh32_toNat b
  have haLt : a.toNat < 2 ^ 64 := a.toNat_lt
  have hbLt : b.toNat < 2 ^ 64 := b.toNat_lt
  have haHiLt : a.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have hbHiLt : b.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have haLoLt : a.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hbLoLt : b.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  let P0 : UInt64 := (a &&& mask32) * (b &&& mask32)
  let P1 : UInt64 := (a &&& mask32) * (b >>> 32)
  let P2 : UInt64 := (a >>> 32) * (b &&& mask32)
  let P3 : UInt64 := (a >>> 32) * (b >>> 32)
  have hp0 : P0.toNat = (a.toNat % 2 ^ 32) * (b.toNat % 2 ^ 32) := by
    show ((a &&& mask32) * (b &&& mask32)).toNat = _
    rw [UInt64.toNat_mul, haLo, hbLo, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 haLoLt hbLoLt)]
  have hp1 : P1.toNat = (a.toNat % 2 ^ 32) * (b.toNat / 2 ^ 32) := by
    show ((a &&& mask32) * (b >>> 32)).toNat = _
    rw [UInt64.toNat_mul, haLo, hbHi, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 haLoLt hbHiLt)]
  have hp2 : P2.toNat = (a.toNat / 2 ^ 32) * (b.toNat % 2 ^ 32) := by
    show ((a >>> 32) * (b &&& mask32)).toNat = _
    rw [UInt64.toNat_mul, haHi, hbLo, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 haHiLt hbLoLt)]
  have hp3 : P3.toNat = (a.toNat / 2 ^ 32) * (b.toNat / 2 ^ 32) := by
    show ((a >>> 32) * (b >>> 32)).toNat = _
    rw [UInt64.toNat_mul, haHi, hbHi, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 haHiLt hbHiLt)]
  let MID : UInt64 := (P0 >>> 32) + (P1 &&& mask32) + (P2 &&& mask32)
  have hP0hi : (P0 >>> 32).toNat = P0.toNat / 2 ^ 32 := u64_rsh32_toNat P0
  have hP1lo : (P1 &&& mask32).toNat = P1.toNat % 2 ^ 32 := u64_and_mask32_toNat P1
  have hP2lo : (P2 &&& mask32).toNat = P2.toNat % 2 ^ 32 := u64_and_mask32_toNat P2
  have hP1hi : (P1 >>> 32).toNat = P1.toNat / 2 ^ 32 := u64_rsh32_toNat P1
  have hP2hi : (P2 >>> 32).toNat = P2.toNat / 2 ^ 32 := u64_rsh32_toNat P2
  have hP0le : P0.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := hp0 ▸ mul_le_max32_sq haLoLt hbLoLt
  have hP1le : P1.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := hp1 ▸ mul_le_max32_sq haLoLt hbHiLt
  have hP2le : P2.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := hp2 ▸ mul_le_max32_sq haHiLt hbLoLt
  have hP3le : P3.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := hp3 ▸ mul_le_max32_sq haHiLt hbHiLt
  have hMidNat : MID.toNat = P0.toNat / 2 ^ 32 + P1.toNat % 2 ^ 32 + P2.toNat % 2 ^ 32 := by
    change (((P0 >>> 32) + (P1 &&& mask32)) + (P2 &&& mask32)).toNat = _
    have h1 : ((P0 >>> 32) + (P1 &&& mask32)).toNat = P0.toNat / 2 ^ 32 + P1.toNat % 2 ^ 32 := by
      rw [UInt64.toNat_add, hP0hi, hP1lo, Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_add, h1, hP2lo, Nat.mod_eq_of_lt (by omega)]
  have hMidHi : (MID >>> 32).toNat = MID.toNat / 2 ^ 32 := u64_rsh32_toNat MID
  have hHiSumLt : P3.toNat + P1.toNat / 2 ^ 32 + P2.toNat / 2 ^ 32 + MID.toNat / 2 ^ 32 < 2 ^ 64 := by
    have h1 : P1.toNat / 2 ^ 32 ≤ 2 ^ 32 - 2 := by omega
    have h2 : P2.toNat / 2 ^ 32 ≤ 2 ^ 32 - 2 := by omega
    have h3 : MID.toNat / 2 ^ 32 ≤ 2 := by omega
    have h4 : (2 ^ 32 - 1) * (2 ^ 32 - 1) + (2 ^ 32 - 2) + (2 ^ 32 - 2) + 2 < 2 ^ 64 := by decide
    omega
  have hHiNat :
      (P3 + (P1 >>> 32) + (P2 >>> 32) + (MID >>> 32)).toNat =
        P3.toNat + P1.toNat / 2 ^ 32 + P2.toNat / 2 ^ 32 + MID.toNat / 2 ^ 32 := by
    have s1 : (P3 + (P1 >>> 32)).toNat = P3.toNat + P1.toNat / 2 ^ 32 := by
      rw [UInt64.toNat_add, hP1hi, Nat.mod_eq_of_lt (by omega)]
    have s2 : (P3 + (P1 >>> 32) + (P2 >>> 32)).toNat =
        P3.toNat + P1.toNat / 2 ^ 32 + P2.toNat / 2 ^ 32 := by
      rw [UInt64.toNat_add, s1, hP2hi, Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_add, s2, hMidHi, Nat.mod_eq_of_lt (by omega)]
  have hFull :
      (P3.toNat + P1.toNat / 2 ^ 32 + P2.toNat / 2 ^ 32 + MID.toNat / 2 ^ 32) * 2 ^ 64 +
      (MID.toNat % 2 ^ 32 * 2 ^ 32 + P0.toNat % 2 ^ 32) = a.toNat * b.toNat := by
    have haSplit : a.toNat = (a.toNat / 2 ^ 32) * 2 ^ 32 + a.toNat % 2 ^ 32 :=
      (Nat.div_add_mod' a.toNat (2 ^ 32)).symm
    have hbSplit : b.toNat = (b.toNat / 2 ^ 32) * 2 ^ 32 + b.toNat % 2 ^ 32 :=
      (Nat.div_add_mod' b.toNat (2 ^ 32)).symm
    have hP0s : P0.toNat = (P0.toNat / 2 ^ 32) * 2 ^ 32 + P0.toNat % 2 ^ 32 :=
      (Nat.div_add_mod' P0.toNat (2 ^ 32)).symm
    have hP1s : P1.toNat = (P1.toNat / 2 ^ 32) * 2 ^ 32 + P1.toNat % 2 ^ 32 :=
      (Nat.div_add_mod' P1.toNat (2 ^ 32)).symm
    have hP2s : P2.toNat = (P2.toNat / 2 ^ 32) * 2 ^ 32 + P2.toNat % 2 ^ 32 :=
      (Nat.div_add_mod' P2.toNat (2 ^ 32)).symm
    have hMids : MID.toNat = (MID.toNat / 2 ^ 32) * 2 ^ 32 + MID.toNat % 2 ^ 32 :=
      (Nat.div_add_mod' MID.toNat (2 ^ 32)).symm
    have hProd : a.toNat * b.toNat =
        P3.toNat * 2 ^ 64 + (P1.toNat + P2.toNat) * 2 ^ 32 + P0.toNat := by
      have hB : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
      calc a.toNat * b.toNat
          = ((a.toNat / 2 ^ 32) * 2 ^ 32 + a.toNat % 2 ^ 32) *
              ((b.toNat / 2 ^ 32) * 2 ^ 32 + b.toNat % 2 ^ 32) := by rw [← haSplit, ← hbSplit]
        _ = (a.toNat / 2 ^ 32) * (b.toNat / 2 ^ 32) * (2 ^ 32 * 2 ^ 32) +
            ((a.toNat % 2 ^ 32) * (b.toNat / 2 ^ 32) +
              (a.toNat / 2 ^ 32) * (b.toNat % 2 ^ 32)) * 2 ^ 32 +
            (a.toNat % 2 ^ 32) * (b.toNat % 2 ^ 32) :=
              mul_split_nat (a.toNat / 2 ^ 32) (a.toNat % 2 ^ 32) (b.toNat / 2 ^ 32)
                (b.toNat % 2 ^ 32) (2 ^ 32)
        _ = P3.toNat * 2 ^ 64 + (P1.toNat + P2.toNat) * 2 ^ 32 + P0.toNat := by
              rw [← hB, hp0, hp1, hp2, hp3]
    rw [hProd]
    have hB : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    have hMidExpand :
        (MID.toNat / 2 ^ 32) * 2 ^ 64 + (MID.toNat % 2 ^ 32) * 2 ^ 32 =
          (P0.toNat / 2 ^ 32 + P1.toNat % 2 ^ 32 + P2.toNat % 2 ^ 32) * 2 ^ 32 := by
      rw [hB, ← Nat.mul_assoc, ← Nat.add_mul, ← hMids, hMidNat]
    have hP1Expand : (P1.toNat / 2 ^ 32) * 2 ^ 64 + (P1.toNat % 2 ^ 32) * 2 ^ 32 = P1.toNat * 2 ^ 32 := by
      rw [hB, ← Nat.mul_assoc, ← Nat.add_mul, ← hP1s]
    have hP2Expand : (P2.toNat / 2 ^ 32) * 2 ^ 64 + (P2.toNat % 2 ^ 32) * 2 ^ 32 = P2.toNat * 2 ^ 32 := by
      rw [hB, ← Nat.mul_assoc, ← Nat.add_mul, ← hP2s]
    let x3 := P3.toNat * 2 ^ 64
    let x1h := (P1.toNat / 2 ^ 32) * 2 ^ 64
    let x2h := (P2.toNat / 2 ^ 32) * 2 ^ 64
    let x1l := (P1.toNat % 2 ^ 32) * 2 ^ 32
    let x2l := (P2.toNat % 2 ^ 32) * 2 ^ 32
    let x0h := (P0.toNat / 2 ^ 32) * 2 ^ 32
    let x0l := P0.toNat % 2 ^ 32
    have hStep1 :
        (P3.toNat + P1.toNat / 2 ^ 32 + P2.toNat / 2 ^ 32 + MID.toNat / 2 ^ 32) * 2 ^ 64 +
          (MID.toNat % 2 ^ 32 * 2 ^ 32 + P0.toNat % 2 ^ 32) =
        x3 + x1h + x2h + (x0h + x1l + x2l) + x0l := by
      have h1 :
          (P3.toNat + P1.toNat / 2 ^ 32 + P2.toNat / 2 ^ 32 + MID.toNat / 2 ^ 32) * 2 ^ 64 +
            (MID.toNat % 2 ^ 32 * 2 ^ 32 + P0.toNat % 2 ^ 32) =
          x3 + x1h + x2h + ((MID.toNat / 2 ^ 32) * 2 ^ 64 + (MID.toNat % 2 ^ 32) * 2 ^ 32) + x0l := by
        simp only [Nat.add_mul, Nat.add_assoc, x3, x1h, x2h, x0l]
      rw [h1, hMidExpand]
      simp only [Nat.add_mul, x0h, x1l, x2l]
    have hStep2 :
        x3 + x1h + x2h + (x0h + x1l + x2l) + x0l =
        x3 + (x1h + x1l) + (x2h + x2l) + (x0h + x0l) :=
      add7_reassoc x3 x1h x2h x0h x1l x2l x0l
    rw [hStep1, hStep2]
    change P3.toNat * 2 ^ 64 +
        ((P1.toNat / 2 ^ 32) * 2 ^ 64 + (P1.toNat % 2 ^ 32) * 2 ^ 32) +
        ((P2.toNat / 2 ^ 32) * 2 ^ 64 + (P2.toNat % 2 ^ 32) * 2 ^ 32) +
        ((P0.toNat / 2 ^ 32) * 2 ^ 32 + P0.toNat % 2 ^ 32) = _
    rw [hP1Expand, hP2Expand, ← hP0s, Nat.add_mul]
    rw [← Nat.add_assoc (P3.toNat * 2 ^ 64)]
  have hLoLt : MID.toNat % 2 ^ 32 * 2 ^ 32 + P0.toNat % 2 ^ 32 < 2 ^ 64 := by
    have hm : MID.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hp : P0.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hMod : (a * b).toNat = MID.toNat % 2 ^ 32 * 2 ^ 32 + P0.toNat % 2 ^ 32 := by
    rw [UInt64.toNat_mul, ← hFull, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hLoLt]
  change (P3 + (P1 >>> 32) + (P2 >>> 32) + (MID >>> 32)).toNat * 2 ^ 64 + (a * b).toNat = _
  rw [hHiNat, hMod, hFull]

/-- Exact `toNat` specification of `mulHi64`: `(mulHi64 a b).toNat = a.toNat * b.toNat / 2^64`. -/
theorem mulHi64_toNat (a b : UInt64) :
    (mulHi64 a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have h := mulHi64_mul_exact a b
  have hLo : (a * b).toNat < 2 ^ 64 := (a * b).toNat_lt
  omega

/-- Declarative `Query.Scalar` combinator computing exact high 64 bits `⌊a * b / 2^64⌋`. -/
@[inline] def mulHi (a b : UInt64) : Scalar UInt64 :=
  ⟨Pure.pure (mulHi64 a b), .ok (mulHi64 a b), fun _ => rfl⟩

theorem mulHi_eval (a b : UInt64) : (mulHi a b).eval = .ok (mulHi64 a b) := rfl

theorem mulHi_eval_ok_iff (a b r : UInt64) :
    (mulHi a b).eval = .ok r ↔ r = mulHi64 a b ∧ r.toNat = a.toNat * b.toNat / 2 ^ 64 := by
  constructor
  · intro h
    rw [mulHi_eval, Except.ok.injEq] at h
    exact ⟨h.symm, h ▸ mulHi64_toNat a b⟩
  · rintro ⟨rfl, _⟩
    rfl

theorem mulHi_exact {a b r : UInt64} (h : (mulHi a b).eval = .ok r) :
    r.toNat = a.toNat * b.toNat / 2 ^ 64 ∧ r.toNat * 2 ^ 64 + (a * b).toNat = a.toNat * b.toNat := by
  rw [mulHi_eval, Except.ok.injEq] at h
  subst h
  exact ⟨mulHi64_toNat a b, mulHi64_mul_exact a b⟩

/-! ### 2. Exact 128÷64 Division (`divU128` Floor / Ceil) & Saturating `mulDiv64Sat` -/

/-- Pure `Nat` specification of 128÷64 division with floor (`ceil = false`) or ceiling (`ceil = true`). -/
def divU128SpecNat (hi lo d : UInt64) (ceil : Bool) : Nat :=
  let n := hi.toNat * 2 ^ 64 + lo.toNat
  if ceil then (n + d.toNat - 1) / d.toNat else n / d.toNat

/-- Pure `Except` mirror of 128÷64 division. -/
def divU128Pure (hi lo d : UInt64) (ceil : Bool := false) : Except UInt64 UInt64 :=
  if d ≠ 0 ∧ divU128SpecNat hi lo d ceil < 2 ^ 64 then
    .ok (UInt64.ofNat (divU128SpecNat hi lo d ceil))
  else
    .error Err.arithmeticOverflow

/-- Fast-path + full 128÷64 unsigned quotient helper (`hi < d`). -/
@[inline] def divU128Quot (hi lo d : UInt64) : UInt64 :=
  if hi == 0 then lo / d else Math.div128 hi lo d

theorem divU128Quot_toNat (hi lo d : UInt64) (hHiLt : hi.toNat < d.toNat) :
    (divU128Quot hi lo d).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat := by
  unfold divU128Quot
  by_cases hhi0 : hi = 0
  · subst hhi0
    simp [UInt64.toNat_div]
  · have hb : (hi == 0) = false := beq_false_of_ne hhi0
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact Math.div128_exact hi lo d hHiLt

/-- Zero-heap, loop-free executable 128÷64 floor/ceil division backed by `LeanSVM.Math.div128`. -/
@[inline] def divU128Exec (hi lo d : UInt64) (ceil : Bool := false) : SolanaM UInt64 := do
  SolanaM.require (d != 0) Err.arithmeticOverflow
  SolanaM.require (hi < d) Err.arithmeticOverflow
  let q := divU128Quot hi lo d
  if !ceil then
    pure q
  else if q * d == lo then
    pure q
  else
    checkedAdd64 q 1

theorem u128_div_lt_2p64_iff (hi lo d : UInt64) (hd : 0 < d.toNat) :
    (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat < 2 ^ 64 ↔ hi.toNat < d.toNat := by
  have hLo : lo.toNat < 2 ^ 64 := lo.toNat_lt
  constructor
  · intro hlt
    exact Classical.byContradiction fun hge => by
      have hle : d.toNat ≤ hi.toNat := Nat.le_of_not_lt hge
      have h1 : d.toNat * 2 ^ 64 ≤ hi.toNat * 2 ^ 64 + lo.toNat :=
        Nat.le_trans (Nat.mul_le_mul_right _ hle) (Nat.le_add_right _ _)
      have h2 : 2 ^ 64 ≤ (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat := by
        rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
        exact h1
      omega
  · intro hlt
    rw [Nat.div_lt_iff_lt_mul hd]
    have h1 : (hi.toNat + 1) * 2 ^ 64 ≤ d.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega

theorem u128_rem_zero_iff_mul_eq (hi lo d q : UInt64)
    (hd : 0 < d.toNat)
    (hq : q.toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat) :
    q * d = lo ↔ (hi.toNat * 2 ^ 64 + lo.toNat) % d.toNat = 0 := by
  let n := hi.toNat * 2 ^ 64 + lo.toNat
  let rem := n % d.toNat
  have hDivMod : q.toNat * d.toNat + rem = n := by
    change q.toNat * d.toNat + n % d.toNat = n
    rw [hq]
    exact Nat.div_add_mod' n d.toNat
  have hRemLt : rem < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt n hd) d.toNat_lt
  have hLoLt : lo.toNat < 2 ^ 64 := lo.toNat_lt
  have hModEq : (q.toNat * d.toNat + rem) % 2 ^ 64 = lo.toNat := by
    rw [hDivMod]
    change (hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ 64 = lo.toNat
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hLoLt]
  rw [← UInt64.toNat_inj, UInt64.toNat_mul]
  constructor
  · intro hmul
    have h1 : (lo.toNat + rem) % 2 ^ 64 = lo.toNat := by
      calc (lo.toNat + rem) % 2 ^ 64
          = (lo.toNat % 2 ^ 64 + rem % 2 ^ 64) % 2 ^ 64 := Nat.add_mod _ _ _
        _ = (q.toNat * d.toNat % 2 ^ 64 % 2 ^ 64 + rem % 2 ^ 64) % 2 ^ 64 := by rw [hmul]
        _ = (q.toNat * d.toNat % 2 ^ 64 + rem % 2 ^ 64) % 2 ^ 64 := by rw [Nat.mod_mod]
        _ = (q.toNat * d.toNat + rem) % 2 ^ 64 := (Nat.add_mod _ _ _).symm
        _ = lo.toNat := hModEq
    by_cases hsum : lo.toNat + rem < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hsum] at h1
      change rem = 0
      omega
    · have hge : 2 ^ 64 ≤ lo.toNat + rem := Nat.le_of_not_lt hsum
      have hsub : (lo.toNat + rem) % 2 ^ 64 = lo.toNat + rem - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      change rem = 0
      omega
  · intro hrem0
    change rem = 0 at hrem0
    rw [hrem0, Nat.add_zero] at hModEq
    exact hModEq

theorem ceil_div_eq_of_rem (n d : Nat) (hd : 0 < d) :
    (n + d - 1) / d = if n % d = 0 then n / d else n / d + 1 := by
  have hdm : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hrem := Nat.mod_lt n hd
  by_cases hr : n % d = 0
  · simp only [hr, ↓reduceIte]
    have h1 : n + d - 1 = d * (n / d) + (d - 1) := by omega
    rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt (show d - 1 < d by omega), Nat.add_zero]
  · simp only [hr, ↓reduceIte]
    have hmul : d * (n / d + 1) = d * (n / d) + d := by rw [Nat.mul_add, Nat.mul_one]
    have h1 : n + d - 1 = d * (n / d + 1) + (n % d - 1) := by omega
    rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt (show n % d - 1 < d by omega), Nat.add_zero]

private theorem require_bind_true {α : Type} (b : Bool) (err : UInt64) (k : SolanaM α) (s : SvmState)
    (hb : b = true) : (SolanaM.require b err >>= fun _ => k) s = k s := by
  subst hb
  rfl

private theorem require_bind_false {α : Type} (b : Bool) (err : UInt64) (k : SolanaM α) (s : SvmState)
    (hb : b = false) : (SolanaM.require b err >>= fun _ => k) s = .err err s := by
  subst hb
  rfl

private theorem checkedAdd64_eval (a b : UInt64) (s : SvmState) :
    checkedAdd64 a b s =
      Query.result s (if a.toNat + b.toNat < 2 ^ 64 then .ok (a + b)
        else .error Err.arithmeticOverflow) :=
  (Query.Scalar.add a b).valid s

/-- Exact state-preserving evaluation of `divU128Exec` for all inputs `(hi, lo, d, ceil)`. -/
theorem divU128Exec_eval (hi lo d : UInt64) (ceil : Bool) (s : SvmState) :
    divU128Exec hi lo d ceil s = Query.result s (divU128Pure hi lo d ceil) := by
  unfold divU128Exec divU128Pure divU128SpecNat
  by_cases hd0 : d = 0
  · subst hd0
    rw [require_bind_false _ _ _ _ (by decide)]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Query.result]
  · have hdPos : 0 < d.toNat := (u64_ne_zero_iff_pos d).mp hd0
    have hdBne : (d != 0) = true := bne_iff_ne.mpr hd0
    rw [require_bind_true _ _ _ _ hdBne]
    by_cases hHiLt : hi < d
    · have hDecHi : decide (hi < d) = true := decide_eq_true hHiLt
      rw [require_bind_true _ _ _ _ hDecHi]
      have hHiLtNat : hi.toNat < d.toNat := UInt64.lt_iff_toNat_lt.mp hHiLt
      have hFloorLt : (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat < 2 ^ 64 :=
        (u128_div_lt_2p64_iff hi lo d hdPos).mpr hHiLtNat
      have hqNat0 : (divU128Quot hi lo d).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat :=
        divU128Quot_toNat hi lo d hHiLtNat
      generalize hqDef : divU128Quot hi lo d = q at hqNat0 ⊢
      clear hqDef
      have hqEq : q = UInt64.ofNat ((hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat) := by
        apply UInt64.toNat_inj.mp
        rw [hqNat0, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFloorLt]
      cases ceil with
      | false =>
        simp only [hd0, ne_eq, not_false_eq_true, true_and, Bool.false_eq_true,
          ↓reduceIte, Bool.not_false, hFloorLt, Pure.pure, SolanaM.pure, Query.result]
        exact congrArg (fun v => SvmStep.ok v s) hqEq
      | true =>
        have hCeilFormula := ceil_div_eq_of_rem (hi.toNat * 2 ^ 64 + lo.toNat) d.toNat hdPos
        have hRemIff := u128_rem_zero_iff_mul_eq hi lo d q hdPos hqNat0
        simp only [hd0, ne_eq, not_false_eq_true, true_and, ↓reduceIte,
          Bool.not_true, Bool.false_eq_true, hCeilFormula]
        by_cases hRem0 : (hi.toNat * 2 ^ 64 + lo.toNat) % d.toNat = 0
        · have hBeq : (q * d == lo) = true := beq_iff_eq.mpr (hRemIff.mpr hRem0)
          rw [ite_eq_left hBeq, ite_eq_left hRem0, ite_eq_left hFloorLt]
          exact congrArg (fun v => SvmStep.ok v s) hqEq
        · have hBeq : (q * d == lo) = false := beq_false_of_ne (mt hRemIff.mp hRem0)
          rw [ite_eq_right (fun h => Bool.noConfusion (hBeq.symm.trans h)), ite_eq_right hRem0]
          rw [checkedAdd64_eval]
          have h1 : (1 : UInt64).toNat = 1 := rfl
          rw [hqNat0, h1]
          by_cases hSucc : (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat + 1 < 2 ^ 64
          · rw [ite_eq_left hSucc, ite_eq_left hSucc]
            dsimp only [Query.result]
            congr 1
            apply UInt64.toNat_inj.mp
            have hNW : q.toNat + (1 : UInt64).toNat < 2 ^ 64 := by
              rw [hqNat0, h1]
              exact hSucc
            rw [u64_add_toNat_noWrap hNW, hqNat0, h1, UInt64.toNat_ofNat',
              Nat.mod_eq_of_lt hSucc]
          · rw [ite_eq_right hSucc, ite_eq_right hSucc]
    · have hDecHi : decide (hi < d) = false := decide_eq_false hHiLt
      rw [require_bind_false _ _ _ _ hDecHi]
      have hHiGe : d.toNat ≤ hi.toNat := Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.mpr hHiLt)
      have hFloorGe : 2 ^ 64 ≤ (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat := by
        have hNotLt := mt (u128_div_lt_2p64_iff hi lo d hdPos).mp (by omega)
        omega
      have hSpecGe : 2 ^ 64 ≤ if ceil = true then
          (hi.toNat * 2 ^ 64 + lo.toNat + d.toNat - 1) / d.toNat
        else (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat := by
        cases ceil with
        | false => exact hFloorGe
        | true =>
          simp only [↓reduceIte, ceil_div_eq_of_rem _ _ hdPos]
          by_cases hR : (hi.toNat * 2 ^ 64 + lo.toNat) % d.toNat = 0
          · simp only [hR, ↓reduceIte]
            exact hFloorGe
          · simp only [hR, ↓reduceIte]
            omega
      have hNotLt : ¬ ((if ceil = true then
          (hi.toNat * 2 ^ 64 + lo.toNat + d.toNat - 1) / d.toNat
        else (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat) < 2 ^ 64) := Nat.not_lt.mpr hSpecGe
      simp only [hd0, ne_eq, not_false_eq_true, true_and, hNotLt, ↓reduceIte, Query.result]

/-- Declarative `Query.Scalar` 128÷64 division with floor (`ceil = false`) or ceiling (`ceil = true`). -/
@[inline] def divU128 (hi lo d : UInt64) (ceil : Bool := false) : Scalar UInt64 :=
  ⟨divU128Exec hi lo d ceil, divU128Pure hi lo d ceil, divU128Exec_eval hi lo d ceil⟩

@[inline] def divU128Floor (hi lo d : UInt64) : Scalar UInt64 := divU128 hi lo d false
@[inline] def divU128Ceil (hi lo d : UInt64) : Scalar UInt64 := divU128 hi lo d true

theorem divU128_eval_ok_iff (hi lo d : UInt64) (ceil : Bool) (r : UInt64) :
    (divU128 hi lo d ceil).eval = .ok r ↔
      d ≠ 0 ∧ divU128SpecNat hi lo d ceil < 2 ^ 64 ∧ r.toNat = divU128SpecNat hi lo d ceil := by
  change divU128Pure hi lo d ceil = .ok r ↔ _
  unfold divU128Pure
  split
  · rename_i h
    rw [Except.ok.injEq]
    constructor
    · intro hr
      subst hr
      exact ⟨h.1, h.2, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h.2]⟩
    · rintro ⟨_, _, hr⟩
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h.2, hr]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hd, hlt, _⟩
    exact h ⟨hd, hlt⟩

theorem divU128Floor_exact {hi lo d r : UInt64} (h : (divU128Floor hi lo d).eval = .ok r) :
    0 < d.toNat ∧
    r.toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / d.toNat ∧
    r.toNat * d.toNat ≤ hi.toNat * 2 ^ 64 + lo.toNat ∧
    hi.toNat * 2 ^ 64 + lo.toNat < (r.toNat + 1) * d.toNat := by
  obtain ⟨hd, _, hr⟩ := (divU128_eval_ok_iff hi lo d false r).mp h
  have hdPos : 0 < d.toNat := (u64_ne_zero_iff_pos d).mp hd
  simp only [divU128SpecNat, Bool.false_eq_true, ↓reduceIte] at hr
  have h1 := Nat.div_mul_le_self (hi.toNat * 2 ^ 64 + lo.toNat) d.toNat
  have h2 := Nat.div_add_mod' (hi.toNat * 2 ^ 64 + lo.toNat) d.toNat
  have h3 := Nat.mod_lt (hi.toNat * 2 ^ 64 + lo.toNat) hdPos
  rw [Nat.add_mul, Nat.one_mul, hr]
  exact ⟨hdPos, rfl, h1, by omega⟩

theorem divU128Ceil_exact {hi lo d r : UInt64} (h : (divU128Ceil hi lo d).eval = .ok r) :
    0 < d.toNat ∧
    r.toNat = (hi.toNat * 2 ^ 64 + lo.toNat + d.toNat - 1) / d.toNat ∧
    hi.toNat * 2 ^ 64 + lo.toNat ≤ r.toNat * d.toNat ∧
    r.toNat * d.toNat < hi.toNat * 2 ^ 64 + lo.toNat + d.toNat := by
  obtain ⟨hd, _, hr⟩ := (divU128_eval_ok_iff hi lo d true r).mp h
  have hdPos : 0 < d.toNat := (u64_ne_zero_iff_pos d).mp hd
  simp only [divU128SpecNat, ↓reduceIte] at hr
  have hCeil := ceil_div_eq_of_rem (hi.toNat * 2 ^ 64 + lo.toNat) d.toNat hdPos
  have hdm := Nat.div_add_mod' (hi.toNat * 2 ^ 64 + lo.toNat) d.toNat
  have hrem := Nat.mod_lt (hi.toNat * 2 ^ 64 + lo.toNat) hdPos
  refine ⟨hdPos, hr, ?_, ?_⟩
  · rw [hr, hCeil]
    split
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      omega
  · rw [hr, hCeil]
    split
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Saturating 128-bit `mulDiv` (floor or ceiling): rejects `d = 0` with `Err.arithmeticOverflow`,
    clamps any quotient `≥ 2^64` to `0xFFFFFFFFFFFFFFFF`. -/
@[inline] def mulDiv64SatExec (a b d : UInt64) (ceil : Bool := false) : SolanaM UInt64 := do
  SolanaM.require (d != 0) Err.arithmeticOverflow
  let hi := mulHi64 a b
  let lo := a * b
  if hi >= d then
    pure 0xFFFFFFFFFFFFFFFF
  else
    let q := divU128Quot hi lo d
    if !ceil || q * d == lo then
      pure q
    else
      pure (if q == 0xFFFFFFFFFFFFFFFF then 0xFFFFFFFFFFFFFFFF else q + 1)

def mulDiv64SatSpecNat (a b d : UInt64) (ceil : Bool) : Nat :=
  let raw := if ceil then (a.toNat * b.toNat + d.toNat - 1) / d.toNat else a.toNat * b.toNat / d.toNat
  Min.min raw (2 ^ 64 - 1)

theorem mulDiv64SatExec_eval (a b d : UInt64) (ceil : Bool) (s : SvmState) :
    mulDiv64SatExec a b d ceil s =
      Query.result s (if d ≠ 0 then .ok (UInt64.ofNat (mulDiv64SatSpecNat a b d ceil))
        else .error Err.arithmeticOverflow) := by
  unfold mulDiv64SatExec mulDiv64SatSpecNat
  by_cases hd0 : d = 0
  · subst hd0
    rw [require_bind_false _ _ _ _ (by decide)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Query.result]
  · have hdPos : 0 < d.toNat := (u64_ne_zero_iff_pos d).mp hd0
    have hdBne : (d != 0) = true := bne_iff_ne.mpr hd0
    rw [require_bind_true _ _ _ _ hdBne]
    dsimp only
    have hProd : (mulHi64 a b).toNat * 2 ^ 64 + (a * b).toNat = a.toNat * b.toNat :=
      mulHi64_mul_exact a b
    have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
    generalize hHiDef : mulHi64 a b = hi at hProd ⊢
    generalize hLoDef : a * b = lo at hProd ⊢
    clear hHiDef hLoDef
    simp only [hd0, ne_eq, not_false_eq_true, ↓reduceIte, Pure.pure, Query.result]
    by_cases hGe : hi ≥ d
    · have hGeNat : d.toNat ≤ hi.toNat := UInt64.le_iff_toNat_le.mp hGe
      have hFlGe : 2 ^ 64 ≤ a.toNat * b.toNat / d.toNat := by
        rw [← hProd]
        have hNot := mt (u128_div_lt_2p64_iff hi lo d hdPos).mp (by omega)
        omega
      have hMin : Min.min (if ceil = true then (a.toNat * b.toNat + d.toNat - 1) / d.toNat
          else a.toNat * b.toNat / d.toNat) (2 ^ 64 - 1) = 2 ^ 64 - 1 := by
        cases ceil with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Nat.min_eq_right (by omega)
        | true =>
          simp only [↓reduceIte, ceil_div_eq_of_rem _ _ hdPos]
          by_cases hR : (a.toNat * b.toNat) % d.toNat = 0
          · rw [ite_eq_left hR]
            exact Nat.min_eq_right (by omega)
          · rw [ite_eq_right hR]
            exact Nat.min_eq_right (by omega)
      simp only [hGe, ↓reduceIte, hMin]
      rfl
    · have hLtNat : hi.toNat < d.toNat :=
        Nat.lt_of_not_ge (fun h => hGe (UInt64.le_iff_toNat_le.mpr h))
      have hFlLt : a.toNat * b.toNat / d.toNat < 2 ^ 64 := by
        rw [← hProd]
        exact (u128_div_lt_2p64_iff hi lo d hdPos).mpr hLtNat
      have hqNat : (divU128Quot hi lo d).toNat = a.toNat * b.toNat / d.toNat := by
        rw [divU128Quot_toNat hi lo d hLtNat, hProd]
      simp only [hGe, ↓reduceIte]
      generalize hqDef : divU128Quot hi lo d = q at hqNat ⊢
      clear hqDef
      cases ceil with
      | false =>
        simp only [Bool.not_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
        congr 1
        apply UInt64.toNat_inj.mp
        rw [hqNat, Nat.min_eq_left (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFlLt]
      | true =>
        have hRemIff : q * d = lo ↔ (a.toNat * b.toNat) % d.toNat = 0 := by
          rw [← hProd]
          exact u128_rem_zero_iff_mul_eq hi lo d q hdPos (by rw [hqNat, hProd])
        simp only [Bool.not_true, Bool.false_or, ↓reduceIte, ceil_div_eq_of_rem _ _ hdPos]
        by_cases hr0 : (a.toNat * b.toNat) % d.toNat = 0
        · have hMulEq : (q * d == lo) = true := beq_iff_eq.mpr (hRemIff.mpr hr0)
          rw [ite_eq_left hMulEq, ite_eq_left hr0]
          dsimp only [Pure.pure, SolanaM.pure]
          congr 1
          apply UInt64.toNat_inj.mp
          rw [hqNat, Nat.min_eq_left (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFlLt]
        · have hMulNe : (q * d == lo) = false := beq_false_of_ne (mt hRemIff.mp hr0)
          rw [ite_eq_right (fun h => Bool.noConfusion (hMulNe.symm.trans h)), ite_eq_right hr0]
          dsimp only [Pure.pure, SolanaM.pure]
          congr 1
          apply UInt64.toNat_inj.mp
          by_cases hqMax : q = 0xFFFFFFFFFFFFFFFF
          · subst hqMax
            simp only [beq_self_eq_true, ↓reduceIte, hMax] at hqNat ⊢
            rw [Nat.min_eq_right (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          · have hqNe : (q == 0xFFFFFFFFFFFFFFFF) = false := beq_false_of_ne hqMax
            have hqLt : q.toNat < 2 ^ 64 - 1 := by
              have hne : q.toNat ≠ 2 ^ 64 - 1 := fun h => hqMax (UInt64.toNat_inj.mp (by rw [h, hMax]))
              have := q.toNat_lt
              omega
            have h1 : (1 : UInt64).toNat = 1 := rfl
            rw [ite_eq_right (fun h => Bool.noConfusion (hqNe.symm.trans h))]
            have hNW : q.toNat + (1 : UInt64).toNat < 2 ^ 64 := by omega
            have hMinLt : a.toNat * b.toNat / d.toNat + 1 ≤ 2 ^ 64 - 1 := by omega
            have hModLt : a.toNat * b.toNat / d.toNat + 1 < 2 ^ 64 := by omega
            rw [u64_add_toNat_noWrap hNW, h1, hqNat, Nat.min_eq_left hMinLt,
              UInt64.toNat_ofNat', Nat.mod_eq_of_lt hModLt]

@[inline] def mulDiv64Sat (a b d : UInt64) : Scalar UInt64 :=
  ⟨mulDiv64SatExec a b d false,
    if d ≠ 0 then .ok (UInt64.ofNat (mulDiv64SatSpecNat a b d false)) else .error Err.arithmeticOverflow,
    mulDiv64SatExec_eval a b d false⟩

@[inline] def mulDiv64CeilSat (a b d : UInt64) : Scalar UInt64 :=
  ⟨mulDiv64SatExec a b d true,
    if d ≠ 0 then .ok (UInt64.ofNat (mulDiv64SatSpecNat a b d true)) else .error Err.arithmeticOverflow,
    mulDiv64SatExec_eval a b d true⟩

theorem mulDiv64Sat_eval_ok_iff (a b d r : UInt64) :
    (mulDiv64Sat a b d).eval = .ok r ↔
      d ≠ 0 ∧ r.toNat = Min.min (a.toNat * b.toNat / d.toNat) (2 ^ 64 - 1) := by
  change (if d ≠ 0 then Except.ok (UInt64.ofNat (mulDiv64SatSpecNat a b d false))
    else Except.error Err.arithmeticOverflow) = .ok r ↔ _
  unfold mulDiv64SatSpecNat
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hd
    rw [Except.ok.injEq]
    constructor
    · intro hr
      subst hr
      have hLt : Min.min (a.toNat * b.toNat / d.toNat) (2 ^ 64 - 1) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
      exact ⟨hd, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]⟩
    · rintro ⟨_, hr⟩
      have hLt : Min.min (a.toNat * b.toNat / d.toNat) (2 ^ 64 - 1) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt, hr]
  · rename_i hd
    simp [hd]

theorem mulDiv64CeilSat_eval_ok_iff (a b d r : UInt64) :
    (mulDiv64CeilSat a b d).eval = .ok r ↔
      d ≠ 0 ∧ r.toNat = Min.min ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) (2 ^ 64 - 1) := by
  change (if d ≠ 0 then Except.ok (UInt64.ofNat (mulDiv64SatSpecNat a b d true))
    else Except.error Err.arithmeticOverflow) = .ok r ↔ _
  unfold mulDiv64SatSpecNat
  simp only [↓reduceIte]
  split
  · rename_i hd
    rw [Except.ok.injEq]
    constructor
    · intro hr
      subst hr
      have hLt : Min.min ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) (2 ^ 64 - 1) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
      exact ⟨hd, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]⟩
    · rintro ⟨_, hr⟩
      have hLt : Min.min ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) (2 ^ 64 - 1) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt, hr]
  · rename_i hd
    simp [hd]

end LeanSVM.Verify.DslArithU128
