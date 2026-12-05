/-
  LeanSVM.Math
  Overflow-safe 128-bit fixed-point arithmetic and integer square root for Solana DeFi
  (AMMs, Lending protocols, Dutch Auctions, Bonding Curves).
  Zero heap allocations, zero external dependencies, with kernel-checked Lean 4 theorems.
-/
import LeanSVM.Types
import LeanSVM.Runtime
import LeanSVM.Input

namespace LeanSVM.Math

/-! ### Loop-free 128-by-64 division

Knuth's Algorithm D for two 32-bit digits (Hacker's Delight `divlu`): normalize the divisor so its top bit is
set, then find each 32-bit quotient digit with one native 64-bit divide and at most two corrections. No loop:
a handful of branches instead of 64 shift-and-subtract steps. Exactness: `div128_exact`. -/

/-- Shift `v ≠ 0` left until its top bit is set: returns `(v·2^s, s)`. Six branch steps. -/
@[inline] private def div128Normalize (v : UInt64) : UInt64 × UInt64 :=
  let (v, s) := if v ≤ 0xFFFFFFFF then (v <<< 32, (32 : UInt64)) else (v, 0)
  let (v, s) := if v ≤ 0xFFFFFFFFFFFF then (v <<< 16, s + 16) else (v, s)
  let (v, s) := if v ≤ 0xFFFFFFFFFFFFFF then (v <<< 8, s + 8) else (v, s)
  let (v, s) := if v ≤ 0x0FFFFFFFFFFFFFFF then (v <<< 4, s + 4) else (v, s)
  let (v, s) := if v ≤ 0x3FFFFFFFFFFFFFFF then (v <<< 2, s + 2) else (v, s)
  if v ≤ 0x7FFFFFFFFFFFFFFF then (v <<< 1, s + 1) else (v, s)

/-- One correction of a digit estimate: if `q` is too big, take one off (keeping `q·vn1 + r` fixed). -/
@[inline] private def div128Fix (q r b vn1 vn0 : UInt64) : UInt64 × UInt64 :=
  if q ≥ 0x100000000 || (r < 0x100000000 && q * vn0 > (r <<< 32) + b) then (q - 1, r + vn1) else (q, r)

/-- One 32-bit quotient digit of `(a·2³² + b) / vN` for a normalized `vN = vn1·2³² + vn0` and `a < vN`:
returns the digit and the remainder. -/
@[inline] private def div128Digit (a b vN vn1 vn0 : UInt64) : UInt64 × UInt64 :=
  let q := a / vn1
  let r := a - q * vn1
  let (q, r) := div128Fix q r b vn1 vn0
  let (q, _) := div128Fix q r b vn1 vn0
  (q, (a <<< 32) + b - q * vN)

/-- `⌊(hi·2⁶⁴ + lo) / v⌋` for `hi < v` (`div128_exact`). -/
@[inline] private def div128 (hi lo v : UInt64) : UInt64 :=
  let (vN, s) := div128Normalize v
  let un32 := if s == 0 then hi else (hi <<< s) ||| (lo >>> (64 - s))
  let un10 := lo <<< s
  let vn1 := vN >>> 32
  let vn0 := vN &&& 0xFFFFFFFF
  let (q1, r1) := div128Digit un32 (un10 >>> 32) vN vn1 vn0
  let (q0, _) := div128Digit r1 (un10 &&& 0xFFFFFFFF) vN vn1 vn0
  (q1 <<< 32) ||| q0

/-- Outlined 128-bit slow path for `mulDiv64`: writes quotient to `outPtr` or fails with overflow.
    Compiled ONCE per binary (shared across all `mulDiv64` call sites!). -/
@[noinline] private def mulDiv128Slow (a b denom outPtr : UInt64) : SolanaM Unit := do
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
  let lo := (p0 &&& mask32) ||| (mid <<< 32)
  let hi := p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)

  if hi == 0 then
    rawStoreU64 outPtr (lo / denom)
  else
    SolanaM.require (hi < denom) Err.arithmeticOverflow
    rawStoreU64 outPtr (div128 hi lo denom)

/-- Exact overflow-free `⌊(a * b) / denom⌋` using full 128-bit intermediate precision!
    - Fast path (`(a ||| b) <= 0xFFFFFFFF`): single `mul64` + `div64`!
    - Full 128-bit path: calls shared `mulDiv128Slow`.
    Automatically outlined once per binary by `lean-svm` when called multiple times! -/
def mulDiv64 (a b denom : UInt64) : SolanaM UInt64 := do
  SolanaM.require (denom != 0) Err.arithmeticOverflow
  if a == 0 || b == 0 then
    return 0
  if (a ||| b) <= 0xFFFFFFFF then
    return (a * b) / denom
  else
    let outBuf ← stackAlloc 8
    mulDiv128Slow a b denom outBuf
    rawLoadU64 outBuf

/-- Ceiling division version `⌈(a * b) / denom⌉` (useful for protocol-favorable rounding). -/
def mulDiv64Ceil (a b denom : UInt64) : SolanaM UInt64 := do
  SolanaM.require (denom != 0) Err.arithmeticOverflow
  if a == 0 || b == 0 then
    return 0
  let q ← mulDiv64 a b denom
  -- Check if `(a * b) % denom != 0` via fast check when `a|b <= 0xFFFFFFFF` or conservative check
  if (a ||| b) <= 0xFFFFFFFF then
    if (a * b) % denom == 0 then return q
    else checkedAdd64 q 1
  else
    -- For large values, check `q * denom` vs `a * b` mod 2^64 (sufficient since remainder < denom)
    if q * denom == a * b then return q
    else checkedAdd64 q 1

/-- Newton-Raphson integer square root loop (converges within `fuel = 32` for every `UInt64`;
    at most 16 lowering steps / 17 iterations proved, exact worst-case 13 lowering steps at
    `x = 2^48 - 1` and `x = 2^64 - 1`). -/
private def isqrtLoop (x y : UInt64) (fuel : UInt64) : UInt64 :=
  if h : fuel = 0 then
    y
  else
    let next := (y + x / y) >>> 1
    if next >= y then
      y
    else
      isqrtLoop x next (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- Exact floor integer square root `⌊√x⌋` for any `UInt64` (0 heap, 0 stack). -/
@[noinline] def isqrt64 (x : UInt64) : UInt64 :=
  if x <= 1 then x
  else
    -- Fast initial upper-bound guess via bit-length halving
    let g0 :=
      if x >= 0x100000000 then
        if x >= 0x1000000000000 then (x >>> 24) + 1
        else (x >>> 16) + 1
      else
        if x >= 0x10000 then (x >>> 8) + 1
        else (x >>> 1) + 1
    isqrtLoop x g0 32

/-! ### Formal Verification Theorems -/

/-- Formal theorem: `mulDiv64` rejects division by zero with `Err.arithmeticOverflow`. -/
theorem mulDiv64_div_zero (a b : UInt64) (s : SvmState) :
    SolanaM.runEntry (do let _ ← mulDiv64 a b 0; pure ()) s = (Err.arithmeticOverflow, s) := by
  unfold SolanaM.runEntry mulDiv64
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]

/-- Formal theorem: `mulDiv64` on 32-bit operands computes exact `(a * b) / denom` without overflow. -/
theorem mulDiv64_fast_exact (a b denom : UInt64) (s : SvmState)
    (hd : denom ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hsmall : (a ||| b) ≤ 0xFFFFFFFF) :
    mulDiv64 a b denom s = .ok ((a * b) / denom) s := by
  unfold mulDiv64
  have h1 : (denom != 0) = true := bne_iff_ne.mpr hd
  have h2 : (a == 0 || b == 0) = false := by
    simp [beq_eq_false_iff_ne, ha, hb]
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
    h1, h2, hsmall, ↓reduceIte, Bool.false_eq_true]

/-! ### Exact 128-Bit `mulDiv64` / `mulDiv64Ceil` Arithmetic & Memory-Frame Proofs -/

private theorem u64_and_mask32_toNat (x : UInt64) :
    (x &&& 0xFFFFFFFF).toNat = x.toNat % 4294967296 := by
  have h : (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and]
    change x.toNat &&& (2 ^ 32 - 1) = x.toNat % 2 ^ 32
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  simpa using h

private theorem u64_rsh32_toNat (x : UInt64) :
    (x >>> 32).toNat = x.toNat / 4294967296 := by
  rw [UInt64.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow]

private theorem mul_lt_2p64_of_lt_2p32 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    x * y < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_pred_of_lt hx) (Nat.le_pred_of_lt hy)) (by decide)

private theorem u64_or_low32_high32 (x y : UInt64) :
    ((x &&& (0xFFFFFFFF : UInt64)) ||| (y <<< 32)) = (x &&& (0xFFFFFFFF : UInt64)) + (y <<< 32) := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_or, UInt64.toBitVec_add]
  symm
  apply BitVec.add_eq_or_of_and_eq_zero
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases h32 : i < 32
  · simp [h32]
  · have hmask : (4294967295#64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      have hpow : 4294967295 < 2 ^ i :=
        Nat.lt_of_lt_of_le (by decide : 4294967295 < 2 ^ 32)
          (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 32 ≤ i))
      simp [hi, Nat.testBit_lt_two_pow hpow]
    simp [h32, hmask]

private theorem u64_or_le_u32_left (a b : UInt64) (h : (a ||| b) ≤ 0xFFFFFFFF) : a ≤ 0xFFFFFFFF := by
  have hlt : (a ||| b).toNat < 2 ^ 32 := by
    have := UInt64.le_iff_toNat_le.mp h
    have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
    omega
  have ha : a.toNat < 2 ^ 32 := Classical.byContradiction fun hge => by
    have hge' : 2 ^ 32 ≤ a.toNat := Nat.le_of_not_lt hge
    have hlog : Nat.log2 a.toNat ≥ 32 := (Nat.le_log2 (by omega)).mpr hge'
    have htb : (a.toNat ||| b.toNat).testBit (Nat.log2 a.toNat) = true := by
      rw [Nat.testBit_or, Nat.testBit_log2 (by omega)]; rfl
    have htb0 : (a.toNat ||| b.toNat).testBit (Nat.log2 a.toNat) = false := by
      apply Nat.testBit_lt_two_pow
      have hor : (a ||| b).toNat = a.toNat ||| b.toNat := UInt64.toNat_or a b
      rw [← hor]
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega : 0 < 2) hlog)
    rw [htb] at htb0; cases htb0
  exact UInt64.le_iff_toNat_le.mpr (by
    have hmax : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
    omega)

private theorem u64_or_le_u32_right (a b : UInt64) (h : (a ||| b) ≤ 0xFFFFFFFF) : b ≤ 0xFFFFFFFF := by
  have hcomm : b ||| a = a ||| b := by
    apply UInt64.toBitVec_inj.mp; exact BitVec.or_comm b.toBitVec a.toBitVec
  exact u64_or_le_u32_left b a (by rwa [hcomm])

private theorem mul128_split_exact (a b : UInt64) :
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
    let lo := (p0 &&& mask32) ||| (mid <<< 32)
    let hi := p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)
    hi.toNat * 18446744073709551616 + lo.toNat = a.toNat * b.toNat := by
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
  have hP0lt : P0.toNat < 2 ^ 64 := P0.toNat_lt
  have hP1lt : P1.toNat < 2 ^ 64 := P1.toNat_lt
  have hP2lt : P2.toNat < 2 ^ 64 := P2.toNat_lt
  let MID : UInt64 := (P0 >>> 32) + (P1 &&& mask32) + (P2 &&& mask32)
  have hmid : MID.toNat = P0.toNat / 2 ^ 32 + P1.toNat % 2 ^ 32 + P2.toNat % 2 ^ 32 := by
    show ((P0 >>> 32) + (P1 &&& mask32) + (P2 &&& mask32)).toNat = _
    rw [UInt64.toNat_add, UInt64.toNat_add, u64_rsh32_toNat, u64_and_mask32_toNat, u64_and_mask32_toNat]
    have h1 : P0.toNat / 2 ^ 32 + P1.toNat % 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt]; omega
  have hlo : ((P0 &&& mask32) ||| (MID <<< 32)).toNat =
      P0.toNat % 2 ^ 32 + (MID.toNat % 2 ^ 32) * 2 ^ 32 := by
    have hshift : (MID <<< 32).toNat = (MID.toNat % 2 ^ 32) * 2 ^ 32 := by
      rw [UInt64.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]
      conv => lhs; rw [show (18446744073709551616 : Nat) = 4294967296 * 4294967296 by decide]
      rw [Nat.mul_comm MID.toNat, Nat.mul_mod_mul_left, Nat.mul_comm]
    rw [u64_or_low32_high32 P0 MID, UInt64.toNat_add, u64_and_mask32_toNat, hshift, Nat.mod_eq_of_lt]
    have h1 : P0.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h2 : MID.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hhi : (P3 + (P1 >>> 32) + (P2 >>> 32) + (MID >>> 32)).toNat =
      P3.toNat + P1.toNat / 2 ^ 32 + P2.toNat / 2 ^ 32 + MID.toNat / 2 ^ 32 := by
    have hP3b : P3.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
      rw [hp3]; exact Nat.mul_le_mul (Nat.le_pred_of_lt haHiLt) (Nat.le_pred_of_lt hbHiLt)
    have hP1m : P1.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
      rw [hp1]; exact Nat.mul_le_mul (Nat.le_pred_of_lt haLoLt) (Nat.le_pred_of_lt hbHiLt)
    have hP2m : P2.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
      rw [hp2]; exact Nat.mul_le_mul (Nat.le_pred_of_lt haHiLt) (Nat.le_pred_of_lt hbLoLt)
    have hP1b : P1.toNat / 2 ^ 32 ≤ 2 ^ 32 - 2 := by omega
    have hP2b : P2.toNat / 2 ^ 32 ≤ 2 ^ 32 - 2 := by omega
    have hMIDb : MID.toNat / 2 ^ 32 ≤ 2 := by rw [hmid]; omega
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add,
        u64_rsh32_toNat, u64_rsh32_toNat, u64_rsh32_toNat]
    have s1 : P3.toNat + P1.toNat / 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt s1]
    have s2 : P3.toNat + P1.toNat / 2 ^ 32 + P2.toNat / 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt s2, Nat.mod_eq_of_lt]; omega
  change (P3 + (P1 >>> 32) + (P2 >>> 32) + (MID >>> 32)).toNat * 18446744073709551616 +
      ((P0 &&& mask32) ||| (MID <<< 32)).toNat = a.toNat * b.toNat
  rw [hhi, hlo]
  have hab : a.toNat * b.toNat =
      P3.toNat * 18446744073709551616 + (P1.toNat + P2.toNat) * 4294967296 + P0.toNat := by
    have haD : a.toNat = (a.toNat / 2 ^ 32) * 2 ^ 32 + a.toNat % 2 ^ 32 :=
      (Nat.div_add_mod' a.toNat (2 ^ 32)).symm
    have hbD : b.toNat = (b.toNat / 2 ^ 32) * 2 ^ 32 + b.toNat % 2 ^ 32 :=
      (Nat.div_add_mod' b.toNat (2 ^ 32)).symm
    rw [hp0, hp1, hp2, hp3]
    conv => lhs; rw [haD, hbD]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    have h1 : 2 ^ 32 * (b.toNat / 2 ^ 32 * 2 ^ 32) = (b.toNat / 2 ^ 32) * 18446744073709551616 := by
      rw [Nat.mul_comm (2 ^ 32), Nat.mul_assoc]
    have h2 : 2 ^ 32 * (b.toNat % 2 ^ 32) = (b.toNat % 2 ^ 32) * 2 ^ 32 := Nat.mul_comm _ _
    rw [h1, h2]
    simp only [← Nat.mul_assoc]
    omega
  rw [hab]
  have hP0d : P0.toNat = (P0.toNat / 4294967296) * 4294967296 + P0.toNat % 4294967296 :=
    (Nat.div_add_mod' P0.toNat 4294967296).symm
  have hP1d : P1.toNat = (P1.toNat / 4294967296) * 4294967296 + P1.toNat % 4294967296 :=
    (Nat.div_add_mod' P1.toNat 4294967296).symm
  have hP2d : P2.toNat = (P2.toNat / 4294967296) * 4294967296 + P2.toNat % 4294967296 :=
    (Nat.div_add_mod' P2.toNat 4294967296).symm
  have hMIDd : MID.toNat = (MID.toNat / 4294967296) * 4294967296 + MID.toNat % 4294967296 :=
    (Nat.div_add_mod' MID.toNat 4294967296).symm
  have hmid' : MID.toNat = P0.toNat / 4294967296 + P1.toNat % 4294967296 + P2.toNat % 4294967296 := hmid
  omega

/-! ### Exactness of the loop-free 128-by-64 division -/

/-- For a normalized divisor `V = vn1·B + vn0` (`2·vn1 ≥ B`, `vn0 < B`) and `a < V`, the true digit
`qd = ⌊(a·B + b)/V⌋` is below `B`, and the estimate `⌊a/vn1⌋` is between `qd` and `qd + 2`. -/
private theorem d128_est_bounds (B a b vn1 vn0 : Nat) (h1 : B ≤ 2 * vn1) (h0 : vn0 < B) (hb : b < B)
    (ha : a < vn1 * B + vn0) :
    (a * B + b) / (vn1 * B + vn0) < B ∧
    (a * B + b) / (vn1 * B + vn0) ≤ a / vn1 ∧
    a / vn1 ≤ (a * B + b) / (vn1 * B + vn0) + 2 := by
  have hv1 : 0 < vn1 := by omega
  have hB0 : 0 < B := by omega
  have hV0 : 0 < vn1 * B + vn0 := Nat.lt_of_lt_of_le (Nat.mul_pos hv1 hB0) (Nat.le_add_right _ _)
  -- the digit fits
  have hq : (a * B + b) / (vn1 * B + vn0) < B := by
    apply (Nat.div_lt_iff_lt_mul hV0).mpr
    have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt ha)
    rw [Nat.succ_mul] at h
    rw [Nat.mul_comm B]; omega
  refine ⟨hq, ?_, ?_⟩
  · -- qd ≤ a / vn1: qd·vn1·B ≤ qd·V ≤ X < (a+1)·B
    apply (Nat.le_div_iff_mul_le hv1).mpr
    have hqV := Nat.div_mul_le_self (a * B + b) (vn1 * B + vn0)
    generalize (a * B + b) / (vn1 * B + vn0) = qd at *
    have e : qd * (vn1 * B + vn0) = qd * vn1 * B + qd * vn0 := by rw [Nat.mul_add, Nat.mul_assoc]
    have h : qd * vn1 * B < (a + 1) * B := by rw [Nat.succ_mul]; omega
    have := Nat.lt_of_mul_lt_mul_right h
    omega
  · -- a / vn1 ≤ qd + 2
    have hqV' : a * B + b < ((a * B + b) / (vn1 * B + vn0) + 1) * (vn1 * B + vn0) := by
      rw [Nat.succ_mul]; exact Nat.lt_div_mul_add hV0
    generalize (a * B + b) / (vn1 * B + vn0) = qd at *
    have hQa := Nat.div_mul_le_self a vn1
    generalize a / vn1 = Q at *
    have e : (qd + 1) * (vn1 * B + vn0) = (qd + 1) * vn1 * B + (qd + 1) * vn0 := by
      rw [Nat.mul_add, Nat.mul_assoc]
    have h2 : (qd + 1) * vn0 ≤ (qd + 1) * B := Nat.mul_le_mul_left _ (Nat.le_of_lt h0)
    have h3 : a * B < ((qd + 1) * vn1 + (qd + 1)) * B := by rw [Nat.add_mul]; omega
    have h4 := Nat.lt_of_mul_lt_mul_right h3
    have h5 : Q * vn1 < (qd + 3) * vn1 := by
      have e2 : (qd + 3) * vn1 = (qd + 1) * vn1 + 2 * vn1 := by
        rw [show qd + 3 = (qd + 1) + 2 by omega, Nat.add_mul]
      omega
    have := Nat.lt_of_mul_lt_mul_right h5
    omega

/-- The correction test is exact: with `q·vn1 + r = a`, `q·vn0 > r·B + b` holds exactly when `q` is above the true
digit `⌊(a·B + b)/(vn1·B + vn0)⌋`. -/
private theorem d128_fix_cond (B a b q r vn1 vn0 : Nat) (_hB : 0 < B) (hinv : q * vn1 + r = a) (hV : 0 < vn1 * B + vn0) :
    r * B + b < q * vn0 ↔ (a * B + b) / (vn1 * B + vn0) < q := by
  rw [Nat.div_lt_iff_lt_mul hV]
  have e : q * (vn1 * B + vn0) = q * vn1 * B + q * vn0 := by rw [Nat.mul_add, Nat.mul_assoc]
  have e2 : a * B = q * vn1 * B + r * B := by rw [← hinv, Nat.add_mul]
  omega

/-- When `r ≥ B` (and `q·vn0 < B·B`), `q` is not above the true digit. -/
private theorem d128_fix_big_r (B a b q r vn1 vn0 : Nat) (hinv : q * vn1 + r = a) (hV : 0 < vn1 * B + vn0)
    (hr : B ≤ r) (hqv : q * vn0 < B * B) :
    ¬ (a * B + b) / (vn1 * B + vn0) < q := by
  rw [Nat.div_lt_iff_lt_mul hV]
  have e : q * (vn1 * B + vn0) = q * vn1 * B + q * vn0 := by rw [Nat.mul_add, Nat.mul_assoc]
  have e2 : a * B = q * vn1 * B + r * B := by rw [← hinv, Nat.add_mul]
  have : B * B ≤ r * B := Nat.mul_le_mul_right _ hr
  omega

private theorem u64_lsh32_toNat (x : UInt64) : (x <<< 32).toNat = x.toNat * 4294967296 % 18446744073709551616 := by
  rw [UInt64.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]

/-- `fix` on 64-bit words: it takes one off `q` exactly when `q` is above the true digit, keeping `q·vn1 + r = a`. -/
private theorem d128_fix_spec (q r b vn1 vn0 : UInt64) (a : Nat)
    (h1 : 2147483648 ≤ vn1.toNat) (h0 : vn0.toNat < 4294967296) (hb : b.toNat < 4294967296)
    (ha : a < vn1.toNat * 4294967296 + vn0.toNat)
    (hinv : q.toNat * vn1.toNat + r.toNat = a) (hr : r.toNat < 3 * vn1.toNat) (hvn1 : vn1.toNat < 4294967296)
    (qd : Nat) (hqd : qd = (a * 4294967296 + b.toNat) / (vn1.toNat * 4294967296 + vn0.toNat))
    (hlo : qd ≤ q.toNat) :
    (div128Fix q r b vn1 vn0).1.toNat = (if qd < q.toNat then q.toNat - 1 else q.toNat) ∧
    (div128Fix q r b vn1 vn0).1.toNat * vn1.toNat + (div128Fix q r b vn1 vn0).2.toNat = a ∧
    (div128Fix q r b vn1 vn0).2.toNat ≤ r.toNat + vn1.toNat := by
  have hV : 0 < vn1.toNat * 4294967296 + vn0.toNat := by omega
  have hqB : qd < 4294967296 := hqd ▸ (d128_est_bounds 4294967296 a b.toNat vn1.toNat vn0.toNat (by omega) h0 hb ha).1
  -- the Bool test equals `qd < q`
  have hcond : (q ≥ 0x100000000 || (r < 0x100000000 && q * vn0 > (r <<< 32) + b)) = decide (qd < q.toNat) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hq : 4294967296 ≤ q.toNat
    · have : q ≥ 0x100000000 := by simp [UInt64.le_iff_toNat_le]; omega
      exact ⟨fun _ => by omega, fun _ => Or.inl this⟩
    · have hf : ¬ q ≥ 0x100000000 := by simp [UInt64.le_iff_toNat_le]; omega
      have hqv : q.toNat * vn0.toNat < 4294967296 * 4294967296 :=
        Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.le_of_lt h0) (by omega)
      by_cases hrs : r.toNat < 4294967296
      · have hrt : r < 0x100000000 := by simp [UInt64.lt_iff_toNat_lt]; omega
        have e1 : (q * vn0).toNat = q.toNat * vn0.toNat := by
          rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
        have e2 : ((r <<< 32) + b).toNat = r.toNat * 4294967296 + b.toNat := by
          rw [UInt64.toNat_add, u64_lsh32_toNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have key := d128_fix_cond 4294967296 a b.toNat q.toNat r.toNat vn1.toNat vn0.toNat (by decide) hinv hV
        have hgt : q * vn0 > (r <<< 32) + b ↔ r.toNat * 4294967296 + b.toNat < q.toNat * vn0.toNat := by
          simp only [GT.gt, UInt64.lt_iff_toNat_lt, e1, e2]
        rw [hgt, key, ← hqd]
        exact ⟨fun h => h.elim (fun h' => absurd h' hf) (fun h' => h'.2), fun h => Or.inr ⟨hrt, h⟩⟩
      · have hrf : ¬ r < 0x100000000 := by simp [UInt64.lt_iff_toNat_lt]; omega
        have := d128_fix_big_r 4294967296 a b.toNat q.toNat r.toNat vn1.toNat vn0.toNat hinv hV (by omega) hqv
        rw [← hqd] at this
        exact ⟨fun h => h.elim (fun h' => absurd h' hf) (fun h' => absurd h'.1 hrf), fun h => absurd h this⟩
  unfold div128Fix
  rw [hcond]
  by_cases hlt : qd < q.toNat
  · simp only [hlt, decide_true, ite_true]
    have e1 : (q - 1).toNat = q.toNat - 1 := UInt64.toNat_sub_of_le q 1 (by simp [UInt64.le_iff_toNat_le]; omega)
    have e2 : (r + vn1).toNat = r.toNat + vn1.toNat := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [e1, e2]
    refine ⟨rfl, ?_, Nat.le_refl _⟩
    have : (q.toNat - 1) * vn1.toNat + vn1.toNat = q.toNat * vn1.toNat := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  · simp only [hlt, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨trivial, hinv, by omega⟩

private theorem d128_wrap_sub (A b q V m : Nat) (hX : V * q + m = A + b) (hm : m < V) (hV : V < 18446744073709551616) :
    (18446744073709551616 - q * V % 18446744073709551616 +
      (A % 18446744073709551616 + b) % 18446744073709551616) % 18446744073709551616 = m := by
  rw [Nat.mul_comm] at hX; omega

private theorem d128_digit_eq (a b vN vn1 vn0 : UInt64) : div128Digit a b vN vn1 vn0 =
    ((div128Fix (div128Fix (a / vn1) (a - a / vn1 * vn1) b vn1 vn0).1
        (div128Fix (a / vn1) (a - a / vn1 * vn1) b vn1 vn0).2 b vn1 vn0).1,
     (a <<< 32) + b - (div128Fix (div128Fix (a / vn1) (a - a / vn1 * vn1) b vn1 vn0).1
        (div128Fix (a / vn1) (a - a / vn1 * vn1) b vn1 vn0).2 b vn1 vn0).1 * vN) := rfl

/-- One digit is exact: the quotient digit and remainder of `(a·2³² + b) / vN`. -/
private theorem d128_digit_spec (a b vN vn1 vn0 : UInt64)
    (hvN : vN.toNat = vn1.toNat * 4294967296 + vn0.toNat)
    (h1 : 2147483648 ≤ vn1.toNat) (hvn1 : vn1.toNat < 4294967296) (h0 : vn0.toNat < 4294967296)
    (hb : b.toNat < 4294967296) (ha : a.toNat < vN.toNat) :
    (div128Digit a b vN vn1 vn0).1.toNat = (a.toNat * 4294967296 + b.toNat) / vN.toNat ∧
    (div128Digit a b vN vn1 vn0).2.toNat = (a.toNat * 4294967296 + b.toNat) % vN.toNat := by
  rw [d128_digit_eq]
  have ha' : a.toNat < vn1.toNat * 4294967296 + vn0.toNat := hvN ▸ ha
  obtain ⟨hB, hle, hge⟩ := d128_est_bounds 4294967296 a.toNat b.toNat vn1.toNat vn0.toNat (by omega) h0 hb ha'
  have eq0 : (a / vn1).toNat = a.toNat / vn1.toNat := UInt64.toNat_div a vn1
  have hm : (a / vn1).toNat * vn1.toNat ≤ a.toNat := by rw [eq0]; exact Nat.div_mul_le_self _ _
  have em : (a / vn1 * vn1).toNat = (a / vn1).toNat * vn1.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hm a.toNat_lt)
  have er : (a - a / vn1 * vn1).toNat = a.toNat - (a / vn1).toNat * vn1.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [em]; exact hm)), em]
  have hinv0 : (a / vn1).toNat * vn1.toNat + (a - a / vn1 * vn1).toNat = a.toNat := by rw [er]; omega
  have hr0' : (a - a / vn1 * vn1).toNat < vn1.toNat := by
    rw [er, eq0]; have e := Nat.div_add_mod a.toNat vn1.toNat; rw [Nat.mul_comm] at e
    have := Nat.mod_lt a.toNat (show 0 < vn1.toNat by omega); omega
  have hr0 : (a - a / vn1 * vn1).toNat < 3 * vn1.toNat := by omega
  obtain ⟨f1q, f1i, f1r⟩ := d128_fix_spec (a / vn1) (a - a / vn1 * vn1) b vn1 vn0 a.toNat h1 h0 hb ha' hinv0 hr0 hvn1
    _ rfl (by rw [eq0]; exact hle)
  generalize hqd : (a.toNat * 4294967296 + b.toNat) / (vn1.toNat * 4294967296 + vn0.toNat) = qd at *
  obtain ⟨f2q, -, -⟩ := d128_fix_spec (div128Fix (a / vn1) (a - a / vn1 * vn1) b vn1 vn0).1
    (div128Fix (a / vn1) (a - a / vn1 * vn1) b vn1 vn0).2 b vn1 vn0 a.toNat h1 h0 hb ha' f1i (by omega) hvn1
    qd hqd.symm (by rw [f1q]; split <;> omega)
  have hq : (div128Fix (div128Fix (a / vn1) (a - a / vn1 * vn1) b vn1 vn0).1
        (div128Fix (a / vn1) (a - a / vn1 * vn1) b vn1 vn0).2 b vn1 vn0).1.toNat = qd := by
    rw [f2q, f1q, eq0]
    by_cases hc : qd < a.toNat / vn1.toNat <;> simp only [hc, ↓reduceIte] <;> (try split) <;> omega
  generalize (div128Fix (div128Fix (a / vn1) (a - a / vn1 * vn1) b vn1 vn0).1
        (div128Fix (a / vn1) (a - a / vn1 * vn1) b vn1 vn0).2 b vn1 vn0).1 = q at hq ⊢
  rw [hvN, hqd]
  refine ⟨hq, ?_⟩
  show ((a <<< 32) + b - q * vN).toNat = _
  -- the remainder, computed with wrap-around
  have hX := Nat.div_add_mod (a.toNat * 4294967296 + b.toNat) (vn1.toNat * 4294967296 + vn0.toNat)
  have hmod := Nat.mod_lt (a.toNat * 4294967296 + b.toNat) (show 0 < vn1.toNat * 4294967296 + vn0.toNat by omega)
  rw [hqd] at hX
  have hvlt : vn1.toNat * 4294967296 + vn0.toNat < 18446744073709551616 := by omega
  rw [UInt64.toNat_sub, UInt64.toNat_add, u64_lsh32_toNat, UInt64.toNat_mul, hq, hvN]
  simp only [Nat.reducePow]
  exact d128_wrap_sub _ _ _ _ _ hX hmod hvlt

private def d128StepP (p : UInt64 × UInt64) (kk T : UInt64) : UInt64 × UInt64 :=
  if p.1 ≤ T then (p.1 <<< kk, p.2 + kk) else (p.1, p.2)

private theorem d128_normalize_eq (v : UInt64) : div128Normalize v =
    d128StepP (d128StepP (d128StepP (d128StepP (d128StepP (d128StepP (v, 0) 32 0xFFFFFFFF) 16 0xFFFFFFFFFFFF) 8 0xFFFFFFFFFFFFFF)
      4 0x0FFFFFFFFFFFFFFF) 2 0x3FFFFFFFFFFFFFFF) 1 0x7FFFFFFFFFFFFFFF := by
  unfold div128Normalize d128StepP
  by_cases h : v ≤ 0xFFFFFFFF <;> simp only [h, ↓reduceIte] <;> rfl

private theorem d128_nstep (p : UInt64 × UInt64) (kk T : UInt64) (k m v : Nat) (hkk : kk.toNat = k)
    (hT : T.toNat + 1 = 2 ^ (64 - k)) (hmk : m + 2 * k = 64) (hs : p.2.toNat + k < 64)
    (hx : p.1.toNat = v * 2 ^ p.2.toNat) (hm : 2 ^ m ≤ p.1.toNat) :
    (d128StepP p kk T).1.toNat = v * 2 ^ (d128StepP p kk T).2.toNat ∧ 2 ^ (64 - k) ≤ (d128StepP p kk T).1.toNat ∧
    (d128StepP p kk T).2.toNat ≤ p.2.toNat + k := by
  unfold d128StepP
  by_cases h : p.1 ≤ T
  · simp only [h, ↓reduceIte]
    have hlt : p.1.toNat < 2 ^ (64 - k) := by rw [UInt64.le_iff_toNat_le] at h; omega
    have h64 : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
    have hsh : (p.1 <<< kk).toNat = p.1.toNat * 2 ^ k := by
      rw [UInt64.toNat_shiftLeft, hkk, Nat.mod_eq_of_lt (show k < 64 by omega), Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by rw [← h64]; exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos k))
    have hadd : (p.2 + kk).toNat = p.2.toNat + k := by
      rw [UInt64.toNat_add, hkk]; exact Nat.mod_eq_of_lt (by omega)
    rw [hsh, hadd, hx, Nat.pow_add, Nat.mul_assoc]
    refine ⟨rfl, ?_, Nat.le_refl _⟩
    have : 2 ^ (64 - k) = 2 ^ m * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
    rw [this, ← Nat.mul_assoc, ← hx]
    exact Nat.mul_le_mul_right _ hm
  · simp only [h, ↓reduceIte]
    rw [UInt64.le_iff_toNat_le] at h
    exact ⟨hx, by omega, by omega⟩

/-- `normalize v = (v·2^s, s)` with the top bit set and `s ≤ 63`. -/
private theorem d128_normalize_spec (v : UInt64) (hv : v.toNat ≠ 0) :
    (div128Normalize v).1.toNat = v.toNat * 2 ^ (div128Normalize v).2.toNat ∧
    9223372036854775808 ≤ (div128Normalize v).1.toNat ∧ (div128Normalize v).2.toNat ≤ 63 := by
  rw [d128_normalize_eq]
  obtain ⟨a1, b1, c1⟩ := d128_nstep (v, 0) 32 0xFFFFFFFF 32 0 v.toNat rfl rfl rfl (by simp) (by simp)
    (by simp; omega)
  obtain ⟨a2, b2, c2⟩ := d128_nstep _ 16 0xFFFFFFFFFFFF 16 32 v.toNat rfl rfl rfl (by simp at c1; omega) a1 b1
  obtain ⟨a3, b3, c3⟩ := d128_nstep _ 8 0xFFFFFFFFFFFFFF 8 48 v.toNat rfl rfl rfl (by simp at c1; omega) a2 b2
  obtain ⟨a4, b4, c4⟩ := d128_nstep _ 4 0x0FFFFFFFFFFFFFFF 4 56 v.toNat rfl rfl rfl (by simp at c1; omega) a3 b3
  obtain ⟨a5, b5, c5⟩ := d128_nstep _ 2 0x3FFFFFFFFFFFFFFF 2 60 v.toNat rfl rfl rfl (by simp at c1; omega) a4 b4
  obtain ⟨a6, b6, c6⟩ := d128_nstep _ 1 0x7FFFFFFFFFFFFFFF 1 62 v.toNat rfl rfl rfl (by simp at c1; omega) a5 b5
  exact ⟨a6, b6, by simp at c1; omega⟩

private theorem d128_or_add {a b : Nat} (i : Nat) (ha : a % 2 ^ i = 0) (hb : b < 2 ^ i) : a ||| b = a + b := by
  have e : a = (a / 2 ^ i) <<< i := by
    rw [Nat.shiftLeft_eq, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)]
  rw [e, ← Nat.shiftLeft_add_eq_or_of_lt hb]

private theorem d128_two_level (A B c V : Nat) (hV : 0 < V) : (A * B + c) / V = A / V * B + (A % V * B + c) / V := by
  have h := Nat.div_add_mod A V
  have e : A * B + c = (A % V * B + c) + V * (A / V * B) := by
    conv => lhs; rw [← h]
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  rw [e, Nat.add_mul_div_left _ _ hV]; omega

/-- The two digits combine to the full quotient, for any normalized divisor and any split `un32·2⁶⁴ + un10` with
`un32 < vN`. -/
private theorem d128_digits (un32 un10 vN : UInt64) (htop : 9223372036854775808 ≤ vN.toNat) (hlt : un32.toNat < vN.toNat) :
    (((div128Digit un32 (un10 >>> 32) vN (vN >>> 32) (vN &&& 0xFFFFFFFF)).1 <<< 32) |||
      (div128Digit (div128Digit un32 (un10 >>> 32) vN (vN >>> 32) (vN &&& 0xFFFFFFFF)).2
        (un10 &&& 0xFFFFFFFF) vN (vN >>> 32) (vN &&& 0xFFFFFFFF)).1).toNat =
    (un32.toNat * 18446744073709551616 + un10.toNat) / vN.toNat := by
  have hv1 := u64_rsh32_toNat vN
  have hv0 := u64_and_mask32_toNat vN
  have hvN : vN.toNat = (vN >>> 32).toNat * 4294967296 + (vN &&& 0xFFFFFFFF).toNat := by
    rw [hv1, hv0]; have := Nat.div_add_mod vN.toNat 4294967296; omega
  have hvlt := vN.toNat_lt
  have hb1 : (un10 >>> 32).toNat < 4294967296 := by rw [u64_rsh32_toNat]; have := un10.toNat_lt; omega
  have hb0 : (un10 &&& 0xFFFFFFFF).toNat < 4294967296 := by rw [u64_and_mask32_toNat]; omega
  obtain ⟨d1q, d1r⟩ := d128_digit_spec un32 (un10 >>> 32) vN _ _ hvN (by omega) (by omega) (by omega) hb1 hlt
  have hpos : 0 < vN.toNat := by omega
  have hr1 : (div128Digit un32 (un10 >>> 32) vN (vN >>> 32) (vN &&& 0xFFFFFFFF)).2.toNat < vN.toNat := by
    rw [d1r]; exact Nat.mod_lt _ hpos
  obtain ⟨d0q, -⟩ := d128_digit_spec _ (un10 &&& 0xFFFFFFFF) vN _ _ hvN (by omega) (by omega) (by omega) hb0 hr1
  have q1lt : (un32.toNat * 4294967296 + (un10 >>> 32).toNat) / vN.toNat < 4294967296 := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    have := Nat.mul_le_mul_right 4294967296 (show un32.toNat + 1 ≤ vN.toNat by omega)
    rw [Nat.succ_mul, Nat.mul_comm vN.toNat] at this; omega
  have q0lt : ((un32.toNat * 4294967296 + (un10 >>> 32).toNat) % vN.toNat * 4294967296 +
      (un10 &&& 0xFFFFFFFF).toNat) / vN.toNat < 4294967296 := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    have := Nat.mul_le_mul_right 4294967296
      (show (un32.toNat * 4294967296 + (un10 >>> 32).toNat) % vN.toNat + 1 ≤ vN.toNat by
        have := Nat.mod_lt (un32.toNat * 4294967296 + (un10 >>> 32).toNat) hpos; omega)
    rw [Nat.succ_mul, Nat.mul_comm vN.toNat] at this; omega
  rw [d1r] at d0q
  generalize (div128Digit un32 (un10 >>> 32) vN (vN >>> 32) (vN &&& 0xFFFFFFFF)).1 = q1 at d1q ⊢
  generalize (div128Digit _ (un10 &&& 0xFFFFFFFF) vN (vN >>> 32) (vN &&& 0xFFFFFFFF)).1 = q0 at d0q ⊢
  have hsh : (q1 <<< 32).toNat = q1.toNat * 4294967296 := by
    rw [u64_lsh32_toNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_or, hsh, d128_or_add 32 (by simp) (by rw [d0q]; simpa using q0lt), d0q, d1q]
  -- (un32·2⁶⁴ + un10) = (un32·2³² + u1)·2³² + u0
  have hu : un32.toNat * 18446744073709551616 + un10.toNat =
      (un32.toNat * 4294967296 + (un10 >>> 32).toNat) * 4294967296 + (un10 &&& 0xFFFFFFFF).toNat := by
    rw [u64_rsh32_toNat, u64_and_mask32_toNat]; have := Nat.div_add_mod un10.toNat 4294967296; omega
  rw [hu, d128_two_level (un32.toNat * 4294967296 + (un10 >>> 32).toNat) 4294967296 _ _ hpos]

/-- Shifting the dividend by the divisor's normalization shift `s`: high word and low word. -/
private theorem d128_split_spec (hi lo vN s : UInt64) (v S : Nat) (hS : s.toNat = S) (hSle : S ≤ 63)
    (hvN : vN.toNat = v * 2 ^ S) (hhi : hi.toNat < v) :
    (if s == 0 then hi else (hi <<< s) ||| (lo >>> (64 - s))).toNat * 18446744073709551616 + (lo <<< s).toNat =
      (hi.toNat * 18446744073709551616 + lo.toNat) * 2 ^ S ∧
    (if s == 0 then hi else (hi <<< s) ||| (lo >>> (64 - s))).toNat < vN.toNat := by
  have hvlt := vN.toNat_lt
  have hP : 0 < 2 ^ S := Nat.two_pow_pos S
  have hlo := lo.toNat_lt
  -- the bound, from the equation
  have bound : ∀ u32 u10 : Nat, u32 * 18446744073709551616 + u10 = (hi.toNat * 18446744073709551616 + lo.toNat) * 2 ^ S →
      u32 < vN.toNat := by
    intro u32 u10 h
    have a1 : hi.toNat * 18446744073709551616 + lo.toNat < v * 18446744073709551616 := by
      have := Nat.mul_le_mul_right 18446744073709551616 (show hi.toNat + 1 ≤ v by omega)
      rw [Nat.succ_mul] at this; simp only [Nat.reducePow] at hlo; omega
    have a2 := Nat.mul_lt_mul_of_pos_right a1 hP
    rw [Nat.mul_right_comm, ← hvN] at a2
    omega
  by_cases h0 : S = 0
  · have hs0 : s = 0 := UInt64.toNat_inj.mp (by simp [hS, h0])
    subst hs0
    have : (lo <<< (0 : UInt64)).toNat = lo.toNat := by
      rw [UInt64.toNat_shiftLeft]; simp
    simp only [beq_self_eq_true, ↓reduceIte, this, h0, Nat.pow_zero, Nat.mul_one]
    rw [h0, Nat.pow_zero, Nat.mul_one] at hvN
    exact ⟨trivial, by omega⟩
  · have hsne : (s == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [h] at hS; simp at hS; omega
    simp only [hsne, Bool.false_eq_true, ↓reduceIte]
    have h64 : 2 ^ (64 - S) * 2 ^ S = 18446744073709551616 := by rw [← Nat.pow_add]; rw [show 64 - S + S = 64 by omega]
    have hQ : 0 < 2 ^ (64 - S) := Nat.two_pow_pos _
    have hhiP : hi.toNat * 2 ^ S < vN.toNat := by rw [hvN]; exact Nat.mul_lt_mul_of_pos_right hhi hP
    have e1 : (hi <<< s).toNat = hi.toNat * 2 ^ S := by
      rw [UInt64.toNat_shiftLeft, hS, Nat.mod_eq_of_lt (show S < 64 by omega), Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have e64 : (64 - s).toNat = 64 - S := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega)), hS]; rfl
    have e2 : (lo >>> (64 - s)).toNat = lo.toNat / 2 ^ (64 - S) := by
      rw [UInt64.toNat_shiftRight, e64, Nat.mod_eq_of_lt (show 64 - S < 64 by omega), Nat.shiftRight_eq_div_pow]
    have e3 : (lo <<< s).toNat = lo.toNat * 2 ^ S % 18446744073709551616 := by
      rw [UInt64.toNat_shiftLeft, hS, Nat.mod_eq_of_lt (show S < 64 by omega), Nat.shiftLeft_eq]
    have hdl : lo.toNat / 2 ^ (64 - S) < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul hQ, Nat.mul_comm, h64]; simpa using hlo
    have eor : ((hi <<< s) ||| (lo >>> (64 - s))).toNat = hi.toNat * 2 ^ S + lo.toNat / 2 ^ (64 - S) := by
      rw [UInt64.toNat_or, e1, e2, d128_or_add S (Nat.mul_mod_left _ _) hdl]
    have eq : (hi.toNat * 2 ^ S + lo.toNat / 2 ^ (64 - S)) * 18446744073709551616 + lo.toNat * 2 ^ S % 18446744073709551616 =
        (hi.toNat * 18446744073709551616 + lo.toNat) * 2 ^ S := by
      have d1 : lo.toNat * 2 ^ S / 18446744073709551616 = lo.toNat / 2 ^ (64 - S) := by
        rw [← h64]; exact Nat.mul_div_mul_right _ _ hP
      have d2 := Nat.div_add_mod (lo.toNat * 2 ^ S) 18446744073709551616
      rw [d1] at d2
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm hi.toNat]
      omega
    rw [eor, e3]
    exact ⟨eq, bound _ _ eq⟩

/-- **The loop-free divide is exact**: for `hi < v`, `div128 hi lo v = ⌊(hi·2⁶⁴ + lo) / v⌋`. -/
private theorem div128_exact (hi lo v : UInt64) (h : hi.toNat < v.toNat) :
    (div128 hi lo v).toNat = (hi.toNat * 18446744073709551616 + lo.toNat) / v.toNat := by
  obtain ⟨n1, n2, n3⟩ := d128_normalize_spec v (by omega)
  unfold div128
  generalize div128Normalize v = p at n1 n2 n3 ⊢
  obtain ⟨vN, s⟩ := p
  dsimp only at n1 n2 n3
  obtain ⟨sp1, sp2⟩ := d128_split_spec hi lo vN s v.toNat s.toNat rfl n3 n1 h
  have key := d128_digits _ (lo <<< s) vN n2 sp2
  rw [sp1, n1, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)] at key
  exact key

/-- **THEOREM (`LeanSVM.Math.mulDiv64` Exact 128-Bit Floor Division & Memory Frame)**:
    Whenever `mulDiv64 a b denom s = .ok q s'` (on EITHER the 64-bit fast path OR the full
    128-bit `mulDiv128Slow` path):
    1. `denom.toNat > 0` and `q.toNat = (a.toNat * b.toNat) / denom.toNat` EXACTLY!
    2. Every memory byte outside the 8-byte stack scratch `[s.stackSp - 8, s.stackSp)` is
       bit-for-bit preserved (`s'.mem x = s.mem x`)! -/
theorem mulDiv64_ok_spec (a b denom q : UInt64) (s s' : SvmState)
    (hsp : 8 ≤ s.stackSp.toNat)
    (h : mulDiv64 a b denom s = .ok q s') :
    0 < denom.toNat ∧
    q.toNat = (a.toNat * b.toNat) / denom.toNat ∧
    (s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) ∧
    (∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → s'.mem x = s.mem x) := by
  unfold mulDiv64 at h
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require] at h
  by_cases hd : (denom != 0) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hd)] at h
    dsimp only [SolanaM.pure] at h
    have hdPos : 0 < denom.toNat := by
      have hne : denom ≠ 0 := bne_iff_ne.mp hd
      have hne0 : denom.toNat ≠ 0 := fun hz => hne (UInt64.toNat_inj.mp hz)
      omega
    by_cases hz : (a == 0 || b == 0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at h
      cases h
      simp only [Bool.or_eq_true, beq_iff_eq] at hz
      refine ⟨hdPos, ?_, Or.inl rfl, fun _ _ => rfl⟩
      rcases hz with rfl | rfl <;> simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at h
      by_cases hsm : (a ||| b) ≤ 0xFFFFFFFF
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hsm)] at h
        cases h
        have haLe : a ≤ 0xFFFFFFFF := u64_or_le_u32_left a b hsm
        have hbLe : b ≤ 0xFFFFFFFF := u64_or_le_u32_right a b hsm
        have ha32 : a.toNat < 2 ^ 32 := by
          have := UInt64.le_iff_toNat_le.mp haLe
          have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
          omega
        have hb32 : b.toNat < 2 ^ 32 := by
          have := UInt64.le_iff_toNat_le.mp hbLe
          have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
          omega
        have hmul : (a * b).toNat = a.toNat * b.toNat := by
          rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 ha32 hb32)]
        refine ⟨hdPos, ?_, Or.inl rfl, fun _ _ => rfl⟩
        rw [UInt64.toNat_div, hmul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hsm)] at h
        unfold stackAlloc rawStackAlloc mulDiv128Slow rawStoreU64 rawLoadU64 at h
        simp only [Bind.bind, SolanaM.require] at h
        dsimp only [SolanaM.bind, SolanaM.pure] at h
        have halign : ((8 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 8 := by decide
        rw [halign] at h
        have hsplit := mul128_split_exact a b
        dsimp only at hsplit
        let mask32 : UInt64 := 0xFFFFFFFF
        let hi : UInt64 := (a >>> 32) * (b >>> 32) +
          (((a &&& mask32) * (b >>> 32)) >>> 32) +
          (((a >>> 32) * (b &&& mask32)) >>> 32) +
          ((((((a &&& mask32) * (b &&& mask32)) >>> 32) +
            (((a &&& mask32) * (b >>> 32)) &&& mask32) +
            (((a >>> 32) * (b &&& mask32)) &&& mask32))) >>> 32)
        let lo : UInt64 := (((a &&& mask32) * (b &&& mask32)) &&& mask32) |||
          (((((a &&& mask32) * (b &&& mask32)) >>> 32) +
            (((a &&& mask32) * (b >>> 32)) &&& mask32) +
            (((a >>> 32) * (b &&& mask32)) &&& mask32)) <<< 32)
        have hsp_sub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show (8 : UInt64).toNat ≤ s.stackSp.toNat from hsp))]; rfl
        have hsp_le : s.stackSp - 8 ≤ 0xFFFFFFFFFFFFFFF7 := by
          apply UInt64.le_iff_toNat_le.mpr
          rw [hsp_sub]
          have : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
          have : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
          omega
        have hsp_add : (s.stackSp - 8) + 8 = s.stackSp := by
          apply UInt64.toBitVec_inj.mp; exact BitVec.sub_add_cancel s.stackSp.toBitVec (8 : UInt64).toBitVec
        by_cases hhi0 : (hi == 0) = true
        · have hhi0' := hhi0
          dsimp only [hi, mask32] at hhi0'
          rw [ite_eq_left_of_eq_true _ _ (eq_true hhi0')] at h
          cases h
          have hhiZero : hi.toNat = 0 := congrArg UInt64.toNat (beq_iff_eq.mp hhi0)
          change hi.toNat * 18446744073709551616 + lo.toNat = a.toNat * b.toNat at hsplit
          rw [hhiZero] at hsplit; simp only [Nat.zero_mul, Nat.zero_add] at hsplit
          refine ⟨hdPos, ?_, Or.inr rfl, ?_⟩
          · rw [SvmState.readU64_writeU64_same, UInt64.toNat_div]
            exact congrArg (· / denom.toNat) hsplit
          · intro x hx
            have hx' : x < s.stackSp - 8 ∨ (s.stackSp - 8) + 8 ≤ x := by rwa [hsp_add]
            exact SvmState.mem_writeU64_outside { s with stackSp := s.stackSp - 8 } (s.stackSp - 8) x _ hsp_le hx'
        · have hhi0' := hhi0
          dsimp only [hi, mask32] at hhi0'
          rw [ite_eq_right_of_eq_false _ _ (eq_false hhi0')] at h
          simp only [decide_eq_true_eq] at h
          by_cases hlt : hi < denom
          · have hlt' := hlt
            dsimp only [hi, mask32] at hlt'
            rw [ite_eq_left_of_eq_true _ _ (eq_true hlt')] at h
            unfold SolanaM.bind at h
            dsimp only [SolanaM.pure] at h
            cases h
            have hhiLt : hi.toNat < denom.toNat := UInt64.lt_iff_toNat_lt.mp hlt
            have hdiv := div128_exact hi lo denom hhiLt
            refine ⟨hdPos, ?_, Or.inr rfl, ?_⟩
            · rw [SvmState.readU64_writeU64_same]
              change (div128 hi lo denom).toNat = _
              rw [hdiv]
              exact congrArg (· / denom.toNat) hsplit
            · intro x hx
              have hx' : x < s.stackSp - 8 ∨ (s.stackSp - 8) + 8 ≤ x := by rwa [hsp_add]
              exact SvmState.mem_writeU64_outside { s with stackSp := s.stackSp - 8 } (s.stackSp - 8) x _ hsp_le hx'
          · have hlt' := hlt
            dsimp only [hi, mask32] at hlt'
            rw [ite_eq_right_of_eq_false _ _ (eq_false hlt')] at h
            unfold SolanaM.bind at h
            dsimp only [SolanaM.fail] at h; cases h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)] at h; dsimp only [SolanaM.fail] at h; cases h

/-- **THEOREM (`LeanSVM.Math.mulDiv64Ceil` Exact 128-Bit Ceiling Division & Memory Frame)**:
    Whenever `mulDiv64Ceil a b denom s = .ok q s'`:
    1. `denom.toNat > 0` and `q.toNat = (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat` (exact ceiling!)
    2. `s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8`.
    3. Every memory byte outside `[s.stackSp - 8, s.stackSp)` is bit-for-bit preserved! -/
theorem mulDiv64Ceil_ok_spec (a b denom q : UInt64) (s s' : SvmState)
    (hsp : 8 ≤ s.stackSp.toNat)
    (h : mulDiv64Ceil a b denom s = .ok q s') :
    0 < denom.toNat ∧
    q.toNat = (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat ∧
    (s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) ∧
    (∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → s'.mem x = s.mem x) := by
  unfold mulDiv64Ceil at h
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require] at h
  by_cases hd : (denom != 0) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hd)] at h
    dsimp only [SolanaM.pure] at h
    have hdPos : 0 < denom.toNat := by
      have hne : denom ≠ 0 := bne_iff_ne.mp hd
      have hne0 : denom.toNat ≠ 0 := fun hz => hne (UInt64.toNat_inj.mp hz)
      omega
    by_cases hz : (a == 0 || b == 0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at h
      cases h
      simp only [Bool.or_eq_true, beq_iff_eq] at hz
      refine ⟨hdPos, ?_, Or.inl rfl, fun _ _ => rfl⟩
      rcases hz with rfl | rfl <;> simp [Nat.div_eq_of_lt (by omega : denom.toNat - 1 < denom.toNat)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at h
      unfold SolanaM.bind at h
      cases hmd : mulDiv64 a b denom s with
      | err c st => rw [hmd] at h; cases h
      | ok q0 s1 =>
        rw [hmd] at h
        dsimp only at h
        have ⟨_, hq0, hsp1, hmem1⟩ := mulDiv64_ok_spec a b denom q0 s s1 hsp hmd
        have hrem_eq : a.toNat * b.toNat = q0.toNat * denom.toNat + (a.toNat * b.toNat) % denom.toNat := by
          rw [hq0]; exact (Nat.div_add_mod' _ _).symm
        have hremLt : (a.toNat * b.toNat) % denom.toNat < denom.toNat := Nat.mod_lt _ hdPos
        have hceil_zero : (a.toNat * b.toNat) % denom.toNat = 0 →
            (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat = q0.toNat := by
          intro hr0
          have h1 : a.toNat * b.toNat + denom.toNat - 1 = denom.toNat * q0.toNat + (denom.toNat - 1) := by
            rw [Nat.mul_comm denom.toNat q0.toNat]; omega
          rw [h1, Nat.mul_add_div hdPos, Nat.div_eq_of_lt (by omega : denom.toNat - 1 < denom.toNat)]; omega
        have hceil_pos : (a.toNat * b.toNat) % denom.toNat ≠ 0 →
            (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat = q0.toNat + 1 := by
          intro hrp
          have h1 : a.toNat * b.toNat + denom.toNat - 1 =
              denom.toNat * (q0.toNat + 1) + ((a.toNat * b.toNat) % denom.toNat - 1) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm denom.toNat q0.toNat]; omega
          rw [h1, Nat.mul_add_div hdPos, Nat.div_eq_of_lt (by omega : (a.toNat * b.toNat) % denom.toNat - 1 < denom.toNat)]
        have hchk : ∀ q' : UInt64, checkedAdd64 q0 1 s1 = .ok q' s' → q'.toNat = q0.toNat + 1 ∧ s' = s1 := by
          intro q' hc
          unfold checkedAdd64 at hc
          simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, decide_eq_true_eq] at hc
          by_cases hov : q0 + 1 ≥ q0
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hov)] at hc
            dsimp only [SolanaM.pure] at hc
            cases hc
            have hle : q0.toNat ≤ (q0 + 1).toNat := UInt64.le_iff_toNat_le.mp hov
            have h1 : (1 : UInt64).toNat = 1 := rfl
            have hlt : q0.toNat + 1 < 2 ^ 64 := by
              rcases Nat.lt_or_ge (q0.toNat + 1) (2 ^ 64) with hlt | hge
              · exact hlt
              · exfalso
                have : (q0 + 1).toNat = 0 := by
                  rw [UInt64.toNat_add, h1]
                  have := q0.toNat_lt; omega
                have := q0.toNat_lt; omega
            exact ⟨by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt hlt], rfl⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hov)] at hc; dsimp only [SolanaM.fail] at hc; cases hc
        by_cases hsm : (a ||| b) ≤ 0xFFFFFFFF
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hsm)] at h
          have haLe : a ≤ 0xFFFFFFFF := u64_or_le_u32_left a b hsm
          have hbLe : b ≤ 0xFFFFFFFF := u64_or_le_u32_right a b hsm
          have ha32 : a.toNat < 2 ^ 32 := by
            have := UInt64.le_iff_toNat_le.mp haLe
            have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
            omega
          have hb32 : b.toNat < 2 ^ 32 := by
            have := UInt64.le_iff_toNat_le.mp hbLe
            have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
            omega
          have hmul : (a * b).toNat = a.toNat * b.toNat := by
            rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 ha32 hb32)]
          by_cases hmod0 : ((a * b) % denom == 0) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hmod0)] at h; cases h
            have hr0 : (a.toNat * b.toNat) % denom.toNat = 0 := by
              have := congrArg UInt64.toNat (beq_iff_eq.mp hmod0)
              rwa [UInt64.toNat_mod, hmul] at this
            exact ⟨hdPos, (hceil_zero hr0).symm, hsp1, hmem1⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hmod0)] at h
            have ⟨hq', hs'⟩ := hchk q h
            have hrp : (a.toNat * b.toNat) % denom.toNat ≠ 0 := by
              intro hr0
              apply hmod0; apply beq_iff_eq.mpr; apply UInt64.toNat_inj.mp
              rw [UInt64.toNat_mod, hmul]; exact hr0
            exact ⟨hdPos, by rw [hq', hceil_pos hrp], by rw [hs']; exact hsp1, fun x hx => by rw [hs']; exact hmem1 x hx⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hsm)] at h
          have hmod_iff : (q0 * denom == a * b) = true ↔ (a.toNat * b.toNat) % denom.toNat = 0 := by
            rw [beq_iff_eq]
            constructor
            · intro heq
              have htn := congrArg UInt64.toNat heq
              rw [UInt64.toNat_mul, UInt64.toNat_mul] at htn
              have hrLt64 : (a.toNat * b.toNat) % denom.toNat < 2 ^ 64 := Nat.lt_trans hremLt denom.toNat_lt
              have hcongr : (q0.toNat * denom.toNat + (a.toNat * b.toNat) % denom.toNat) % 2 ^ 64 =
                  (q0.toNat * denom.toNat) % 2 ^ 64 := by rw [← hrem_eq, ← htn]
              omega
            · intro hr0
              apply UInt64.toNat_inj.mp
              rw [UInt64.toNat_mul, UInt64.toNat_mul, hrem_eq, hr0, Nat.add_zero]
          by_cases hqd : (q0 * denom == a * b) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hqd)] at h; cases h
            exact ⟨hdPos, (hceil_zero (hmod_iff.mp hqd)).symm, hsp1, hmem1⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hqd)] at h
            have ⟨hq', hs'⟩ := hchk q h
            have hrp : (a.toNat * b.toNat) % denom.toNat ≠ 0 := fun hr0 => hqd (hmod_iff.mpr hr0)
            exact ⟨hdPos, by rw [hq', hceil_pos hrp], by rw [hs']; exact hsp1, fun x hx => by rw [hs']; exact hmem1 x hx⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)] at h; dsimp only [SolanaM.fail] at h; cases h

/-- **THEOREM (`LeanSVM.Math.mulDiv64_succeeds` — Liveness & Exact Value)**:
    Whenever `denom ≠ 0`, `a.toNat * b.toNat / denom.toNat < 2 ^ 64`, and `8 ≤ s.stackSp.toNat`,
    `mulDiv64 a b denom s` ALWAYS succeeds with exact floor quotient `q.toNat = a.toNat * b.toNat / denom.toNat`,
    preserving every byte outside `[s.stackSp - 8, s.stackSp)`! -/
theorem mulDiv64_succeeds (a b denom : UInt64) (s : SvmState)
    (hd : denom ≠ 0)
    (hNoOv : a.toNat * b.toNat / denom.toNat < 2 ^ 64)
    (hsp : 8 ≤ s.stackSp.toNat) :
    ∃ q s', mulDiv64 a b denom s = .ok q s' ∧
      q.toNat = a.toNat * b.toNat / denom.toNat ∧
      (s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) ∧
      (∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → s'.mem x = s.mem x) := by
  have hdPos : 0 < denom.toNat := by
    have hne0 : denom.toNat ≠ 0 := fun hz => hd (UInt64.toNat_inj.mp hz)
    omega
  have hEx : ∃ q s', mulDiv64 a b denom s = .ok q s' := by
    unfold mulDiv64
    have hdT : (denom != 0) = true := bne_iff_ne.mpr hd
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, hdT, ↓reduceIte, SolanaM.pure]
    by_cases hz : (a == 0 || b == 0) = true
    · simp only [hz, ↓reduceIte]; exact ⟨0, s, rfl⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      by_cases hsm : (a ||| b) ≤ 0xFFFFFFFF
      · simp only [hsm, ↓reduceIte]; exact ⟨(a * b) / denom, s, rfl⟩
      · simp only [hsm, ↓reduceIte]
        unfold stackAlloc rawStackAlloc mulDiv128Slow rawStoreU64 rawLoadU64
        dsimp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure]
        have hsplit := mul128_split_exact a b
        dsimp only at hsplit
        split
        · exact ⟨_, _, rfl⟩
        · have hhiLt :
            ((a >>> 32) * (b >>> 32) +
             (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) >>> 32) +
             (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
             ((((((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
               (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) &&& (0xFFFFFFFF : UInt64)) +
               (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) &&& (0xFFFFFFFF : UInt64)))) >>> 32)) < denom := by
            apply UInt64.lt_iff_toNat_lt.mpr
            by_cases hlt :
              ((a >>> 32) * (b >>> 32) +
               (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) >>> 32) +
               (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
               ((((((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
                 (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) &&& (0xFFFFFFFF : UInt64)) +
                 (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) &&& (0xFFFFFFFF : UInt64)))) >>> 32)).toNat < denom.toNat
            · exact hlt
            · exfalso
              have hge' : denom.toNat ≤
                ((a >>> 32) * (b >>> 32) +
                 (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) >>> 32) +
                 (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
                 ((((((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
                   (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) &&& (0xFFFFFFFF : UInt64)) +
                   (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) &&& (0xFFFFFFFF : UInt64)))) >>> 32)).toNat := Nat.le_of_not_lt hlt
              have hmul : denom.toNat * 2 ^ 64 ≤
                ((a >>> 32) * (b >>> 32) +
                 (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) >>> 32) +
                 (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
                 ((((((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
                   (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) &&& (0xFFFFFFFF : UInt64)) +
                   (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) &&& (0xFFFFFFFF : UInt64)))) >>> 32)).toNat * 2 ^ 64 :=
                Nat.mul_le_mul_right (2 ^ 64) hge'
              have hmul' : 2 ^ 64 * denom.toNat ≤ a.toNat * b.toNat := by
                rw [Nat.mul_comm]; omega
              have hdiv : 2 ^ 64 ≤ a.toNat * b.toNat / denom.toNat :=
                (Nat.le_div_iff_mul_le hdPos).mpr hmul'
              omega
          exfalso
          rename_i heq
          split at heq
          · cases heq
          · simp only [hhiLt, decide_true, ↓reduceIte, SolanaM.bind, SolanaM.pure] at heq
            cases heq
  rcases hEx with ⟨q, s', hok⟩
  have ⟨_, hq, hsp', hmem⟩ := mulDiv64_ok_spec a b denom q s s' hsp hok
  exact ⟨q, s', hok, hq, hsp', hmem⟩

/-- **THEOREM (`LeanSVM.Math.mulDiv64Ceil_succeeds` — Liveness & Exact Ceiling Value)**:
    Whenever `denom ≠ 0`, `(a.toNat * b.toNat + denom.toNat - 1) / denom.toNat < 2 ^ 64`,
    and `8 ≤ s.stackSp.toNat`, `mulDiv64Ceil a b denom s` ALWAYS succeeds with exact ceiling
    quotient `q.toNat = (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat`! -/
theorem mulDiv64Ceil_succeeds (a b denom : UInt64) (s : SvmState)
    (hd : denom ≠ 0)
    (hNoOv : (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat < 2 ^ 64)
    (hsp : 8 ≤ s.stackSp.toNat) :
    ∃ q s', mulDiv64Ceil a b denom s = .ok q s' ∧
      q.toNat = (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat ∧
      (s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) ∧
      (∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → s'.mem x = s.mem x) := by
  have hdPos : 0 < denom.toNat := by
    have hne0 : denom.toNat ≠ 0 := fun hz => hd (UInt64.toNat_inj.mp hz)
    omega
  have hFloorLt : a.toNat * b.toNat / denom.toNat < 2 ^ 64 := by
    have hle : a.toNat * b.toNat / denom.toNat ≤ (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat :=
      Nat.div_le_div_right (by omega)
    omega
  have hEx : ∃ q s', mulDiv64Ceil a b denom s = .ok q s' := by
    unfold mulDiv64Ceil
    have hdT : (denom != 0) = true := bne_iff_ne.mpr hd
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, hdT, ↓reduceIte, SolanaM.pure]
    by_cases hz : (a == 0 || b == 0) = true
    · simp only [hz, ↓reduceIte]; exact ⟨0, s, rfl⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      rcases mulDiv64_succeeds a b denom s hd hFloorLt hsp with ⟨q0, s1, hmd, hq0, _, _⟩
      unfold SolanaM.bind
      rw [hmd]
      have hrem_eq : a.toNat * b.toNat = q0.toNat * denom.toNat + (a.toNat * b.toNat) % denom.toNat := by
        rw [hq0]; exact (Nat.div_add_mod' _ _).symm
      have hremLt : (a.toNat * b.toNat) % denom.toNat < denom.toNat := Nat.mod_lt _ hdPos
      have hCeilOfPos : (a.toNat * b.toNat) % denom.toNat ≠ 0 → q0.toNat + 1 < 2 ^ 64 := by
        intro hrp
        have h1 : a.toNat * b.toNat + denom.toNat - 1 =
            denom.toNat * (q0.toNat + 1) + ((a.toNat * b.toNat) % denom.toNat - 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm denom.toNat q0.toNat]; omega
        have hEq : (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat = q0.toNat + 1 := by
          rw [h1, Nat.mul_add_div hdPos, Nat.div_eq_of_lt (by omega : (a.toNat * b.toNat) % denom.toNat - 1 < denom.toNat)]
        omega
      have hAddOk : q0.toNat + 1 < 2 ^ 64 → ∃ q', checkedAdd64 q0 1 s1 = .ok q' s1 := by
        intro hlt
        unfold checkedAdd64 SolanaM.require
        have hge : q0 + 1 ≥ q0 := by
          apply UInt64.le_iff_toNat_le.mpr
          have h1 : (1 : UInt64).toNat = 1 := rfl
          rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt hlt]; omega
        simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hge, decide_true, ↓reduceIte]
        exact ⟨q0 + 1, rfl⟩
      by_cases hsm : (a ||| b) ≤ 0xFFFFFFFF
      · simp only [hsm, ↓reduceIte]
        by_cases hmod0 : ((a * b) % denom == 0) = true
        · simp only [hmod0, ↓reduceIte]; exact ⟨q0, s1, rfl⟩
        · simp only [hmod0, Bool.false_eq_true, ↓reduceIte]
          have ha32 : a.toNat < 2 ^ 32 := by
            have h1 := UInt64.le_iff_toNat_le.mp (u64_or_le_u32_left a b hsm)
            have h2 : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
            omega
          have hb32 : b.toNat < 2 ^ 32 := by
            have h1 := UInt64.le_iff_toNat_le.mp (u64_or_le_u32_right a b hsm)
            have h2 : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
            omega
          have hmul : (a * b).toNat = a.toNat * b.toNat := by
            rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 ha32 hb32)]
          have hrp : (a.toNat * b.toNat) % denom.toNat ≠ 0 := by
            intro hr0; apply hmod0; apply beq_iff_eq.mpr; apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_mod, hmul]; exact hr0
          rcases hAddOk (hCeilOfPos hrp) with ⟨q', hq'⟩
          exact ⟨q', s1, hq'⟩
      · simp only [hsm, ↓reduceIte]
        by_cases hqd : (q0 * denom == a * b) = true
        · simp only [hqd, ↓reduceIte]; exact ⟨q0, s1, rfl⟩
        · simp only [hqd, Bool.false_eq_true, ↓reduceIte]
          have hrp : (a.toNat * b.toNat) % denom.toNat ≠ 0 := by
            intro hr0; apply hqd; apply beq_iff_eq.mpr; apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_mul, UInt64.toNat_mul, hrem_eq, hr0, Nat.add_zero]
          rcases hAddOk (hCeilOfPos hrp) with ⟨q', hq'⟩
          exact ⟨q', s1, hq'⟩
  rcases hEx with ⟨q, s', hok⟩
  have ⟨_, hq, hsp', hmem⟩ := mulDiv64Ceil_ok_spec a b denom q s s' hsp hok
  exact ⟨q, s', hok, hq, hsp', hmem⟩

/-! ### Exact Floor Integer Square Root (`isqrt64_exact`) Proofs -/

private theorem u64_rsh_toNat_gen (x : UInt64) (k : Nat) (hk : k < 64) :
    (x >>> UInt64.ofNat k).toNat = x.toNat / 2 ^ k := by
  have hk64 : k < 2 ^ 64 := by omega
  have hMod : (UInt64.ofNat k).toNat % 64 = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk]
  rw [UInt64.toNat_shiftRight]
  change x.toNat >>> ((UInt64.ofNat k).toNat % 64) = x.toNat / 2 ^ k
  rw [hMod, Nat.shiftRight_eq_div_pow]

/-- Exact `Nat` Newton-Raphson step never drops below `s = Nat.sqrt x`. -/
private theorem newton_ge_sqrt {x y : Nat} (hx : 2 ≤ x) (hy : Nat.sqrt x ≤ y) :
    Nat.sqrt x ≤ (y + x / y) / 2 := by
  let s := Nat.sqrt x
  have hys : s ≤ y := hy
  have hsPos : 1 ≤ s := by
    have hlt : x < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x
    by_cases h0 : s = 0
    · rw [h0] at hlt; omega
    · omega
  have hsq : s * s ≤ x := Nat.sqrt_le x
  by_cases h2s : 2 * Nat.sqrt x ≤ y
  · have : 0 ≤ x / y := Nat.zero_le _
    omega
  · have hle2s : y ≤ 2 * s := by omega
    have hMulLe : (2 * s - y) * y ≤ s * s := by
      let a := 2 * s - y
      let d := y - s
      have hyEq : y = s + d := by omega
      have haEq : a + d = s := by omega
      have hId : a * y + d * d = s * s := by
        calc a * y + d * d
            = a * (s + d) + d * d := by rw [hyEq]
          _ = a * s + a * d + d * d := by rw [Nat.mul_add]
          _ = a * s + (a + d) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
          _ = a * s + s * d := by rw [haEq]
          _ = a * s + d * s := by rw [Nat.mul_comm s d]
          _ = (a + d) * s := by rw [← Nat.add_mul]
          _ = s * s := by rw [haEq]
      change a * y ≤ s * s
      omega
    have hDivGe : 2 * s - y ≤ x / y :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_trans hMulLe hsq)
    omega

/-- For `y ≥ s + 1`, `x / y ≤ s` (strictly below `s + 1`). -/
private theorem div_le_sqrt_of_gt {x y : Nat} (hy : Nat.sqrt x + 1 ≤ y) :
    x / y ≤ Nat.sqrt x := by
  have hlt : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
  have hle : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ (Nat.sqrt x + 1) * y :=
    Nat.mul_le_mul_left _ hy
  have hdiv : x / y < Nat.sqrt x + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le hlt hle)
  omega

/-- For `y ≥ s` and `x ≥ 2`, `x / y ≤ s + 2` (covers `x = 3, s = 1, y = 1` where `x / y = 3`). -/
private theorem div_le_sqrt_add2_of_ge {x y : Nat} (hx : 2 ≤ x) (hy : Nat.sqrt x ≤ y) :
    x / y ≤ Nat.sqrt x + 2 := by
  by_cases hgt : Nat.sqrt x + 1 ≤ y
  · have := div_le_sqrt_of_gt hgt; omega
  · have heq : y = Nat.sqrt x := by omega
    subst heq
    have hlt : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
    have hsPos : 1 ≤ Nat.sqrt x := by
      by_cases h0 : Nat.sqrt x = 0
      · rw [h0] at hlt; omega
      · omega
    have hle : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ (Nat.sqrt x + 3) * Nat.sqrt x := by
      have h1 : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) = Nat.sqrt x * Nat.sqrt x + 2 * Nat.sqrt x + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have h2 : (Nat.sqrt x + 3) * Nat.sqrt x = Nat.sqrt x * Nat.sqrt x + 3 * Nat.sqrt x := by
        rw [Nat.add_mul]
      omega
    have hdiv : x / Nat.sqrt x < Nat.sqrt x + 3 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le hlt hle)
    omega

/-- Exact stopping criterion: for `y ≥ s`, `(y + x / y) / 2 < y` whenever `y ≥ s + 1`. -/
private theorem newton_lt_of_gt {x y : Nat} (hy : Nat.sqrt x + 1 ≤ y) :
    (y + x / y) / 2 < y := by
  have := div_le_sqrt_of_gt hy
  omega

/-- Exact stopping criterion at fixed point: `(s + x / s) / 2 ≥ s`. -/
private theorem newton_ge_self_at_sqrt {x : Nat} (hx : 2 ≤ x) :
    Nat.sqrt x ≤ (Nat.sqrt x + x / Nat.sqrt x) / 2 :=
  newton_ge_sqrt hx (Nat.le_refl _)

/-- Linear halving of excess: for `y ≥ s + 1`, `next - s ≤ (y - s) / 2`. -/
private theorem newton_linear_shrink {x y : Nat} (hy : Nat.sqrt x + 1 ≤ y) :
    (y + x / y) / 2 - Nat.sqrt x ≤ (y - Nat.sqrt x) / 2 := by
  have := div_le_sqrt_of_gt hy
  omega

/-- Exact single-step convergence from `y = s + 1` to `s`. -/
private theorem newton_from_succ_eq_sqrt {x : Nat} (hx : 2 ≤ x) :
    ((Nat.sqrt x + 1) + x / (Nat.sqrt x + 1)) / 2 = Nat.sqrt x := by
  have hge := newton_ge_sqrt hx (by omega : Nat.sqrt x ≤ Nat.sqrt x + 1)
  have hlt := newton_lt_of_gt (x := x) (y := Nat.sqrt x + 1) (Nat.le_refl _)
  omega

/-- **Quadratic Convergence Step (`newton_quad_shrink`)**:
    For any `y ≥ s + 1`, if `c * (y - (s + 1)) ≤ s`, then for `next = (y + x / y) / 2`:
    `(2 * c * c) * (next - (s + 1)) ≤ s`!
    Zero real numbers or logarithms — pure exact `Nat` algebra! -/
private theorem newton_quad_shrink {x y c : Nat} (hx : 2 ≤ x) (hy : Nat.sqrt x + 1 ≤ y)
    (hc : c * (y - (Nat.sqrt x + 1)) ≤ Nat.sqrt x) :
    (2 * c * c) * ((y + x / y) / 2 - (Nat.sqrt x + 1)) ≤ Nat.sqrt x := by
  let s := Nat.sqrt x
  let next := (y + x / y) / 2
  by_cases hle : next ≤ s + 1
  · have hz : next - (s + 1) = 0 := by omega
    change (2 * c * c) * (next - (s + 1)) ≤ s
    rw [hz, Nat.mul_zero]; exact Nat.zero_le _
  · have hsPos : 1 ≤ s := by
      have hlt := Nat.lt_succ_sqrt x
      by_cases h0 : s = 0
      · rw [show Nat.sqrt x = 0 from h0] at hlt; omega
      · omega
    have hltX : x < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x
    have hNextMul : 2 * next ≤ y + x / y := Nat.mul_div_le (y + x / y) 2
    have hDivMul : y * (x / y) ≤ x := Nat.mul_div_le x y
    have h2yNext : 2 * y * next ≤ y * y + x := by
      calc 2 * y * next
          = y * (2 * next) := by rw [Nat.mul_comm 2 y, Nat.mul_assoc]
        _ ≤ y * (y + x / y) := Nat.mul_le_mul_left y hNextMul
        _ = y * y + y * (x / y) := Nat.mul_add y y (x / y)
        _ ≤ y * y + x := Nat.add_le_add_left hDivMul _
    -- Let e = y - (s + 1). Show 2 * y * (next - (s + 1)) ≤ e * e.
    let e := y - (s + 1)
    have hyEq : y = (s + 1) + e := by omega
    have hQuadKey : 2 * y * (next - (s + 1)) ≤ e * e := by
      have hLHS : 2 * y * (next - (s + 1)) + 2 * y * (s + 1) = 2 * y * next := by
        rw [← Nat.mul_add]; congr 1; omega
      have hRHS : y * y + (s + 1) * (s + 1) = e * e + 2 * y * (s + 1) := by
        have h1 : y * y = (s + 1) * (s + 1) + 2 * ((s + 1) * e) + e * e := by
          calc y * y
              = ((s + 1) + e) * ((s + 1) + e) := by rw [hyEq]
            _ = (s + 1) * ((s + 1) + e) + e * ((s + 1) + e) := Nat.add_mul ..
            _ = ((s + 1) * (s + 1) + (s + 1) * e) + (e * (s + 1) + e * e) := by
                rw [Nat.mul_add (s + 1) (s + 1) e, Nat.mul_add e (s + 1) e]
            _ = (s + 1) * (s + 1) + 2 * ((s + 1) * e) + e * e := by
                rw [Nat.mul_comm e (s + 1)]; omega
        have h2 : 2 * y * (s + 1) = 2 * ((s + 1) * (s + 1)) + 2 * ((s + 1) * e) := by
          calc 2 * y * (s + 1)
              = 2 * (((s + 1) + e) * (s + 1)) := by rw [hyEq, Nat.mul_assoc]
            _ = 2 * ((s + 1) * (s + 1) + e * (s + 1)) := by rw [Nat.add_mul]
            _ = 2 * ((s + 1) * (s + 1)) + 2 * (e * (s + 1)) := Nat.mul_add ..
            _ = 2 * ((s + 1) * (s + 1)) + 2 * ((s + 1) * e) := by rw [Nat.mul_comm e (s + 1)]
        omega
      omega
    have h2sNext : 2 * s * (next - (s + 1)) ≤ e * e := by
      have : 2 * s * (next - (s + 1)) ≤ 2 * y * (next - (s + 1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
      exact Nat.le_trans this hQuadKey
    have hMulC2 : s * ((2 * c * c) * (next - (s + 1))) ≤ s * s := by
      calc s * ((2 * c * c) * (next - (s + 1)))
          = (c * c) * (2 * s * (next - (s + 1))) := by ac_rfl
        _ ≤ (c * c) * (e * e) := Nat.mul_le_mul_left (c * c) h2sNext
        _ = (c * e) * (c * e) := by ac_rfl
        _ ≤ s * s := Nat.mul_le_mul hc hc
    exact Nat.le_of_mul_le_mul_left hMulC2 hsPos

/-- Doubling-squaring sequence `quadC k`: `1, 2, 8, 128, 32768, 2^31, 2^63`. -/
private def quadC : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * quadC k * quadC k

private theorem quadC_six : 2 ^ 32 ≤ quadC 6 := by decide

/-- One-step `UInt64` unfolding of `isqrtLoop` with zero wraparound. -/
private theorem isqrtLoop_step_eq (x y fuel : UInt64)
    (hx : 2 ≤ x.toNat) (hyGe : Nat.sqrt x.toNat ≤ y.toNat) (hyHi : y.toNat ≤ 2 ^ 40)
    (hFuel : 1 ≤ fuel.toNat) :
    let nxtNat := (y.toNat + x.toNat / y.toNat) / 2
    let nxtU64 := (y + x / y) >>> 1
    nxtU64.toNat = nxtNat ∧
    isqrtLoop x y fuel =
      if nxtNat ≥ y.toNat then y else isqrtLoop x nxtU64 (fuel - 1) := by
  have hsLt : Nat.sqrt x.toNat < 2 ^ 32 := by
    have hsq := Nat.sqrt_le x.toNat
    have hxlt := x.toNat_lt
    by_cases h : Nat.sqrt x.toNat < 2 ^ 32
    · exact h
    · exfalso
      have hge : 2 ^ 32 ≤ Nat.sqrt x.toNat := Nat.le_of_not_lt h
      have hmul : 2 ^ 32 * 2 ^ 32 ≤ Nat.sqrt x.toNat * Nat.sqrt x.toNat := Nat.mul_le_mul hge hge
      omega
  have hDivLe : x.toNat / y.toNat ≤ Nat.sqrt x.toNat + 2 := div_le_sqrt_add2_of_ge hx hyGe
  have hDivEq : (x / y).toNat = x.toNat / y.toNat := UInt64.toNat_div x y
  have hAddNW : y.toNat + (x / y).toNat < 2 ^ 64 := by rw [hDivEq]; omega
  have hAddEq : (y + x / y).toNat = y.toNat + x.toNat / y.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hAddNW, hDivEq]
  have hNxtEq : ((y + x / y) >>> 1).toNat = (y.toNat + x.toNat / y.toNat) / 2 := by
    have h1 : (1 : UInt64) = UInt64.ofNat 1 := rfl
    rw [h1, u64_rsh_toNat_gen _ 1 (by decide), hAddEq]
  have hFuelNe : fuel ≠ 0 := fun h0 => by subst h0; simp at hFuel
  refine ⟨hNxtEq, ?_⟩
  rw [isqrtLoop]
  simp only [hFuelNe, ↓reduceDIte]
  have hGeIff : ((y + x / y) >>> 1 ≥ y) ↔ ((y.toNat + x.toNat / y.toNat) / 2 ≥ y.toNat) := by
    rw [ge_iff_le, ge_iff_le, UInt64.le_iff_toNat_le, hNxtEq]
  by_cases hge : (y.toNat + x.toNat / y.toNat) / 2 ≥ y.toNat
  · have hgeU : (y + x / y) >>> 1 ≥ y := hGeIff.mpr hge
    simp [hge, hgeU]
  · have hgeU : ¬ ((y + x / y) >>> 1 ≥ y) := fun hc => hge (hGeIff.mp hc)
    simp [hge, hgeU]

/-- Quadratic-phase convergence: once `quadC k * (y - (s + 1)) ≤ s`, `isqrtLoop` converges to `s`
    in at most `(6 - k) + 2` fuel steps! -/
private theorem isqrtLoop_quad_converges (x : UInt64) (hx : 2 ≤ x.toNat) :
    ∀ (rem : Nat) (y fuel : UInt64),
      rem ≤ 6 →
      Nat.sqrt x.toNat ≤ y.toNat →
      y.toNat ≤ 2 ^ 40 →
      quadC (6 - rem) * (y.toNat - (Nat.sqrt x.toNat + 1)) ≤ Nat.sqrt x.toNat →
      rem + 2 ≤ fuel.toNat →
      (isqrtLoop x y fuel).toNat = Nat.sqrt x.toNat := by
  have hsLt : Nat.sqrt x.toNat < 2 ^ 32 := by
    have hsq := Nat.sqrt_le x.toNat
    have hxlt := x.toNat_lt
    by_cases h : Nat.sqrt x.toNat < 2 ^ 32
    · exact h
    · exfalso
      have hge : 2 ^ 32 ≤ Nat.sqrt x.toNat := Nat.le_of_not_lt h
      have hmul : 2 ^ 32 * 2 ^ 32 ≤ Nat.sqrt x.toNat * Nat.sqrt x.toNat := Nat.mul_le_mul hge hge
      omega
  intro rem
  induction rem with
  | zero =>
    intro y fuel _ hyGe hyHi hQ hFuel
    have hC6 : 2 ^ 32 ≤ quadC 6 := quadC_six
    have hE0 : y.toNat - (Nat.sqrt x.toNat + 1) = 0 := by
      by_cases hz : y.toNat - (Nat.sqrt x.toNat + 1) = 0
      · exact hz
      · exfalso
        have hpos : 1 ≤ y.toNat - (Nat.sqrt x.toNat + 1) := by omega
        have hmul : quadC 6 * 1 ≤ quadC 6 * (y.toNat - (Nat.sqrt x.toNat + 1)) :=
          Nat.mul_le_mul_left _ hpos
        simp at hQ hmul
        omega
    have hLeS1 : y.toNat ≤ Nat.sqrt x.toNat + 1 := by omega
    rcases isqrtLoop_step_eq x y fuel hx hyGe hyHi (by omega) with ⟨hNxtEq, hStep⟩
    rw [hStep]
    by_cases hEqS : y.toNat = Nat.sqrt x.toNat
    · have hStop : (y.toNat + x.toNat / y.toNat) / 2 ≥ y.toNat := by
        rw [hEqS]; exact newton_ge_self_at_sqrt hx
      simp only [hStop, ↓reduceIte]
      exact hEqS
    · have hEqS1 : y.toNat = Nat.sqrt x.toNat + 1 := by omega
      have hNxtS : (y.toNat + x.toNat / y.toNat) / 2 = Nat.sqrt x.toNat := by
        rw [hEqS1]; exact newton_from_succ_eq_sqrt hx
      have hNotStop : ¬ ((y.toNat + x.toNat / y.toNat) / 2 ≥ y.toNat) := by omega
      simp only [hNotStop, ↓reduceIte]
      have hFuel1 : 1 ≤ (fuel - 1).toNat := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]; omega
      rcases isqrtLoop_step_eq x ((y + x / y) >>> 1) (fuel - 1) hx
        (by rw [hNxtEq, hNxtS]; exact Nat.le_refl _) (by rw [hNxtEq, hNxtS]; omega) hFuel1 with ⟨_, hStep2⟩
      rw [hStep2]
      have hStop2 : (((y + x / y) >>> 1).toNat + x.toNat / ((y + x / y) >>> 1).toNat) / 2 ≥
          ((y + x / y) >>> 1).toNat := by
        rw [hNxtEq, hNxtS]; exact newton_ge_self_at_sqrt hx
      simp only [hStop2, ↓reduceIte]
      rw [hNxtEq, hNxtS]
  | succ r ih =>
    intro y fuel hrLe hyGe hyHi hQ hFuel
    rcases isqrtLoop_step_eq x y fuel hx hyGe hyHi (by omega) with ⟨hNxtEq, hStep⟩
    rw [hStep]
    by_cases hEqS : y.toNat = Nat.sqrt x.toNat
    · have hStop : (y.toNat + x.toNat / y.toNat) / 2 ≥ y.toNat := by
        rw [hEqS]; exact newton_ge_self_at_sqrt hx
      simp only [hStop, ↓reduceIte]
      exact hEqS
    · have hyGt : Nat.sqrt x.toNat + 1 ≤ y.toNat := by omega
      have hLt : (y.toNat + x.toNat / y.toNat) / 2 < y.toNat := newton_lt_of_gt hyGt
      have hNotStop : ¬ ((y.toNat + x.toNat / y.toNat) / 2 ≥ y.toNat) := by omega
      simp only [hNotStop, ↓reduceIte]
      have hQNext : quadC (6 - r) * (((y + x / y) >>> 1).toNat - (Nat.sqrt x.toNat + 1)) ≤ Nat.sqrt x.toNat := by
        rw [hNxtEq, show 6 - r = (6 - (r + 1)) + 1 by omega]
        unfold quadC
        exact newton_quad_shrink hx hyGt hQ
      have hFuel1 : r + 2 ≤ (fuel - 1).toNat := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]; omega
      exact ih ((y + x / y) >>> 1) (fuel - 1) (by omega)
        (by rw [hNxtEq]; exact newton_ge_sqrt hx hyGe)
        (by rw [hNxtEq]; omega)
        hQNext hFuel1

/-- Linear-halving phase convergence: if `y - s ≤ 2^m * s` and `fuel ≥ m + 8`,
    `isqrtLoop` converges to `Nat.sqrt x.toNat`! -/
private theorem isqrtLoop_linear_converges (x : UInt64) (hx : 2 ≤ x.toNat) :
    ∀ (m : Nat) (y fuel : UInt64),
      Nat.sqrt x.toNat ≤ y.toNat →
      y.toNat ≤ 2 ^ 40 →
      y.toNat - Nat.sqrt x.toNat ≤ 2 ^ m * Nat.sqrt x.toNat →
      m + 8 ≤ fuel.toNat →
      (isqrtLoop x y fuel).toNat = Nat.sqrt x.toNat := by
  intro m
  induction m with
  | zero =>
    intro y fuel hyGe hyHi hExcess hFuel
    have hQ : quadC (6 - 6) * (y.toNat - (Nat.sqrt x.toNat + 1)) ≤ Nat.sqrt x.toNat := by
      simp [quadC] at hExcess ⊢; omega
    exact isqrtLoop_quad_converges x hx 6 y fuel (Nat.le_refl _) hyGe hyHi hQ (by omega)
  | succ m' ih =>
    intro y fuel hyGe hyHi hExcess hFuel
    rcases isqrtLoop_step_eq x y fuel hx hyGe hyHi (by omega) with ⟨hNxtEq, hStep⟩
    rw [hStep]
    by_cases hEqS : y.toNat = Nat.sqrt x.toNat
    · have hStop : (y.toNat + x.toNat / y.toNat) / 2 ≥ y.toNat := by
        rw [hEqS]; exact newton_ge_self_at_sqrt hx
      simp only [hStop, ↓reduceIte]
      exact hEqS
    · have hyGt : Nat.sqrt x.toNat + 1 ≤ y.toNat := by omega
      have hLt : (y.toNat + x.toNat / y.toNat) / 2 < y.toNat := newton_lt_of_gt hyGt
      have hNotStop : ¬ ((y.toNat + x.toNat / y.toNat) / 2 ≥ y.toNat) := by omega
      simp only [hNotStop, ↓reduceIte]
      have hShrink : ((y + x / y) >>> 1).toNat - Nat.sqrt x.toNat ≤ 2 ^ m' * Nat.sqrt x.toNat := by
        rw [hNxtEq]
        have hHalf := newton_linear_shrink hyGt
        have hPow : 2 ^ (m' + 1) * Nat.sqrt x.toNat = 2 * (2 ^ m' * Nat.sqrt x.toNat) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ m') 2, Nat.mul_assoc]
        omega
      have hFuel1 : m' + 8 ≤ (fuel - 1).toNat := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]; omega
      exact ih ((y + x / y) >>> 1) (fuel - 1)
        (by rw [hNxtEq]; exact newton_ge_sqrt hx hyGe)
        (by rw [hNxtEq]; omega)
        hShrink hFuel1

/-- Helper bounding `g0 = (x >>> k) + 1` for each of the 3 upper bit-length-halving branches. -/
private theorem isqrt_branch_bounds (x : UInt64) (k : Nat) (hk : k < 64)
    (hLo : 2 ^ (2 * k) ≤ x.toNat) (hHi : x.toNat < 2 ^ (2 * (k + 8)))
    (hCap : 2 ^ (k + 16) ≤ 2 ^ 40) :
    let g0 := (x >>> UInt64.ofNat k) + 1
    Nat.sqrt x.toNat ≤ g0.toNat ∧
    g0.toNat ≤ 2 ^ 40 ∧
    g0.toNat - Nat.sqrt x.toNat ≤ 512 * Nat.sqrt x.toNat := by
  let s := Nat.sqrt x.toNat
  have hsq : s * s ≤ x.toNat := Nat.sqrt_le x.toNat
  have hlt : x.toNat < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x.toNat
  have hsGe : 2 ^ k ≤ s := by
    by_cases h : 2 ^ k ≤ s
    · exact h
    · exfalso
      have hle : s + 1 ≤ 2 ^ k := by omega
      have hmul : (s + 1) * (s + 1) ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul hle hle
      have hpow : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← Nat.pow_add, Nat.two_mul]
      omega
  have hsLt : s < 2 ^ (k + 8) := by
    by_cases h : s < 2 ^ (k + 8)
    · exact h
    · exfalso
      have hge : 2 ^ (k + 8) ≤ s := Nat.le_of_not_lt h
      have hmul : 2 ^ (k + 8) * 2 ^ (k + 8) ≤ s * s := Nat.mul_le_mul hge hge
      have hpow : 2 ^ (k + 8) * 2 ^ (k + 8) = 2 ^ (2 * (k + 8)) := by rw [← Nat.pow_add, Nat.two_mul]
      omega
  have hRsh : (x >>> UInt64.ofNat k).toNat = x.toNat / 2 ^ k := u64_rsh_toNat_gen x k hk
  have hDivHi : x.toNat / 2 ^ k < 2 ^ (k + 16) := by
    apply Nat.div_lt_of_lt_mul
    have hpow : 2 ^ k * 2 ^ (k + 16) = 2 ^ (2 * (k + 8)) := by rw [← Nat.pow_add]; congr 1; omega
    omega
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hAddNW : (x >>> UInt64.ofNat k).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
    rw [hRsh, h1]; omega
  have hG0 : ((x >>> UInt64.ofNat k) + 1).toNat = x.toNat / 2 ^ k + 1 := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hAddNW, hRsh, h1]
  have hPowPos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hDivGe : s ≤ x.toNat / 2 ^ k := by
    apply (Nat.le_div_iff_mul_le hPowPos).mpr
    exact Nat.le_trans (Nat.mul_le_mul_left s hsGe) hsq
  have hDivUp : x.toNat / 2 ^ k ≤ 256 * (s + 1) := by
    have hMul : x.toNat < 2 ^ k * (256 * (s + 1) + 1) := by
      have h1' : (s + 1) * (s + 1) ≤ 2 ^ (k + 8) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2' : 2 ^ (k + 8) = 2 ^ k * 256 := Nat.pow_add 2 k 8
      rw [h2', Nat.mul_assoc] at h1'
      have h3' : 2 ^ k * (256 * (s + 1)) ≤ 2 ^ k * (256 * (s + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
      exact Nat.lt_of_lt_of_le hlt (Nat.le_trans h1' h3')
    have := Nat.div_lt_of_lt_mul hMul
    omega
  have hsPos : 1 ≤ s := Nat.le_trans (Nat.pow_pos (by decide)) hsGe
  refine ⟨by rw [hG0]; omega, by rw [hG0]; omega, by rw [hG0]; omega⟩

/-- **THEOREM (`isqrt64_exact`)**:
    For EVERY `x : UInt64`, `isqrt64 x` computes the EXACT mathematical floor square root
    `Nat.sqrt x.toNat` (zero overflow, guaranteed convergence within `fuel = 32`)! -/
theorem isqrt64_exact (x : UInt64) : (isqrt64 x).toNat = Nat.sqrt x.toNat := by
  unfold isqrt64
  by_cases h01 : x ≤ 1
  · simp only [h01, ↓reduceIte]
    have hle : x.toNat ≤ 1 := UInt64.le_iff_toNat_le.mp h01
    have hsq := Nat.sqrt_le x.toNat
    have hlt := Nat.lt_succ_sqrt x.toNat
    have hcases : x.toNat = 0 ∨ x.toNat = 1 := by omega
    rcases hcases with h | h
    · rw [h] at hsq hlt ⊢
      by_cases hs0 : Nat.sqrt 0 = 0
      · exact hs0.symm
      · exfalso
        have hge : 1 ≤ Nat.sqrt 0 := by omega
        have := Nat.mul_le_mul hge hge
        omega
    · rw [h] at hsq hlt ⊢
      by_cases hs1 : Nat.sqrt 1 = 1
      · exact hs1.symm
      · exfalso
        by_cases hs0 : Nat.sqrt 1 = 0
        · rw [hs0] at hlt; omega
        · have hge : 2 ≤ Nat.sqrt 1 := by omega
          have := Nat.mul_le_mul hge hge
          omega
  · simp only [h01, ↓reduceIte]
    have hxGe2 : 2 ≤ x.toNat := by
      have : ¬ (x.toNat ≤ 1) := fun h => h01 (UInt64.le_iff_toNat_le.mpr h)
      omega
    have hFuel : 9 + 8 ≤ (32 : UInt64).toNat := by decide
    have hPow9 : 2 ^ 9 = 512 := rfl
    by_cases h32 : x ≥ 0x100000000
    · simp only [h32, ↓reduceIte]
      have hxGe32 : 2 ^ 32 ≤ x.toNat := by
        have := UInt64.le_iff_toNat_le.mp h32
        have hC : (0x100000000 : UInt64).toNat = 2 ^ 32 := by decide
        omega
      by_cases h48 : x ≥ 0x1000000000000
      · simp only [h48, ↓reduceIte]
        have hxGe48 : 2 ^ 48 ≤ x.toNat := by
          have := UInt64.le_iff_toNat_le.mp h48
          have hC : (0x1000000000000 : UInt64).toNat = 2 ^ 48 := by decide
          omega
        have ⟨hGe, hHi, hEx⟩ := isqrt_branch_bounds x 24 (by decide) hxGe48 x.toNat_lt (by decide)
        exact isqrtLoop_linear_converges x hxGe2 9 ((x >>> 24) + 1) 32 hGe hHi (by rw [hPow9]; exact hEx) hFuel
      · simp only [h48, ↓reduceIte]
        have hxLt48 : x.toNat < 2 ^ 48 := by
          have hC : (0x1000000000000 : UInt64).toNat = 2 ^ 48 := by decide
          have : ¬ (2 ^ 48 ≤ x.toNat) := fun h => h48 (UInt64.le_iff_toNat_le.mpr (by rw [hC]; exact h))
          omega
        have ⟨hGe, hHi, hEx⟩ := isqrt_branch_bounds x 16 (by decide) hxGe32 hxLt48 (by decide)
        exact isqrtLoop_linear_converges x hxGe2 9 ((x >>> 16) + 1) 32 hGe hHi (by rw [hPow9]; exact hEx) hFuel
    · simp only [h32, ↓reduceIte]
      have hxLt32 : x.toNat < 2 ^ 32 := by
        have hC : (0x100000000 : UInt64).toNat = 2 ^ 32 := by decide
        have : ¬ (2 ^ 32 ≤ x.toNat) := fun h => h32 (UInt64.le_iff_toNat_le.mpr (by rw [hC]; exact h))
        omega
      by_cases h16 : x ≥ 0x10000
      · simp only [h16, ↓reduceIte]
        have hxGe16 : 2 ^ 16 ≤ x.toNat := by
          have := UInt64.le_iff_toNat_le.mp h16
          have hC : (0x10000 : UInt64).toNat = 2 ^ 16 := by decide
          omega
        have ⟨hGe, hHi, hEx⟩ := isqrt_branch_bounds x 8 (by decide) hxGe16 hxLt32 (by decide)
        exact isqrtLoop_linear_converges x hxGe2 9 ((x >>> 8) + 1) 32 hGe hHi (by rw [hPow9]; exact hEx) hFuel
      · simp only [h16, ↓reduceIte]
        have hxLt16 : x.toNat < 2 ^ 16 := by
          have hC : (0x10000 : UInt64).toNat = 2 ^ 16 := by decide
          have : ¬ (2 ^ 16 ≤ x.toNat) := fun h => h16 (UInt64.le_iff_toNat_le.mpr (by rw [hC]; exact h))
          omega
        let s := Nat.sqrt x.toNat
        have hsq : s * s ≤ x.toNat := Nat.sqrt_le x.toNat
        have hlt : x.toNat < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x.toNat
        have hsPos : 1 ≤ s := by
          by_cases h0 : s = 0
          · rw [h0] at hlt; omega
          · omega
        have hsLt : s < 256 := by
          by_cases h : s < 256
          · exact h
          · exfalso
            have hge : 256 ≤ s := Nat.le_of_not_lt h
            have hmul : 256 * 256 ≤ s * s := Nat.mul_le_mul hge hge
            omega
        have hRsh : (x >>> 1).toNat = x.toNat / 2 := u64_rsh_toNat_gen x 1 (by decide)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hG0 : ((x >>> 1) + 1).toNat = x.toNat / 2 + 1 := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by rw [hRsh, h1]; omega), hRsh, h1]
        have hGe : s ≤ ((x >>> 1) + 1).toNat := by
          rw [hG0]
          by_cases hs1 : s = 1
          · omega
          · have h2s : 2 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
            omega
        have hHi : ((x >>> 1) + 1).toNat ≤ 2 ^ 40 := by rw [hG0]; omega
        have hEx : ((x >>> 1) + 1).toNat - s ≤ 512 * s := by
          rw [hG0]
          have h1' : (s + 1) * (s + 1) ≤ 256 * (s + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        exact isqrtLoop_linear_converges x hxGe2 9 ((x >>> 1) + 1) 32 hGe hHi (by rw [hPow9]; exact hEx) hFuel

/-- **THEOREM (`isqrt64_sq_le`)**: `(isqrt64 x)^2 ≤ x` for every `x : UInt64`. -/
theorem isqrt64_sq_le (x : UInt64) : (isqrt64 x).toNat * (isqrt64 x).toNat ≤ x.toNat := by
  rw [isqrt64_exact]
  exact Nat.sqrt_le x.toNat

/-- **THEOREM (`isqrt64_lt_succ_sq`)**: `x < (isqrt64 x + 1)^2` for every `x : UInt64`. -/
theorem isqrt64_lt_succ_sq (x : UInt64) :
    x.toNat < ((isqrt64 x).toNat + 1) * ((isqrt64 x).toNat + 1) := by
  rw [isqrt64_exact]
  exact Nat.lt_succ_sqrt x.toNat

/-- **THEOREM (`isqrt64_spec_bounds`)**:
    Combined exact floor square-root characterization for every `x : UInt64`. -/
theorem isqrt64_spec_bounds (x : UInt64) :
    (isqrt64 x).toNat * (isqrt64 x).toNat ≤ x.toNat ∧
    x.toNat < ((isqrt64 x).toNat + 1) * ((isqrt64 x).toNat + 1) :=
  ⟨isqrt64_sq_le x, isqrt64_lt_succ_sq x⟩

/-- Unique characterization helper: if `r^2 ≤ x < (r + 1)^2`, then `isqrt64 x = r`. -/
theorem isqrt64_eq_of_bounds (x r : UInt64)
    (hLo : r.toNat * r.toNat ≤ x.toNat)
    (hHi : x.toNat < (r.toNat + 1) * (r.toNat + 1)) :
    isqrt64 x = r := by
  apply UInt64.toNat_inj.mp
  have ⟨hSq, hSucc⟩ := isqrt64_spec_bounds x
  by_cases hlt : (isqrt64 x).toNat < r.toNat
  · exfalso
    have hle : (isqrt64 x).toNat + 1 ≤ r.toNat := by omega
    have := Nat.mul_le_mul hle hle
    omega
  · by_cases hgt : r.toNat < (isqrt64 x).toNat
    · exfalso
      have hle : r.toNat + 1 ≤ (isqrt64 x).toNat := by omega
      have := Nat.mul_le_mul hle hle
      omega
    · omega

/-- Concrete boundary witnesses (including the 13-step worst cases `2^48 - 1` and `2^64 - 1`). -/
theorem isqrt64_boundary_witnesses :
    isqrt64 0 = 0 ∧
    isqrt64 1 = 1 ∧
    isqrt64 2 = 1 ∧
    isqrt64 0x0000FFFFFFFFFFFF = 0xFFFFFF ∧
    isqrt64 0xFFFFFFFFFFFFFFFF = 0xFFFFFFFF :=
  ⟨isqrt64_eq_of_bounds 0 0 (by decide) (by decide),
   isqrt64_eq_of_bounds 1 1 (by decide) (by decide),
   isqrt64_eq_of_bounds 2 1 (by decide) (by decide),
   isqrt64_eq_of_bounds 0x0000FFFFFFFFFFFF 0xFFFFFF (by decide) (by decide),
   isqrt64_eq_of_bounds 0xFFFFFFFFFFFFFFFF 0xFFFFFFFF (by decide) (by decide)⟩

end LeanSVM.Math
