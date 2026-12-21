import LeanSVM.Verify.DslArithU128Core

/-!
# LeanSVM.Verify.DslArithU128

Declarative decimal-exponent `E6` scaling (`scaleE6`, `scaleU128ToE6`, `pow10U64`) and
`Query.Scalar` aliases (`Scalar.mulHi`, `Scalar.divU128`, `Scalar.scaleE6`, `Scalar.scaleU128ToE6`)
for `lean-svm#146`.

Pure Lean 4 kernel proofs, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslArithU128

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith

/-! ### 1. Loop-Free `pow10U64` (`0 ≤ k ≤ 19`) -/

/-- Branchless, loop-free exact `10^k` for `0 ≤ k ≤ 19` (`10^19 < 2^64`), 5 straight-line
    ALU steps with 0 branches and 0 heap (`b_i ∈ {0, 1}` multiplies by `1` or `10^(2^i)`). -/
@[inline] def pow10U64 (k : UInt64) : UInt64 :=
  let r0 : UInt64 := (1 : UInt64) + (k &&& 1) * 9
  let r1 : UInt64 := r0 * ((1 : UInt64) + ((k >>> 1) &&& 1) * 99)
  let r2 : UInt64 := r1 * ((1 : UInt64) + ((k >>> 2) &&& 1) * 9999)
  let r3 : UInt64 := r2 * ((1 : UInt64) + ((k >>> 3) &&& 1) * 99999999)
  r3 * ((1 : UInt64) + ((k >>> 4) &&& 1) * 9999999999999999)

private theorem pow10U64_fin20 :
    ∀ k : Fin 20, (pow10U64 (UInt64.ofNat k.val)).toNat = 10 ^ k.val := by
  decide

theorem pow10U64_toNat {k : UInt64} (hk : k.toNat ≤ 19) :
    (pow10U64 k).toNat = 10 ^ k.toNat := by
  have h := pow10U64_fin20 ⟨k.toNat, by omega⟩
  simpa [UInt64.ofNat_toNat] using h

/-! ### 2. Signed `i32` Exponent & `E6` Fixed-Point Scaling (`scaleE6`, `scaleU128ToE6`) -/

/-- Signed two's-complement interpretation of a wire `i32` (`UInt32`), defeq to `DslFeeds.u32ToI32`. -/
def i32Val (w : UInt32) : Int :=
  if w.toNat < 2 ^ 31 then (w.toNat : Int) else (w.toNat : Int) - (2 ^ 32 : Int)

/-- Pure `Nat` specification of scaling `n * 10^(expo + 6)` with floor (`ceil = false`) or
    ceiling (`ceil = true`). -/
def scaleE6SpecNat (n : Nat) (expo : UInt32) (ceil : Bool) : Nat :=
  let e : Int := i32Val expo + 6
  if 0 ≤ e then
    n * 10 ^ e.toNat
  else
    let d : Nat := 10 ^ (-e).toNat
    if ceil then (n + d - 1) / d else n / d

/-- Pure `Except` mirror of `E6` scaling, guarding extreme exponents so `.eval` never computes
    huge `10 ^ |expo|` powers while remaining provably equal to the unbounded `scaleE6SpecNat`. -/
def scaleE6Pure (n : Nat) (expo : UInt32) (ceil : Bool) : Except UInt64 UInt64 :=
  if n == 0 then
    .ok 0
  else
    let e : Int := i32Val expo + 6
    if 0 ≤ e then
      if 19 < e.toNat then
        .error Err.arithmeticOverflow
      else
        let r := n * 10 ^ e.toNat
        if r < 2 ^ 64 then .ok (UInt64.ofNat r) else .error Err.arithmeticOverflow
    else
      let k : Nat := (-e).toNat
      if 38 < k ∧ n < 2 ^ 128 then
        .ok (if ceil then 1 else 0)
      else
        let d : Nat := 10 ^ k
        let r := if ceil then (n + d - 1) / d else n / d
        if r < 2 ^ 64 then .ok (UInt64.ofNat r) else .error Err.arithmeticOverflow

/-- Zero-heap executable `UInt64 → E6` scaling for any two's-complement `expo : UInt32`. -/
@[inline] def scaleE6Exec (v : UInt64) (expo : UInt32) (ceil : Bool := false) : SolanaM UInt64 := do
  if v == 0 then
    pure 0
  else if expo < 0x80000000 then
    let shift : UInt64 := expo.toUInt64 + 6
    SolanaM.require (shift <= 19) Err.arithmeticOverflow
    checkedMul64 v (pow10U64 shift)
  else
    let absE : UInt64 := (0x100000000 : UInt64) - expo.toUInt64
    if absE <= 6 then
      let shift : UInt64 := 6 - absE
      checkedMul64 v (pow10U64 shift)
    else
      let negShift : UInt64 := absE - 6
      if negShift > 19 then
        pure (if ceil then 1 else 0)
      else
        let d := pow10U64 negShift
        let q := v / d
        if ceil && v % d != 0 then
          pure (q + 1)
        else
          pure q

private theorem ten_pow_ge_2p64 {k : Nat} (hk : 20 ≤ k) : 2 ^ 64 < 10 ^ k := by
  have h20 : 2 ^ 64 < 10 ^ 20 := by decide
  exact Nat.lt_of_lt_of_le h20 (Nat.pow_le_pow_right (by decide : 0 < 10) hk)

private theorem ten_pow39_gt_2p128 {k : Nat} (hk : 39 ≤ k) : 2 ^ 128 < 10 ^ k := by
  have h39 : 2 ^ 128 < 10 ^ 39 := by decide
  exact Nat.lt_of_lt_of_le h39 (Nat.pow_le_pow_right (by decide : 0 < 10) hk)

private theorem checkedMul64_eval (a b : UInt64) (s : SvmState) :
    checkedMul64 a b s =
      Query.result s (if a.toNat * b.toNat < 2 ^ 64 then .ok (a * b)
        else .error Err.arithmeticOverflow) :=
  (DslArith.checkedMul a b Err.arithmeticOverflow).valid s

private theorem scaleE6SpecNat_zero (expo : UInt32) (ceil : Bool) :
    scaleE6SpecNat 0 expo ceil = 0 := by
  unfold scaleE6SpecNat
  by_cases hE : 0 ≤ i32Val expo + 6
  · rw [ite_eq_left hE, Nat.zero_mul]
  · rw [ite_eq_right hE]
    have hPowPos : 0 < 10 ^ (-(i32Val expo + 6)).toNat := Nat.pow_pos (by decide)
    cases ceil with
    | false => simp
    | true =>
      simp only [↓reduceIte, Nat.zero_add]
      exact Nat.div_eq_of_lt (by omega)

theorem scaleE6Pure_eq_spec (n : Nat) (expo : UInt32) (ceil : Bool) :
    scaleE6Pure n expo ceil =
      if scaleE6SpecNat n expo ceil < 2 ^ 64 then
        .ok (UInt64.ofNat (scaleE6SpecNat n expo ceil))
      else
        .error Err.arithmeticOverflow := by
  unfold scaleE6Pure
  by_cases hn0 : n = 0
  · subst hn0
    simp [scaleE6SpecNat_zero]
  · have hnPos : 0 < n := Nat.pos_of_ne_zero hn0
    have hnBeq : (n == 0) = false := beq_false_of_ne hn0
    simp only [hnBeq, Bool.false_eq_true, ↓reduceIte]
    unfold scaleE6SpecNat
    by_cases hE : 0 ≤ i32Val expo + 6
    · rw [ite_eq_left hE, ite_eq_left hE]
      by_cases hGt : 19 < (i32Val expo + 6).toNat
      · rw [ite_eq_left hGt]
        have hPow : 10 ^ 20 ≤ 10 ^ (i32Val expo + 6).toNat :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h1020 : 2 ^ 64 ≤ 10 ^ 20 := by decide
        have hMul : 10 ^ (i32Val expo + 6).toNat ≤ n * 10 ^ (i32Val expo + 6).toNat :=
          Nat.le_mul_of_pos_left _ hnPos
        rw [ite_eq_right (by omega)]
      · rw [ite_eq_right hGt]
    · rw [ite_eq_right hE, ite_eq_right hE]
      by_cases hUnder : 38 < (-(i32Val expo + 6)).toNat ∧ n < 2 ^ 128
      · rw [ite_eq_left hUnder]
        have hPow : 10 ^ 39 ≤ 10 ^ (-(i32Val expo + 6)).toNat :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h1039 : 2 ^ 128 < 10 ^ 39 := by decide
        have hdGt : n < 10 ^ (-(i32Val expo + 6)).toNat := by omega
        cases ceil with
        | false =>
          have hq : n / 10 ^ (-(i32Val expo + 6)).toNat = 0 := Nat.div_eq_of_lt hdGt
          simp [hq]
        | true =>
          have hq : (n + 10 ^ (-(i32Val expo + 6)).toNat - 1) /
              10 ^ (-(i32Val expo + 6)).toNat = 1 := by
            have hSub : n + 10 ^ (-(i32Val expo + 6)).toNat - 1 =
                (n - 1) + 1 * 10 ^ (-(i32Val expo + 6)).toNat := by omega
            rw [hSub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
          simp [hq]
      · rw [ite_eq_right hUnder]

theorem scaleE6Exec_eval (v : UInt64) (expo : UInt32) (ceil : Bool) (s : SvmState) :
    scaleE6Exec v expo ceil s = Query.result s (scaleE6Pure v.toNat expo ceil) := by
  rw [scaleE6Pure_eq_spec]
  unfold scaleE6Exec
  by_cases hv0 : v = 0
  · subst hv0
    have h0 : (0 : UInt64).toNat = 0 := rfl
    simp only [beq_self_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure, h0, scaleE6SpecNat_zero,
      Query.result]
    rfl
  · have hvPos : 0 < v.toNat := (u64_ne_zero_iff_pos v).mp hv0
    have hvBeq : (v == 0) = false := beq_false_of_ne hv0
    have hSign : (0x80000000 : UInt32).toNat = 2 ^ 31 := by decide
    have hExpLt32 : expo.toNat < 2 ^ 32 := expo.toNat_lt
    have hExp64 : expo.toUInt64.toNat = expo.toNat := UInt32.toNat_toUInt64 expo
    simp only [hvBeq, Bool.false_eq_true, ↓reduceIte]
    unfold scaleE6SpecNat i32Val
    by_cases hPos : expo < 0x80000000
    · have hPosNat : expo.toNat < 2 ^ 31 := by
        simpa [UInt32.lt_iff_toNat_lt, hSign] using hPos
      have hNonNeg : (0 : Int) ≤ (expo.toNat : Int) + 6 := by omega
      have hToNat : ((expo.toNat : Int) + 6).toNat = expo.toNat + 6 := by omega
      have hShiftNat : (expo.toUInt64 + 6).toNat = expo.toNat + 6 := by
        have h6 : (6 : UInt64).toNat = 6 := rfl
        rw [u64_add_toNat_noWrap (by omega), hExp64, h6]
      simp only [hPos, hPosNat, hNonNeg, hToNat, ↓reduceIte, SolanaM.require, Bind.bind,
        SolanaM.bind]
      by_cases hLe19 : expo.toUInt64 + 6 ≤ 19
      · have hDec : decide (expo.toUInt64 + 6 ≤ 19) = true := decide_eq_true hLe19
        have hLe19Nat : expo.toNat + 6 ≤ 19 := by
          have h19 : (19 : UInt64).toNat = 19 := rfl
          have := UInt64.le_iff_toNat_le.mp hLe19
          omega
        have hPow : (pow10U64 (expo.toUInt64 + 6)).toNat = 10 ^ (expo.toNat + 6) := by
          rw [pow10U64_toNat (by omega), hShiftNat]
        simp only [hDec, ↓reduceIte, SolanaM.pure]
        rw [checkedMul64_eval, hPow]
        by_cases hFit : v.toNat * 10 ^ (expo.toNat + 6) < 2 ^ 64
        · simp only [hFit, ↓reduceIte, Query.result]
          congr 1
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_mul, hPow, Nat.mod_eq_of_lt hFit, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt hFit]
        · simp only [hFit, ↓reduceIte, Query.result]
      · have hDec : decide (expo.toUInt64 + 6 ≤ 19) = false := decide_eq_false hLe19
        have hGt19 : 20 ≤ expo.toNat + 6 := by
          have h19 : (19 : UInt64).toNat = 19 := rfl
          have := mt UInt64.le_iff_toNat_le.mpr hLe19
          omega
        have hOv : ¬ (v.toNat * 10 ^ (expo.toNat + 6) < 2 ^ 64) := by
          have h1 := ten_pow_ge_2p64 hGt19
          have h2 : 10 ^ (expo.toNat + 6) ≤ v.toNat * 10 ^ (expo.toNat + 6) :=
            Nat.le_mul_of_pos_left _ hvPos
          omega
        simp only [hDec, Bool.false_eq_true, hOv, ↓reduceIte, SolanaM.fail, Query.result]
    · have hNegNat : ¬ (expo.toNat < 2 ^ 31) := by
        simpa [UInt32.lt_iff_toNat_lt, hSign] using hPos
      have h2p32 : (0x100000000 : UInt64).toNat = 2 ^ 32 := by decide
      have hAbsNat : ((0x100000000 : UInt64) - expo.toUInt64).toNat = 2 ^ 32 - expo.toNat := by
        rw [u64_sub_toNat_noWrap (by omega), h2p32, hExp64]
      simp only [hPos, hNegNat, ↓reduceIte]
      by_cases hAbsLe6 : (0x100000000 : UInt64) - expo.toUInt64 ≤ 6
      · have hAbsLe6Nat : 2 ^ 32 - expo.toNat ≤ 6 := by
          have h6 : (6 : UInt64).toNat = 6 := rfl
          have := UInt64.le_iff_toNat_le.mp hAbsLe6
          omega
        have hNonNeg : (0 : Int) ≤ (expo.toNat : Int) - 2 ^ 32 + 6 := by omega
        have hShiftNat : (6 - ((0x100000000 : UInt64) - expo.toUInt64)).toNat =
            ((expo.toNat : Int) - 2 ^ 32 + 6).toNat := by
          have h6 : (6 : UInt64).toNat = 6 := rfl
          rw [u64_sub_toNat_noWrap (by omega), h6, hAbsNat]
          omega
        have hPow : (pow10U64 (6 - ((0x100000000 : UInt64) - expo.toUInt64))).toNat =
            10 ^ ((expo.toNat : Int) - 2 ^ 32 + 6).toNat := by
          rw [pow10U64_toNat (by omega), hShiftNat]
        simp only [hAbsLe6, hNonNeg, ↓reduceIte]
        rw [checkedMul64_eval, hPow]
        by_cases hFit : v.toNat * 10 ^ ((expo.toNat : Int) - 2 ^ 32 + 6).toNat < 2 ^ 64
        · rw [ite_eq_left hFit, ite_eq_left hFit]
          exact congrArg (fun w => SvmStep.ok w s) (UInt64.toNat_inj.mp (by
            rw [UInt64.toNat_mul, hPow, Nat.mod_eq_of_lt hFit, UInt64.toNat_ofNat',
              Nat.mod_eq_of_lt hFit]))
        · rw [ite_eq_right hFit, ite_eq_right hFit]
      · have hAbsGt6 : 6 < 2 ^ 32 - expo.toNat := by
          have h6 : (6 : UInt64).toNat = 6 := rfl
          have := mt UInt64.le_iff_toNat_le.mpr hAbsLe6
          omega
        have hIsNeg : ¬ ((0 : Int) ≤ (expo.toNat : Int) - 2 ^ 32 + 6) := by omega
        have hNegShiftNat : ((0x100000000 : UInt64) - expo.toUInt64 - 6).toNat =
            (-((expo.toNat : Int) - 2 ^ 32 + 6)).toNat := by
          have h6 : (6 : UInt64).toNat = 6 := rfl
          rw [u64_sub_toNat_noWrap (by omega), hAbsNat, h6]
          omega
        simp only [hAbsLe6, hIsNeg, ↓reduceIte]
        have hkEq : (-((expo.toNat : Int) - 2 ^ 32 + 6)).toNat = 2 ^ 32 - expo.toNat - 6 := by omega
        generalize hkDef : (-((expo.toNat : Int) - 2 ^ 32 + 6)).toNat = k at hNegShiftNat hkEq ⊢
        clear hkDef
        have hkPos : 1 ≤ k := by omega
        have hdPos : 0 < 10 ^ k := Nat.pow_pos (by decide)
        by_cases hGt19 : (0x100000000 : UInt64) - expo.toUInt64 - 6 > 19
        · have hkGe20 : 20 ≤ k := by
            have h19 : (19 : UInt64).toNat = 19 := rfl
            have := UInt64.lt_iff_toNat_lt.mp hGt19
            omega
          have hPowGt : 2 ^ 64 < 10 ^ k := ten_pow_ge_2p64 hkGe20
          have hvLt : v.toNat < 10 ^ k := Nat.lt_trans v.toNat_lt hPowGt
          rw [ite_eq_left hGt19]
          cases ceil with
          | false =>
            have hDiv0 : v.toNat / 10 ^ k = 0 := Nat.div_eq_of_lt hvLt
            simp only [Bool.false_eq_true, ↓reduceIte, hDiv0, Pure.pure, SolanaM.pure, Query.result]
            rfl
          | true =>
            have hDiv1 : (v.toNat + 10 ^ k - 1) / 10 ^ k = 1 := by
              rw [ceil_div_eq_of_rem v.toNat (10 ^ k) hdPos, Nat.mod_eq_of_lt hvLt,
                Nat.div_eq_of_lt hvLt]
              have hvNe0 : v.toNat ≠ 0 := by omega
              rw [ite_eq_right hvNe0]
            simp only [↓reduceIte, hDiv1, Pure.pure, SolanaM.pure, Query.result]
            rfl
        · have hkLe19 : k ≤ 19 := by
            have h19 : (19 : UInt64).toNat = 19 := rfl
            have := mt UInt64.lt_iff_toNat_lt.mpr hGt19
            omega
          have hdNat : (pow10U64 ((0x100000000 : UInt64) - expo.toUInt64 - 6)).toNat = 10 ^ k := by
            rw [pow10U64_toNat (by omega), hNegShiftNat]
          rw [ite_eq_right hGt19]
          generalize hdDef : pow10U64 ((0x100000000 : UInt64) - expo.toUInt64 - 6) = d at hdNat ⊢
          clear hdDef
          have hdGe10 : 10 ≤ d.toNat := by
            rw [hdNat]
            have : 10 ^ 1 ≤ 10 ^ k := Nat.pow_le_pow_right (by decide : 0 < 10) hkPos
            simpa using this
          have hqLt : v.toNat / 10 ^ k + 1 < 2 ^ 64 := by
            have hvLt := v.toNat_lt
            have : v.toNat / 10 ^ k ≤ v.toNat / 10 := Nat.div_le_div_left (by omega) (by decide)
            omega
          have hqLt0 : v.toNat / 10 ^ k < 2 ^ 64 := by omega
          cases ceil with
          | false =>
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure]
            rw [ite_eq_left hqLt0]
            exact congrArg (fun w => SvmStep.ok w s) (UInt64.toNat_inj.mp (by
              rw [UInt64.toNat_div, hdNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hqLt0]))
          | true =>
            simp only [Bool.true_and, ↓reduceIte, ceil_div_eq_of_rem v.toNat (10 ^ k) hdPos]
            have hModEq : (v % d).toNat = v.toNat % 10 ^ k := by
              rw [UInt64.toNat_mod, hdNat]
            by_cases hr0 : v.toNat % 10 ^ k = 0
            · have hModZero : v % d = 0 := by
                apply UInt64.toNat_inj.mp
                rw [hModEq, hr0]
                rfl
              have hBne : (v % d != 0) = false := by simp [hModZero]
              rw [ite_eq_right (fun h => Bool.noConfusion (hBne.symm.trans h)), ite_eq_left hr0,
                ite_eq_left hqLt0]
              exact congrArg (fun w => SvmStep.ok w s) (UInt64.toNat_inj.mp (by
                rw [UInt64.toNat_div, hdNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hqLt0]))
            · have hModNz : v % d ≠ 0 := fun hz => hr0 (by
                rw [← hModEq, hz]
                rfl)
              have hBne : (v % d != 0) = true := bne_iff_ne.mpr hModNz
              rw [ite_eq_left hBne, ite_eq_right hr0, ite_eq_left hqLt]
              exact congrArg (fun w => SvmStep.ok w s) (UInt64.toNat_inj.mp (by
                have h1 : (1 : UInt64).toNat = 1 := rfl
                have hNW : (v / d).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
                  rw [UInt64.toNat_div, hdNat, h1]
                  exact hqLt
                rw [u64_add_toNat_noWrap hNW, UInt64.toNat_div, hdNat, h1, UInt64.toNat_ofNat',
                  Nat.mod_eq_of_lt hqLt]))

/-- Declarative `Query.Scalar` scaling `v * 10^(expo + 6)` to `E6` fixed-point (floor or ceil). -/
@[inline] def scaleE6 (v : UInt64) (expo : UInt32) (ceil : Bool := false) : Scalar UInt64 :=
  ⟨scaleE6Exec v expo ceil, scaleE6Pure v.toNat expo ceil, scaleE6Exec_eval v expo ceil⟩

private theorem scaleE6Pure_ok_iff (n : Nat) (expo : UInt32) (ceil : Bool) (r : UInt64) :
    scaleE6Pure n expo ceil = .ok r ↔
      scaleE6SpecNat n expo ceil < 2 ^ 64 ∧ r.toNat = scaleE6SpecNat n expo ceil := by
  rw [scaleE6Pure_eq_spec]
  split
  · rename_i h
    rw [Except.ok.injEq]
    constructor
    · intro hr
      subst hr
      exact ⟨h, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]⟩
    · rintro ⟨_, hr⟩
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h, hr]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hlt, _⟩
    exact h hlt

theorem scaleE6_eval_ok_iff (v : UInt64) (expo : UInt32) (ceil : Bool) (r : UInt64) :
    (scaleE6 v expo ceil).eval = .ok r ↔
      scaleE6SpecNat v.toNat expo ceil < 2 ^ 64 ∧ r.toNat = scaleE6SpecNat v.toNat expo ceil :=
  scaleE6Pure_ok_iff v.toNat expo ceil r

/-- Two-stage 128-bit division by `10^19 * d2` (`10 ≤ d2 ≤ 10^19`), zero loops, zero heap. -/
@[inline] private def divU128By10p19And (hi lo d2 : UInt64) (ceil : Bool) : UInt64 :=
  let d1 : UInt64 := 10000000000000000000
  let q1Hi : UInt64 := hi / d1
  let rHi : UInt64 := hi % d1
  let q1Lo : UInt64 := divU128Quot rHi lo d1
  let rem1Nz : Bool := q1Lo * d1 != lo
  let q2 : UInt64 := divU128Quot q1Hi q1Lo d2
  let rem2Nz : Bool := q2 * d2 != q1Lo
  if ceil && (rem1Nz || rem2Nz) then q2 + 1 else q2

private theorem divU128By10p19And_toNat (hi lo d2 : UInt64) (ceil : Bool)
    (hd2Ge : 10 ≤ d2.toNat) :
    let n := hi.toNat * 2 ^ 64 + lo.toNat
    let D := 10 ^ 19 * d2.toNat
    (divU128By10p19And hi lo d2 ceil).toNat = if ceil then (n + D - 1) / D else n / D := by
  dsimp only [divU128By10p19And]
  let d1 : UInt64 := 10000000000000000000
  have hd1Nat : d1.toNat = 10 ^ 19 := by decide
  have hd1Pos : 0 < d1.toNat := by omega
  have hd2Pos : 0 < d2.toNat := by omega
  let n := hi.toNat * 2 ^ 64 + lo.toNat
  have hNLt : n < 2 ^ 128 := by
    have h1 := hi.toNat_lt
    have h2 := lo.toNat_lt
    have h128 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
    have h3 : (hi.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega
  have hq1HiNat : (hi / d1).toNat = hi.toNat / d1.toNat := UInt64.toNat_div hi d1
  have hrHiNat : (hi % d1).toNat = hi.toNat % d1.toNat := UInt64.toNat_mod hi d1
  have hrHiLt : (hi % d1).toNat < d1.toNat := by
    rw [hrHiNat]
    exact Nat.mod_lt _ hd1Pos
  have hq1HiLe1 : (hi / d1).toNat ≤ 1 := by
    have := hi.toNat_lt
    rw [hq1HiNat, hd1Nat]
    omega
  have hq1LoNat : (divU128Quot (hi % d1) lo d1).toNat =
      ((hi % d1).toNat * 2 ^ 64 + lo.toNat) / d1.toNat :=
    divU128Quot_toNat (hi % d1) lo d1 hrHiLt
  generalize hq1LoDef : divU128Quot (hi % d1) lo d1 = q1Lo at hq1LoNat ⊢
  clear hq1LoDef
  have hNRewrite : n = ((hi / d1).toNat * 2 ^ 64) * d1.toNat + ((hi % d1).toNat * 2 ^ 64 + lo.toNat) := by
    have hHiSplit : hi.toNat = (hi / d1).toNat * d1.toNat + (hi % d1).toNat := by
      rw [hq1HiNat, hrHiNat]
      exact (Nat.div_add_mod' hi.toNat d1.toNat).symm
    calc n = ((hi / d1).toNat * d1.toNat + (hi % d1).toNat) * 2 ^ 64 + lo.toNat := by
            change hi.toNat * 2 ^ 64 + lo.toNat = _
            rw [← hHiSplit]
      _ = ((hi / d1).toNat * 2 ^ 64) * d1.toNat + ((hi % d1).toNat * 2 ^ 64 + lo.toNat) := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm d1.toNat (2 ^ 64), ← Nat.mul_assoc,
              Nat.add_assoc]
  have hQ1Exact : (hi / d1).toNat * 2 ^ 64 + q1Lo.toNat = n / d1.toNat := by
    rw [hNRewrite, Nat.mul_comm ((hi / d1).toNat * 2 ^ 64) d1.toNat, Nat.mul_add_div hd1Pos, hq1LoNat]
  have hR1Eq : n % d1.toNat = ((hi % d1).toNat * 2 ^ 64 + lo.toNat) % d1.toNat := by
    rw [hNRewrite, Nat.mul_add_mod_self_right]
  have hRem1Iff : (q1Lo * d1 != lo) = true ↔ n % d1.toNat ≠ 0 := by
    rw [bne_iff_ne, hR1Eq]
    exact not_congr (u128_rem_zero_iff_mul_eq (hi % d1) lo d1 q1Lo hd1Pos hq1LoNat)
  have hq2Nat : (divU128Quot (hi / d1) q1Lo d2).toNat =
      ((hi / d1).toNat * 2 ^ 64 + q1Lo.toNat) / d2.toNat :=
    divU128Quot_toNat (hi / d1) q1Lo d2 (by omega)
  generalize hq2Def : divU128Quot (hi / d1) q1Lo d2 = q2 at hq2Nat ⊢
  clear hq2Def
  have hD : 10 ^ 19 * d2.toNat = d1.toNat * d2.toNat := by rw [hd1Nat]
  have hDPos : 0 < 10 ^ 19 * d2.toNat := Nat.mul_pos (by decide) hd2Pos
  have hq2Floor : q2.toNat = n / (10 ^ 19 * d2.toNat) := by
    rw [hq2Nat, hQ1Exact, Nat.div_div_eq_div_mul, ← hD]
  have hRem2Iff : (q2 * d2 != q1Lo) = true ↔ (n / d1.toNat) % d2.toNat ≠ 0 := by
    rw [bne_iff_ne, ← hQ1Exact]
    exact not_congr (u128_rem_zero_iff_mul_eq (hi / d1) q1Lo d2 q2 hd2Pos hq2Nat)
  have hRemTotal :
      n % (10 ^ 19 * d2.toNat) ≠ 0 ↔ n % d1.toNat ≠ 0 ∨ (n / d1.toNat) % d2.toNat ≠ 0 := by
    rw [hD, Nat.mod_mul]
    constructor
    · intro hne
      exact Classical.byContradiction fun hboth => by
        have hA : n % d1.toNat = 0 := Classical.byContradiction fun hc => hboth (Or.inl hc)
        have hB : (n / d1.toNat) % d2.toNat = 0 :=
          Classical.byContradiction fun hc => hboth (Or.inr hc)
        rw [hA, hB] at hne
        exact hne (by simp)
    · intro hor hz
      have ⟨hA0, hMul0⟩ := Nat.add_eq_zero_iff.mp hz
      rcases hor with hA | hB
      · exact hA hA0
      · rcases Nat.mul_eq_zero.mp hMul0 with hD0 | hB0
        · exact (Nat.ne_of_gt hd1Pos) hD0
        · exact hB hB0
  have hq2SuccLt : n / (10 ^ 19 * d2.toNat) + 1 < 2 ^ 64 := by
    have h20 : 10 ^ 20 ≤ 10 ^ 19 * d2.toNat := by
      have : 10 ^ 19 * 10 = 10 ^ 20 := by decide
      have hmul := Nat.mul_le_mul_left (10 ^ 19) hd2Ge
      omega
    have hDivLe : n / (10 ^ 19 * d2.toNat) ≤ n / 10 ^ 20 := Nat.div_le_div_left h20 (by decide)
    have hBound : 2 ^ 128 / 10 ^ 20 + 2 < 2 ^ 64 := by decide
    have hDivLt : n / 10 ^ 20 ≤ 2 ^ 128 / 10 ^ 20 := Nat.div_le_div_right (by omega)
    omega
  cases ceil with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hq2Floor
  | true =>
    simp only [Bool.true_and, ↓reduceIte]
    rw [ceil_div_eq_of_rem (hi.toNat * 2 ^ 64 + lo.toNat) (10 ^ 19 * d2.toNat) hDPos]
    have hFlagIff : ((q1Lo * d1 != lo) || (q2 * d2 != q1Lo)) = true ↔
        n % (10 ^ 19 * d2.toNat) ≠ 0 := by
      rw [Bool.or_eq_true, hRem1Iff, hRem2Iff, ← hRemTotal]
    by_cases hr0 : (hi.toNat * 2 ^ 64 + lo.toNat) % (10 ^ 19 * d2.toNat) = 0
    · have hFlagF : ((q1Lo * d1 != lo) || (q2 * d2 != q1Lo)) = false := by
        cases hf : ((q1Lo * d1 != lo) || (q2 * d2 != q1Lo)) with
        | false => rfl
        | true => exact absurd hr0 (hFlagIff.mp hf)
      rw [ite_eq_right (fun h => Bool.noConfusion (hFlagF.symm.trans h)), ite_eq_left hr0]
      exact hq2Floor
    · have hFlagT : ((q1Lo * d1 != lo) || (q2 * d2 != q1Lo)) = true := hFlagIff.mpr hr0
      rw [ite_eq_left hFlagT, ite_eq_right hr0]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hNW : q2.toNat + (1 : UInt64).toNat < 2 ^ 64 := by
        rw [hq2Floor, h1]
        exact hq2SuccLt
      rw [u64_add_toNat_noWrap hNW, hq2Floor, h1]

/-- Zero-heap executable 128-bit `(hi, lo) → E6` scaling for any two's-complement `expo : UInt32`. -/
@[inline] def scaleU128ToE6Exec (hi lo : UInt64) (expo : UInt32) (ceil : Bool := false) :
    SolanaM UInt64 := do
  if hi == 0 then
    scaleE6Exec lo expo ceil
  else if expo < 0x80000000 then
    SolanaM.fail Err.arithmeticOverflow
  else
    let absE : UInt64 := (0x100000000 : UInt64) - expo.toUInt64
    if absE <= 6 then
      SolanaM.fail Err.arithmeticOverflow
    else
      let negShift : UInt64 := absE - 6
      if negShift <= 19 then
        divU128Exec hi lo (pow10U64 negShift) ceil
      else if negShift <= 38 then
        pure (divU128By10p19And hi lo (pow10U64 (negShift - 19)) ceil)
      else
        pure (if ceil then 1 else 0)

theorem scaleU128ToE6Exec_eval (hi lo : UInt64) (expo : UInt32) (ceil : Bool) (s : SvmState) :
    scaleU128ToE6Exec hi lo expo ceil s =
      Query.result s (scaleE6Pure (hi.toNat * 2 ^ 64 + lo.toNat) expo ceil) := by
  unfold scaleU128ToE6Exec
  by_cases hhi0 : hi = 0
  · subst hhi0
    have h0 : (0 : UInt64).toNat * 2 ^ 64 + lo.toNat = lo.toNat := by simp
    simp only [beq_self_eq_true, ↓reduceIte, h0]
    exact scaleE6Exec_eval lo expo ceil s
  · have hhiPos : 0 < hi.toNat := (u64_ne_zero_iff_pos hi).mp hhi0
    have hhiBeq : (hi == 0) = false := beq_false_of_ne hhi0
    have hNGe : 2 ^ 64 ≤ hi.toNat * 2 ^ 64 + lo.toNat := by
      have h1 : 2 ^ 64 ≤ hi.toNat * 2 ^ 64 := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ 64) hhiPos
      exact Nat.le_trans h1 (Nat.le_add_right _ _)
    have hNLt : hi.toNat * 2 ^ 64 + lo.toNat < 2 ^ 128 := by
      have h1 := hi.toNat_lt
      have h2 := lo.toNat_lt
      have h128 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
      have h3 : (hi.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul] at h3
      omega
    have hSign : (0x80000000 : UInt32).toNat = 2 ^ 31 := by decide
    have hExpLt32 : expo.toNat < 2 ^ 32 := expo.toNat_lt
    have hExp64 : expo.toUInt64.toNat = expo.toNat := UInt32.toNat_toUInt64 expo
    simp only [hhiBeq, Bool.false_eq_true, ↓reduceIte]
    rw [scaleE6Pure_eq_spec]
    unfold scaleE6SpecNat i32Val
    by_cases hPos : expo < 0x80000000
    · have hPosNat : expo.toNat < 2 ^ 31 := by
        simpa [UInt32.lt_iff_toNat_lt, hSign] using hPos
      have hNonNeg : (0 : Int) ≤ (expo.toNat : Int) + 6 := by omega
      have hPowPos : 0 < 10 ^ ((expo.toNat : Int) + 6).toNat := Nat.pow_pos (by decide)
      have hOv : ¬ ((hi.toNat * 2 ^ 64 + lo.toNat) * 10 ^ ((expo.toNat : Int) + 6).toNat < 2 ^ 64) := by
        have := Nat.le_mul_of_pos_right (hi.toNat * 2 ^ 64 + lo.toNat) hPowPos
        omega
      simp only [hPos, hPosNat, hNonNeg, hOv, ↓reduceIte, SolanaM.fail, Query.result]
    · have hNegNat : ¬ (expo.toNat < 2 ^ 31) := by
        simpa [UInt32.lt_iff_toNat_lt, hSign] using hPos
      have h2p32 : (0x100000000 : UInt64).toNat = 2 ^ 32 := by decide
      have hAbsNat : ((0x100000000 : UInt64) - expo.toUInt64).toNat = 2 ^ 32 - expo.toNat := by
        rw [u64_sub_toNat_noWrap (by omega), h2p32, hExp64]
      simp only [hPos, hNegNat, ↓reduceIte]
      by_cases hAbsLe6 : (0x100000000 : UInt64) - expo.toUInt64 ≤ 6
      · have hAbsLe6Nat : 2 ^ 32 - expo.toNat ≤ 6 := by
          have h6 : (6 : UInt64).toNat = 6 := rfl
          have := UInt64.le_iff_toNat_le.mp hAbsLe6
          omega
        have hNonNeg : (0 : Int) ≤ (expo.toNat : Int) - 2 ^ 32 + 6 := by omega
        have hPowPos : 0 < 10 ^ ((expo.toNat : Int) - 2 ^ 32 + 6).toNat := Nat.pow_pos (by decide)
        have hOv : ¬ ((hi.toNat * 2 ^ 64 + lo.toNat) *
            10 ^ ((expo.toNat : Int) - 2 ^ 32 + 6).toNat < 2 ^ 64) := by
          have := Nat.le_mul_of_pos_right (hi.toNat * 2 ^ 64 + lo.toNat) hPowPos
          omega
        simp only [hAbsLe6, hNonNeg, hOv, ↓reduceIte, SolanaM.fail, Query.result]
      · have hAbsGt6 : 6 < 2 ^ 32 - expo.toNat := by
          have h6 : (6 : UInt64).toNat = 6 := rfl
          have := mt UInt64.le_iff_toNat_le.mpr hAbsLe6
          omega
        have hIsNeg : ¬ ((0 : Int) ≤ (expo.toNat : Int) - 2 ^ 32 + 6) := by omega
        have hNegShiftNat : ((0x100000000 : UInt64) - expo.toUInt64 - 6).toNat =
            (-((expo.toNat : Int) - 2 ^ 32 + 6)).toNat := by
          have h6 : (6 : UInt64).toNat = 6 := rfl
          rw [u64_sub_toNat_noWrap (by omega), hAbsNat, h6]
          omega
        simp only [hAbsLe6, hIsNeg, ↓reduceIte]
        have hkEq : (-((expo.toNat : Int) - 2 ^ 32 + 6)).toNat = 2 ^ 32 - expo.toNat - 6 := by omega
        generalize hkDef : (-((expo.toNat : Int) - 2 ^ 32 + 6)).toNat = k at hNegShiftNat hkEq ⊢
        clear hkDef
        have hdPos : 0 < 10 ^ k := Nat.pow_pos (by decide)
        by_cases hLe19 : (0x100000000 : UInt64) - expo.toUInt64 - 6 ≤ 19
        · have hkLe19 : k ≤ 19 := by
            have h19 : (19 : UInt64).toNat = 19 := rfl
            have := UInt64.le_iff_toNat_le.mp hLe19
            omega
          rw [ite_eq_left hLe19, divU128Exec_eval]
          have hdNat : (pow10U64 ((0x100000000 : UInt64) - expo.toUInt64 - 6)).toNat = 10 ^ k := by
            rw [pow10U64_toNat (by omega), hNegShiftNat]
          have hdNe0 : pow10U64 ((0x100000000 : UInt64) - expo.toUInt64 - 6) ≠ 0 :=
            (u64_ne_zero_iff_pos _).mpr (by
              rw [hdNat]
              exact hdPos)
          unfold divU128Pure divU128SpecNat
          simp only [hdNe0, hdNat, ne_eq, not_false_eq_true, true_and]
        · have hkGe20 : 20 ≤ k := by
            have h19 : (19 : UInt64).toNat = 19 := rfl
            have := mt UInt64.le_iff_toNat_le.mpr hLe19
            omega
          rw [ite_eq_right hLe19]
          by_cases hLe38 : (0x100000000 : UInt64) - expo.toUInt64 - 6 ≤ 38
          · have hkLe38 : k ≤ 38 := by
              have h38 : (38 : UInt64).toNat = 38 := rfl
              have := UInt64.le_iff_toNat_le.mp hLe38
              omega
            have hSub19 : ((0x100000000 : UInt64) - expo.toUInt64 - 6 - 19).toNat = k - 19 := by
              have h19 : (19 : UInt64).toNat = 19 := rfl
              rw [u64_sub_toNat_noWrap (by omega), hNegShiftNat, h19]
            have hd2Nat : (pow10U64 ((0x100000000 : UInt64) - expo.toUInt64 - 6 - 19)).toNat =
                10 ^ (k - 19) := by
              rw [pow10U64_toNat (by omega), hSub19]
            have hd2Ge10 : 10 ≤ (pow10U64 ((0x100000000 : UInt64) - expo.toUInt64 - 6 - 19)).toNat := by
              rw [hd2Nat]
              have : 10 ^ 1 ≤ 10 ^ (k - 19) := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)
              simpa using this
            have hSpecEq := divU128By10p19And_toNat hi lo
              (pow10U64 ((0x100000000 : UInt64) - expo.toUInt64 - 6 - 19)) ceil hd2Ge10
            dsimp only at hSpecEq
            have hPowComb : 10 ^ 19 * (pow10U64 ((0x100000000 : UInt64) - expo.toUInt64 - 6 - 19)).toNat =
                10 ^ k := by
              rw [hd2Nat, ← Nat.pow_add, show 19 + (k - 19) = k by omega]
            rw [hPowComb] at hSpecEq
            have hLt64 : (if ceil = true then (hi.toNat * 2 ^ 64 + lo.toNat + 10 ^ k - 1) / 10 ^ k
                else (hi.toNat * 2 ^ 64 + lo.toNat) / 10 ^ k) < 2 ^ 64 := by
              rw [← hSpecEq]
              exact (divU128By10p19And hi lo _ ceil).toNat_lt
            rw [ite_eq_left hLe38, ite_eq_left hLt64]
            exact congrArg (fun w => SvmStep.ok w s) (UInt64.toNat_inj.mp (by
              rw [hSpecEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64]))
          · have hkGe39 : 39 ≤ k := by
              have h38 : (38 : UInt64).toNat = 38 := rfl
              have := mt UInt64.le_iff_toNat_le.mpr hLe38
              omega
            have hPowGt : 2 ^ 128 < 10 ^ k := ten_pow39_gt_2p128 hkGe39
            have hNLtPow : hi.toNat * 2 ^ 64 + lo.toNat < 10 ^ k := Nat.lt_trans hNLt hPowGt
            rw [ite_eq_right hLe38]
            cases ceil with
            | false =>
              have hDiv0 : (hi.toNat * 2 ^ 64 + lo.toNat) / 10 ^ k = 0 := Nat.div_eq_of_lt hNLtPow
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hDiv0]
              rfl
            | true =>
              have hDiv1 : (hi.toNat * 2 ^ 64 + lo.toNat + 10 ^ k - 1) / 10 ^ k = 1 := by
                rw [ceil_div_eq_of_rem _ _ hdPos, Nat.mod_eq_of_lt hNLtPow, Nat.div_eq_of_lt hNLtPow]
                have hne : hi.toNat * 2 ^ 64 + lo.toNat ≠ 0 := by omega
                rw [ite_eq_right hne]
              simp only [↓reduceIte]
              rw [hDiv1]
              rfl

/-- Declarative `Query.Scalar` scaling `(hi * 2^64 + lo) * 10^(expo + 6)` to `E6` fixed-point. -/
@[inline] def scaleU128ToE6 (hi lo : UInt64) (expo : UInt32) (ceil : Bool := false) : Scalar UInt64 :=
  ⟨scaleU128ToE6Exec hi lo expo ceil,
    scaleE6Pure (hi.toNat * 2 ^ 64 + lo.toNat) expo ceil,
    scaleU128ToE6Exec_eval hi lo expo ceil⟩

theorem scaleU128ToE6_eval_ok_iff (hi lo : UInt64) (expo : UInt32) (ceil : Bool) (r : UInt64) :
    (scaleU128ToE6 hi lo expo ceil).eval = .ok r ↔
      scaleE6SpecNat (hi.toNat * 2 ^ 64 + lo.toNat) expo ceil < 2 ^ 64 ∧
      r.toNat = scaleE6SpecNat (hi.toNat * 2 ^ 64 + lo.toNat) expo ceil :=
  scaleE6Pure_ok_iff (hi.toNat * 2 ^ 64 + lo.toNat) expo ceil r

end LeanSVM.Verify.DslArithU128

namespace LeanSVM.Verify.Query.Scalar

/-- Alias `Scalar.mulHi` (`lean-svm#146`). -/
@[inline] abbrev mulHi (a b : UInt64) : Scalar UInt64 :=
  LeanSVM.Verify.DslArithU128.mulHi a b

/-- Alias `Scalar.divU128` (`lean-svm#146`). -/
@[inline] abbrev divU128 (hi lo d : UInt64) (ceil : Bool := false) : Scalar UInt64 :=
  LeanSVM.Verify.DslArithU128.divU128 hi lo d ceil

/-- Alias `Scalar.scaleE6` (`lean-svm#146`). -/
@[inline] abbrev scaleE6 (v : UInt64) (expo : UInt32) (ceil : Bool := false) : Scalar UInt64 :=
  LeanSVM.Verify.DslArithU128.scaleE6 v expo ceil

/-- Alias `Scalar.scaleU128ToE6` (`lean-svm#146`). -/
@[inline] abbrev scaleU128ToE6 (hi lo : UInt64) (expo : UInt32) (ceil : Bool := false) :
    Scalar UInt64 :=
  LeanSVM.Verify.DslArithU128.scaleU128ToE6 hi lo expo ceil

end LeanSVM.Verify.Query.Scalar
