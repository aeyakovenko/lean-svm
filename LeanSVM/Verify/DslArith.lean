import LeanSVM.Verify.Query
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.TypedMath

/-!
Declarative `Query.Scalar` checked-arithmetic & comparison combinators (Feature #5):
- Compiles directly to zero-allocation `SolanaM` checked ops reusing `TypedMath` (`checkedAdd64Err`,
  `satSub64`, `BPS_SCALE`), `LeanSVM.Input` (`checkedSub64`, `checkedMul64`), `Query.Scalar.mulDiv`,
  and `Math.mulDiv64Ceil`.
- Exposes exact `eval_ok_iff`, `eval_err_iff`, and `*_exact` equations in `Nat` and `UInt64`
  (no-wrap bounds, exact values, and floor/ceil rational sandwiches) so downstream VCs hit
  `omega` directly without unwrapping `Scalar.eval`.
-/
namespace LeanSVM.Verify.DslArith

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.MathSpecs

/-- Standard basis-points denominator (`10_000` bps = 100%), aliasing `TypedMath.BPS_SCALE`. -/
abbrev BPS_DENOM : UInt64 := BPS_SCALE

private theorem u64_ne_zero_iff_pos (x : UInt64) : x ≠ 0 ↔ 0 < x.toNat := by
  constructor
  · intro hne
    have hz : x.toNat ≠ 0 := fun h => hne (UInt64.toNat_inj.mp h)
    omega
  · intro hpos hz
    subst hz
    simp at hpos

private theorem ite_except_ok_iff {p : Prop} [Decidable p] {α : Type} {a r : α} {err : UInt64} :
    (if p then Except.ok a else Except.error err) = .ok r ↔ p ∧ r = a := by
  by_cases hp : p
  · simp [hp, eq_comm]
  · simp [hp]

private theorem ite_except_err_iff {p : Prop} [Decidable p] {α : Type} {a : α} {err e : UInt64} :
    (if p then Except.ok a else Except.error err) = .error e ↔ ¬ p ∧ e = err := by
  by_cases hp : p
  · simp [hp]
  · simp [hp, eq_comm]

private theorem mulDiv64Ceil_pure (a b d : UInt64) :
    ∃ r : Except UInt64 UInt64,
      (∀ e, r = .error e → e = Err.arithmeticOverflow) ∧
      ∀ s, Math.mulDiv64Ceil a b d s = result s r := by
  have hOkErr (q : UInt64) : ∀ e, Except.ok (ε := UInt64) q = .error e → e = Err.arithmeticOverflow := by
    intro _ h
    cases h
  have hErrEq : ∀ e, Except.error (α := UInt64) Err.arithmeticOverflow = .error e → e = Err.arithmeticOverflow :=
    fun _ h => (Except.error.inj h).symm
  have hAdd (q : UInt64) :
      ∃ r : Except UInt64 UInt64,
        (∀ e, r = .error e → e = Err.arithmeticOverflow) ∧
        ∀ s, checkedAdd64 q 1 s = result s r := by
    by_cases h : decide (q + 1 ≥ q) = true
    · exact ⟨.ok (q + 1), hOkErr _, fun _ => by
        simp [checkedAdd64, SolanaM.require, h, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, result]⟩
    · exact ⟨.error Err.arithmeticOverflow, hErrEq, fun _ => by
        simp [checkedAdd64, SolanaM.require, h, Bind.bind, SolanaM.bind, SolanaM.fail, result]⟩
  by_cases hd : (d != 0) = true
  · by_cases hz : (a == 0 || b == 0) = true
    · exact ⟨.ok 0, hOkErr 0, fun _ => by
        simp [Math.mulDiv64Ceil, SolanaM.require, hd, hz, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, result]⟩
    · by_cases hmd : d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64
      · let q : UInt64 := UInt64.ofNat (a.toNat * b.toNat / d.toNat)
        have hstep (s : SvmState) :
            Math.mulDiv64Ceil a b d s =
              (if (a ||| b) ≤ 0xFFFFFFFF then
                  if (a * b) % d == 0 then Pure.pure q else checkedAdd64 q 1
                else
                  if q * d == a * b then Pure.pure q else checkedAdd64 q 1) s := by
          simp [Math.mulDiv64Ceil, SolanaM.require, hd, hz, Bind.bind, SolanaM.bind,
            Pure.pure, SolanaM.pure, Math.mulDiv64_eval, hmd, q]
        by_cases hsm : (a ||| b) ≤ 0xFFFFFFFF
        · by_cases hr : ((a * b) % d == 0) = true
          · exact ⟨.ok q, hOkErr q, fun s => by simp [hstep s, hsm, hr, Pure.pure, SolanaM.pure, result]⟩
          · obtain ⟨r, herr, hrun⟩ := hAdd q
            exact ⟨r, herr, fun s => by simp [hstep s, hsm, hr, hrun s]⟩
        · by_cases hr : (q * d == a * b) = true
          · exact ⟨.ok q, hOkErr q, fun s => by simp [hstep s, hsm, hr, Pure.pure, SolanaM.pure, result]⟩
          · obtain ⟨r, herr, hrun⟩ := hAdd q
            exact ⟨r, herr, fun s => by simp [hstep s, hsm, hr, hrun s]⟩
      · exact ⟨.error Err.arithmeticOverflow, hErrEq, fun s => by
          simp [Math.mulDiv64Ceil, SolanaM.require, hd, hz, Bind.bind, SolanaM.bind,
            SolanaM.pure, Math.mulDiv64_eval, hmd, result]⟩
  · exact ⟨.error Err.arithmeticOverflow, hErrEq, fun _ => by
      simp [Math.mulDiv64Ceil, SolanaM.require, hd, Bind.bind, SolanaM.bind, SolanaM.fail, result]⟩

/-- Exact state-preserving evaluation of `Math.mulDiv64Ceil` for every `SvmState` (zero stack
    allocation, covering both success and error paths). -/
theorem mulDiv64Ceil_eval (a b d : UInt64) (s : SvmState) :
    Math.mulDiv64Ceil a b d s =
      if d ≠ 0 ∧ (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64 then
        .ok (UInt64.ofNat ((a.toNat * b.toNat + d.toNat - 1) / d.toNat)) s
      else
        .err Err.arithmeticOverflow s := by
  let s8 : SvmState := { s with stackSp := 8 }
  have hsp : 8 ≤ s8.stackSp.toNat := Nat.le_refl 8
  obtain ⟨r, herr, hrun⟩ := mulDiv64Ceil_pure a b d
  rw [hrun s]
  split
  · rename_i hcond
    obtain ⟨q, s', hok, hqNat, _, _⟩ := Math.mulDiv64Ceil_succeeds a b d s8 hcond.1 hcond.2 hsp
    rw [hrun s8] at hok
    cases r with
    | error e => cases hok
    | ok q' =>
      cases hok
      dsimp only [result]
      congr 1
      apply UInt64.toNat_inj.mp
      rw [hqNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hcond.2]
  · rename_i hcond
    cases hr : r with
    | ok q =>
      have hm : Math.mulDiv64Ceil a b d s8 = .ok q s8 := by
        rw [hrun s8, hr]
        rfl
      have ⟨hdPos, hqNat, _, _⟩ := Math.mulDiv64Ceil_ok_spec a b d q s8 s8 hsp hm
      exact False.elim (hcond ⟨(u64_ne_zero_iff_pos d).mpr hdPos, hqNat ▸ q.toNat_lt⟩)
    | error e =>
      have he : e = Err.arithmeticOverflow := herr e hr
      subst he
      rfl

/-! ### 1. Checked Arithmetic `Query.Scalar` Combinators -/

/-- Checked `UInt64` addition backed directly by `TypedMath.checkedAdd64Err`. -/
@[inline] def checkedAdd (a b : UInt64) (err : UInt64 := Err.arithmeticOverflow) : Scalar UInt64 :=
  ⟨checkedAdd64Err a b err,
    if a.toNat + b.toNat < 2 ^ 64 then .ok (a + b) else .error err, fun _ => by
      dsimp only [checkedAdd64Err, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
        SolanaM.require, SolanaM.fail]
      simp only [ge_iff_le, decide_eq_true_eq, u64_add_ge_self_iff]
      by_cases h : a.toNat + b.toNat < 2 ^ 64
      · simp [h, SolanaM.pure, result]
      · simp [h, SolanaM.fail, result]⟩

/-- Checked `UInt64` subtraction with customizable error code (backed directly by `checkedSub64`). -/
@[inline] def checkedSub (a b : UInt64) (err : UInt64 := Err.arithmeticOverflow) : Scalar UInt64 :=
  ⟨checkedSub64 a b err,
    if b.toNat ≤ a.toNat then .ok (a - b) else .error err, fun _ => by
      dsimp only [checkedSub64, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require, SolanaM.fail]
      simp only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le]
      by_cases h : b.toNat ≤ a.toNat
      · simp [h, SolanaM.pure, result]
      · simp [h, SolanaM.fail, result]⟩

/-- Checked `UInt64` multiplication with customizable error code (defeq to `checkedMul64` for default `err`). -/
@[inline] def checkedMul (a b : UInt64) (err : UInt64 := Err.arithmeticOverflow) : Scalar UInt64 :=
  ⟨if a == 0 then
      pure 0
    else do
      let prod := a * b
      SolanaM.require (prod / a == b) err
      pure prod,
    if a.toNat * b.toNat < 2 ^ 64 then .ok (a * b) else .error err, fun _ => by
      by_cases ha : a = 0
      · subst ha
        simp [Pure.pure, SolanaM.pure, result]
      · have hba : (a == 0) = false := beq_false_of_ne ha
        have hpos : 0 < a.toNat := (u64_ne_zero_iff_pos a).mp ha
        have hiff : ((a * b) / a == b) = true ↔ a.toNat * b.toNat < 2 ^ 64 := by
          rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_mul]
          constructor
          · intro hdiv
            rcases Nat.lt_or_ge (a.toNat * b.toNat) (2 ^ 64) with hlt | hge
            · exact hlt
            · exfalso
              have hlt : (a.toNat * b.toNat) % 2 ^ 64 < a.toNat * b.toNat := by
                have hmod : (a.toNat * b.toNat) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
                omega
              have hqlt : (a.toNat * b.toNat) % 2 ^ 64 / a.toNat < b.toNat :=
                (Nat.div_lt_iff_lt_mul hpos).mpr (Nat.mul_comm b.toNat a.toNat ▸ hlt)
              omega
          · intro hlt
            rw [Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left b.toNat hpos]
        simp only [hba, Bool.false_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure,
          SolanaM.pure, SolanaM.require]
        by_cases hlt : a.toNat * b.toNat < 2 ^ 64
        · have hm : ((a * b) / a == b) = true := hiff.mpr hlt
          simp [hm, hlt, SolanaM.pure, result]
        · have hm : ¬ ((a * b) / a == b) = true := mt hiff.mp hlt
          simp [hm, hlt, SolanaM.fail, result]⟩

/-- Checked `UInt64` floor division rejecting `b = 0` with `err`
    (defeq to `HandlerStepAuto.checkedDiv64` without pulling heavy `HandlerStepAuto` imports). -/
@[inline] def checkedDiv (a b : UInt64) (err : UInt64 := Err.arithmeticOverflow) : Scalar UInt64 :=
  ⟨do
      SolanaM.require (b != 0) err
      pure (a / b),
    if 0 < b.toNat then .ok (a / b) else .error err, fun _ => by
      dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require, SolanaM.fail]
      simp only [bne_iff_ne, u64_ne_zero_iff_pos]
      by_cases h : 0 < b.toNat
      · simp [h, SolanaM.pure, result]
      · simp [h, SolanaM.fail, result]⟩

/-- Exact 128-bit floor multiply-divide `⌊a * b / d⌋`, reusing `Query.Scalar.mulDiv`. -/
@[inline] def mulDivFloor (a b d : UInt64) : Scalar UInt64 := Scalar.mulDiv a b d

/-- Exact 128-bit ceiling multiply-divide `⌈a * b / d⌉`, backed directly by `Math.mulDiv64Ceil`. -/
@[inline] def mulDivCeil (a b d : UInt64) : Scalar UInt64 :=
  ⟨Math.mulDiv64Ceil a b d,
    if d ≠ 0 ∧ (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64 then
      .ok (UInt64.ofNat ((a.toNat * b.toNat + d.toNat - 1) / d.toNat))
    else
      .error Err.arithmeticOverflow, fun _ => by
      rw [mulDiv64Ceil_eval]
      split
      all_goals rfl⟩

/-- Basis-points floor scaling `⌊a * bps / 10_000⌋` (using `BPS_SCALE`). -/
@[inline] def bpsFloor (a bps : UInt64) : Scalar UInt64 := mulDivFloor a bps BPS_SCALE
/-- Basis-points ceiling scaling `⌈a * bps / 10_000⌉` (using `BPS_SCALE`). -/
@[inline] def bpsCeil (a bps : UInt64) : Scalar UInt64 := mulDivCeil a bps BPS_SCALE

/-- Saturating `UInt64` subtraction backed directly by `TypedMath.satSub64`. -/
@[inline] def satSub (a b : UInt64) : Scalar UInt64 :=
  ⟨Pure.pure (satSub64 a b), .ok (satSub64 a b), fun _ => rfl⟩

/-! ### 2. Comparison Guard Combinators -/

@[inline] def requireLe (a b : UInt64) (err : UInt64) : Scalar Unit := Scalar.require (a <= b) err
@[inline] def requireLt (a b : UInt64) (err : UInt64) : Scalar Unit := Scalar.require (a < b) err
@[inline] def requireEq (a b : UInt64) (err : UInt64) : Scalar Unit := Scalar.require (a == b) err
@[inline] def requireNe (a b : UInt64) (err : UInt64) : Scalar Unit := Scalar.require (a != b) err
@[inline] def requirePos (a : UInt64) (err : UInt64) : Scalar Unit := Scalar.require (a != 0) err

/-! ### 3. Exact `eval_ok_iff`, `eval_err_iff`, and `*_exact` Laws -/

private theorem mulDiv_err_iff {p : Prop} {d e : UInt64} (hd0 : d ≠ 0 → ¬ p → ¬ (d ≠ 0 ∧ p)) :
    (¬ (d ≠ 0 ∧ p) ∧ e = Err.arithmeticOverflow) ↔
      (d = 0 ∨ ¬ p) ∧ e = Err.arithmeticOverflow := by
  have _ := hd0
  constructor
  · rintro ⟨hfail, he⟩
    refine ⟨?_, he⟩
    by_cases hd : d = 0
    · exact Or.inl hd
    · exact Or.inr fun hp => hfail ⟨hd, hp⟩
  · rintro ⟨hd | hnp, he⟩
    · exact ⟨fun h => h.1 hd, he⟩
    · exact ⟨fun h => hnp h.2, he⟩

theorem checkedAdd_eval_ok_iff (a b err r : UInt64) :
    (checkedAdd a b err).eval = .ok r ↔
      a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b ∧ r.toNat = a.toNat + b.toNat := by
  rw [checkedAdd, ite_except_ok_iff]
  exact ⟨fun ⟨hlt, hr⟩ => ⟨hlt, hr, hr ▸ MathAuto.toNat_add_eq hlt⟩, fun ⟨hlt, hr, _⟩ => ⟨hlt, hr⟩⟩
theorem checkedAdd_eval_err_iff (a b err e : UInt64) :
    (checkedAdd a b err).eval = .error e ↔ 2 ^ 64 ≤ a.toNat + b.toNat ∧ e = err := by
  rw [checkedAdd, ite_except_err_iff, Nat.not_lt]
theorem checkedAdd_exact {a b err r : UInt64} (h : (checkedAdd a b err).eval = .ok r) :
    a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b ∧ r.toNat = a.toNat + b.toNat :=
  (checkedAdd_eval_ok_iff a b err r).mp h

theorem checkedSub_eval_ok_iff (a b err r : UInt64) :
    (checkedSub a b err).eval = .ok r ↔
      b.toNat ≤ a.toNat ∧ r = a - b ∧ r.toNat = a.toNat - b.toNat := by
  rw [checkedSub, ite_except_ok_iff]
  exact ⟨fun ⟨hle, hr⟩ => ⟨hle, hr, hr ▸ MathAuto.toNat_sub_eq hle⟩, fun ⟨hle, hr, _⟩ => ⟨hle, hr⟩⟩
theorem checkedSub_eval_err_iff (a b err e : UInt64) :
    (checkedSub a b err).eval = .error e ↔ a.toNat < b.toNat ∧ e = err := by
  rw [checkedSub, ite_except_err_iff, Nat.not_le]
theorem checkedSub_exact {a b err r : UInt64} (h : (checkedSub a b err).eval = .ok r) :
    b.toNat ≤ a.toNat ∧ r = a - b ∧ r.toNat = a.toNat - b.toNat :=
  (checkedSub_eval_ok_iff a b err r).mp h

theorem checkedMul_eval_ok_iff (a b err r : UInt64) :
    (checkedMul a b err).eval = .ok r ↔
      a.toNat * b.toNat < 2 ^ 64 ∧ r = a * b ∧ r.toNat = a.toNat * b.toNat := by
  rw [checkedMul, ite_except_ok_iff]
  exact ⟨fun ⟨hlt, hr⟩ => ⟨hlt, hr, hr ▸ MathAuto.toNat_mul_eq hlt⟩, fun ⟨hlt, hr, _⟩ => ⟨hlt, hr⟩⟩
theorem checkedMul_eval_err_iff (a b err e : UInt64) :
    (checkedMul a b err).eval = .error e ↔ 2 ^ 64 ≤ a.toNat * b.toNat ∧ e = err := by
  rw [checkedMul, ite_except_err_iff, Nat.not_lt]
theorem checkedMul_exact {a b err r : UInt64} (h : (checkedMul a b err).eval = .ok r) :
    a.toNat * b.toNat < 2 ^ 64 ∧ r = a * b ∧ r.toNat = a.toNat * b.toNat :=
  (checkedMul_eval_ok_iff a b err r).mp h

theorem checkedDiv_eval_ok_iff (a b err q : UInt64) :
    (checkedDiv a b err).eval = .ok q ↔
      0 < b.toNat ∧ q = a / b ∧ q.toNat = a.toNat / b.toNat := by
  rw [checkedDiv, ite_except_ok_iff]
  exact ⟨fun ⟨hpos, hq⟩ => ⟨hpos, hq, hq ▸ UInt64.toNat_div a b⟩, fun ⟨hpos, hq, _⟩ => ⟨hpos, hq⟩⟩
theorem checkedDiv_eval_err_iff (a b err e : UInt64) :
    (checkedDiv a b err).eval = .error e ↔ b = 0 ∧ e = err := by
  rw [checkedDiv, ite_except_err_iff]
  refine ⟨fun ⟨h, he⟩ => ⟨UInt64.toNat_inj.mp ?_, he⟩, fun ⟨hb, he⟩ => ⟨hb ▸ Nat.lt_irrefl 0, he⟩⟩
  rw [UInt64.toNat_zero]
  omega
theorem checkedDiv_exact {a b err q : UInt64} (h : (checkedDiv a b err).eval = .ok q) :
    0 < b.toNat ∧ q = a / b ∧ q.toNat = a.toNat / b.toNat ∧
    q.toNat * b.toNat ≤ a.toNat ∧ a.toNat < (q.toNat + 1) * b.toNat := by
  obtain ⟨hpos, hq, hqNat⟩ := (checkedDiv_eval_ok_iff a b err q).mp h
  have h1 : q.toNat * b.toNat ≤ a.toNat := by
    rw [hqNat, Nat.mul_comm]
    exact Nat.mul_div_le a.toNat b.toNat
  have h2 : a.toNat < (q.toNat + 1) * b.toNat := by
    have hdiv := Nat.div_add_mod a.toNat b.toNat
    have hmod := Nat.mod_lt a.toNat hpos
    rw [hqNat, Nat.add_mul, Nat.one_mul, Nat.mul_comm (a.toNat / b.toNat) b.toNat]
    omega
  exact ⟨hpos, hq, hqNat, h1, h2⟩

theorem mulDivFloor_eval_ok_iff (a b d q : UInt64) :
    (mulDivFloor a b d).eval = .ok q ↔
      0 < d.toNat ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 ∧
      q = UInt64.ofNat (a.toNat * b.toNat / d.toNat) ∧ q.toNat = a.toNat * b.toNat / d.toNat := by
  rw [mulDivFloor, Scalar.mulDiv, ite_except_ok_iff, u64_ne_zero_iff_pos]
  exact ⟨fun ⟨⟨hd, hlt⟩, hq⟩ => ⟨hd, hlt, hq, by rw [hq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]⟩,
    fun ⟨hd, hlt, hq, _⟩ => ⟨⟨hd, hlt⟩, hq⟩⟩
theorem mulDivFloor_eval_err_iff (a b d e : UInt64) :
    (mulDivFloor a b d).eval = .error e ↔
      (d = 0 ∨ 2 ^ 64 ≤ a.toNat * b.toNat / d.toNat) ∧ e = Err.arithmeticOverflow := by
  rw [mulDivFloor, Scalar.mulDiv, ite_except_err_iff, mulDiv_err_iff (fun _ hnp h => hnp h.2), Nat.not_lt]
theorem mulDivFloor_exact {a b d q : UInt64} (h : (mulDivFloor a b d).eval = .ok q) :
    0 < d.toNat ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧
    q.toNat * d.toNat ≤ a.toNat * b.toNat ∧ a.toNat * b.toNat < (q.toNat + 1) * d.toNat := by
  obtain ⟨hdPos, hlt, _, hqNat⟩ := (mulDivFloor_eval_ok_iff a b d q).mp h
  have ⟨h1, h2⟩ := MathSpecs.floorMulDiv_exact_sandwich a.toNat b.toNat d.toNat hdPos
  exact ⟨hdPos, hlt, hqNat, hqNat ▸ h1, hqNat ▸ h2⟩

theorem mulDivCeil_eval_ok_iff (a b d q : UInt64) :
    (mulDivCeil a b d).eval = .ok q ↔
      0 < d.toNat ∧ (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64 ∧
      q = UInt64.ofNat ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) ∧
      q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat := by
  rw [mulDivCeil, ite_except_ok_iff, u64_ne_zero_iff_pos]
  exact ⟨fun ⟨⟨hd, hlt⟩, hq⟩ => ⟨hd, hlt, hq, by rw [hq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]⟩,
    fun ⟨hd, hlt, hq, _⟩ => ⟨⟨hd, hlt⟩, hq⟩⟩
theorem mulDivCeil_eval_err_iff (a b d e : UInt64) :
    (mulDivCeil a b d).eval = .error e ↔
      (d = 0 ∨ 2 ^ 64 ≤ (a.toNat * b.toNat + d.toNat - 1) / d.toNat) ∧
      e = Err.arithmeticOverflow := by
  rw [mulDivCeil, ite_except_err_iff, mulDiv_err_iff (fun _ hnp h => hnp h.2), Nat.not_lt]
theorem mulDivCeil_exact {a b d q : UInt64} (h : (mulDivCeil a b d).eval = .ok q) :
    0 < d.toNat ∧ (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64 ∧
    q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧
    a.toNat * b.toNat ≤ q.toNat * d.toNat ∧ q.toNat * d.toNat < a.toNat * b.toNat + d.toNat := by
  obtain ⟨hdPos, hlt, _, hqNat⟩ := (mulDivCeil_eval_ok_iff a b d q).mp h
  have ⟨h1, h2⟩ := MathSpecs.ceilMulDiv_exact_sandwich a.toNat b.toNat d.toNat hdPos
  exact ⟨hdPos, hlt, hqNat, hqNat ▸ h1, hqNat ▸ h2⟩

theorem mulDivFloor_le_mulDivCeil {a b d qf qc : UInt64}
    (hf : (mulDivFloor a b d).eval = .ok qf) (hc : (mulDivCeil a b d).eval = .ok qc) :
    qf ≤ qc ∧ qf.toNat ≤ qc.toNat := by
  obtain ⟨hd, _, hqf, _, _⟩ := mulDivFloor_exact hf
  obtain ⟨_, _, hqc, _, _⟩ := mulDivCeil_exact hc
  have hle : qf.toNat ≤ qc.toNat := by
    rw [hqf, hqc]
    exact MathAuto.floorDiv_le_ceilDiv (a.toNat * b.toNat) d.toNat hd
  exact ⟨UInt64.le_iff_toNat_le.mpr hle, hle⟩

theorem bpsFloor_eval_ok_iff (a bps q : UInt64) :
    (bpsFloor a bps).eval = .ok q ↔
      a.toNat * bps.toNat / 10000 < 2 ^ 64 ∧ q = UInt64.ofNat (a.toNat * bps.toNat / 10000) ∧
      q.toNat = a.toNat * bps.toNat / 10000 := by
  rw [bpsFloor, mulDivFloor_eval_ok_iff, show BPS_DENOM.toNat = 10000 from rfl]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by decide, h⟩⟩

theorem bpsFloor_exact {a bps q : UInt64} (h : (bpsFloor a bps).eval = .ok q) :
    a.toNat * bps.toNat / 10000 < 2 ^ 64 ∧ q.toNat = a.toNat * bps.toNat / 10000 ∧
    q.toNat * 10000 ≤ a.toNat * bps.toNat ∧ a.toNat * bps.toNat < (q.toNat + 1) * 10000 := by
  obtain ⟨_, hlt, hq, h1, h2⟩ := mulDivFloor_exact h
  exact ⟨hlt, hq, h1, h2⟩

theorem bpsCeil_eval_ok_iff (a bps q : UInt64) :
    (bpsCeil a bps).eval = .ok q ↔
      (a.toNat * bps.toNat + 9999) / 10000 < 2 ^ 64 ∧
      q = UInt64.ofNat ((a.toNat * bps.toNat + 9999) / 10000) ∧
      q.toNat = (a.toNat * bps.toNat + 9999) / 10000 := by
  have hsub : a.toNat * bps.toNat + 10000 - 1 = a.toNat * bps.toNat + 9999 := by omega
  rw [bpsCeil, mulDivCeil_eval_ok_iff, show BPS_DENOM.toNat = 10000 from rfl, hsub]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by decide, h⟩⟩

theorem bpsCeil_exact {a bps q : UInt64} (h : (bpsCeil a bps).eval = .ok q) :
    (a.toNat * bps.toNat + 9999) / 10000 < 2 ^ 64 ∧
    q.toNat = (a.toNat * bps.toNat + 9999) / 10000 ∧
    a.toNat * bps.toNat ≤ q.toNat * 10000 ∧ q.toNat * 10000 < a.toNat * bps.toNat + 10000 := by
  have hsub : a.toNat * bps.toNat + 10000 - 1 = a.toNat * bps.toNat + 9999 := by omega
  obtain ⟨_, hlt, hq, h1, h2⟩ := mulDivCeil_exact h
  rw [show BPS_DENOM.toNat = 10000 from rfl, hsub] at hlt hq
  exact ⟨hlt, hq, h1, h2⟩

theorem satSub_eval_ok_iff (a b r : UInt64) :
    (satSub a b).eval = .ok r ↔
      r = satSub64 a b ∧ r.toNat = a.toNat - b.toNat := by
  dsimp only [satSub]
  simp only [Except.ok.injEq]
  exact ⟨fun hr => ⟨hr.symm, hr ▸ satSub64_toNat a b⟩, fun h => h.1.symm⟩

theorem satSub_exact {a b r : UInt64} (h : (satSub a b).eval = .ok r) :
    r.toNat = a.toNat - b.toNat := ((satSub_eval_ok_iff a b r).mp h).2

/-! ### 4. Guard `eval_ok_iff` and `eval_err_iff` Laws -/

theorem requireLe_eval_ok_iff (a b err : UInt64) (u : Unit) :
    (requireLe a b err).eval = .ok u ↔ a ≤ b ∧ a.toNat ≤ b.toNat := by
  rw [requireLe, Scalar.eval_ok_require, decide_eq_true_eq, UInt64.le_iff_toNat_le]
  exact ⟨fun h => ⟨UInt64.le_iff_toNat_le.mpr h, h⟩, And.right⟩
theorem requireLe_eval_err_iff (a b err e : UInt64) :
    (requireLe a b err).eval = .error e ↔ b.toNat < a.toNat ∧ e = err := by
  rw [requireLe, Scalar.eval_err_require, decide_eq_false_iff_not, UInt64.le_iff_toNat_le, Nat.not_le]

theorem requireLt_eval_ok_iff (a b err : UInt64) (u : Unit) :
    (requireLt a b err).eval = .ok u ↔ a < b ∧ a.toNat < b.toNat := by
  rw [requireLt, Scalar.eval_ok_require, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
  exact ⟨fun h => ⟨UInt64.lt_iff_toNat_lt.mpr h, h⟩, And.right⟩
theorem requireLt_eval_err_iff (a b err e : UInt64) :
    (requireLt a b err).eval = .error e ↔ b.toNat ≤ a.toNat ∧ e = err := by
  rw [requireLt, Scalar.eval_err_require, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, Nat.not_lt]

theorem requireEq_eval_ok_iff (a b err : UInt64) (u : Unit) :
    (requireEq a b err).eval = .ok u ↔ a = b ∧ a.toNat = b.toNat := by
  rw [requireEq, Scalar.eval_ok_require, beq_iff_eq]
  exact ⟨fun h => ⟨h, congrArg UInt64.toNat h⟩, And.left⟩
theorem requireEq_eval_err_iff (a b err e : UInt64) :
    (requireEq a b err).eval = .error e ↔ a ≠ b ∧ e = err := by
  rw [requireEq, Scalar.eval_err_require, beq_eq_false_iff_ne]

theorem requireNe_eval_ok_iff (a b err : UInt64) (u : Unit) :
    (requireNe a b err).eval = .ok u ↔ a ≠ b ∧ a.toNat ≠ b.toNat := by
  rw [requireNe, Scalar.eval_ok_require, bne_iff_ne]
  exact ⟨fun h => ⟨h, fun hn => h (UInt64.toNat_inj.mp hn)⟩, And.left⟩
theorem requireNe_eval_err_iff (a b err e : UInt64) :
    (requireNe a b err).eval = .error e ↔ a = b ∧ e = err := by
  rw [requireNe, Scalar.eval_err_require, bne_eq_false_iff_eq]

theorem requirePos_eval_ok_iff (a err : UInt64) (u : Unit) :
    (requirePos a err).eval = .ok u ↔ a ≠ 0 ∧ 0 < a.toNat := by
  rw [requirePos, Scalar.eval_ok_require, bne_iff_ne]
  exact ⟨fun h => ⟨h, (u64_ne_zero_iff_pos a).mp h⟩, And.left⟩
theorem requirePos_eval_err_iff (a err e : UInt64) :
    (requirePos a err).eval = .error e ↔ a = 0 ∧ e = err := by
  rw [requirePos, Scalar.eval_err_require, bne_eq_false_iff_eq]

/-! ### 5. Inline 4-Word `Pubkey` Equality (`pubkeyEq4`) -/

/-- Fast 4-word `UInt64` equality for `Pubkey` (lowers to 4 inline 64-bit compares with zero helper calls). -/
@[inline] def pubkeyEq4 (a b : Pubkey) : Bool :=
  a.w0 == b.w0 && a.w1 == b.w1 && a.w2 == b.w2 && a.w3 == b.w3

theorem pubkeyEq4_eq_beq (a b : Pubkey) :
    pubkeyEq4 a b = (a == b) := by
  cases a with
  | mk a0 a1 a2 a3 =>
    cases b with
    | mk b0 b1 b2 b3 =>
      simp [pubkeyEq4, BEq.beq, instBEqPubkey.beq, Bool.and_assoc]

/-- Lowering lemma rewriting `Pubkey` `BEq` (`==`) to inline 4-word `pubkeyEq4`. -/
@[simp] theorem pubkey_beq_eq_pubkeyEq4 (a b : Pubkey) :
    (a == b) = pubkeyEq4 a b :=
  (pubkeyEq4_eq_beq a b).symm

/-- Lowering lemma rewriting `Pubkey` `bne` (`!=`) to `!pubkeyEq4`. -/
@[simp] theorem pubkey_bne_eq_not_pubkeyEq4 (a b : Pubkey) :
    (a != b) = !pubkeyEq4 a b := by
  rw [bne, pubkey_beq_eq_pubkeyEq4]

theorem pubkeyEq4_eq_true_iff (a b : Pubkey) :
    pubkeyEq4 a b = true ↔ a = b := by
  cases a with
  | mk a0 a1 a2 a3 =>
    cases b with
    | mk b0 b1 b2 b3 =>
      simp [pubkeyEq4, and_assoc]

/-- Declarative `Scalar` guard requiring two `Pubkey` values to match via inline 4-word comparison. -/
@[inline] def requirePubkeyEq4 (a b : Pubkey) (err : UInt64 := Err.invalidAccountData) : Scalar Unit :=
  Scalar.require (pubkeyEq4 a b) err

theorem requirePubkeyEq4_eval_ok_iff (a b : Pubkey) (err : UInt64) (u : Unit) :
    (requirePubkeyEq4 a b err).eval = .ok u ↔ a = b := by
  rw [requirePubkeyEq4, Scalar.eval_ok_require, pubkeyEq4_eq_true_iff]

theorem requirePubkeyEq4_eval_err_iff (a b : Pubkey) (err e : UInt64) :
    (requirePubkeyEq4 a b err).eval = .error e ↔ a ≠ b ∧ e = err := by
  rw [requirePubkeyEq4, Scalar.eval_err_require, Bool.eq_false_iff, Ne, pubkeyEq4_eq_true_iff]

end LeanSVM.Verify.DslArith
