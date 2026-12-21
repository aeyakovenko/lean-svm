import LeanSVM.Verify.DslArithU128
import LeanSVM.Verify.Hygiene

/-!
Tests & hygiene audit for `LeanSVM.Verify.DslArithU128` (`lean-svm#146`).
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslArithU128Test

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArithU128

private def isOk {α : Type} [BEq α] (x : Except UInt64 α) (v : α) : Bool :=
  match x with
  | .ok a => a == v
  | .error _ => false

private def isErr {α : Type} (x : Except UInt64 α) (e : UInt64) : Bool :=
  match x with
  | .ok _ => false
  | .error e' => e' == e

/-! ### 1. `mulHi` `#guard` Witnesses -/

#guard mulHi64 0 0xFFFFFFFFFFFFFFFF == 0
#guard mulHi64 0x100000000 0x100000000 == 1
#guard mulHi64 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF == 0xFFFFFFFFFFFFFFFE
#guard isOk (Scalar.mulHi 0x8000000000000000 4).eval 2

/-! ### 2. `divU128` Floor / Ceil & Saturating `mulDiv64Sat` `#guard` Witnesses -/

-- Exact 128-bit division: (1 * 2^64 + 0) / 2 = 2^63
#guard isOk (Scalar.divU128 1 0 2 false).eval 0x8000000000000000
#guard isOk (Scalar.divU128 1 0 2 true).eval 0x8000000000000000
-- Non-zero remainder: (1 * 2^64 + 1) / 2 = 2^63 (floor) / 2^63 + 1 (ceil)
#guard isOk (Scalar.divU128 1 1 2 false).eval 0x8000000000000000
#guard isOk (Scalar.divU128 1 1 2 true).eval 0x8000000000000001
-- Overflow when hi >= d or div by zero
#guard isErr (Scalar.divU128 2 0 2 false).eval Err.arithmeticOverflow
#guard isErr (Scalar.divU128 0 10 0 false).eval Err.arithmeticOverflow
-- Exact ceiling overflow: ((2^64 - 1) * 2 + 1) / 2 = 2^64 overflows ceil, fits floor
#guard isOk (Scalar.divU128 1 0xFFFFFFFFFFFFFFFF 2 false).eval 0xFFFFFFFFFFFFFFFF
#guard isErr (Scalar.divU128 1 0xFFFFFFFFFFFFFFFF 2 true).eval Err.arithmeticOverflow

-- Saturating mulDiv64Sat / mulDiv64CeilSat
#guard isOk (mulDiv64Sat 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 1).eval 0xFFFFFFFFFFFFFFFF
#guard isOk (mulDiv64CeilSat 10 3 4).eval 8
#guard isErr (mulDiv64Sat 10 3 0).eval Err.arithmeticOverflow

/-! ### 3. `pow10U64`, `scaleE6`, and `scaleU128ToE6` `#guard` Witnesses -/

#guard pow10U64 0 == 1
#guard pow10U64 6 == 1000000
#guard pow10U64 19 == 10000000000000000000

-- Pyth-style expo = -8 (two's complement 0xFFFFFFF8): divide by 100
#guard isOk (Scalar.scaleE6 123456789 0xFFFFFFF8 false).eval 1234567
#guard isOk (Scalar.scaleE6 123456789 0xFFFFFFF8 true).eval 1234568
-- expo = -6 (0xFFFFFFFA): identity
#guard isOk (Scalar.scaleE6 42000000 0xFFFFFFFA false).eval 42000000
-- expo = -4 (0xFFFFFFFC): multiply by 100
#guard isOk (Scalar.scaleE6 500 0xFFFFFFFC false).eval 50000
-- Positive expo = +2: multiply by 10^8
#guard isOk (Scalar.scaleE6 3 2 false).eval 300000000
-- Huge negative expo = -30 (0xFFFFFFE2): underflow to 0 (floor) / 1 (ceil)
#guard isOk (Scalar.scaleE6 999 0xFFFFFFE2 false).eval 0
#guard isOk (Scalar.scaleE6 999 0xFFFFFFE2 true).eval 1
-- 128-bit scaling with expo = -26 (0xFFFFFFE6, negShift = 20 = 19 + 1, two-stage div128!)
-- (10 * 2^64 + 0) / 10^20 = 184467440737095516160 / 10^20 = 1 (floor), 2 (ceil)
#guard isOk (Scalar.scaleU128ToE6 10 0 0xFFFFFFE6 false).eval 1
#guard isOk (Scalar.scaleU128ToE6 10 0 0xFFFFFFE6 true).eval 2
-- 128-bit scaling with expo = -50 (0xFFFFFFCE, negShift = 44 > 38)
#guard isOk (Scalar.scaleU128ToE6 1 0 0xFFFFFFCE false).eval 0
#guard isOk (Scalar.scaleU128ToE6 1 0 0xFFFFFFCE true).eval 1
-- Scaling overflow rejection (positive shift > 19 and shift <= 19 product overflow)
#guard isErr (Scalar.scaleE6 1 14 false).eval Err.arithmeticOverflow
#guard isErr (Scalar.scaleE6 20 13 false).eval Err.arithmeticOverflow
#guard isErr (Scalar.scaleU128ToE6 1 0 0xFFFFFFFA false).eval Err.arithmeticOverflow
-- Extreme signed i32 endpoints: i32::MAX (0x7FFFFFFF) and i32::MIN (0x80000000)
#guard isErr (Scalar.scaleE6 1 0x7FFFFFFF false).eval Err.arithmeticOverflow
#guard isOk (Scalar.scaleE6 0 0x7FFFFFFF false).eval 0
#guard isOk (Scalar.scaleE6 1 0x80000000 false).eval 0
#guard isOk (Scalar.scaleE6 1 0x80000000 true).eval 1
#guard isErr (Scalar.scaleU128ToE6 1 0 0x7FFFFFFF false).eval Err.arithmeticOverflow
#guard isOk (Scalar.scaleU128ToE6 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 0x80000000 false).eval 0
#guard isOk (Scalar.scaleU128ToE6 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 0x80000000 true).eval 1
-- Saturating mulDiv64CeilSat overflow clamp to u64::MAX
#guard isOk (mulDiv64CeilSat 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 1).eval 0xFFFFFFFFFFFFFFFF
#guard isErr (mulDiv64CeilSat 10 3 0).eval Err.arithmeticOverflow

/-! ### 4. Formal End-to-End Runtime Witness -/

/-- Exact runtime witness combining `mulHi` and `divU128` into a 128-bit price scaling pipeline. -/
theorem pyth_e6_scale_spec {raw : UInt64} {r : UInt64}
    (h : (Scalar.scaleE6 raw 0xFFFFFFF8 true).eval = .ok r) :
    r.toNat = (raw.toNat + 99) / 100 := by
  have ⟨_, hr⟩ := (scaleE6_eval_ok_iff raw 0xFFFFFFF8 true r).mp h
  have hi32 : i32Val 0xFFFFFFF8 = -8 := by decide
  unfold scaleE6SpecNat at hr
  rw [hi32] at hr
  simpa using hr

/-- Runtime execution witness on any `SvmState`. -/
theorem divU128_runtime_witness (s : SvmState) :
    (Scalar.divU128 1 1 2 true).run s = .ok 0x8000000000000001 s := by
  rw [Scalar.run_ok_iff, divU128_eval_ok_iff]
  decide

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslArithU128."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslArithU128Test."

end LeanSVM.Verify.DslArithU128Test
