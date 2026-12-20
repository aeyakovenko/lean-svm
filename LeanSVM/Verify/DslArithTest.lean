import LeanSVM.Verify.DslArith
import LeanSVM.Verify.Hygiene

/-!
Tests & hygiene audit for `LeanSVM.Verify.DslArith` (Feature #5):
- Concrete `#guard` checks covering every `DslArith` combinator on positive paths,
  128-bit intermediate `mulDivFloor`/`mulDivCeil`, overflow/underflow, and div-by-zero.
- Composed DeFi fee/settlement `Scalar` pipeline proved directly via `*_exact` + `omega`
  without unwrapping `Scalar.eval`.
- `Hygiene.auditNamespace` over both `LeanSVM.Verify.DslArith.` and `LeanSVM.Verify.DslArithTest.`.
-/
namespace LeanSVM.Verify.DslArithTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith

def ERR_ZERO : UInt64 := 0x1001
def ERR_CAP : UInt64 := 0x1002
def ERR_SUB : UInt64 := 0x1003
def ERR_DIV : UInt64 := 0x1004

private def isOk {α : Type} [BEq α] (x : Except UInt64 α) (v : α) : Bool :=
  match x with
  | .ok a => a == v
  | .error _ => false

private def isErr {α : Type} (x : Except UInt64 α) (e : UInt64) : Bool :=
  match x with
  | .ok _ => false
  | .error e' => e' == e

/-! ### 1. Positive & Rejection `#guard` Smoke Tests -/

#guard isOk (checkedAdd 10 25).eval 35
#guard isErr (checkedAdd 0xFFFFFFFFFFFFFFFF 1).eval Err.arithmeticOverflow
#guard isErr (checkedAdd 0xFFFFFFFFFFFFFFFF 1 ERR_CAP).eval ERR_CAP

#guard isOk (checkedSub 40 15).eval 25
#guard isErr (checkedSub 10 15 ERR_SUB).eval ERR_SUB

#guard isOk (checkedMul 0 0xFFFFFFFFFFFFFFFF).eval 0
#guard isOk (checkedMul 1000000 2000000).eval 2000000000000
#guard isErr (checkedMul 0x100000000 0x100000000).eval Err.arithmeticOverflow

#guard isOk (checkedDiv 100 3 ERR_DIV).eval 33
#guard isErr (checkedDiv 100 0 ERR_DIV).eval ERR_DIV

-- Full 128-bit intermediate (product = 2^80 > 2^64, quotient = 2^40 < 2^64)
#guard isOk (mulDivFloor 0x10000000000 0x10000000000 0x10000000000).eval 0x10000000000
#guard isOk (mulDivFloor 10 3 4).eval 7
#guard isErr (mulDivFloor 10 3 0).eval Err.arithmeticOverflow
#guard isErr (mulDivFloor 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 1).eval Err.arithmeticOverflow

#guard isOk (mulDivCeil 0x10000000000 0x10000000000 0x10000000000).eval 0x10000000000
#guard isOk (mulDivCeil 10 3 4).eval 8
#guard isOk (mulDivCeil 12 3 4).eval 9
#guard isErr (mulDivCeil 10 3 0).eval Err.arithmeticOverflow
#guard isErr (mulDivCeil 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 1).eval Err.arithmeticOverflow

#guard isOk (bpsFloor 10001 30).eval 30
#guard isOk (bpsCeil 10001 30).eval 31
#guard isOk (bpsFloor 10000 30).eval 30
#guard isOk (bpsCeil 10000 30).eval 30

#guard isOk (satSub 50 20).eval 30
#guard isOk (satSub 20 50).eval 0

#guard isOk (requireLe 5 5 ERR_CAP).eval ()
#guard isErr (requireLe 6 5 ERR_CAP).eval ERR_CAP
#guard isOk (requireLt 4 5 ERR_CAP).eval ()
#guard isErr (requireLt 5 5 ERR_CAP).eval ERR_CAP
#guard isOk (requireEq 7 7 ERR_CAP).eval ()
#guard isErr (requireEq 7 8 ERR_CAP).eval ERR_CAP
#guard isOk (requireNe 7 8 ERR_CAP).eval ()
#guard isErr (requireNe 7 7 ERR_CAP).eval ERR_CAP
#guard isOk (requirePos 1 ERR_ZERO).eval ()
#guard isErr (requirePos 0 ERR_ZERO).eval ERR_ZERO

/-! ### 2. Composed DeFi Settlement Calculation (Direct `omega` Closure) -/

/-- Protocol-favorable fee deduction: requires positive `gross`, computes ceiling fee in bps,
    caps fee at `maxFee`, and returns `(fee, net)`. -/
@[inline] def calcTradeNet (gross feeBps maxFee : UInt64) : Scalar (UInt64 × UInt64) := do
  requirePos gross ERR_ZERO
  let fee ← bpsCeil gross feeBps
  requireLe fee maxFee ERR_CAP
  let net ← checkedSub gross fee ERR_SUB
  return (fee, net)

/-- Exact conservation & protocol-favorable fee rounding proved directly via `*_exact` + `omega`. -/
theorem calcTradeNet_spec {gross feeBps maxFee fee net : UInt64}
    (h : (calcTradeNet gross feeBps maxFee).eval = .ok (fee, net)) :
    0 < gross.toNat ∧
    fee.toNat + net.toNat = gross.toNat ∧
    fee.toNat ≤ maxFee.toNat ∧
    gross.toNat * feeBps.toNat ≤ fee.toNat * 10000 ∧
    fee.toNat * 10000 < gross.toNat * feeBps.toNat + 10000 := by
  simp only [calcTradeNet, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨_, hPos, fee', hFee, _, hCap, net', hNet, rfl, rfl⟩ := h
  have ⟨_, hGrossPos⟩ := (requirePos_eval_ok_iff ..).mp hPos
  have ⟨_, _, hCeilLo, hCeilHi⟩ := bpsCeil_exact hFee
  have ⟨_, hFeeLe⟩ := (requireLe_eval_ok_iff ..).mp hCap
  have ⟨hSubLe, _, hNetNat⟩ := checkedSub_exact hNet
  omega

/-- Concrete positive runtime execution witness on an arbitrary `SvmState`. -/
theorem calcTradeNet_run_witness (s : SvmState) :
    (calcTradeNet 10001 30 100).run s = .ok (31, 9970) s := by
  rw [Scalar.run_ok_iff]
  simp only [calcTradeNet, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq]
  refine ⟨(), (requirePos_eval_ok_iff ..).mpr (by decide), 31, (bpsCeil_eval_ok_iff ..).mpr (by decide),
    (), (requireLe_eval_ok_iff ..).mpr (by decide), 9970, (checkedSub_eval_ok_iff ..).mpr (by decide),
    rfl, rfl⟩

/-- Concrete rejection witness: `gross = 0` fails with `ERR_ZERO` on any `SvmState`. -/
theorem calcTradeNet_reject_zero (s : SvmState) :
    (calcTradeNet 0 30 100).run s = .err ERR_ZERO s := by
  rw [Scalar.run_err_iff]
  rfl

/-- Concrete overflow rejection witness on `checkedAdd` at runtime. -/
theorem checkedAdd_overflow_witness (s : SvmState) :
    (checkedAdd 0xFFFFFFFFFFFFFFFF 1 ERR_CAP).run s = .err ERR_CAP s := by
  rw [Scalar.run_err_iff, checkedAdd_eval_err_iff]
  decide

/-- Concrete div-by-zero rejection witness on `checkedDiv` and `mulDivCeil` at runtime. -/
theorem div_zero_reject_witness (s : SvmState) :
    (checkedDiv 42 0 ERR_DIV).run s = .err ERR_DIV s ∧
    (mulDivCeil 42 7 0).run s = .err Err.arithmeticOverflow s := by
  rw [Scalar.run_err_iff, Scalar.run_err_iff, checkedDiv_eval_err_iff, mulDivCeil_eval_err_iff]
  decide

/-- Floor never exceeds ceil for arbitrary valid inputs. -/
theorem bps_floor_le_ceil {a bps qf qc : UInt64}
    (hf : (bpsFloor a bps).eval = .ok qf) (hc : (bpsCeil a bps).eval = .ok qc) :
    qf ≤ qc :=
  (mulDivFloor_le_mulDivCeil hf hc).1

/-! ### 3. Inline 4-Word `Pubkey` Equality (`pubkeyEq4`) Tests -/

def pkA : Pubkey := ⟨0x1111, 0x2222, 0x3333, 0x4444⟩
def pkB : Pubkey := ⟨0x1111, 0x2222, 0x3333, 0x5555⟩

#guard pubkeyEq4 pkA pkA == true
#guard pubkeyEq4 pkA pkB == false
#guard isOk (requirePubkeyEq4 pkA pkA ERR_CAP).eval ()
#guard isErr (requirePubkeyEq4 pkA pkB ERR_CAP).eval ERR_CAP

theorem pubkeyEq4_matches_beq_and_eq (a b : Pubkey) :
    pubkeyEq4 a b = (a == b) ∧ (pubkeyEq4 a b = true ↔ a = b) :=
  ⟨pubkeyEq4_eq_beq a b, pubkeyEq4_eq_true_iff a b⟩

theorem requirePubkeyEq4_runtime_witness (s : SvmState) :
    (requirePubkeyEq4 pkA pkA ERR_CAP).run s = .ok () s ∧
    (requirePubkeyEq4 pkA pkB ERR_CAP).run s = .err ERR_CAP s := by
  constructor
  · rw [Scalar.run_ok_iff, requirePubkeyEq4_eval_ok_iff]
  · rw [Scalar.run_err_iff, requirePubkeyEq4_eval_err_iff]
    exact ⟨by decide, rfl⟩

/-! ### 4. Automated Hygiene & Axiom Audit -/

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslArith."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslArithTest."

end LeanSVM.Verify.DslArithTest
