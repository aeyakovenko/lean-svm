/-
  Examples.RiskGate

  A deterministic pre-trade risk gate for autonomous order intents.

  Instruction data (32 bytes, little-endian):
    [0..8]   notional      requested position notional, in base units
    [8..16]  collateral    margin backing the position
    [16..24] maxLeverage   maximum allowed notional / collateral ratio
    [24..32] maxNotional   per-order notional cap

  The gate rejects an order unless all of the following hold:
    * collateral, leverage and notional are nonzero
    * leverage is at most 125x
    * collateral is at most floor(UInt64.max / 125), so `collateral * maxLeverage`
      cannot wrap for any accepted leverage
    * notional does not exceed either the per-order cap or the collateral capacity.

  This is the policy half of an on-chain cabinet: the solver chooses direction and size
  off-chain, while this handler only decides whether the resulting intent is admissible.
  A program can compose it with a Percolator state transition, so an adversarial agent
  cannot submit an over-leveraged or oversized transition through the verified path.
-/
import LeanSVM
import LeanSVM.Verify

open LeanSVM

namespace Examples.RiskGate

/-- `UInt64.max / 125`, the largest collateral that keeps `collateral * 125` below 2^64. -/
abbrev maxSafeCollateral : UInt64 := 0xFFFFFFFFFFFFFFFF / 125

/-- The complete admission predicate for one order intent. -/
@[inline] def riskGate (notional collateral maxLeverage maxNotional : UInt64) : Bool :=
  (collateral != 0) && (maxLeverage != 0) && (maxLeverage <= 125) && (notional != 0) &&
    (notional <= maxNotional) && (notional <= collateral * maxLeverage) &&
      (collateral <= maxSafeCollateral)

/-- Read the four order fields and enforce the risk gate atomically. -/
@[inline] def processRisk (ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 32) Err.invalidInstructionData
  let notional ← loadU64 ixPtr 0
  let collateral ← loadU64 ixPtr 8
  let maxLeverage ← loadU64 ixPtr 16
  let maxNotional ← loadU64 ixPtr 24
  SolanaM.require (riskGate notional collateral maxLeverage maxNotional) Err.invalidInstructionData

/-- Entry point: parse one account input and apply the risk gate to its instruction data. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (_acc, ix, _progId) ← Input.parse1 input
  processRisk ix.ptr ix.len

theorem riskGate_accepted (n c l m : UInt64) (h : riskGate n c l m = true) :
    c ≠ 0 ∧ l ≠ 0 ∧ l ≤ 125 ∧ n ≠ 0 ∧ n ≤ m ∧ n ≤ c * l ∧ c ≤ maxSafeCollateral := by
  unfold riskGate at h
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem riskGate_rejects_zero_collateral (n l m : UInt64) :
    riskGate n 0 l m = false := by
  simp [riskGate]

theorem riskGate_rejects_zero_leverage (n c m : UInt64) :
    riskGate n c 0 m = false := by
  simp [riskGate]

theorem riskGate_rejects_unknown_leverage (n c l m : UInt64) (h : 125 < l) :
    riskGate n c l m = false := by
  unfold riskGate
  have hle : ¬ l ≤ 125 := fun hl => by
    have := UInt64.lt_iff_toNat_lt.mp h
    have h2 := UInt64.le_iff_toNat_le.mp hl
    omega
  simp [hle]

theorem riskGate_rejects_over_cap (n c l m : UInt64) (h : m < n) :
    riskGate n c l m = false := by
  unfold riskGate
  have hle : ¬ n ≤ m := fun hl => by
    have := UInt64.lt_iff_toNat_lt.mp h
    have h2 := UInt64.le_iff_toNat_le.mp hl
    omega
  simp [hle]

theorem riskGate_rejects_over_capacity (n c l m : UInt64) (h : c * l < n) :
    riskGate n c l m = false := by
  unfold riskGate
  have hle : ¬ n ≤ c * l := fun hl => by
    have := UInt64.lt_iff_toNat_lt.mp h
    have h2 := UInt64.le_iff_toNat_le.mp hl
    omega
  simp [hle]

/-- On any state, `processRisk` accepts exactly when the instruction is at least 32 bytes
    and the four fields satisfy the gate and the gate never mutates VM state. -/
theorem processRisk_run (ixPtr : Ptr) (ixLen : UInt64) (s : SvmState) :
    SolanaM.runEntry (processRisk ixPtr ixLen) s =
      ((if ixLen ≥ 32 then
          (if riskGate (s.readU64 ixPtr) (s.readU64 (ixPtr + 8))
              (s.readU64 (ixPtr + 16)) (s.readU64 (ixPtr + 24))
            then 0 else Err.invalidInstructionData)
        else Err.invalidInstructionData), s) := by
  have he : (Err.invalidInstructionData == (0 : UInt64)) = false := by decide
  unfold SolanaM.runEntry processRisk loadU64 rawLoadU64
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, UInt64.add_zero]
  by_cases hlen : ixLen ≥ 32
  · have hlb : decide (ixLen ≥ 32) = true := decide_eq_true hlen
    simp only [hlb, ↓reduceIte, SolanaM.pure]
    by_cases hgate : riskGate (s.readU64 ixPtr) (s.readU64 (ixPtr + 8))
        (s.readU64 (ixPtr + 16)) (s.readU64 (ixPtr + 24)) = true
    · simp [hlen, hgate, SolanaM.pure]
    · have hgb : riskGate (s.readU64 ixPtr) (s.readU64 (ixPtr + 8))
          (s.readU64 (ixPtr + 16)) (s.readU64 (ixPtr + 24)) = false := by
        cases h : riskGate (s.readU64 ixPtr) (s.readU64 (ixPtr + 8))
            (s.readU64 (ixPtr + 16)) (s.readU64 (ixPtr + 24)) with
        | false => rfl
        | true => simp_all
      simp [hlen, hgb, SolanaM.fail, he]
  · have hlb : decide (ixLen ≥ 32) = false := decide_eq_false_iff_not.mpr hlen
    simp [hlen, SolanaM.fail, he]

/-- An accepted order cannot wrap the collateral-capacity multiplication. -/
theorem riskGate_capacity_no_overflow (n c l m : UInt64) (h : riskGate n c l m = true) :
    c.toNat * l.toNat < 2 ^ 64 := by
  have ha := riskGate_accepted n c l m h
  have hc : c.toNat ≤ 18446744073709551615 / 125 := by
    simpa [maxSafeCollateral] using UInt64.le_iff_toNat_le.mp ha.2.2.2.2.2.2
  have hl : l.toNat ≤ 125 := UInt64.le_iff_toNat_le.mp ha.2.2.1
  have hbound : (18446744073709551615 / 125) * 125 < 2 ^ 64 := by decide
  have hmul : c.toNat * l.toNat ≤ (18446744073709551615 / 125) * 125 :=
    Nat.mul_le_mul hc hl
  omega

/-- Sufficiency: every field that meets the published limits is accepted. -/
theorem riskGate_accepts (n c l m : UInt64)
    (hc : c ≠ 0) (hl0 : l ≠ 0) (hl : l ≤ 125) (hn : n ≠ 0)
    (hcapn : n ≤ m) (hcap : n ≤ c * l) (hsafe : c ≤ maxSafeCollateral) :
    riskGate n c l m = true := by
  unfold riskGate
  simp [hc, hl0, hl, hn, hcapn, hcap, hsafe]

end Examples.RiskGate