/-
  Examples.ConfigMaskGate
  A structural "config mask" instruction gate modelled as a Solana handler in Lean 4,
  with kernel-checked proofs of its full acceptance behaviour over the whole `UInt32`
  mask space (no bound on the mask).

  The handler mirrors a real two-guard structural check that runs before any of the
  per-bit 4-byte values are read:

      if mask >> 5 != 0            { reject "unknown config bit" }
      if (mask & 0b11) ∈ {01, 10}  { reject "half a priority fee" }
      else                         { accept }

  Bits 0 and 1 are the two 32-bit halves of one 64-bit value, so a mask with exactly
  one of them set would ask for half of that value; the second guard forbids it.
  Bits 2..4 are independent single-value flags; bit 5 and above are unknown and rejected.

  `mask` is read as a little-endian `UInt32` from the instruction data (`loadU32`), exactly
  as the on-chain reader does, and the guards use Lean's own `>>>` / `&&&` on `UInt32`,
  the same operators as the source. The subsequent value reads are out of scope for this
  example, which proves precisely the structural acceptance predicate.
-/
import LeanSVM
import LeanSVM.Verify

open LeanSVM

namespace Examples.ConfigMaskGate

/-- The structural config-mask gate. Reads a little-endian `UInt32` mask from the
    instruction data and applies the two rejection guards, or accepts. -/
@[inline] def processConfig (ixPtr : Ptr) : SolanaM Unit := do
  let mask ← loadU32 ixPtr 0
  -- Guard 1: any bit at position 5 or higher is an unknown config bit.
  SolanaM.require (mask >>> 5 == 0) Err.invalidInstructionData
  -- Guard 2: a lone priority-fee half (low two bits = 01 or 10) is malformed.
  SolanaM.require (!(mask &&& 3 == 1 || mask &&& 3 == 2)) Err.invalidInstructionData

/-- Entry point: parse one account input and run the config gate over its instruction data. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (_acc, ix, _progId) ← Input.parse1 input
  processConfig ix.ptr

/-! ### Supporting arithmetic fact (core Lean 4 only, no Mathlib) -/

/-- The low two bits of any `UInt32` are one of `{00, 01, 10, 11}`.
    Proved by bounding `(m &&& 3).toNat ≤ 3` (`Nat.and_le_right`) and enumerating. -/
theorem low_two_bits (m : UInt32) :
    m &&& 3 = 0 ∨ m &&& 3 = 1 ∨ m &&& 3 = 2 ∨ m &&& 3 = 3 := by
  have hb : (m &&& 3).toNat ≤ 3 := by rw [UInt32.toNat_and]; exact Nat.and_le_right
  have hcase : (m &&& 3).toNat = 0 ∨ (m &&& 3).toNat = 1 ∨
               (m &&& 3).toNat = 2 ∨ (m &&& 3).toNat = 3 := by omega
  rcases hcase with h | h | h | h
  · exact Or.inl (UInt32.toNat_inj.mp (by simpa using h))
  · exact Or.inr (Or.inl (UInt32.toNat_inj.mp (by simpa using h)))
  · exact Or.inr (Or.inr (Or.inl (UInt32.toNat_inj.mp (by simpa using h))))
  · exact Or.inr (Or.inr (Or.inr (UInt32.toNat_inj.mp (by simpa using h))))

/-! ### Theorems about the gate (whole `UInt32` mask space, VM state model) -/

/-- Normal form of running the gate: the VM state is never changed, and the exit code is
    `invalidInstructionData` unless both structural guards pass, in which case it is `0`.
    Everything else is derived from this one reduction of `SolanaM.runEntry`. -/
theorem config_run_norm (ixPtr : Ptr) (s : SvmState) :
    SolanaM.runEntry (processConfig ixPtr) s =
      ((if s.readU32 ixPtr >>> 5 == 0 then
          (if (s.readU32 ixPtr &&& 3 == 1) || (s.readU32 ixPtr &&& 3 == 2)
             then Err.invalidInstructionData else 0)
        else Err.invalidInstructionData), s) := by
  have he : (Err.invalidInstructionData == (0 : UInt64)) = false := by decide
  unfold SolanaM.runEntry processConfig loadU32 rawLoadU32
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, UInt64.add_zero]
  by_cases h1 : (s.readU32 ixPtr >>> 5 == 0) = true <;>
  by_cases h2 : ((s.readU32 ixPtr &&& 3 == 1) || (s.readU32 ixPtr &&& 3 == 2)) = true <;>
    simp_all only [SolanaM.pure, SolanaM.fail, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]

/-- THEOREM 1 (unknown config bit rejected): if the mask has any bit at position 5 or higher
    (`mask >> 5 ≠ 0`), the gate rejects with `invalidInstructionData` and leaves VM state untouched. -/
theorem config_rejects_unknown_bits (ixPtr : Ptr) (s : SvmState)
    (h : s.readU32 ixPtr >>> 5 ≠ 0) :
    SolanaM.runEntry (processConfig ixPtr) s = (Err.invalidInstructionData, s) := by
  rw [config_run_norm]
  have : (s.readU32 ixPtr >>> 5 == 0) = false := by rw [beq_eq_false_iff_ne]; exact h
  rw [this]; simp

/-- THEOREM 2 (lone priority-fee half rejected): if the low two bits are `01` or `10`,
    the gate rejects with `invalidInstructionData`, regardless of the high bits. -/
theorem config_rejects_half_fee (ixPtr : Ptr) (s : SvmState)
    (h : s.readU32 ixPtr &&& 3 = 1 ∨ s.readU32 ixPtr &&& 3 = 2) :
    SolanaM.runEntry (processConfig ixPtr) s = (Err.invalidInstructionData, s) := by
  rw [config_run_norm]
  have h2 : ((s.readU32 ixPtr &&& 3 == 1) || (s.readU32 ixPtr &&& 3 == 2)) = true := by
    rcases h with h | h <;> simp [h]
  by_cases h1 : (s.readU32 ixPtr >>> 5 == 0) = true <;> simp [h1, h2]

/-- THEOREM 3 (valid mask accepted): a mask with no high bits (`mask >> 5 = 0`) and low two
    bits in `{00, 11}` is accepted (`code = 0`) and leaves VM state untouched. -/
theorem config_accepts_valid (ixPtr : Ptr) (s : SvmState)
    (hhi : s.readU32 ixPtr >>> 5 = 0)
    (hlo : s.readU32 ixPtr &&& 3 = 0 ∨ s.readU32 ixPtr &&& 3 = 3) :
    SolanaM.runEntry (processConfig ixPtr) s = (0, s) := by
  rw [config_run_norm]
  have h1 : (s.readU32 ixPtr >>> 5 == 0) = true := by rw [hhi]; rfl
  have h2 : ((s.readU32 ixPtr &&& 3 == 1) || (s.readU32 ixPtr &&& 3 == 2)) = false := by
    rcases hlo with h | h <;> simp [h]
  rw [h1, h2]; simp

/-- THEOREM 4 (exact acceptance characterisation): the gate accepts (`code = 0`, state untouched)
    **iff** the mask has no bit at position 5 or higher and its low two bits are `00` or `11`. -/
theorem config_accepts_iff (ixPtr : Ptr) (s : SvmState) :
    SolanaM.runEntry (processConfig ixPtr) s = (0, s) ↔
      (s.readU32 ixPtr >>> 5 = 0 ∧
        (s.readU32 ixPtr &&& 3 = 0 ∨ s.readU32 ixPtr &&& 3 = 3)) := by
  constructor
  · intro hacc
    refine ⟨?_, ?_⟩
    · -- No high bit: otherwise the first guard would have rejected.
      by_cases hhi : s.readU32 ixPtr >>> 5 = 0
      · exact hhi
      · rw [config_rejects_unknown_bits ixPtr s hhi, Prod.mk.injEq] at hacc
        exact absurd hacc.1 (by decide)
    · -- Low two bits in {00,11}: the only other possibilities (01,10) are rejected.
      rcases low_two_bits (s.readU32 ixPtr) with h | h | h | h
      · exact Or.inl h
      · rw [config_rejects_half_fee ixPtr s (Or.inl h), Prod.mk.injEq] at hacc
        exact absurd hacc.1 (by decide)
      · rw [config_rejects_half_fee ixPtr s (Or.inr h), Prod.mk.injEq] at hacc
        exact absurd hacc.1 (by decide)
      · exact Or.inr h
  · intro ⟨hhi, hlo⟩
    exact config_accepts_valid ixPtr s hhi hlo

#print axioms config_run_norm
#print axioms config_rejects_unknown_bits
#print axioms config_rejects_half_fee
#print axioms config_accepts_valid
#print axioms config_accepts_iff

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "Examples.ConfigMaskGate.")

end Examples.ConfigMaskGate
