/-
  LeanSVM.Svm.RealBytesChainProg (`lean-svm#127`):
  Real multi-opcode, looping, clamping, account-writing cursor-scratch Solana entrypoint
  modeled after `Percolator.Matcher` (account header check, multi-opcode dispatch,
  multi-leg bounded loop, arithmetic clamp, account memory writeback, 0 syscalls,
  0 `rawStackAlloc`). Compiled through the real `lean-svm` strict certification pipeline
  and certified end-to-end to `LeanSVM.Svm.ChainRefines` in `RealBytesChainTest.lean`.
-/
import LeanSVM.Runtime

set_option autoImplicit false

namespace LeanSVM.Svm.RealBytesChainProg

open LeanSVM

/-- Bounded multi-leg accumulation loop (adds `10` per leg for `rem` iterations). -/
def accumLegs (rem : UInt64) (acc : UInt64) : UInt64 :=
  if h : rem = 0 then acc
  else accumLegs (rem - 1) (acc + 10)
termination_by rem.toNat
decreasing_by
  have hNe : rem.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp hz)
  have hPos : 0 < rem.toNat := Nat.pos_of_ne_zero hNe
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  omega

/-- Real multi-opcode cursor-scratch entrypoint modeled after `Percolator.Matcher`:
    - Header check: fails with non-zero error code `1` if `numAccounts == 0`.
    - Reads opcode `op` at `input + 8` and parameter `arg` at `input + 16`:
      * `op == 0`: clamps `arg` to `≤ 4`, runs multi-leg loop `accumLegs clamped 0`,
        writes total to `input + 16`.
      * `op == 1`: clamps `arg` to `≤ 100`, writes clamped value to `input + 16`.
      * otherwise: fails with non-zero error code `2`. -/
def miniMatcherEntry : Ptr → SolanaM Unit := fun input => do
  let n ← rawLoadU64 input
  if n == 0 then
    SolanaM.fail 1
  else
    let op ← rawLoadU64 (input + 8)
    let arg ← rawLoadU64 (input + 16)
    if op == 0 then
      let clamped := if arg ≤ 4 then arg else 4
      let total := accumLegs clamped 0
      rawStoreU64 (input + 16) total
      pure ()
    else if op == 1 then
      let clamped := if arg ≤ 100 then arg else 100
      rawStoreU64 (input + 16) clamped
      pure ()
    else
      SolanaM.fail 2

end LeanSVM.Svm.RealBytesChainProg
