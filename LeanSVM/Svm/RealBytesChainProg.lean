/-
  LeanSVM.Svm.RealBytesChainProg (`lean-svm#127`):
  Real multi-opcode, looping, clamping, account-writing cursor-scratch Solana entrypoints
  using the genuine Agave serialized account ABI layout:
  - `input + 0`  : `numAccounts : UInt64`
  - `input + 88` : Account 0 `dataLen : UInt64` (`slot0 + ABI.accDataLenOffset`)
  - `input + 96` : Account 0 `data[0..7]` (`op : UInt64`)
  - `input + 104`: Account 0 `data[8..15]` (`arg : UInt64`)
  - `input + 112`: Account 0 `data[16..23]` (`out : UInt64`, written back)

  Also includes compact fixtures for `CertDump`:
  - `helperCertFixtureEntry`: calls a `@[noinline]` helper (`helpers.size = 1`) for P1.1
    6-component `HelperReplayChain` verification.
  - `clockCertFixtureEntry`: calls `getClock` (`sol_get_clock_sysvar`) for P1.2 Tier 2
    `HostSafeCert` verification.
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

/-- Real Solana-ABI multi-opcode cursor-scratch entrypoint modeled after `Percolator.Matcher`:
    - Header check: fails with `1` if `numAccounts == 0`.
    - Account 0 data-length check: fails with `2` if `acc0.dataLen < 24` (`input + 88`).
    - Reads `op := acc0.data[0..7]` (`input + 96`) and `arg := acc0.data[8..15]` (`input + 104`):
      * `op == 0`: clamps `arg ≤ 4`, runs `accumLegs clamped 0`, writes total to `input + 112`.
      * `op == 1`: clamps `arg ≤ 100`, writes clamped value to `input + 112`.
      * otherwise: fails with `3`. -/
def miniMatcherEntry : Ptr → SolanaM Unit := fun input => do
  let n ← rawLoadU64 input
  if n == 0 then
    SolanaM.fail 1
  else
    let dlen ← rawLoadU64 (input + 88)
    if dlen < 24 then
      SolanaM.fail 2
    else
      let op ← rawLoadU64 (input + 96)
      let arg ← rawLoadU64 (input + 104)
      if op == 0 then
        let clamped := if arg ≤ 4 then arg else 4
        let total := accumLegs clamped 0
        rawStoreU64 (input + 112) total
        pure ()
      else if op == 1 then
        let clamped := if arg ≤ 100 then arg else 100
        rawStoreU64 (input + 112) clamped
        pure ()
      else
        SolanaM.fail 3

/-- Non-inlined helper used to exercise `CertDump` 6-component `HelperReplayChain` (P1.1). -/
@[noinline]
def helperAddTen (x : UInt64) : UInt64 :=
  x + 10

/-- Multi-function entrypoint with 1 helper (`optProg.helpers.size = 1`) for `CertDump` P1.1. -/
def helperCertFixtureEntry : Ptr → SolanaM Unit := fun input => do
  let n ← rawLoadU64 input
  if n == 0 then
    SolanaM.fail 1
  else
    let dlen ← rawLoadU64 (input + 88)
    if dlen < 16 then
      SolanaM.fail 2
    else
      let v ← rawLoadU64 (input + 96)
      let out := helperAddTen v
      rawStoreU64 (input + 104) out
      pure ()

/-- Tier 2 (`checkHostSafeStatic`) entrypoint calling `sol_get_clock_sysvar` for `CertDump` P1.2. -/
def clockCertFixtureEntry : Ptr → SolanaM Unit := fun input => do
  let n ← rawLoadU64 input
  if n == 0 then
    SolanaM.fail 1
  else
    let dlen ← rawLoadU64 (input + 88)
    if dlen < 8 then
      SolanaM.fail 2
    else
      let buf ← rawStackAlloc 40
      let _ ← getClock buf
      let slot ← rawLoadU64 buf
      rawStoreU64 (input + 96) slot
      pure ()

end LeanSVM.Svm.RealBytesChainProg
