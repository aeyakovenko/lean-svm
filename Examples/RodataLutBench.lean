/-
  Examples.RodataLutBench
  End-to-end LiteSVM regression & benchmark comparing static `.rodata` lookup tables
  (`rodataGetU8`, `rodataGetU16`, `rodataGetU64`) against a 128-entry `if`/`match` branch tree,
  certified end-to-end with `--certify`.

  Accounts:
    0. `[writable]` Output buffer account (`dataLen == 32`, owned by this program)

  Entrypoints:
    - `entrypoint` (`rodata_lut.so`): unmasked dynamic `idx : UInt64` lookup in 128-entry
      `.rodata` table `lut128`; returns exact `lutVal idx` for `idx < 128` and `0` for OOB `idx >= 128`.
    - `maskedEntry` (`rodata_lut_masked.so`): masked `(idx &&& 127)` lookup in `lut128`;
      `VRange` interval analysis proves `0 <= (idx &&& 127) < 128` and folds away the bounds check.
    - `branchTreeEntry` (`branch_lut.so`): equivalent 128-entry `if`/`match` branch-tree baseline.
    - `widthsEntry` (`rodata_lut_widths.so`): multi-width `.rodata` alignment & OOB regression
      exercising `1->2` and `2->8` alignment padding (`log "abcd"` + 5-byte `tblU8` + `tblU16` + `lut128` + empty `#[]`).
-/
import LeanSVM
import LeanSVM.Verify

open LeanSVM

namespace Examples.RodataLutBench

@[inline] def lutVal (i : UInt64) : UInt64 :=
  ((i + 1) * 0x9E3779B97F4A7C15) ^^^ (i * 0x100000001B3)

/-- Compile-time 128-entry `UInt64` lookup table lowered to 8-byte-aligned `.rodata`. -/
def lut128 : Array UInt64 :=
  Array.ofFn (n := 128) fun i => lutVal i.val.toUInt64

/-- Compile-time `UInt8` byte table placed directly after an odd-length string in `.rodata`. -/
def tblU8 : ByteArray :=
  ByteArray.mk #[0x12, 0x34, 0x56, 0x78, 0x9A]

/-- Compile-time `UInt16` table requiring 2-byte alignment padding after uneven `.rodata` entries. -/
def tblU16 : Array UInt16 :=
  #[0x1122, 0x3344, 0x5566, 0x7788]

open Lean in
/-- Depth-`d` `if idx < mid` tree over `[lo, lo + 16·2^d)` ending in 16-way literal `match` leaves. -/
private def lutTree (i : Term) (lo : Nat) : Nat → MacroM Term
  | 0 => do
    let alts ← (List.range' lo 16).toArray.mapM fun k =>
      `(Parser.Term.matchAltExpr| | $(quote k) => $(quote (lutVal k.toUInt64).toNat))
    `(match $i:term with $alts:matchAlt* | _ => 0)
  | d + 1 => do
    let mid := lo + 16 * 2 ^ d
    let (l, r) := (← lutTree i lo d, ← lutTree i mid d)
    `(if $i < $(quote mid) then $l else $r)

local macro "lut_tree% " i:term : term => lutTree i 0 3

/-- Equivalent 128-entry `if`/`match` branch tree (macro-generated, no `.rodata`). -/
@[inline] def branchLut128 (idx : UInt64) : UInt64 := lut_tree% idx

@[inline] private def parseAndLoadIdx (input : Ptr) : SolanaM (AccountView × UInt64) := do
  let (outAcc, ix, progId) ← Input.parse1 input
  let writable ← AccountView.isWritable outAcc
  SolanaM.require writable Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr outAcc) progId
  SolanaM.require owned Err.illegalOwner
  let dlen ← AccountView.dataLen outAcc
  SolanaM.require (dlen == 32) Err.invalidAccountData
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  let idx ← loadU64 ix.ptr 0
  pure (outAcc, idx)

/-- Dynamic `.rodata` 128-entry `UInt64` LUT entrypoint (bounds-checked; OOB `idx >= 128` returns `0`). -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (outAcc, idx) ← parseAndLoadIdx input
  AccountView.writeDataU64 outAcc 0 (rodataGetU64 lut128 idx)

/-- Masked `.rodata` 128-entry `UInt64` LUT entrypoint (`idx &&& 127` lets `VRange` eliminate the bounds check). -/
def maskedEntry (input : Ptr) : SolanaM Unit := do
  let (outAcc, idx) ← parseAndLoadIdx input
  AccountView.writeDataU64 outAcc 0 (rodataGetU64 lut128 (idx &&& 127))

/-- Equivalent 128-entry `if`/`match` branch tree baseline. -/
def branchTreeEntry (input : Ptr) : SolanaM Unit := do
  let (outAcc, idx) ← parseAndLoadIdx input
  AccountView.writeDataU64 outAcc 0 (branchLut128 idx)

/-- Multi-width `.rodata` alignment & OOB verification entrypoint (`log "abcd"` + `u8` (5B -> 9) + `u16` (pad 1B -> 10..18) + `u64` (pad 6B -> 24..1048) + empty `#[]`). -/
def widthsEntry (input : Ptr) : SolanaM Unit := do
  let (outAcc, idx) ← parseAndLoadIdx input
  log "abcd"
  AccountView.writeDataU64 outAcc 0  (rodataGetU8  tblU8  idx).toUInt64
  AccountView.writeDataU64 outAcc 8  (rodataGetU16 tblU16 idx).toUInt64
  AccountView.writeDataU64 outAcc 16 (rodataGetU64 lut128 idx)
  AccountView.writeDataU64 outAcc 24 (rodataGetU64 #[] idx)

/-! ### Kernel-Checked Parity Theorems (Zero `sorry`, Zero Custom Axioms) -/

theorem rodataGetU64_lut128_eq_lutVal : ∀ i < 128, rodataGetU64 lut128 i.toUInt64 = lutVal i.toUInt64 := by decide +kernel

theorem branchLut128_eq_lutVal : ∀ i < 128, branchLut128 i.toUInt64 = lutVal i.toUInt64 := by decide +kernel

/-- OOB indices (and the empty table) return `0`. -/
theorem rodataLut_oob_returns_zero : rodataGetU64 lut128 128 = 0 ∧ rodataGetU64 lut128 0xFFFFFFFFFFFFFFFF = 0 ∧
    rodataGetU8 tblU8 5 = 0 ∧ rodataGetU16 tblU16 4 = 0 ∧ rodataGetU64 #[] 0 = 0 := by decide +kernel

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.RodataLutBench.")

end Examples.RodataLutBench
