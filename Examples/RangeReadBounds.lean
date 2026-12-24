/-
  Examples.RangeReadBounds
  Kernel-checked read-bounds VC on compiled handlers that index an account by a loop counter
  (`aeyakovenko/lean-svm#136`).

  The checker takes the bound on the index from the handler's own tests: `count ≤ limit`, then
  `i < count`.  Each account handler is certified at the largest `limit` that fits the 272 bytes it
  asks for, and rejected at one more.  Rows of instruction data are bounded by the count the
  handler checks against `ix_len`.  A countdown loop keeps `offset + 8 * words` below a constant.
-/
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Compiler.DataLenBoundsCertify
import LeanSVM.Compiler.LowerTraceToExpr

set_option autoImplicit false

namespace Examples.RangeReadBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.DataLenBounds

private theorem up {i count : UInt64} (h : i < count) :
    count.toNat - (i + 1).toNat < count.toNat - i.toNat := by
  have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    have := count.toNat_lt
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Find `key` among the `count` words from byte 208 of the data at `d`. -/
@[noinline] def lookup (d : Ptr) (key i count : UInt64) : SolanaM Unit := do
  if h : i < count then
    if (← loadU64 d (208 + i * 8)) == key then return ()
    else lookup d key (i + 1) count
  else SolanaM.fail Err.invalidAccountData
termination_by count.toNat - i.toNat
decreasing_by exact up h

/-- Write entry `j`, two words from byte 16. -/
@[noinline] def put (d : Ptr) (j : UInt64) : SolanaM Unit := do
  storeU64 d (16 + j * 16) j
  storeU64 d (24 + j * 16) j

/-- Write the entries from `j` up to `count`. -/
def fill (d : Ptr) (j count : UInt64) : SolanaM Unit := do
  if h : j < count then
    put d j
    fill d (j + 1) count
termination_by count.toNat - j.toNat
decreasing_by exact up h

/-- Read the first and last word of row `j` of `count`, where a row is 48 bytes, from byte 16.
    `count` is a parameter so that the call can pass on that `j` is below it. -/
@[noinline] def row (ix : Ptr) (j count : UInt64) : SolanaM Unit := do
  SolanaM.require (count != 0) Err.invalidInstructionData
  let item := ix + 16 + j * 48
  SolanaM.require ((← loadU8 item 0) == 0) Err.invalidInstructionData
  SolanaM.require ((← loadU64 item 40) == 0) Err.invalidInstructionData

/-- Read the rows from `j` up to `count`. -/
def rows (ix : Ptr) (j count : UInt64) : SolanaM Unit := do
  if h : j < count then
    row ix j count
    rows ix (j + 1) count
termination_by count.toNat - j.toNat
decreasing_by exact up h

/-- The first byte of the instruction data behind the accounts is the number of rows. -/
@[inline] def withRows (stride : UInt64) (input : Ptr) (body : Ptr → UInt64 → SolanaM Unit) :
    SolanaM Unit := do
  let n ← loadU64 input 0
  let second ← AccountView.nextCursor (input + 8)
  let afterAccounts ← Input.skipAccounts second (n - 1)
  let len ← loadU64 afterAccounts 0
  SolanaM.require (len >= 16) Err.invalidInstructionData
  let ix := afterAccounts + 8
  let count := (← loadU8 ix 0).toUInt64
  SolanaM.require (count <= 8) Err.invalidInstructionData
  SolanaM.require (16 + count * stride <= len) Err.invalidInstructionData
  body ix count

def rows48 (input : Ptr) : SolanaM Unit := withRows 48 input fun ix n => rows ix 0 n

/-- The length check allows 40 bytes for a row of 48. -/
def rows40 (input : Ptr) : SolanaM Unit := withRows 40 input fun ix n => rows ix 0 n

/-- One row past the last. -/
def rows48Past (input : Ptr) : SolanaM Unit := withRows 48 input fun ix n => rows ix 0 (n + 1)

@[inline] def withCount (limit : UInt64) (input : Ptr) (body : Ptr → UInt64 → SolanaM Unit) :
    SolanaM Unit := do
  SolanaM.require (decide ((← loadU64 input 88) >= 272)) Err.accountDataTooSmall
  let d := input + 96
  let count := (← loadU8 d 0).toUInt64
  SolanaM.require (count <= limit) Err.invalidAccountData
  body d count

def lookup8 (input : Ptr) : SolanaM Unit := withCount 8 input fun d n => lookup d 7 0 n
def lookup9 (input : Ptr) : SolanaM Unit := withCount 9 input fun d n => lookup d 7 0 n
/-- One past the last word: `i ≤ count`. -/
def lookup8Past (input : Ptr) : SolanaM Unit := withCount 8 input fun d n => lookup d 7 0 (n + 1)
def fill16 (input : Ptr) : SolanaM Unit := withCount 16 input fun d n => fill d 0 n
def fill17 (input : Ptr) : SolanaM Unit := withCount 17 input fun d n => fill d 0 n

/-- `CPI.zeroWords` counts the words down while the offset goes up: 32 words from byte 16 end at
    272, 33 do not fit. -/
@[inline] def wipe (words : UInt64) (input : Ptr) : SolanaM Unit := do
  SolanaM.require (decide ((← loadU64 input 88) >= 272)) Err.accountDataTooSmall
  CPI.zeroWords (input + 96 + 16) 0 words

def wipe32 (input : Ptr) : SolanaM Unit := wipe 32 input
def wipe33 (input : Ptr) : SolanaM Unit := wipe 33 input

open Lean Elab Command in
run_cmd do
  for (src, name) in [(``lookup8, `lookup8Prog), (``lookup9, `lookup9Prog),
      (``lookup8Past, `lookup8PastProg), (``fill16, `fill16Prog), (``fill17, `fill17Prog),
      (``rows48, `rows48Prog), (``rows40, `rows40Prog), (``rows48Past, `rows48PastProg),
      (``wipe32, `wipe32Prog), (``wipe33, `wipe33Prog)] do
    match diagnoseStrict (← getEnv) src {} with
    | .error err => throwError "compiling {src} failed: {repr err}"
    | .ok res =>
      liftTermElabM <| addDecl <| .defnDecl
        { name := `Examples.RangeReadBounds ++ name
          levelParams := []
          type := mkConst ``LeanSVM.Compiler.Program
          value := toExpr res.optProg
          hints := .abbrev
          safety := .safe }

theorem lookup8_certified : (certifyReadBounds lookup8Prog).isSome = true := by
  decide +kernel

theorem lookup9_rejected : certifyReadBounds lookup9Prog = none := by
  decide +kernel

theorem lookup8Past_rejected : certifyReadBounds lookup8PastProg = none := by
  decide +kernel

theorem fill16_certified : (certifyReadBounds fill16Prog).isSome = true := by
  decide +kernel

theorem fill17_rejected : certifyReadBounds fill17Prog = none := by
  decide +kernel

theorem rows48_certified : (certifyReadBounds rows48Prog).isSome = true := by
  decide +kernel

theorem rows40_rejected : certifyReadBounds rows40Prog = none := by
  decide +kernel

theorem rows48Past_rejected : certifyReadBounds rows48PastProg = none := by
  decide +kernel

theorem wipe32_certified : (certifyReadBounds wipe32Prog).isSome = true := by
  decide +kernel

theorem wipe33_rejected : certifyReadBounds wipe33Prog = none := by
  decide +kernel

end Examples.RangeReadBounds
