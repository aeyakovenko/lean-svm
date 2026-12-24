/-
  Examples.RangeReadBounds
  Kernel-checked read-bounds VC on compiled handlers that index an account by a loop counter
  (`aeyakovenko/lean-svm#136`).

  The checker takes the bound on the index from the handler's own tests: `count ≤ limit`, then
  `i < count`.  Each handler is certified at the largest `limit` that fits the 272 bytes it asks
  for, and rejected at one more.
-/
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
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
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

open Lean Elab Command in
run_cmd do
  for (src, name) in [(``lookup8, `lookup8Prog), (``lookup9, `lookup9Prog),
      (``lookup8Past, `lookup8PastProg), (``fill16, `fill16Prog), (``fill17, `fill17Prog)] do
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

end Examples.RangeReadBounds
