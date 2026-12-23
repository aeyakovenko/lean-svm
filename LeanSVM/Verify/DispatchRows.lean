import LeanSVM.Input

/-!
The router on the first data byte, and `exactly`, which refuses extra accounts. The router is apart from
`CheckedDispatch`, which has the theorems about it, so that an audited deployment can use it. To compile it, give each
row its own `DslGenericEntry.dsl_entry` definition and take `unroll_entry (dispatchRows rows bad input)` as the entry
point. `DispatchCertTest` certifies such a program.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.CheckedDispatch
open LeanSVM LeanSVM.Input

abbrev OpcodeRows := List (UInt8 × (Ptr → SolanaM Unit))

/-- The handler of the first row with tag `op`, else error `bad`. Written by recursion on the rows so that
`unroll_entry` turns it into a chain of comparisons. -/
def selectOp : OpcodeRows → UInt64 → UInt8 → Ptr → SolanaM Unit
  | [], bad, _, _ => SolanaM.fail bad
  | row :: rows, bad, op, input => if op == row.1 then row.2 input else selectOp rows bad op input

/-- Run `entry` only if the instruction passes exactly `n` accounts. Any other number is refused before `entry` starts,
and nothing but the number is read: too few with `notEnoughAccountKeys`, too many with `tooMany`. An account that is
passed twice counts twice. For a declared handler write `dsl_entry exactly h clock dupErr input`. -/
@[inline] def exactly (n : Nat) (entry : Ptr → SolanaM Unit) (tooMany : UInt64 := Err.invalidArgument) (input : Ptr) :
    SolanaM Unit := do
  let num ← numAccounts input
  SolanaM.require (num >= UInt64.ofNat n) Err.notEnoughAccountKeys
  SolanaM.require (num <= UInt64.ofNat n) tooMany
  entry input

/-- `exactly`, with up to `more` further accounts after the `n`: refuses fewer than `n` accounts with
`notEnoughAccountKeys` and more than `n + more` with `tooMany`, and reads nothing else. For a handler whose declared
call hands further accounts on, `more` is `call.more`. -/
@[inline] def upTo (n more : Nat) (entry : Ptr → SolanaM Unit) (tooMany : UInt64 := Err.invalidArgument) (input : Ptr) :
    SolanaM Unit := do
  let num ← numAccounts input
  SolanaM.require (num >= UInt64.ofNat n) Err.notEnoughAccountKeys
  SolanaM.require (num <= UInt64.ofNat (n + more)) tooMany
  entry input

theorem upTo_zero (n : Nat) (entry : Ptr → SolanaM Unit) (tooMany : UInt64) :
    upTo n 0 entry tooMany = exactly n entry tooMany := rfl

/-- Read the first data byte and run the row with that tag. To compile it: one definition
`def h1Entry (input : Ptr) := dsl_entry h1 clock dupErr input` for each handler, rows that name those definitions,
and `unroll_entry (dispatchRows rows bad input)` as the entry point. A row that holds `h1.entry ..` itself does not
certify (`reachable .unreach`). -/
def dispatchRows (rows : OpcodeRows) (bad : UInt64) (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  selectOp rows bad op input

end LeanSVM.Verify.CheckedDispatch
