import LeanSVM.Input

/-!
The router on the first data byte. It is apart from `CheckedDispatch`, which has the theorems about it, so that
an audited deployment can use it.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.CheckedDispatch
open LeanSVM LeanSVM.Input

abbrev OpcodeRows := List (UInt8 × (Ptr → SolanaM Unit))

def selectOp (rows : OpcodeRows) (bad : UInt64) (op : UInt8) (input : Ptr) : SolanaM Unit :=
  rows.foldr (fun r rest => if op == r.1 then r.2 input else rest) (SolanaM.fail bad)

def dispatchRows (rows : OpcodeRows) (bad : UInt64) (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  selectOp rows bad op input

end LeanSVM.Verify.CheckedDispatch
