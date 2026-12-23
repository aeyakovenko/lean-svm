import LeanSVM
import LeanSVM.Compiler.LowerControl

/-!
Certification regression for lean-svm#233 (`||` in `require`) and lean-svm#218 (a record chosen by an `if`).

The two sides of `||` share the rest of the handler as a join, and one parameter of that join is `()`. A
record chosen by an `if` and used afterwards is chosen field by field with `Math.select64`.
-/

set_option autoImplicit false

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerCertificate

namespace Examples.JoinConstantReplay

structure Pair where
  (first second : UInt64)

@[inline] def load (p : Ptr) : SolanaM Pair := return ⟨← loadU64 p 0, ← loadU64 p 8⟩

def entry (input : Ptr) : SolanaM Unit := do
  let a ← load input
  let b ← load (input + 16)
  let k ← loadU64 input 32
  SolanaM.require (k == 0 || a.first ≤ a.second) Err.invalidArgument
  let x : Pair := ⟨Math.select64 (k == 0) a.first b.first, Math.select64 (k == 0) a.second b.second⟩
  SolanaM.require (x.first ≤ x.second || k == 1) Err.invalidArgument
  storeU64 input 40 x.first
  storeU64 input 48 x.second

/-- A parameter with no register is accepted only for a jump that passes that very constant. -/
example : LowerLayout.checkFields [(1, .ctorTag 0 [])] [.var 1] [.ctorTag 0 []] = true := by decide
example : LowerLayout.checkFields [(1, .ctorTag 1 [])] [.var 1] [.ctorTag 0 []] = false := by decide
example : LowerLayout.checkFields [(1, .boolReg 6)] [.var 1] [.ctorTag 0 []] = false := by decide

/-- It takes no register, and no other constant passes for it. -/
example : LowerControl.joinFields [.ctorTag 0 []] [] [] = some [.ctorTag 0 []] := by decide
example : LowerControl.joinFields [.ctorTag 0 []] [6] [6] = none := by decide

end Examples.JoinConstantReplay
