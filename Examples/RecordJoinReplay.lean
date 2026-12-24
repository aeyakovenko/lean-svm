import LeanSVM
import LeanSVM.Compiler.LowerControl

/-!
Certification regression for lean-svm#231: a join point that takes a record. The register for each field
must be the one the jump passes for that field.
-/

set_option autoImplicit false

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerCertificate

namespace Examples.RecordJoinReplay

/-- A two-field record parameter takes its two registers, in order. -/
def pair : List VarRep := [.ctorTag 0 [.reg 1, .reg 2]]

example : LowerControl.joinFields pair [1, 2] [7, 8] = some [.ctorTag 0 [.reg 7, .reg 8]] := by decide
example : LowerControl.joinFields pair [2, 1] [8, 7] = none := by decide     -- fields swapped in the block
example : LowerControl.joinFields pair [1] [7] = none := by decide           -- a register short
example : LowerControl.joinFields pair [1, 2, 3] [7, 8, 9] = none := by decide  -- a register over
example : LowerControl.joinFields [.ctorTag 0 [.reg 1, .boolReg 2]] [1, 2] [7, 8] =
    some [.ctorTag 0 [.reg 7, .boolReg 8]] := by decide
example : LowerControl.joinFields [.ctorTag 0 [.ctorTag 0 [.reg 1], .erased, .reg 2]] [1, 2] [7, 8] =
    some [.ctorTag 0 [.ctorTag 0 [.reg 7], .erased, .reg 8]] := by decide

/-- A jump must pass that very record. -/
def passed : List VarRep := [.ctorTag 0 [.reg 7, .reg 8]]

example : LowerLayout.checkFields [(1, .ctorTag 0 [.reg 7, .reg 8])] [.var 1] passed = true := by decide
example : LowerLayout.checkFields [(1, .ctorTag 0 [.reg 8, .reg 7])] [.var 1] passed = false := by decide
example : LowerLayout.checkFields [(1, .ctorTag 1 [.reg 7, .reg 8])] [.var 1] passed = false := by decide
example : LowerLayout.checkFields [(1, .ctorTag 0 [.reg 7])] [.var 1] passed = false := by decide

/-- Two records of one shape may not change places. -/
def two : List VarRep := [.ctorTag 0 [.reg 1, .reg 2], .ctorTag 0 [.reg 3, .reg 4]]

example : (LowerControl.joinFields two [1, 2, 3, 4] [5, 6, 7, 8]).isSome := by decide
example : LowerControl.joinFields two [3, 4, 1, 2] [7, 8, 5, 6] = none := by decide
example : LowerLayout.checkFields [(1, .ctorTag 0 [.reg 5, .reg 6]), (2, .ctorTag 0 [.reg 7, .reg 8])]
    [.var 2, .var 1] [.ctorTag 0 [.reg 5, .reg 6], .ctorTag 0 [.reg 7, .reg 8]] = false := by decide

end Examples.RecordJoinReplay
