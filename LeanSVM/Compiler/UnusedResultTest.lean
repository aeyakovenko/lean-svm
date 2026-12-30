import LeanSVM.Compiler.OptimizeEndToEnd

/-! `dcePass` drops the result register of a syscall that nothing reads, and `checkDceStep` accepts that step only. -/

set_option autoImplicit false

namespace LeanSVM.Compiler.UnusedResultTest
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs

/-- `v3` is the result of the syscall. -/
private def fn (stmts : Array Stmt) (r : VReg) : Func :=
  { name := "f", params := #[0], blocks := #[{ id := 0, stmts, term := .ret r }] }

private def hash (dst? : Option VReg) : Stmt := .syscall dst? "sol_sha256" #[0, 1, 2]
private def consts : Array Stmt := #[.constImm 1 1, .constImm 2 7]

/-- Nothing reads `v3`: the register goes and the syscall stays. -/
example : checkDceStep (fn (consts.push (hash (some 3))) 1) (fn (consts.push (hash none)) 1) [0, 1, 2] = true := by
  decide

/-- The syscall itself may not go. -/
example : checkDceStep (fn (consts.push (hash (some 3))) 1) (fn consts 1) [0, 1, 2] = false := by decide

/-- `v3` is returned: the register may not go, whatever the certificate says. -/
example : checkDceStep (fn (consts.push (hash (some 3))) 3) (fn (consts.push (hash none)) 3) [0, 1, 2, 3] = false ∧
    checkDceStep (fn (consts.push (hash (some 3))) 3) (fn (consts.push (hash none)) 3) [0, 1, 2] = false := by decide

/-- Another syscall in its place is refused. -/
example : checkDceStep (fn (consts.push (hash (some 3))) 1)
    (fn (consts.push (.syscall none "sol_keccak256" #[0, 1, 2])) 1) [0, 1, 2] = false := by decide

/-- What the optimizer makes of the two programs. -/
private def resultOf (r : VReg) : List (Option VReg) :=
  (optimizeFunc (fn (consts.push (hash (some 3))) r)).blocks.toList.flatMap fun b =>
    b.stmts.toList.filterMap fun | .syscall d _ _ => some d | _ => none

#guard resultOf 1 == [none]
#guard resultOf 3 == [some 3]

end LeanSVM.Compiler.UnusedResultTest
