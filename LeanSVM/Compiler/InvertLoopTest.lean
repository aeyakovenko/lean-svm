import LeanSVM.Compiler.OptimizeEndToEnd

/-! `invertLoop?` puts the test of a loop at its end, and `checkInlineTestStep` accepts that step only. -/

set_option autoImplicit false

namespace LeanSVM.Compiler.InvertLoopTest
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs

private def tick : Stmt := .syscall none "sol_log_compute_units_" #[]

/-- Block 1 tests `v2`, block 2 is the loop, block 3 the exit. `arg` is what block 1 passes to block 2,
    `param` what block 2 calls it, `v` what block 2 reads and `back` how it ends. -/
private def loop (arg param : Array VReg) (v : VReg) (back : Term) (exit : VReg := 0) : Func :=
  { name := "f", params := #[0], nextVReg := 5, blocks := #[
      { id := 0, stmts := #[.constImm 1 9], term := .jmp 1 #[1] },
      { id := 1, params := #[2], term := .brCmpImm .ne 2 0 2 arg 3 #[] },
      { id := 2, params := param, stmts := #[tick, .binImm .add64 3 v (-1)], term := back },
      { id := 3, term := .ret exit }] }

/-- The loop as the source has it, with its test at the top. -/
private def top := loop #[] #[] 2 (.jmp 1 #[3])
/-- The same loop, with the parameter `v4` in place of `v2` in block 2. -/
private def renamed := loop #[2] #[4] 4 (.jmp 1 #[3])
private def bottom := loop #[2] #[4] 4 (.brCmpImm .ne 3 0 2 #[3] 3 #[])

example : checkInlineTestStep renamed bottom [2] = true := by decide

/-- Block 2 reads `v2`, which the new branch does not set: refused, whatever the certificate says. -/
example : checkInlineTestStep top (loop #[] #[] 2 (.brCmpImm .ne 3 0 2 #[] 3 #[])) [2] = false ∧
    checkInlineTestStep top (loop #[] #[] 2 (.brCmpImm .ne 3 0 2 #[] 3 #[])) [] = false := by decide

/-- The exit reads `v2`: refused as well. -/
example : checkInlineTestStep (loop #[2] #[4] 4 (.jmp 1 #[3]) 2)
    (loop #[2] #[4] 4 (.brCmpImm .ne 3 0 2 #[3] 3 #[]) 2) [2] = false := by decide

/-- Another condition, the targets exchanged, or the value of the round before are refused. -/
example : checkInlineTestStep renamed (loop #[2] #[4] 4 (.brCmpImm .eq 3 0 2 #[3] 3 #[])) [2] = false ∧
    checkInlineTestStep renamed (loop #[2] #[4] 4 (.brCmpImm .ne 3 0 3 #[] 2 #[3])) [2] = false ∧
    checkInlineTestStep renamed (loop #[2] #[4] 4 (.brCmpImm .ne 4 0 2 #[3] 3 #[])) [2] = false ∧
    checkInlineTestStep renamed (loop #[2] #[4] 4 (.brCmpImm .ne 3 0 2 #[4] 3 #[])) [2] = false := by decide

/-- A parameter that a block reads is not one that may be added. -/
example : checkAddParamsStep top (loop #[2] #[4] 2 (.jmp 1 #[3])) [0, 1, 2, 3] = true ∧
    checkAddParamsStep top renamed [0, 1, 2, 3] = false := by decide

/-- Whether the loop block of the optimized function takes the branch itself. -/
private def testsAtTheEnd (f : Func) : Bool :=
  (optimizeFunc f).blocks.any fun b => b.id == 2 && b.term matches .brCmpImm ..

-- The loop has no jump left, and every step is accepted.
#guard testsAtTheEnd top
#guard ((optimizeFuncWithTrace top).2.map (·.kind)).contains .inlineTest
#guard (optimizeFuncWithTrace top).2.all validateOptStep

/-- Block 2 still reads `v2` after it computed `v3`: the two need a register each, and the loop stays. -/
private def notInPlace : Func :=
  { top with blocks := top.blocks.map fun b =>
      if b.id == 2 then { b with stmts := b.stmts.push (.syscall none "sol_log_64_" #[2, 2, 2, 2, 2]) } else b }

#guard !testsAtTheEnd notInPlace
#guard !((optimizeFuncWithTrace notInPlace).2.map (·.kind)).contains .inlineTest

end LeanSVM.Compiler.InvertLoopTest
