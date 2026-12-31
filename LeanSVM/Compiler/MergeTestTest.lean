import LeanSVM.Compiler.OptimizeEndToEnd

/-! `mergeTestPass` moves the test of a join into the join, so `jumpThreadPass` can thread its edges. -/

set_option autoImplicit false

namespace LeanSVM.Compiler.MergeTestTest
open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs

private def tick : Stmt := .syscall none "sol_log_compute_units_" #[]

/-- `if a != b then false else c == d`, joined in block 3 and tested in block 4: `pubkeyEq` in short.
    `join` is how block 3 ends, `other` how block 5 ends. -/
private def fn (join : Term) (other : Term := .ret 1) : Func :=
  { name := "f", params := #[0, 1, 2, 3], nextVReg := 9, blocks := #[
      { id := 0, term := .brCmp .ne 0 1 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 4 0], term := .jmp 3 #[4] },
      { id := 2, stmts := #[.cmp .eq 5 2 3], term := .jmp 3 #[5] },
      { id := 3, params := #[6], term := join },
      { id := 4, term := .brCmpImm .eq 6 0 5 #[] 6 #[] },
      { id := 5, stmts := #[tick], term := other },
      { id := 6, stmts := #[tick], term := .ret 0 }] }

private def split := fn (.jmp 4 #[])
private def merged := fn (.brCmpImm .eq 6 0 5 #[] 6 #[])

example : checkInlineTestStep split merged [] = true := by decide

/-- Another condition, or the targets exchanged, are refused. -/
example : checkInlineTestStep split (fn (.brCmpImm .ne 6 0 5 #[] 6 #[])) [] = false ∧
    checkInlineTestStep split (fn (.brCmpImm .eq 6 0 6 #[] 5 #[])) [] = false := by decide

/-- How often the optimized function makes a 0/1 value of a comparison. -/
private def flags (f : Func) : Nat :=
  (optimizeFunc f).blocks.foldl (fun n b => n + (b.stmts.filter (· matches .cmp ..)).size) 0

-- Both comparisons branch where they are made, and every step is accepted.
#guard flags split == 0
#guard ((optimizeFuncWithTrace split).2.map (·.kind)).contains .inlineTest
#guard (optimizeFuncWithTrace split).2.all validateOptStep

-- A second jump to the test: it stays in its own block.
private def shared := fn (.jmp 4 #[]) (.brCmp .eq 0 2 4 #[] 6 #[])
#guard !((optimizeFuncWithTrace shared).2.map (·.kind)).contains .inlineTest

end LeanSVM.Compiler.MergeTestTest
