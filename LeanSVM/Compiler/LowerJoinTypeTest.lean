import LeanSVM.Compiler.Lower

/-! The type of a join parameter that Lean left as `lcAny` (lean-svm#244) comes from the jumps, and only when they
all pass the same one. -/

namespace LeanSVM.Compiler.LowerJoinTypeTest
open Lean Lean.Compiler.LCNF

private def jp : FVarId := ⟨`jp⟩
private def a : FVarId := ⟨`a⟩
private def b : FVarId := ⟨`b⟩
private def u64 : Expr := .const ``UInt64 []
private def u32 : Expr := .const ``UInt32 []

private def twoSides : Code .pure :=
  .cases ⟨``Bool, u64, ⟨`d⟩, #[.default (.jmp jp #[.fvar a]), .default (.jmp jp #[.fvar b])]⟩

private def shared (types : List (FVarId × Expr)) : Option Expr :=
  sharedType (jumpArgTypes jp 0 (Std.HashMap.ofList types) twoSides)

#guard shared [(a, u64), (b, u64)] == some u64
-- two types, or one unknown
#guard shared [(a, u64), (b, u32)] == none
#guard shared [(a, u64)] == none

end LeanSVM.Compiler.LowerJoinTypeTest
