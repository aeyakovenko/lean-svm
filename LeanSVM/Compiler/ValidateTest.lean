import LeanSVM.Compiler.Validate

/-!
A program in which a block that the compiler marks as impossible can be reached is refused (lean-svm#173).
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.ValidateTest

def fn (blocks : Array Block) : Func := { name := "f", params := #[0], blocks }

/-- No block jumps to the impossible one: the kernel can compute it. -/
example : checkNoReachableUnreach (fn #[{ id := 0, term := .ret 0 }, { id := 1 }]) = true := by decide

/-- The first block jumps to it. -/
def reached : Func := fn #[{ id := 0, term := .jmp 1 #[] }, { id := 1 }]

/-- Only a block that cannot be reached itself jumps to it. -/
def jumpedTo : Func := fn #[{ id := 0, term := .ret 0 }, { id := 1 }, { id := 2, term := .jmp 1 #[] }]

#guard !checkNoReachableUnreach reached

#guard checkNoReachableUnreach jumpedTo

#guard !checkNoReachableUnreach (fn #[{ id := 0 }])

end LeanSVM.Compiler.ValidateTest
