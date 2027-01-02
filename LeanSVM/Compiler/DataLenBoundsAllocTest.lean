/-
  LeanSVM.Compiler.DataLenBoundsAllocTest (lean-svm#265): what the read-bounds check accepts and refuses in programs
  with a buffer of `stackAlloc`.
-/
import LeanSVM.Compiler.DataLenBoundsCertify

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds.AllocTests

open LeanSVM.Compiler LeanSVM.Compiler.DataLenBounds

private def accepts (blocks : Array Block) (helpers : Array Func := #[]) : Bool :=
  (certifyReadBounds { entry := { name := "entry", params := #[0], blocks }, helpers, rodata := .empty }).isSome

private def straight (stmts : Array Stmt) : Array Block := #[{ id := 0, stmts, term := .ret 0 }]

/-! The last byte of a buffer, and the next one: in a store, in a load, and through a moved pointer. -/

#guard accepts (straight #[.alloc 1 16, .store .b8 1 8 0, .load .b8 2 1 8])
#guard !accepts (straight #[.alloc 1 16, .store .b8 1 9 0])
#guard !accepts (straight #[.alloc 1 16, .load .b8 2 1 9])
#guard !accepts (straight #[.alloc 1 16, .store .b8 1 (-1) 0])
#guard accepts (straight #[.alloc 1 16, .binImm .add64 2 1 8, .store .b8 2 0 0])
#guard !accepts (straight #[.alloc 1 16, .binImm .add64 2 1 9, .store .b8 2 0 0])
-- A pointer past the end may exist, as long as nothing goes through it.
#guard accepts (straight #[.alloc 1 16, .binImm .add64 2 1 17])
#guard !accepts (straight #[.alloc 1 16, .binImm .add64 2 1 17, .load .b1 3 2 (-1)])

/-! A sysvar needs room for its struct: 40 bytes of `Clock`, 24 of `Rent`. -/

#guard accepts (straight #[.alloc 1 40, .syscall none "sol_get_clock_sysvar" #[1]])
#guard !accepts (straight #[.alloc 1 39, .syscall none "sol_get_clock_sysvar" #[1]])
#guard accepts (straight #[.alloc 1 24, .syscall none "sol_get_rent_sysvar" #[1]])
#guard !accepts (straight #[.alloc 1 23, .syscall none "sol_get_rent_sysvar" #[1]])

/-! All buffers together must fit. An `alloc` on a loop has no bound. -/

#guard accepts (straight #[.alloc 1 60000, .alloc 2 60000])
#guard !accepts (straight #[.alloc 1 60000, .alloc 2 70000])

private def twice (again : BlockId) : Array Block := #[
  { id := 0, stmts := #[], term := .jmp 1 #[] },
  { id := 1, stmts := #[.alloc 1 8, .load .b8 2 0 0], term := .brCmpImm .eq 2 0 again #[] 2 #[] },
  { id := 2, stmts := #[], term := .ret 0 }]

#guard accepts (twice 2)
#guard !accepts (twice 1)

/-! A helper that fills the buffer of its caller, and one that writes past it. -/

private def fill (off : Int16) : Func :=
  { name := "fill", labelPrefix := "fill_", params := #[0],
    blocks := #[{ id := 0, stmts := #[.store .b8 0 off 0], term := .ret 0 }] }

#guard accepts (straight #[.alloc 1 16, .call none "fill_" #[1]]) #[fill 8]
#guard !accepts (straight #[.alloc 1 16, .call none "fill_" #[1]]) #[fill 9]

/-! A CPI writes into its account infos, 56 bytes each: the count of them must be known and fit. -/

private def invoke (room : Int32) (count : Stmt) : Array Block :=
  straight #[.alloc 1 40, .alloc 2 room, count, .constImm 4 0,
    .syscall none "sol_invoke_signed_c" #[1, 2, 3, 4, 4]]

#guard accepts (invoke 112 (.constImm 3 2))
#guard !accepts (invoke 111 (.constImm 3 2))
#guard !accepts (invoke 112 (.load .b8 3 0 0))
#guard accepts (invoke 0 (.constImm 3 0))

end LeanSVM.Compiler.DataLenBounds.AllocTests
