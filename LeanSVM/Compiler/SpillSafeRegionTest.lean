import LeanSVM.Compiler.SpillSafe

/-!
# A helper that allocates from the cell, called from two places (stack-cell spike, step 1)

The code the lowering is to emit for `stackAlloc 40`, written by hand: read the pointer from the cell, subtract, write
it back, use the buffer.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.SpillSafeRegionTest

open LeanSVM.Compiler

def cell : UInt64 := 0x20003FFF8

/-- 40 bytes at `v3`. -/
def take : Array Stmt :=
  #[.constImm 1 cell, .load .b8 2 1 0, .binImm .add64 6 2 40, .store .b8 1 0 6, .binOp .sub64 3 1 6]

/-- `n := [cell] + 40; [cell] := n; p := cell - n`, then a word written to the buffer and read back into the input. -/
def helper : Func where
  name := "one"
  labelPrefix := "fn_1_"
  isEntry := false
  params := #[0]
  blocks := #[{ id := 0, stmts := take.append #[.constImm 4 7, .store .b8 3 0 4, .load .b8 5 3 0,
    .store .b8 0 96 5], term := .ret 5 }]
  nextVReg := 7

def entry : Func where
  name := "entry"
  params := #[0]
  blocks := #[{ id := 0, term := .ret 1,
                stmts := #[.call none "fn_1_" #[0], .call none "fn_1_" #[0], .constImm 1 0] }]
  nextVReg := 2

def program : Program := { entry, helpers := #[helper], rodata := ByteArray.empty }

/-- info: true -/
#guard_msgs in #eval (checkSpillSafety program).isNone

/-! Refused: a store one byte past the buffer, and anything but the new end written to the cell. -/

def withStmts (stmts : Array Stmt) : Program :=
  { program with helpers := #[{ helper with blocks := #[{ id := 0, stmts, term := .ret 5 }] }] }

private def allocate : Array Stmt := take.append #[.constImm 4 7, .constImm 5 0]

/-- info: true -/
#guard_msgs in #eval (checkSpillSafety (withStmts (allocate.push (.store .b8 3 32 4)))).isNone
/-- info: false -/
#guard_msgs in #eval (checkSpillSafety (withStmts (allocate.push (.store .b8 3 33 4)))).isNone
/- Into the cell: a number of the program's own, and the count without what was added. -/
/-- info: false -/
#guard_msgs in #eval (checkSpillSafety (withStmts (allocate.push (.store .b8 1 0 4)))).isNone
/-- info: false -/
#guard_msgs in #eval (checkSpillSafety (withStmts (allocate.push (.store .b8 1 0 2)))).isNone
/- A buffer whose bytes the cell does not count yet is not written. -/
/-- info: false -/
#guard_msgs in #eval (checkSpillSafety (withStmts #[.constImm 1 cell, .load .b8 2 1 0, .binImm .add64 6 2 40,
  .binOp .sub64 3 1 6, .constImm 4 7, .store .b8 3 0 4, .constImm 5 0])).isNone
/- A count read before a call that took more does not go back into the cell. -/
private def stale : Program :=
  let other : Func := { helper with name := "other", labelPrefix := "fn_2_", nextVReg := 7,
                                    blocks := #[{ id := 0, stmts := take.push (.constImm 5 0), term := .ret 5 }] }
  let p := withStmts #[.constImm 1 cell, .load .b8 2 1 0, .call none "fn_2_" #[0], .binImm .add64 6 2 40,
    .store .b8 1 0 6, .constImm 5 0]
  { p with helpers := p.helpers.push other }

/-- info: false -/
#guard_msgs in #eval (checkSpillSafety stale).isNone

/-! A buffer across calls. `new` returns 40 fresh bytes and `set` writes its second argument into its first. The
entry is accepted only if the pointer it keeps in the first buffer is still known when it reads it back. -/

private def new : Func :=
  { helper with name := "new", blocks := #[{ id := 0,
                                             stmts := take, term := .ret 3 }], nextVReg := 7 }

private def set : Func where
  name := "set"
  labelPrefix := "fn_2_"
  isEntry := false
  params := #[0, 1]
  blocks := #[{ id := 0, stmts := #[.store .b8 0 0 1, .constImm 2 0], term := .ret 2 }]
  nextVReg := 3

private def calls (stmts : Array Stmt) : Program :=
  let all : Array Stmt := stmts.push (.constImm 9 0)
  { program with entry := { entry with blocks := #[{ id := 0, stmts := all, term := .ret 9 }], nextVReg := 10 },
                 helpers := #[new, set] }

/-- `v0` is the input, `v1` and `v2` are two buffers; `v3` is read from the first one and written through. -/
private def readBack : Array Stmt := #[.load .b8 3 1 0, .constImm 4 0, .store .b8 3 0 4]

private def two : Array Stmt := #[.call (some 1) "fn_1_" #[0], .call (some 2) "fn_1_" #[0]]

/-- info: true -/
#guard_msgs in #eval (checkSpillSafety (calls (#[.call (some 1) "fn_1_" #[0], .store .b8 1 0 0,
  .call (some 2) "fn_1_" #[0]] ++ readBack))).isNone
/-- info: true -/
#guard_msgs in #eval (checkSpillSafety (calls (two ++ #[.call none "fn_2_" #[1, 0]] ++ readBack))).isNone
/- The same, with the pointer put into the second buffer: the first holds nothing known. -/
/-- info: false -/
#guard_msgs in #eval (checkSpillSafety (calls (two ++ #[.call none "fn_2_" #[2, 0]] ++ readBack))).isNone

/-! A syscall fills a buffer to its end and no further. -/

private def fill (n : UInt64) : Program :=
  calls #[.call (some 1) "fn_1_" #[0], .constImm 2 0, .constImm 3 n, .syscall none "sol_memset_" #[1, 2, 3]]

/-- info: true -/
#guard_msgs in #eval (checkSpillSafety (fill 40)).isNone
/-- info: false -/
#guard_msgs in #eval (checkSpillSafety (fill 41)).isNone

/-- An allocation on every turn of a loop has no bound. -/
def looping : Program :=
  { program with
    helpers := #[{ helper with blocks := #[
      { id := 0, stmts := #[.constImm 5 0], term := .jmp 1 #[] },
      { id := 1, stmts := take.push (.store .b8 3 0 5), term := .jmp 1 #[] }] }] }

/-- info: some "TraceSpillSafe violation in 'entry': one: allocation on a loop:   store.LeanSVM.SBPF.MemSize.b8 [v1 + 0], v6" -/
#guard_msgs (whitespace := lax) in #eval checkSpillSafety looping

/-- The same through a call: the helper itself has no loop. -/
def loopingCall : Program :=
  { program with entry := { entry with blocks := #[
    { id := 0, stmts := #[], term := .jmp 1 #[] },
    { id := 1, stmts := #[.call none "fn_1_" #[0]], term := .jmp 1 #[] }] } }

/-- info: some "TraceSpillSafe violation in 'entry': allocation on a loop: call of one" -/
#guard_msgs (whitespace := lax) in #eval checkSpillSafety loopingCall

end LeanSVM.Compiler.SpillSafeRegionTest
