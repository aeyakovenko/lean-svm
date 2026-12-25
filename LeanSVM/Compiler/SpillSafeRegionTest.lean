import LeanSVM.Compiler.SpillSafe

/-!
# A helper that allocates (lean-svm#173), called from two places

`alloc` is what the lowering emits for `stackAlloc`.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.SpillSafeRegionTest

open LeanSVM.Compiler

/-- 40 bytes at `v3`. -/
def take : Array Stmt := #[.alloc 3 40]

/-- 40 bytes are taken, then a word written to the buffer and read back into the input. -/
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

/-! Refused: a store one byte past the buffer, and any store to the cell. -/

def withStmts (stmts : Array Stmt) : Program :=
  { program with helpers := #[{ helper with blocks := #[{ id := 0, stmts, term := .ret 5 }] }] }

private def allocate : Array Stmt := take.append #[.constImm 4 7, .constImm 5 0, .constImm 1 stackCell]

/-- info: true -/
#guard_msgs in #eval (checkSpillSafety (withStmts (allocate.push (.store .b8 3 32 4)))).isNone
/-- info: false -/
#guard_msgs in #eval (checkSpillSafety (withStmts (allocate.push (.store .b8 3 33 4)))).isNone
/-- info: false -/
#guard_msgs in #eval (checkSpillSafety (withStmts (allocate.push (.store .b8 1 0 4)))).isNone
/- More than the region holds. -/
/-- info: false -/
#guard_msgs in #eval (checkSpillSafety (withStmts #[.alloc 3 0x3F000, .constImm 5 0])).isNone

/-! A buffer across calls. `new` returns 40 fresh bytes and `set` writes its second argument into its first. The
entry is accepted only if the pointer it keeps in the first buffer is still known when it reads it back. -/

private def new : Func :=
  { helper with name := "new", blocks := #[{ id := 0, stmts := take, term := .ret 3 }] }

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

/-- info: some "TraceSpillSafe violation in 'entry': one: allocation on a loop:   v3 = alloc 40" -/
#guard_msgs (whitespace := lax) in #eval checkSpillSafety looping

/-- The same through a call: the helper itself has no loop. -/
def loopingCall : Program :=
  { program with entry := { entry with blocks := #[
    { id := 0, stmts := #[], term := .jmp 1 #[] },
    { id := 1, stmts := #[.call none "fn_1_" #[0]], term := .jmp 1 #[] }] } }

/-- info: some "TraceSpillSafe violation in 'entry': allocation on a loop: call of one" -/
#guard_msgs (whitespace := lax) in #eval checkSpillSafety loopingCall

/-! ## Two result words

`pick` returns tag 0 with a place in 0..7, or tag 1 with any 8 bytes of the input. The word keeps its range only
with its tag: the entry may write the input at that place where the tag is 0, and nowhere else. -/

private def pick : Func where
  name := "pick"
  labelPrefix := "fn_3_"
  isEntry := false
  params := #[0]
  blocks := #[
    { id := 0, stmts := #[.load .b1 1 0 0], term := .brCmpImm .eq 1 0 1 #[] 2 #[] },
    { id := 1, stmts := #[.load .b1 2 0 1, .binImm .and64 3 2 7, .constImm 4 0], term := .retTagWord 4 3 },
    { id := 2, stmts := #[.load .b8 5 0 8, .constImm 6 1], term := .retTagWord 6 5 }]
  nextVReg := 7

/-- The entry writes one byte at `v2` of the input on the edge to `onZero`. -/
private def use (onZero onOther : BlockId) (callee : Func := pick) : Program :=
  { program with
    entry := { entry with nextVReg := 6, blocks := #[
      { id := 0, stmts := #[.callTagWord 1 2 "fn_3_" #[0]], term := .brCmpImm .eq 1 0 onZero #[] onOther #[] },
      { id := 1, stmts := #[.binOp .add64 3 0 2, .constImm 4 0, .store .b1 3 0 4], term := .ret 4 },
      { id := 2, stmts := #[.constImm 4 0], term := .ret 4 }] }
    helpers := #[callee] }

/-- info: true -/
#guard_msgs in #eval (checkSpillSafety (use 1 2)).isNone
/- The same write where the tag is not 0. -/
/-- info: false -/
#guard_msgs in #eval (checkSpillSafety (use 2 1)).isNone

/-- `pick`, but before returning it writes through eight bytes of the input, which may point at a spill. -/
private def spoils : Func :=
  { pick with blocks := #[pick.blocks[0]!, pick.blocks[1]!,
    { id := 2, stmts := #[.load .b8 5 0 8, .constImm 6 1, .store .b8 5 0 6], term := .retTagWord 6 5 }] }

/-- info: false -/
#guard_msgs in #eval (checkSpillSafety (use 1 2 spoils)).isNone

/-- info: some "TraceSpillSafe violation: recursive call to outlined helper (cycle in call graph)" -/
#guard_msgs (whitespace := lax) in
#eval checkSpillSafety (use 1 2 { pick with blocks := #[
  { id := 0, stmts := #[.callTagWord 1 2 "fn_3_" #[0]], term := .retTagWord 1 2 }] })

end LeanSVM.Compiler.SpillSafeRegionTest
