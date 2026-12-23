import LeanSVM.Compiler.SpillSafe

/-!
Build-time regression for the spill gate at calls. A callee is given only the stack entries its pointers reach,
when the caller keeps at least 32. Each program below that must be refused sits next to its nearest accepted one.
The entry keeps 32 words of its own, so the narrow path runs.

The last two refusals depend on the gate noticing that the callee did something to the entries as a whole.
-/

set_option autoImplicit false

open LeanSVM.Compiler

namespace Examples.SpillCallRegression

/-- Words 3 to 34 below the frame top; words 1 and 2 are what a pointer to -16 reaches. -/
def filler : Array Stmt :=
  #[.constImm 1 0] ++ (Array.range 32).map fun i => .storeStack .b8 (Int16.ofInt (-24 - 8 * i)) 1

/-- Write through a pointer made by adding the word at `slot` to another stack address. -/
def writeWith (slot : Int16) : Array Stmt :=
  #[.loadStack .b8 3 slot, .stackAddr 4 (-2000), .binOp .add64 5 4 3, .storeImm .b8 5 0 1]

def program (entry : Array Block) (callee : Func) : Program :=
  { entry := { name := "entry", params := #[0], blocks := entry, stackAllocBytes := 4096 },
    helpers := #[callee], rodata := .empty }

def helper (params : Array VReg) (blocks : Array Block) : Func :=
  { name := "h", labelPrefix := "h", isEntry := false, params, blocks, stackAllocBytes := 64 }

/-! ### A word the callee can reach -/

/-- Keep a zero at -16, give the callee its address, then write with the word. -/
def reached (calleeOff : Int16) : Program :=
  program
    #[{ id := 0, stmts := filler ++ #[.storeStack .b8 (-16) 1, .stackAddr 2 (-16), .call none "h" #[2]] ++
          writeWith (-16), term := .ret 1 }]
    (helper #[10] #[{ id := 0, stmts := #[.storeImm .b8 10 calleeOff 5], term := .ret 10 }])

#guard (checkSpillSafety (reached 0)).isSome     -- the callee overwrites the word
#guard checkSpillSafety (reached 8) == none      -- it overwrites the one above

/-! ### A word it cannot reach, lost by a write through a pointer of unknown origin -/

/-- The callee stores through `r13`: its argument on one path, on the other `other`. -/
def joined (other : VReg) : Program :=
  program
    #[{ id := 0, stmts := filler ++ #[.storeStack .b8 (-280) 1, .stackAddr 2 (-16), .call none "h" #[2]] ++
          writeWith (-280), term := .ret 1 }]
    (helper #[10] #[
      { id := 0, stmts := #[.loadStack .b8 11 (-32), .stackAddr 12 (-8)], term := .br 11 1 #[] 2 #[] },
      { id := 1, term := .jmp 3 #[10] },
      { id := 2, term := .jmp 3 #[other] },
      { id := 3, params := #[13], stmts := #[.storeImm .b8 13 0 1], term := .ret 10 }])

#guard (checkSpillSafety (joined 12)).isSome     -- two different boxes: the store may be anywhere
#guard checkSpillSafety (joined 10) == none      -- one box

/-! ### A word it cannot reach, changed by a CPI

The entry keeps the stride past the first account's data. Rounding it down to 8 keeps the lower bound 10336 only
while it is known to be that stride; the write afterwards needs that bound. -/

def cpiCallee (call : Array Stmt) : Func :=
  helper #[10, 14] #[{ id := 0, stmts := #[.storeStack .b8 (-56) 14, .storeStack .b8 (-40) 14,
      .storeStack .b8 (-32) 14, .stackAddr 15 (-64), .constImm 16 1] ++ call, term := .ret 10 }]

def walked (call : Array Stmt) : Program :=
  program
    #[{ id := 0, stmts := #[.load .b8 6 0 0], term := .brCmpImm .uge 6 1 1 #[] 2 #[] },
      { id := 1, stmts := #[.binImm .add64 7 0 8, .binImm .add64 8 7 80, .load .b8 9 8 0,
            .binImm .add64 20 9 10343] ++ filler ++
          #[.storeStack .b8 (-280) 20, .stackAddr 2 (-16), .call none "h" #[2, 0],
            .loadStack .b8 3 (-280), .binImm .and64 21 3 (-8), .binOp .add64 22 0 21,
            .binImm .sub64 22 22 2147483647, .binImm .sub64 22 22 2147483647, .binImm .sub64 22 22 10002,
            .storeImm .b8 22 0 1], term := .ret 1 },
      { id := 2, stmts := #[.constImm 1 0], term := .ret 1 }]
    (cpiCallee call)

#guard (checkSpillSafety (walked #[.syscall (some 17) "sol_invoke_signed_c" #[15, 15, 16, 16, 16]])).isSome
#guard checkSpillSafety (walked #[]) == none

end Examples.SpillCallRegression
