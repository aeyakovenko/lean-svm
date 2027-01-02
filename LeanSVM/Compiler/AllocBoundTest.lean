/- `checkAllocBound` on small programs (lean-svm#173). At `maxDepth` 62 there are 4088 bytes for buffers. -/
import LeanSVM.Compiler.AllocBound
import LeanSVM.Compiler.ReplayLayout

set_option autoImplicit false

namespace LeanSVM.Compiler.AllocBoundTest

open LeanSVM.Compiler LeanSVM.Compiler.AllocBound

private def func (name : String) (blocks : Array Block) : Func :=
  { name := name, labelPrefix := name, params := #[], blocks := blocks }

private def takes (name : String) (size : Int32) : Func :=
  func name #[{ id := 0, stmts := #[.alloc 0 size], term := .ret 0 }]

private def program (blocks : Array Block) (helpers : Array Func) : Program :=
  { entry := func "entry" blocks, helpers := helpers, rodata := ByteArray.empty }

/-- A helper called twice on a path counts twice. -/
private def twice (size : Int32) : Program :=
  program #[{ id := 0, stmts := #[.call none "h" #[], .call none "h" #[]], term := .ret 0 }] #[takes "h" size]

#guard checkAllocBound (twice 2040) 62
#guard !checkAllocBound (twice 2048) 62

/-- The refusal of a loop that the check finds no bound for. -/
private def unbounded : String := "`entry` allocates on a loop with no known bound on the number of its turns: " ++
  "compare the count with a constant before the loop"

/-- An `alloc` on a loop. -/
private def looping : Program :=
  program #[{ id := 0, stmts := #[.alloc 0 8], term := .br 0 0 #[] 1 #[] }, { id := 1, term := .ret 0 }] #[]

#guard !checkAllocBound looping 62
#guard explainAllocBound looping 62 == some unbounded

/-- A loop that itself takes nothing, around a call of a helper that does. -/
private def loopingCall : Program :=
  program #[{ id := 0, stmts := #[.call none "h" #[]], term := .br 0 0 #[] 1 #[] }, { id := 1, term := .ret 0 }]
    #[takes "h" 8]

#guard !checkAllocBound loopingCall 62
#guard explainAllocBound loopingCall 62 == some unbounded

/-- On two exclusive branches the larger counts. -/
private def branches (left right : Int32) : Program :=
  program #[{ id := 0, term := .br 0 1 #[] 2 #[] }, { id := 1, stmts := #[.alloc 0 left], term := .ret 0 },
    { id := 2, stmts := #[.alloc 0 right], term := .ret 0 }] #[]

#guard checkAllocBound (branches 4088 4088) 62
#guard !checkAllocBound (branches 8 4096) 62
#guard explainAllocBound (branches 8 4096) 62 ==
  some ("`entry` may take 4096 bytes of stack buffers, 4088 are free: buffers start above the frames of 62 " ++
    "nested calls, so that a pointer into one reaches no frame")

-- A shallower program leaves the frames of 32 calls free as well.
#guard room 1 == 126968
#guard explainAllocBound (twice 65000) 1 == some ("`entry` may take 130000 bytes of stack buffers, 126968 are " ++
  "free: buffers start above the frames of 32 nested calls, so that a pointer into one reaches no frame")
#guard !checkAllocBound (branches 8 (-8)) 62

/-! Loops whose turns are counted (lean-svm#258). -/

/-- Block 1 is the head of a loop that counts from `first` by `step` while `v1 op last`, with `body` on every turn. -/
private def counting (first : UInt64) (step : Int32) (op : CmpOp) (last : Int32) (body : Array Stmt)
    (helpers : Array Func := #[]) : Program :=
  program #[{ id := 0, stmts := #[.constImm 0 first], term := .jmp 1 #[0] },
    { id := 1, params := #[1], term := .brCmpImm op 1 last 2 #[] 3 #[] },
    { id := 2, stmts := body ++ #[.binImm .add64 2 1 step], term := .jmp 1 #[2] },
    { id := 3, term := .ret 1 }] helpers

/-- What a run of the program may take, if the check accepts it. -/
private def whole (p : Program) : Option Nat :=
  let cert := computeAllocCert p 62
  if verifyAllocCert p 62 cert then some (cert.entry.getD 0 0) else none

#guard whole (counting 0 1 .ult 5 #[.alloc 9 8]) == some 40
#guard whole (counting 2 1 .ule 5 #[.alloc 9 8]) == some 32
#guard whole (counting 5 (-1) .ne 0 #[.alloc 9 8]) == some 40
-- A turn that calls a helper takes what the helper takes, twice if it calls it twice.
#guard whole (counting 0 1 .ult 5 #[.call none "h" #[], .call none "h" #[]] #[takes "h" 8]) == some 80
-- The room is the same for a loop: 511 turns of 8 bytes fit into 4088, 512 do not.
#guard whole (counting 0 1 .ult 511 #[.alloc 9 8]) == some 4088
#guard whole (counting 0 1 .ult 512 #[.alloc 9 8]) == none
#guard explainAllocBound (counting 0 1 .ult 512 #[.alloc 9 8]) 62 ==
  some ("`entry` may take 4096 bytes of stack buffers, 4088 are free: buffers start above the frames of 62 " ++
    "nested calls, so that a pointer into one reaches no frame")
-- Steps of two reach 6, not 5: with `ne` the loop passes its end, with `ult` it stops.
#guard whole (counting 0 2 .ne 5 #[.alloc 9 8]) == none
#guard (whole (counting 0 2 .ult 5 #[.alloc 9 8])).isSome
-- The count does not move, or moves away from the end.
#guard whole (counting 0 0 .ult 5 #[.alloc 9 8]) == none
#guard explainAllocBound (counting 0 0 .ult 5 #[.alloc 9 8]) 62 == some unbounded
#guard whole (counting 7 1 .ugt 5 #[.alloc 9 8]) == none
-- An end below zero as a signed number is a large one.
#guard whole (counting 0 1 .ult (-1) #[.alloc 9 8]) == none

/-- A loop of three turns around a loop of two. -/
private def turnsInTurns : Program :=
  program #[{ id := 0, stmts := #[.constImm 0 0], term := .jmp 1 #[0] },
    { id := 1, params := #[1], term := .brCmpImm .ult 1 3 2 #[] 6 #[] },
    { id := 2, stmts := #[.constImm 2 0], term := .jmp 3 #[2] },
    { id := 3, params := #[3], term := .brCmpImm .ult 3 2 4 #[] 5 #[] },
    { id := 4, stmts := #[.alloc 9 8, .binImm .add64 4 3 1], term := .jmp 3 #[4] },
    { id := 5, stmts := #[.binImm .add64 5 1 1], term := .jmp 1 #[5] },
    { id := 6, term := .ret 1 }] #[]

#guard whole turnsInTurns == some 48

/-- A helper that loops as often as its parameter says. -/
private def times : Func :=
  { func "times" #[{ id := 0, stmts := #[.constImm 1 0], term := .jmp 1 #[1] },
      { id := 1, params := #[2], term := .brCmp .ult 2 0 2 #[] 3 #[] },
      { id := 2, stmts := #[.alloc 9 8, .binImm .add64 3 2 1], term := .jmp 1 #[3] },
      { id := 3, term := .ret 2 }] with params := #[0] }

/-- `times` called with the input's first byte, or its first word, if it is at most `most`. -/
private def asked (size : SBPF.MemSize) (most : Option Int32) : Program :=
  program #[{ id := 0, stmts := #[.load size 1 0 0], term := match most with
      | some n => .brCmpImm .ule 1 n 1 #[] 2 #[]
      | none => .jmp 1 #[] },
    { id := 1, stmts := #[.call none "times" #[1]], term := .ret 1 }, { id := 2, term := .ret 1 }] #[times]

#guard whole (asked .b8 (some 16)) == some 128
#guard whole (asked .b1 none) == some 2040
#guard whole (asked .b8 none) == none

/-! A certificate with a smaller number anywhere is refused. -/

/-- The certificate of `counting 0 1 .ult 5 #[.alloc 9 8]` with other numbers. -/
private def claimed (need : Array Nat) (limit bytes hi : Nat) : Bool :=
  let turns (limit hi : Nat) : AtBlock := ⟨[⟨1, 0, hi⟩], [⟨1, 1, true, limit, bytes⟩]⟩
  verifyAllocCert (counting 0 1 .ult 5 #[.alloc 9 8]) 62
    ⟨need, [], [(1, turns limit hi), (2, turns (limit - 1) (hi - 1))], []⟩

#guard claimed #[40, 0, 8, 0] 5 8 5
#guard !claimed #[39, 0, 8, 0] 5 8 5
#guard !claimed #[40, 0, 7, 0] 5 8 5
#guard !claimed #[40, 0, 8, 0] 4 8 5
#guard !claimed #[40, 0, 8, 0] 5 7 5
#guard !claimed #[40, 0, 8, 0] 5 8 4

/-! The gate takes the depth from the program, and leaves a program without `alloc` to the other checks. -/

#guard allocGate (twice 2040) == none
#guard (allocGate looping).isSome
#guard allocGate (program #[{ id := 0, term := .jmp 0 #[] }] #[]) == none
#guard (allocGate (twice 130000)).isSome

/-! `callDepth` is the depth of the layout the certificate is checked with. -/

/-- A helper that calls a helper. -/
private def nested : Program :=
  program #[{ id := 0, stmts := #[.call none "g" #[]], term := .ret 0 }]
    #[takes "h" 8, func "g" #[{ id := 0, stmts := #[.call none "h" #[]], term := .ret 0 }]]

#guard callDepth nested == 2
#guard callDepth nested == (ReplayLayout.inferFrame nested).maxDepth
#guard callDepth (twice 8) == (ReplayLayout.inferFrame (twice 8)).maxDepth
#guard callDepth looping == (ReplayLayout.inferFrame looping).maxDepth

end LeanSVM.Compiler.AllocBoundTest
