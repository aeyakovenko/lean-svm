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

/-- An `alloc` on a loop. -/
private def looping : Program :=
  program #[{ id := 0, stmts := #[.alloc 0 8], term := .br 0 0 #[] 1 #[] }, { id := 1, term := .ret 0 }] #[]

#guard !checkAllocBound looping 62
#guard explainAllocBound looping 62 == some "`entry` allocates on a loop (lean-svm#258)"

/-- A loop that itself takes nothing, around a call of a helper that does. -/
private def loopingCall : Program :=
  program #[{ id := 0, stmts := #[.call none "h" #[]], term := .br 0 0 #[] 1 #[] }, { id := 1, term := .ret 0 }]
    #[takes "h" 8]

#guard !checkAllocBound loopingCall 62
#guard explainAllocBound loopingCall 62 == some "`entry` allocates on a loop (lean-svm#258)"

/-- On two exclusive branches the larger counts. -/
private def branches (left right : Int32) : Program :=
  program #[{ id := 0, term := .br 0 1 #[] 2 #[] }, { id := 1, stmts := #[.alloc 0 left], term := .ret 0 },
    { id := 2, stmts := #[.alloc 0 right], term := .ret 0 }] #[]

#guard checkAllocBound (branches 4088 4088) 62
#guard !checkAllocBound (branches 8 4096) 62
#guard explainAllocBound (branches 8 4096) 62 ==
  some "`entry` may take 4089 bytes of stack buffers or more; 4088 are free"
#guard !checkAllocBound (branches 8 (-8)) 62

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
