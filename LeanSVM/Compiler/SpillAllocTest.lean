import LeanSVM.Compiler.SpillCertSynth

/-!
# `alloc` in the certificate-checking spill analysis (lean-svm#173)

`checkSpillProgFrameAllocUnproved` follows a buffer: loads and stores in it pass, beside a host call that
writes into it.
The proved checkers still refuse the program.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.SpillAllocTest

open LeanSVM.Compiler LeanSVM.Compiler.SpillReachability ProgramRefinement RuntimeFrameSafety

/-- 64 bytes, the clock written into them, a word read and stored back further on. -/
def body (extra : Array Stmt) : Func where
  name := "entry"
  params := #[0]
  blocks := #[{ id := 0, term := .ret 4, stmts := #[.alloc 1 64, .syscall (some 2) "sol_get_clock_sysvar" #[1],
    .load .b8 3 1 0, .store .b8 1 48 3, .constImm 4 0].append extra }]
  nextVReg := 8

def program (extra : Array Stmt) : Program := { entry := body extra, helpers := #[], rodata := ByteArray.empty }

private def funcCert (f : Func) : FuncCert :=
  { func := f,
    alloc := { locs := {}, orderedBlocks := f.blocks, totalStackBytes := 0, spillCount := 0, usesScratch := false },
    inCert := [(0, [])], outCert := [(0, [])] }

private def frames : FrameLayoutCert := { maxDepth := 1, maxFrameBytes := 64, entryRank := 0, helperRanks := [] }

private def cert (p : Program) : SpillProgCert := SpillCertSynth.synthSpillProgCert p 0x200001000 1 false

private def accepted (p : Program) : Bool :=
  checkSpillProgFrameAllocUnproved frames (funcCert p.entry) [] 0x200001000 (cert p) p

/-- info: true -/
#guard_msgs in #eval accepted (program #[])
-- With the account walk, the mode `--certify` synthesizes in.
/-- info: true -/
#guard_msgs in #eval checkSpillProgFrameAllocUnproved frames (funcCert (body #[])) [] 0x200001000
  (SpillCertSynth.synthSpillProgCert (program #[]) 0x200001000 1 true) (program #[])
/-- info: false -/
#guard_msgs in #eval checkSpillProgFrame frames (funcCert (body #[])) [] 0x200001000 (cert (program #[])) (program #[])

/-! A host call's write must stay in the region, below the cell. The analysis knows of a buffer only that it ends at or
below the cell, so a write of the 40 bytes of the clock is accepted into a buffer of 40 or more, and refused into one
of 16, also where a newer buffer would take the rest. -/

/-- One buffer of `size` bytes, the clock written into it. -/
def clockInto (size : Int32) : Program where
  entry := { body #[] with
    blocks := #[{ id := 0, term := .ret 4,
                  stmts := #[.alloc 1 size, .syscall (some 2) "sol_get_clock_sysvar" #[1], .constImm 4 0] }] }
  helpers := #[]
  rodata := ByteArray.empty

/-- info: true -/
#guard_msgs in #eval accepted (clockInto 40)
/-- info: false -/
#guard_msgs in #eval accepted (clockInto 16)
/-- info: false -/
#guard_msgs in #eval accepted (program #[.alloc 5 16, .syscall (some 6) "sol_get_clock_sysvar" #[5]])

/-! Refused: a load past the buffer, a store to the cell through a pointer that is no buffer, and more than the region
holds. -/

/-- info: false -/
#guard_msgs in #eval accepted (program #[.load .b8 5 1 64])
/-- info: false -/
#guard_msgs in #eval accepted (program #[.constImm 5 stackCell, .store .b8 5 0 4])
/-- info: false -/
#guard_msgs in #eval accepted (program #[.alloc 5 0x3F000])

/-! A pointer the check cannot tell from the cell: a word loaded from the input. -/

/-- info: false -/
#guard_msgs in #eval accepted (program #[.load .b8 5 0 0, .store .b8 5 0 4])

/-! A field of a buffer, taken by adding a constant: the same buffer, up to its end. -/

/-- info: true -/
#guard_msgs in #eval accepted (program #[.binImm .add64 5 1 56, .load .b8 6 5 0])
/-- info: false -/
#guard_msgs in #eval accepted (program #[.binImm .add64 5 1 60, .load .b8 6 5 0])
/-- info: false -/
#guard_msgs in #eval accepted (program #[.binImm .add64 5 1 32, .store .b8 5 32 4])
/-- info: false -/
#guard_msgs in #eval accepted (program #[.binImm .add64 5 1 64, .load .b1 6 5 0])
-- The newer buffer is the lower one, and keeps its own size.
/-- info: false -/
#guard_msgs in #eval accepted (program #[.alloc 5 16, .binImm .add64 6 5 8, .load .b8 7 6 8])

-- One caller passes an unknown value: the join is unknown and the load is refused.
example : checkSpillAccessFrame 0x200001000 0x200001000 0x200000000 0 0 [] []
    { entries := [(0, .unknown)] } [] (.load .b8 1 0 0) = false := by decide

-- A value outside every frame: a load passes, a store does not.
example : checkSpillAccessFrame 0x200001000 0x200001000 0x200000000 0 0 [] []
    { entries := [(0, .noFrame 0x1FFFFF000 8)] } [] (.load .b8 1 0 0) = true := by decide
example : checkSpillAccessFrame 0x200001000 0x200001000 0x200000000 0 0 [] []
    { entries := [(0, .noFrame 0x1FFFFF000 8)] } [] (.store .b8 0 0 1) = false := by decide

end LeanSVM.Compiler.SpillAllocTest
