import LeanSVM.Compiler.SpillCertSynth

/-!
# `alloc` in the certificate-checking spill analysis (lean-svm#173)

`checkSpillProgFrame` follows a buffer: loads and stores in it pass, beside a host call that writes into it. A host
call that reads through a pointer is refused in such a program.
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
  checkSpillProgFrame frames (funcCert p.entry) [] 0x200001000 (cert p) p

/-- info: true -/
#guard_msgs in #eval accepted (program #[])
-- With the account walk, the mode `--certify` synthesizes in.
/-- info: true -/
#guard_msgs in #eval checkSpillProgFrame frames (funcCert (body #[])) [] 0x200001000
  (SpillCertSynth.synthSpillProgCert (program #[]) 0x200001000 1 true) (program #[])
-- A certificate without the floor says nothing about the buffers, and is refused.
/-- info: false -/
#guard_msgs in #eval checkSpillProgFrame frames (funcCert (body #[])) [] 0x200001000
  { cert (program #[]) with allocLo := none } (program #[])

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

-- A load through `noFrame` whose room would reach the cell is refused; with room enough it keeps the cell.
example : stmtKeepsCell 0x200001000 0x200001000 0x200000000 0 { entries := [(0, .noFrame 0 4)] }
    (.load .b8 1 0 0) = false := by decide
example : stmtKeepsCell 0x200001000 0x200001000 0x200000000 0 { entries := [(0, .noFrame 0 8)] }
    (.load .b8 1 0 0) = true := by decide

-- A value outside every frame: a load passes, a store does not.
example : checkSpillAccessFrame 0x200001000 0x200001000 0x200000000 0 0 [] []
    { entries := [(0, .noFrame 0x1FFFFF000 8)] } [] (.load .b8 1 0 0) = true := by decide
example : checkSpillAccessFrame 0x200001000 0x200001000 0x200000000 0 0 [] []
    { entries := [(0, .noFrame 0x1FFFFF000 8)] } [] (.store .b8 0 0 1) = false := by decide

/-! Each host call that writes: refused when the write crosses the cell. `v1` is a buffer of 128 bytes, the topmost,
`v2` its last byte, `v3` the length 16; `v5` is no pointer (the one-byte bump of the last call cannot be made to
cross: a pointer past the buffer is not formed). -/

def calls (sym : String) (args : Array VReg) : Program where
  entry := { body #[] with
    blocks := #[{ id := 0, term := .ret 4,
                  stmts := #[.alloc 1 128, .binImm .add64 2 1 127, .constImm 3 16, .syscall (some 5) sym args,
                    .constImm 4 0] }] }
  helpers := #[]
  rodata := ByteArray.empty

/-- A call, with a write inside the buffer and one over the cell. -/
def writes : List (String × Array VReg × Array VReg) :=
  [("sol_memset_", #[1, 3, 3], #[2, 3, 3]),
   ("sol_get_clock_sysvar", #[1], #[2]),
   ("sol_get_rent_sysvar", #[1], #[2]),
   ("sol_get_return_data", #[1, 3, 1], #[2, 3, 1]),
   ("sol_get_return_data", #[1, 3, 1], #[1, 3, 2])]

/-- info: true -/
#guard_msgs in #eval writes.all fun (sym, inside, _) => accepted (calls sym inside)
/-- info: true -/
#guard_msgs in #eval writes.all fun (sym, _, over) => !accepted (calls sym over)

/-- Calls that read through a pointer, each with every pointer inside the buffer. -/
def reads : List (String × Array VReg) :=
  [("sol_log_", #[1, 3]),
   ("sol_set_return_data", #[1, 3]),
   ("sol_memcpy_", #[1, 1, 3]),
   ("sol_memcmp_", #[1, 1, 3, 1]),
   ("sol_sha256", #[1, 3, 1]),
   ("sol_keccak256", #[1, 3, 1]),
   ("sol_blake3", #[1, 3, 1]),
   ("sol_secp256k1_recover", #[1, 3, 1, 1]),
   ("sol_create_program_address", #[1, 3, 1, 1]),
   ("sol_try_find_program_address", #[1, 3, 1, 1, 1])]

/-- info: true -/
#guard_msgs in #eval reads.all fun (sym, args) => !accepted (calls sym args)

/-! A frame address, as a store would take it: the clock into the 40 bytes below `r10`, and not 8 bytes higher, where
it would pass the end. -/

def framed (off : Int16) : Program where
  entry := { body #[] with
    stackAllocBytes := 40
    blocks := #[{ id := 0, term := .ret 4,
                  stmts := #[.alloc 1 8, .stackAddr 5 off, .syscall (some 6) "sol_get_clock_sysvar" #[5],
                    .constImm 4 0] }] }
  helpers := #[]
  rodata := ByteArray.empty

private def framedAccepted (p : Program) : Bool :=
  let fc := funcCert p.entry
  checkSpillProgFrame frames { fc with alloc := { fc.alloc with totalStackBytes := 40 } } [] 0x200001000 (cert p) p

/-- info: true -/
#guard_msgs in #eval framedAccepted (framed (-40))
/-- info: false -/
#guard_msgs in #eval framedAccepted (framed (-32))

/-! Two buffers joined (lean-svm#173, `bufPtr`): `v5` is the buffer of 40 bytes or the one of 64, so what both have is
left, 40 bytes. -/

def joined (extra : Array Stmt) : Program where
  entry := { body #[] with
    blocks := #[
      { id := 0, term := .brCmpImm .eq 3 0 1 #[] 2 #[],
        stmts := #[.alloc 1 40, .alloc 2 64, .load .b1 3 0 0, .constImm 4 0] },
      { id := 1, term := .jmp 3 #[], stmts := #[.mov 5 1] },
      { id := 2, term := .jmp 3 #[], stmts := #[.mov 5 2] },
      { id := 3, term := .ret 4, stmts := extra }] }
  helpers := #[]
  rodata := ByteArray.empty

/-- info: true -/
#guard_msgs in #eval accepted (joined #[.load .b8 6 5 32, .store .b8 5 32 4])
-- One byte more than the room.
/-- info: false -/
#guard_msgs in #eval accepted (joined #[.store .b8 5 33 4])
/-- info: false -/
#guard_msgs in #eval accepted (joined #[.load .b8 6 5 33])
-- A shift takes from the room.
/-- info: true -/
#guard_msgs in #eval accepted (joined #[.binImm .add64 6 5 32, .store .b8 6 0 4])
/-- info: false -/
#guard_msgs in #eval accepted (joined #[.binImm .add64 6 5 33, .store .b8 6 0 4])
/-- info: false -/
#guard_msgs in #eval accepted (joined #[.binImm .add64 6 5 40, .store .b1 6 0 4])
/-- info: false -/
#guard_msgs in #eval accepted (joined #[.binImm .add64 6 5 32, .binImm .add64 7 6 8, .store .b1 7 0 4])
-- A pointer kept in a frame slot is followed, until a store through the joined pointer.
private def kept : SpillTransfer.SpillEnv :=
  { entries := [(0, .bufPtr 0 40), (1, .stackPtr (-64) 0 (-8) (-8))], stackSlots := [(-8, .inputPtr 8 8)] }

private def reload (before : List Stmt) : SpillVal :=
  ((before ++ [Stmt.load .b8 2 1 0]).foldl
    (fun env s => SpillTransfer.spillStmtEnvRange 0x200001000 0x200001000 0x200000000 0 env s true) kept).get 2

/-- info: true -/
#guard_msgs in #eval reload [] == .inputPtr 8 8
/-- info: true -/
#guard_msgs in #eval reload [Stmt.store .b8 0 0 3] == .unknown

/-! The clock and the rent are written where a store may write (`sysvarPtrOk`): the room must hold them, and the
input is no place for them. -/

/-- info: true -/
#guard_msgs in #eval accepted (clockInto 40)
/-- info: false -/
#guard_msgs in #eval accepted (clockInto 39)
/-- info: true -/
#guard_msgs in #eval accepted (program #[.binImm .add64 5 1 24, .syscall (some 6) "sol_get_clock_sysvar" #[5]])
-- Shifted past the room.
/-- info: false -/
#guard_msgs in #eval accepted (program #[.binImm .add64 5 1 32, .syscall (some 6) "sol_get_clock_sysvar" #[5]])
/-- info: true -/
#guard_msgs in #eval accepted (program #[.binImm .add64 5 1 40, .syscall (some 6) "sol_get_rent_sysvar" #[5]])
/-- info: false -/
#guard_msgs in #eval accepted (program #[.binImm .add64 5 1 48, .syscall (some 6) "sol_get_rent_sysvar" #[5]])
/-- info: false -/
#guard_msgs in #eval accepted (program #[.syscall (some 6) "sol_get_clock_sysvar" #[0]])
-- A joined buffer pointer, by the room both have.
/-- info: true -/
#guard_msgs in #eval accepted (joined #[.syscall (some 6) "sol_get_clock_sysvar" #[5]])
/-- info: false -/
#guard_msgs in #eval accepted (joined #[.binImm .add64 6 5 8, .syscall (some 7) "sol_get_clock_sysvar" #[6]])

end LeanSVM.Compiler.SpillAllocTest
