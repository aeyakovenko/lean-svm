import LeanSVM.Compiler.SpillCertSynth

/-!
# `alloc` in the certificate-checking spill analysis (lean-svm#173)

`checkSpillProgFrame` follows a buffer: loads and stores in it pass, beside a host call that writes into it. Of the host
calls that read through a pointer only the memory calls pass in such a program (lean-svm#329).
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

-- An address read back and range-checked keeps the frames out, so its callers' join with a walk pointer does too.
example : LeanSVM.Compiler.SpillTransfer.SpillVal.le (.inputPtr 0 18446744056529682343) (.noFrame 0x1FFFFF000 4294967296) = true := by decide
example : LeanSVM.Compiler.SpillTransfer.SpillVal.le (.accWalk false (.fixed 2 0 false)) (.noFrame 0x1FFFFF000 4294967296) = true := by decide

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

/-- A call, with a write inside the buffer and one over the cell. What the two program-address calls read is checked
by `PdaWitness.checkPdaArgs`. -/
def writes : List (String × Array VReg × Array VReg) :=
  [("sol_memset_", #[1, 3, 3], #[2, 3, 3]),
   ("sol_get_clock_sysvar", #[1], #[2]),
   ("sol_get_rent_sysvar", #[1], #[2]),
   ("sol_memcpy_", #[1, 1, 3], #[2, 1, 3]),
   ("sol_memcmp_", #[1, 1, 3, 1], #[1, 1, 3, 2]),
   ("sol_get_return_data", #[1, 3, 1], #[2, 3, 1]),
   ("sol_get_return_data", #[1, 3, 1], #[1, 3, 2]),
   ("sol_create_program_address", #[1, 3, 1, 1], #[1, 3, 1, 2]),
   ("sol_try_find_program_address", #[1, 3, 1, 1, 1], #[1, 3, 1, 2, 1])]

/-- info: true -/
#guard_msgs in #eval writes.all fun (sym, inside, _) => accepted (calls sym inside)
/-- info: true -/
#guard_msgs in #eval writes.all fun (sym, _, over) => !accepted (calls sym over)

/-- `sol_memcpy_` and `sol_memcmp_` reading over the cell, each writing inside the buffer. The program would see the
cell, whose content differs between SolanaM and sBPF. This check refuses them (`memArgsOk`), so that the kernel-proof
path can accept the two calls in a program that allocates (lean-svm#329). -/
def cellReads : List (String × Array VReg) :=
  [("sol_memcpy_", #[1, 2, 3]),
   ("sol_memcmp_", #[2, 1, 3, 1]),
   ("sol_memcmp_", #[1, 2, 3, 1])]

/-- info: [false, false, false] -/
#guard_msgs in #eval cellReads.map fun (sym, args) => accepted (calls sym args)
-- A load of the cell is refused.
/-- info: false -/
#guard_msgs in #eval accepted (program #[.constImm 5 stackCell, .load .b8 6 5 0])

/-! In a program without a buffer the memory calls are checked too: the saved registers must stay as they are, and
must not be read. `v0` is the input, `v1` an address in the frame, `v2` a word of the input, `v3` the length 16. -/

def plain (sym : String) (args : Array VReg) : Program where
  entry := { body #[] with
    blocks := #[{ id := 0, term := .ret 4,
                  stmts := #[.constImm 1 0x200000FC0, .load .b8 2 0 0, .constImm 3 16, .syscall (some 5) sym args,
                    .constImm 4 0] }] }
  helpers := #[]
  rodata := ByteArray.empty

/-- info: true -/
#guard_msgs in #eval [("sol_memset_", #[0, 3, 3]), ("sol_memcpy_", #[0, 0, 3]), ("sol_memcmp_", #[0, 0, 3, 0])].all
  fun (sym, args) => accepted (plain sym args)
-- Each pointer in turn: an address in the frame, and a value from the input.
/-- info: true -/
#guard_msgs in #eval [1, 2].all fun v =>
  [("sol_memset_", #[v, 3, 3]), ("sol_memcpy_", #[v, 0, 3]), ("sol_memcpy_", #[0, v, 3]), ("sol_memcmp_", #[v, 0, 3, 0]),
    ("sol_memcmp_", #[0, v, 3, 0]), ("sol_memcmp_", #[0, 0, 3, v])].all fun (sym, args) => !accepted (plain sym args)
-- A length from the input.
/-- info: true -/
#guard_msgs in #eval [("sol_memset_", #[0, 3, 2]), ("sol_memcpy_", #[0, 0, 2]), ("sol_memcmp_", #[0, 0, 2, 0])].all
  fun (sym, args) => !accepted (plain sym args)
-- A call with too few arguments.
/-- info: true -/
#guard_msgs in #eval [("sol_memset_", #[0, 3]), ("sol_memcpy_", #[0, 0]), ("sol_memcmp_", #[0, 0, 3])].all
  fun (sym, args) => !accepted (plain sym args)

/-! The ends: a buffer of 32 bytes below the cell, the input, an address that `inputAddr` has checked for 48
bytes. A pointer below the input, one into the frame and a buffer below the floor are refused, also for no bytes. -/

example : clearSpan (some 131072) (.regionPtr 257976 258040 258008 258008) 32 = true ∧
    clearSpan (some 131072) (.regionPtr 257976 258040 258008 258008) 33 = false ∧
    clearSpan none (.inputPtr 4294967264 4294967264) 32 = true ∧
    clearSpan none (.inputPtr 0 (0xFFFFFFFFFFFFFFFF - 48 - 0x400000000)) 48 = true ∧
    clearSpan none (.inputPtr 0 (0xFFFFFFFFFFFFFFFF - 48 - 0x400000000)) 50 = false ∧
    clearSpan none (.inputPtr (-1) 0) 0 = false ∧
    clearSpan (some 131072) (.stackPtr (-64) 0 (-64) (-64)) 0 = false ∧
    clearSpan (some 131072) (.regionPtr 131071 258040 131071 131071) 0 = false := by decide +kernel

/-- The other calls that read through a pointer, each with every pointer inside the buffer. -/
def reads : List (String × Array VReg) :=
  [("sol_log_", #[1, 3]),
   ("sol_set_return_data", #[1, 3]),
   ("sol_sha256", #[1, 3, 1]),
   ("sol_keccak256", #[1, 3, 1]),
   ("sol_blake3", #[1, 3, 1]),
   ("sol_secp256k1_recover", #[1, 3, 1, 1])]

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

/-! Two buffers joined (lean-svm#173): every `alloc` points into the same region, so `v5`, the buffer of 40 bytes or
the one of 64, keeps the room both have, 40 bytes. -/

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

/-! A store loop in a helper over a buffer of the caller, from a start offset known as a range (8..263), one word per
step, at most 255 steps (lean-svm#173, the shape of `CPI.zeroWords`): the relation `off + 8 * n ≤ 2303` bounds the
stores. -/

/-- `zeroWords base off n`. -/
def storeLoop : Func where
  name := "loop"
  labelPrefix := "loop"
  params := #[0, 1, 2]
  nextVReg := 20
  blocks := #[
    { id := 0, term := .jmp 1 #[0, 1, 2], stmts := #[] },
    { id := 1, params := #[3, 4, 5], term := .brCmpImm .ne 5 0 2 #[] 3 #[], stmts := #[.constImm 6 0] },
    { id := 2, term := .jmp 1 #[3, 8, 9],
      stmts := #[.binOp .add64 7 3 4, .store .b8 7 0 6, .binImm .add64 8 4 8, .binImm .add64 9 5 (-1)] },
    { id := 3, term := .ret 6, stmts := #[] }]

/-- A buffer of `size` bytes, start offset 8 plus input byte 0, as many words as input byte 1. -/
def zeroing (size : Int32) : Program where
  entry := { body #[] with
    blocks := #[{ id := 0, term := .ret 9, stmts := #[.alloc 1 size, .load .b1 2 0 0, .binImm .add64 4 2 8,
      .load .b1 6 0 1, .call (some 7) "loop" #[1, 4, 6], .constImm 9 0] }]
    nextVReg := 10 }
  helpers := #[storeLoop]
  rodata := ByteArray.empty

private def zeroingAccepted (size : Int32) : Bool :=
  let p := zeroing size
  checkSpillProgFrame { frames with helperRanks := [("loop", 1)] } (funcCert p.entry) [funcCert storeLoop] 0x200001000
    (SpillCertSynth.synthSpillProgCert p 0x200001000 1 true) p

/-- info: true -/
#guard_msgs in #eval zeroingAccepted 2304
-- One step less room than the last store needs.
/-- info: false -/
#guard_msgs in #eval zeroingAccepted 2296

end LeanSVM.Compiler.SpillAllocTest
