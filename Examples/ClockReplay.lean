import LeanSVM
open LeanSVM

namespace Examples.ClockReplay
/-- The same clock helper is reached one or two frames above the entry stack pointer.
    Its source buffer is always allocated from the entry cursor. -/
@[noinline] def emitSlot (tag : UInt64) : SolanaM Unit := do
  let slot ← getClockSlot
  log64 tag slot 0 0 0

@[noinline] def indirectSlot (tag : UInt64) : SolanaM Unit := do
  emitSlot (tag + 1)

def clockEntrypoint (input : Ptr) : SolanaM Unit := do
  let tag ← rawLoadU64 input
  if tag == 1 then emitSlot tag else indirectSlot tag

/-- Return the success pair directly without first destructuring the clock load. -/
@[noinline] def readSlot : SolanaM UInt64 := getClockSlot

def slotEntrypoint (_ : Ptr) : SolanaM Unit := do
  log64 (← readSlot) 0 0 0 0

/-- Both sites inline the same source allocation. The account count selects the
    entry frame (one) or an actual deeper frame (two). -/
@[inline] def logBuffer (n : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 8
  storeU64 buf 0 n
  log64 (← rawLoadU64 buf) 0 0 0 0

@[noinline] def inHelper (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  if n == 2 then logBuffer n else SolanaM.fail Err.invalidArgument

def bufferEntrypoint (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  if n == 1 then logBuffer n else inHelper input

-- Check both ends of each host write. The first protected byte cannot be overwritten.
open LeanSVM.Verify LeanSVM.Compiler.ReplaySyscall in
#guard
  let p := STACK_MEM_LO
  let room := fun (n a : Ptr) => decide (a < p + n)
  let exactFit := fun sym (n : Ptr) => check (room n) sym p && !check (room (n - 1)) sym p
  exactFit "sol_get_rent_sysvar" 24 && exactFit "sol_get_clock_sysvar" 40 &&
    !check (room 48) "sol_get_clock_sysvar" (p + 1) && !check (room 48) "sol_sha256" p

end Examples.ClockReplay
