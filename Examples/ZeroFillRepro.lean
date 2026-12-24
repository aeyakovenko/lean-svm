/-
  Examples.ZeroFillRepro
  Regression programs for lean-svm#203. `SolanaM` hands out zeroed `stackAlloc` memory, while an
  sBPF call frame is reused by every call at the same depth. An outlined helper therefore has to
  zero each frame byte it may read before writing it, also when the range of that read is bounded
  only by a branch.

  Every entry first calls `dirty`, which fills a 64-byte frame buffer with nonzero words, and then
  a helper at the same depth that reads an untouched buffer. All bytes it reads must be zero.

  Accounts: `[writable]` output (64 bytes, owned by this program).
  Instruction data: `n : u64` (a length or offset).
-/
import LeanSVM

open LeanSVM

namespace Examples.ZeroFillRepro

/-- Leaves eight nonzero words in its frame. -/
@[noinline] def dirty (seed : UInt64) : SolanaM UInt64 := do
  let b ← stackAlloc 64
  storeU64 b 0 seed
  storeU64 b 8 (seed + 1)
  storeU64 b 16 (seed + 2)
  storeU64 b 24 (seed + 3)
  storeU64 b 32 (seed + 4)
  storeU64 b 40 (seed + 5)
  storeU64 b 48 (seed + 6)
  storeU64 b 56 (seed + 7)
  let x ← loadU64 b 0
  let y ← loadU64 b 56
  pure (x ^^^ y)

@[noinline] def retRequired (n : UInt64) : SolanaM Unit := do
  let b ← stackAlloc 32
  SolanaM.require (n <= 32) Err.invalidInstructionData
  setReturnData b n

@[noinline] def retIf (n : UInt64) : SolanaM Unit := do
  let b ← stackAlloc 32
  if n <= 32 then
    setReturnData b n
  else
    SolanaM.fail Err.invalidInstructionData

@[noinline] def retFrom (b : Ptr) (n : UInt64) : SolanaM Unit := do
  SolanaM.require (n <= 32) Err.invalidInstructionData
  setReturnData b n

@[noinline] def retViaCallee (n : UInt64) : SolanaM Unit := do
  let b ← stackAlloc 32
  retFrom b n

@[noinline] def copyRequired (out : Ptr) (n : UInt64) : SolanaM Unit := do
  let b ← stackAlloc 32
  SolanaM.require (n <= 32) Err.invalidInstructionData
  memcpy (out + 8) b n

/-- Writes `0` to `out[8..12]` iff the first `n` bytes of `b` are zero. -/
@[noinline] def cmpRequired (out : Ptr) (n : UInt64) : SolanaM Unit := do
  let b ← stackAlloc 32
  let zeros ← stackAlloc 32
  let res ← stackAlloc 8
  memset zeros 0 32
  SolanaM.require (n <= 32) Err.invalidInstructionData
  sysMemcmp b zeros n res
  let r ← loadU32 res 0
  storeU64 out 8 r.toUInt64

@[noinline] def loadRequired (out : Ptr) (i : UInt64) : SolanaM Unit := do
  let b ← stackAlloc 32
  SolanaM.require (i <= 24) Err.invalidInstructionData
  let v ← loadU64 b i
  storeU64 out 8 v

/-- Reads through a pointer stored behind its parameter. -/
@[noinline] def retThrough (d : Ptr) (n : UInt64) : SolanaM Unit := do
  let p ← loadU64 d 0
  SolanaM.require (n <= 32) Err.invalidInstructionData
  setReturnData p n

/-- The buffer and the struct naming it live in one frame. -/
@[noinline] def retViaStruct (n : UInt64) : SolanaM Unit := do
  let b ← stackAlloc 32
  let d ← stackAlloc 8
  storeU64 d 0 b
  retThrough d n

@[noinline] def retStoreParam (b : Ptr) (n : UInt64) : SolanaM Unit := do
  let d ← stackAlloc 8
  storeU64 d 0 b
  retThrough d n

/-- The buffer is two frames above the read, named by a struct in the frame between. -/
@[noinline] def retViaParamStruct (n : UInt64) : SolanaM Unit := do
  let b ← stackAlloc 32
  retStoreParam b n

@[inline] def withArgs (input : Ptr) (k : Ptr → UInt64 → SolanaM Unit) : SolanaM Unit := do
  let (acc, ix, _) ← Input.parse1 input
  let n ← loadU64 ix.ptr 0
  let out := AccountView.dataPtr acc
  storeU64 out 0 (← dirty (n + 0x1111111111111111))
  k out n

def entryRetRequired (input : Ptr) : SolanaM Unit := withArgs input fun _ n => retRequired n
def entryRetIf (input : Ptr) : SolanaM Unit := withArgs input fun _ n => retIf n
def entryRetViaCallee (input : Ptr) : SolanaM Unit := withArgs input fun _ n => retViaCallee n
def entryRetViaStruct (input : Ptr) : SolanaM Unit := withArgs input fun _ n => retViaStruct n
def entryRetViaParamStruct (input : Ptr) : SolanaM Unit := withArgs input fun _ n => retViaParamStruct n
def entryCopy (input : Ptr) : SolanaM Unit := withArgs input copyRequired
def entryCmp (input : Ptr) : SolanaM Unit := withArgs input cmpRequired
def entryLoad (input : Ptr) : SolanaM Unit := withArgs input loadRequired

end Examples.ZeroFillRepro
