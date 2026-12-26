/-
  LeanSVM.Svm.CertPdaProg (`lean-svm#173`): the smallest programs that derive a program address, with one constant
  seed. The seed table is in a stack buffer, as `PdaSeeds.writeTable` builds it: one descriptor at `+0`, the seed at
  `+16`, the address at `+24`, the bump at `+56`. The program id is read from the input, and
  one of them searches in a helper.
-/
import LeanSVM

set_option autoImplicit false

namespace LeanSVM.Svm.CertPdaProg

open LeanSVM

/-- `sol_create_program_address`: store the first word of the address. -/
def createEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  let buf ← stackAlloc 64
  storeU64 buf 0 (buf + 16)
  storeU64 buf 8 4
  storeU32 buf 16 0x544f5641
  let rc ← createProgramAddress buf 1 (input + 16) (buf + 24)
  SolanaM.require (rc == 0) 2
  let word ← loadU64 buf 24
  rawStoreU64 (input + 96) word

/-- `sol_try_find_program_address`: store the bump. -/
def findEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  let buf ← stackAlloc 64
  storeU64 buf 0 (buf + 16)
  storeU64 buf 8 4
  storeU32 buf 16 0x544f5641
  let rc ← tryFindProgramAddress buf 1 (input + 16) (buf + 24) (buf + 56)
  SolanaM.require (rc == 0) 2
  let bump ← loadU8 buf 56
  rawStoreU64 (input + 96) bump.toUInt64

/-- The search in a function of its own: the program id is that function's parameter. -/
@[noinline] def findBump (programId : Ptr) : SolanaM UInt64 := do
  let buf ← stackAlloc 64
  storeU64 buf 0 (buf + 16)
  storeU64 buf 8 4
  storeU32 buf 16 0x544f5641
  let rc ← tryFindProgramAddress buf 1 programId (buf + 24) (buf + 56)
  SolanaM.require (rc == 0) 2
  let bump ← loadU8 buf 56
  return bump.toUInt64

/-- `findEntry` through `findBump`. -/
def helperEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  let bump ← findBump (input + 16)
  rawStoreU64 (input + 96) bump

end LeanSVM.Svm.CertPdaProg
