/-
  Examples.KeccakCheck
  Zero-heap Solana program for the `sol_keccak256` syscall: hashes the instruction data, passed as TWO
  slices (first half, second half) to exercise the multi-slice path, into a 32-byte account.

  Accounts:
    0. `[writable]` State account (exactly 32 bytes, owned by this program): receives `keccak256(ix_data)`.
-/
import LeanSVM

open LeanSVM

namespace Examples.KeccakCheck

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (stateAcc, ix, progId) ← Input.parse1 input
  let writable ← AccountView.isWritable stateAcc
  SolanaM.require writable Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr stateAcc) progId
  SolanaM.require owned Err.illegalOwner
  let dlen ← AccountView.dataLen stateAcc
  SolanaM.require (dlen == 32) Err.invalidAccountData

  -- Two `SolBytes` descriptors `(ptr, len)` on the stack: `ix[0..h]` and `ix[h..len]`.
  let half := ix.len >>> 1
  let desc ← stackAlloc 32
  storeU64 desc 0 ix.ptr
  storeU64 desc 8 half
  storeU64 desc 16 (ix.ptr + half)
  storeU64 desc 24 (ix.len - half)

  let rc ← keccak256 desc 2 (AccountView.dataPtr stateAcc)
  SolanaM.require (rc == 0) Err.invalidArgument

end Examples.KeccakCheck
