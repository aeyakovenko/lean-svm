/-
  Examples.PdaReturnData
  Zero-heap Solana program testing native PDA & return-data syscalls on LiteSVM:
  - `sol_try_find_program_address` (`tryFindProgramAddress`)
  - `sol_create_program_address` (`createProgramAddress`)
  - `sol_set_return_data` (`setReturnData`) + `sol_get_return_data` (`getReturnData`)

  Accounts:
    0. `[writable]` State account (owned by program, >= 64 bytes)

  Instruction dispatch (`ix[0]`):
    - `0`: `tryFindProgramAddress` on seed `ix[1..]` + round-trip verification via `createProgramAddress`.
           Writes `data[0..32]` = PDA, `data[32]` = canonical bump.
    - `1`: `createProgramAddress` on `[ix[2..], [ix[1]]]`.
           Writes `data[0..32]` = PDA (when `rc == 0`), `data[32..40]` = `rc` (u64).
    - `2`: `setReturnData(ix[1..])` then `getReturnData(data[8..32], 24, data[32..64])`.
           Writes `data[0..8]` = full return-data length (u64), `data[8..32]` = up to 24 bytes,
           `data[32..64]` = 32-byte `program_id`.
-/
import LeanSVM

open LeanSVM

namespace Examples.PdaReturnData

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (stateAcc, ix, progId) ← Input.parse1 input
  let writable ← AccountView.isWritable stateAcc
  SolanaM.require writable Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr stateAcc) progId
  SolanaM.require owned Err.illegalOwner
  let dlen ← AccountView.dataLen stateAcc
  SolanaM.require (dlen >= 64) Err.invalidAccountData
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData

  let tag ← loadU8 ix.ptr 0
  let outBase := AccountView.dataPtr stateAcc

  if tag == 0 then
    -- Single seed slice descriptor `[ptr, len]` on stack
    let seedDesc ← stackAlloc 32
    storeU64 seedDesc 0 (ix.ptr + 1)
    storeU64 seedDesc 8 (ix.len - 1)
    let rc ← tryFindProgramAddress seedDesc 1 progId outBase (outBase + 32)
    SolanaM.require (rc == 0) Err.invalidSeeds
    -- Round-trip check with `sol_create_program_address` using `[seed, [bump]]`
    storeU64 seedDesc 16 (outBase + 32)
    storeU64 seedDesc 24 1
    let checkBuf ← stackAlloc 32
    let rc2 ← createProgramAddress seedDesc 2 progId checkBuf
    SolanaM.require (rc2 == 0) Err.invalidSeeds
    let eq ← pubkeyEq outBase checkBuf
    SolanaM.require eq Err.invalidSeeds
  else if tag == 1 then
    SolanaM.require (ix.len >= 2) Err.invalidInstructionData
    let seedDesc ← stackAlloc 32
    storeU64 seedDesc 0 (ix.ptr + 2)
    storeU64 seedDesc 8 (ix.len - 2)
    storeU64 seedDesc 16 (ix.ptr + 1)
    storeU64 seedDesc 24 1
    let rc ← createProgramAddress seedDesc 2 progId outBase
    AccountView.writeDataU64 stateAcc 32 rc
  else if tag == 2 then
    setReturnData (ix.ptr + 1) (ix.len - 1)
    let totalLen ← getReturnData (outBase + 8) 24 (outBase + 32)
    AccountView.writeDataU64 stateAcc 0 totalLen
  else
    SolanaM.fail Err.invalidInstructionData

/-! ### Kernel-Checked Pure Lean Smoke Tests (`sysGetReturnData` & PDA Syscalls) -/

theorem sysGetReturnData_roundtrip_smoke :
    (let s0 : SvmState := { SvmState.empty with
       callerProgramId := List.replicate 32 0xAB }
     let s1 := s0.writeBytes 0x200000100 [10, 20, 30, 40, 50]
     match sysSetReturnData 0x200000100 5 s1 with
     | .ok () s2 =>
       match sysGetReturnData 0x200000200 3 0x200000300 s2 with
       | .ok totalLen s3 =>
         totalLen == 5 &&
         s3.readBytes 0x200000200 3 == [10, 20, 30] &&
         s3.readBytes 0x200000300 32 == List.replicate 32 0xAB
       | .err _ _ => false
     | .err _ _ => false) = true := by
  decide

theorem sysCreateProgramAddress_rejects_too_many_seeds :
    (match sysCreateProgramAddress 0x200000100 17 0x200000200 0x200000300 SvmState.empty with
     | .ok rc _ => rc == 1
     | .err _ _ => false) = true := by
  decide

theorem sysTryFindProgramAddress_rejects_16_seeds :
    (match sysTryFindProgramAddress 0x200000100 16 0x200000200 0x200000300 0x200000320 SvmState.empty with
     | .ok rc _ => rc == 1
     | .err _ _ => false) = true := by
  decide

end Examples.PdaReturnData
