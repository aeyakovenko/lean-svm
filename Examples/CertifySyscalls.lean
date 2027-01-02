import LeanSVM

/-! Smallest programs for `sol_memcpy_`, `sol_memcmp_` and `sol_log_compute_units_` under `certify`. -/

open LeanSVM

namespace Examples.CertifySyscalls

def copy (input : Ptr) : SolanaM Unit := do
  let (acc, _, _) ← Input.parse1 input
  let dlen ← AccountView.dataLen acc
  SolanaM.require (dlen >= 16) Err.invalidAccountData
  memcpy (acc + (ABI.accDataOffset + 8)) (acc + ABI.accDataOffset) 8

def compare (input : Ptr) : SolanaM Unit := do
  let (acc, _, _) ← Input.parse1 input
  let dlen ← AccountView.dataLen acc
  SolanaM.require (dlen >= 16) Err.invalidAccountData
  let res ← stackAlloc 8
  sysMemcmp (acc + ABI.accDataOffset) (acc + (ABI.accDataOffset + 8)) 8 res
  let r ← loadU32 res 0
  AccountView.writeDataU64 acc 0 r.toUInt64

def units (input : Ptr) : SolanaM Unit := do
  let (acc, _, _) ← Input.parse1 input
  let dlen ← AccountView.dataLen acc
  SolanaM.require (dlen >= 16) Err.invalidAccountData
  logComputeUnits

end Examples.CertifySyscalls
