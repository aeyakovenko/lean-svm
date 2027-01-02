import LeanSVM

/-! Wrong variants of `Examples.CertifySyscalls` that must stay refused
(`scripts/check-certify-examples.sh`). They elaborate; `lean-svm` refuses them. -/

open LeanSVM

namespace Examples.CertifySyscallsRefused

/-- 16 bytes into an 8 byte buffer. -/
def copyTooLong (input : Ptr) : SolanaM Unit := do
  let (acc, _, _) ← Input.parse1 input
  let buf ← stackAlloc 8
  memcpy buf (acc + ABI.accDataOffset) 16

/-- Reads 16 bytes of an 8 byte buffer. -/
def compareTooLong (input : Ptr) : SolanaM Unit := do
  let (acc, _, _) ← Input.parse1 input
  let buf ← stackAlloc 8
  let res ← stackAlloc 8
  sysMemcmp buf (acc + ABI.accDataOffset) 16 res

/-- The 4 byte result starts at the end of its buffer. -/
def compareResultOutside (input : Ptr) : SolanaM Unit := do
  let (acc, _, _) ← Input.parse1 input
  let res ← stackAlloc 8
  sysMemcmp (acc + ABI.accDataOffset) (acc + (ABI.accDataOffset + 8)) 8 (res + 8)

end Examples.CertifySyscallsRefused
