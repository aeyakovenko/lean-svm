/-
  LeanSVM.Svm.CertSyscallProg (`lean-svm#173`): smallest handlers reaching each dynamic-pointer
  syscall. `scripts/check-certify-kernel.sh` dumps their certificates and compiles them. The
  dumped theorems keep `SyscallWitness` and `NamedFrontendTcb` as premises.
-/
import LeanSVM

set_option autoImplicit false

namespace LeanSVM.Svm.CertSyscallProg

open LeanSVM

def returnDataEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  setReturnData (input + 96) 8

def sha256Entry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  let _ ← sha256 (input + 96) 1 (input + 200)

def invokeEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  let ix ← rawStackAlloc 40
  rawStoreU64 ix (input + 96)
  rawStoreU64 (ix + 8) 0
  rawStoreU64 (ix + 16) 0
  rawStoreU64 (ix + 24) 0
  rawStoreU64 (ix + 32) 0
  let _ ← sysInvokeSignedC ix 0 0 0 0

end LeanSVM.Svm.CertSyscallProg
