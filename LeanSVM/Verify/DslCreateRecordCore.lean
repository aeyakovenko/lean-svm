import LeanSVM.CPI

/-!
# LeanSVM.Verify.DslCreateRecordCore

PDA-signed `Allocate` and `Assign`, used to create a program-owned record (`aeyakovenko/lean-svm#140`).
This module has no proofs. What a successful call does is proved in `DslCreateRecordCpi`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCreateRecord

open LeanSVM

/-- PDA-signed `SystemProgram::Allocate`. `signersPtr` is one ready `SolSignerSeedsC`.
    128 stack bytes: 40 instruction, 16 meta, 56 info, 16 data. No heap. -/
@[noinline] def cpiExecAllocate (sysProg acc : AccountView) (space : UInt64) (signersPtr : Ptr) :
    SolanaM Unit := do
  let buf ← stackAlloc 128
  storeU32 (buf + 112) 0 8
  storeU64 (buf + 112) 4 space
  CPI.writeMeta (buf + 40) acc 1 1
  CPI.writeAccountInfo (buf + 56) acc
  CPI.writeInstruction buf (AccountView.keyPtr sysProg) (buf + 40) 1 (buf + 112) 12
  let rc ← sysInvokeSignedC buf (buf + 56) 1 signersPtr 1
  SolanaM.require (rc == 0) rc

/-- PDA-signed `SystemProgram::Assign` to the 32-byte key at `newOwner`.
    152 stack bytes: 40 instruction, 16 meta, 56 info, 40 data. No heap. -/
@[noinline] def cpiExecAssign (sysProg acc : AccountView) (newOwner : Ptr) (signersPtr : Ptr) :
    SolanaM Unit := do
  let buf ← stackAlloc 152
  storeU32 (buf + 112) 0 1
  pubkeyCopy (buf + 112 + 4) newOwner
  CPI.writeMeta (buf + 40) acc 1 1
  CPI.writeAccountInfo (buf + 56) acc
  CPI.writeInstruction buf (AccountView.keyPtr sysProg) (buf + 40) 1 (buf + 112) 36
  let rc ← sysInvokeSignedC buf (buf + 56) 1 signersPtr 1
  SolanaM.require (rc == 0) rc

end LeanSVM.Verify.DslCreateRecord
