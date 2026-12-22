import LeanSVM.CPI

/-!
# LeanSVM.Verify.DslCreateRecordCore

Executable step that creates a program-owned record at a PDA (`aeyakovenko/lean-svm#140`).
This module has no proofs, so entry elaboration can import it cheaply. What a successful run does is
proved in `DslCreateRecordRun`.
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

/-- Whether the System program owns `acc` (all 32 owner bytes are zero). -/
@[inline] def systemOwned (acc : AccountView) : SolanaM Bool := do
  let p := AccountView.ownerPtr acc
  let w0 ← rawLoadU64 p
  let w1 ← rawLoadU64 (p + 8)
  let w2 ← rawLoadU64 (p + 16)
  let w3 ← rawLoadU64 (p + 24)
  return (w0 ||| w1 ||| w2 ||| w3) == 0

/-- Turn `target` into an account of `space` zero bytes owned by the program whose id is at `pid`,
    holding at least `lamports`. `payer` pays what is missing. -/
@[inline] def allocateRecord (sysProg payer target : AccountView) (pid : Ptr) (lamports space : UInt64)
    (signersPtr : Ptr) : SolanaM Unit := do
  CPI.checkSystemProg sysProg
  let payerW ← AccountView.isWritable payer
  let targetW ← AccountView.isWritable target
  SolanaM.require (payerW && targetW) Err.invalidAccountData
  let same ← pubkeyEq (AccountView.keyPtr payer) (AccountView.keyPtr target)
  SolanaM.require (!same) Err.invalidAccountData
  let len ← AccountView.dataLen target
  let unowned ← systemOwned target
  SolanaM.require (len == 0 && unowned) Err.accountAlreadyInitialized
  let held ← AccountView.lamports target
  if held < lamports then CPI.systemTransfer sysProg payer target (lamports - held)
  cpiExecAllocate sysProg target space signersPtr
  cpiExecAssign sysProg target pid signersPtr

end LeanSVM.Verify.DslCreateRecord
