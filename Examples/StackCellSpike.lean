/-
  Examples.StackCellSpike
  Buffers taken from the cell (lean-svm#173): a helper that allocates and hands the buffer back, called at
  several depths, before and after a CPI. Every buffer must be zero when taken and keep what was written to it.

  Accounts: `[System Program, payer (writable, signer), payee (writable)]`.
  Instruction data: 1 byte. 0: allocate only. 1: with a transfer between the allocations. 2: a check that fails.
-/
import LeanSVM

open LeanSVM

namespace Examples.StackCellSpike

@[noinline] def take (tag : UInt64) : SolanaM Ptr := do
  let b ← stackAlloc 40
  let a ← loadU64 b 0
  let z ← loadU64 b 32
  SolanaM.require (a == 0 && z == 0) 100
  storeU64 b 0 tag
  storeU64 b 32 tag
  sysLog64 b tag 0 0 0
  pure b

@[noinline] def check (b : Ptr) (tag : UInt64) : SolanaM Unit := do
  let a ← loadU64 b 0
  let z ← loadU64 b 32
  SolanaM.require (a == tag && z == tag) 101

@[noinline] def deeper1 (tag : UInt64) : SolanaM Ptr := do
  let own ← take (tag + 1)
  let b ← take tag
  check own (tag + 1)
  pure b

@[noinline] def deeper2 (tag : UInt64) : SolanaM Ptr := do
  let own ← take (tag + 10)
  let b ← deeper1 tag
  check own (tag + 10)
  pure b

@[noinline] def transfer (sysProg payer payee : AccountView) : SolanaM Unit := do
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  storeU32 data 0 2
  storeU64 data 4 1000
  LeanSVM.CPI.writeMeta metas        payer 1 1
  LeanSVM.CPI.writeMeta (metas + 16) payee 1 0
  LeanSVM.CPI.writeAccountInfo infos        payer
  LeanSVM.CPI.writeAccountInfo (infos + 56) payee
  LeanSVM.CPI.writeInstruction buf (AccountView.keyPtr sysProg) metas 2 data 12
  let rc ← sysInvokeSignedC buf infos 2 0 0
  SolanaM.require (rc == 0) rc

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (sysProg, payer, payee, ix, _progId) ← Input.parseStrict3 input
  SolanaM.require (ix.len == 1) Err.invalidInstructionData
  let tag ← loadU8 ix.ptr 0
  let b1 ← take 1
  let b2 ← deeper2 2
  let b3 ← take 3
  if tag == 1 then
    transfer sysProg payer payee
  let b4 ← deeper2 4
  let b5 ← take 5
  check b1 1
  check b2 2
  check b3 3
  check b4 4
  check b5 5
  SolanaM.require (tag != 2) 102

end Examples.StackCellSpike
