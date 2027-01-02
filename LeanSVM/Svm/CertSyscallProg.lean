/-
  LeanSVM.Svm.CertSyscallProg (`lean-svm#173`): smallest handlers reaching each dynamic-pointer
  syscall, plus two that read `Clock` offsets 0 and 32.
  `scripts/check-certify-kernel.sh` dumps their certificates and compiles them. `returnDataEntry`,
  `log64Entry`, `logUnitsEntry`, `sha256Entry` and the `mem…Entry` ones also pass `--kernel-proof` with no premise;
  the `memcpy…Entry` and `memcmp…Entry` ones are refused. The dumped `invokeEntry` theorem keeps
  `SyscallWitness` and `NamedFrontendTcb` as premises, the dumped clock theorems keep `NamedFrontendTcb`.
-/
import LeanSVM

set_option autoImplicit false

namespace LeanSVM.Svm.CertSyscallProg

open LeanSVM

def returnDataEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  setReturnData (input + 96) 8

/-- `sol_set_return_data` refuses more than 1024 bytes, so this program errs when the first word
    is not zero. Fixture for programs with a refusing path. -/
def refusingReturnDataEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  if n == 0 then setReturnData (input + 96) 8
  else setReturnData (input + 96) 2000

/-- A store, an event log and a store, the shape of the log at the end of a `dsl_entry` handler. -/
def log64Entry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  rawStoreU64 (input + 96) n
  log64 1 n 0 0 0
  rawStoreU64 (input + 104) n

/-- The compute units are logged between two stores and at the end. -/
def logUnitsEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  rawStoreU64 (input + 96) n
  sysLogComputeUnits
  rawStoreU64 (input + 104) n
  sysLogComputeUnits

/-- Fills, copies and compares 16 bytes of the input, with no stack buffer (lean-svm#329). -/
def memInputEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  memset (input + 96) n 16
  memcpy (input + 112) (input + 96) 16
  sysMemcmp (input + 112) (input + 200) 16 (input + 128)

/-- The same with stack buffers, over a length from the input that the program has bounded. -/
def memBufferEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 (input + 96)
  SolanaM.require (n <= 32) 1
  let buf ← stackAlloc 32
  let res ← stackAlloc 8
  memset buf 7 n
  memcpy (input + 104) buf n
  sysMemcmp (input + 200) buf n res
  let r ← loadU32 res 0
  rawStoreU64 (input + 136) r.toUInt64

@[noinline] def copyKey (dst src : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 32
  memcpy buf src 32
  memcpy dst buf 32

/-- The calls in a helper that gets its pointers from the entry. -/
def memHelperEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  copyKey (input + 96) (input + 16)

/-- A copy into a stack buffer before the accounts are parsed: what it writes is no account. -/
def memBeforeWalkEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 (input + 96)
  SolanaM.require (n <= 32) 1
  let buf ← stackAlloc 32
  memset buf 0 32
  memcpy buf (input + 16) n
  let (acc, _, _) ← Input.parse1 input
  let key ← loadU64 buf 0
  storeU64 acc.dataPtr 0 key

/-- Copies from an address read from the input that `inputAddr` has checked. -/
def memCheckedEntry (input : Ptr) : SolanaM Unit := do
  let p ← rawLoadU64 (input + 96)
  let q ← inputAddr p 48
  memcpy (input + 104) q 48

/-- A copy on one side of a branch, with code after it. -/
def memBranchEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 (input + 96)
  if n > 1 then memcpy (input + 112) (input + 16) 16
  rawStoreU64 (input + 136) n

/-- The clock, a program address and copies of both, in one program. -/
def memMixedEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  let clock ← stackAlloc 40
  let rc ← sysGetClock clock
  SolanaM.require (rc == 0) 2
  let buf ← stackAlloc 64
  storeU64 buf 0 (buf + 16)
  storeU64 buf 8 4
  storeU32 buf 16 0x544f5641
  let rc ← createProgramAddress buf 1 (input + 16) (buf + 24)
  SolanaM.require (rc == 0) 3
  memcpy (input + 96) (buf + 24) 32
  memcpy (input + 136) clock 40

/-- Copies from an address read from the input, which may be that of a saved register. -/
def memcpyInputPointerEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  memcpy (input + 96) n 16

/-- Copies the stack cell, which the source does not have. -/
def memcpyCellEntry (input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 32
  memcpy buf (input + 16) 32
  memcpy (input + 96) 0x20003FFF8 8

/-- Compares with the bytes at an address read from the input. -/
def memcmpInputPointerEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  sysMemcmp input n 16 (input + 96)

/-- Compares over a length read from the input, without a bound. -/
def memcmpInputLengthEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 (input + 96)
  sysMemcmp input (input + 16) n (input + 104)

/-- Hashes one 8-byte slice. The descriptor `(input + 96, 8)` is written into account memory
    first, so both it and the bytes it names are in account memory for every input. -/
def sha256Entry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  rawStoreU64 (input + 96) (input + 96)
  rawStoreU64 (input + 104) 8
  let _ ← sha256 (input + 96) 1 (input + 200)

/-- Hashes two 8-byte slices, a prefix and a value. -/
def sha256PairEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  rawStoreU64 (input + 96) (input + 128)
  rawStoreU64 (input + 104) 8
  rawStoreU64 (input + 112) input
  rawStoreU64 (input + 120) 8
  let _ ← sha256 (input + 96) 2 (input + 200)

/-- The second slice pointer comes from the input. -/
def sha256InputPointerEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  rawStoreU64 (input + 96) (input + 128)
  rawStoreU64 (input + 104) 8
  rawStoreU64 (input + 112) n
  rawStoreU64 (input + 120) 8
  let _ ← sha256 (input + 96) 2 (input + 200)

/-- The second slice length comes from the input. -/
def sha256InputLengthEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  rawStoreU64 (input + 96) (input + 128)
  rawStoreU64 (input + 104) 8
  rawStoreU64 (input + 112) input
  rawStoreU64 (input + 120) n
  let _ ← sha256 (input + 96) 2 (input + 200)

/-- A length word of the table is overwritten by a value from the input. -/
def sha256OverwrittenEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  rawStoreU64 (input + 96) (input + 128)
  rawStoreU64 (input + 104) 8
  rawStoreU64 (input + 112) input
  rawStoreU64 (input + 120) 8
  rawStoreU64 (input + 104) n
  let _ ← sha256 (input + 96) 2 (input + 200)

/-- System Program `Assign` of account 0 to the owner it already has, which `defaultCpiHandler`
    accepts without signer or writable privileges. One 144-byte buffer holds the program key (`+0`),
    account meta (`+32`), account info (`+48`) and instruction (`+104`).

    To keep the dumped certificate within the heartbeat budget the instruction data is not copied:
    it is `input + 44 .. input + 80`, the `u32` tag 1 followed by account 0's owner. The tag is
    written over bytes 24..31 of account 0's pubkey (`input + 40`), and the word is restored after
    the CPI. So the invocation carries an altered pubkey: meta, account info and caller slot agree
    because all three read it from the same address, but a validator would not find that account.
    This fixture exercises certificate dumping and is not a deployable program. Account info fields
    the handler does not consult are left unwritten (they do appear in `cpiTrace`).

    The CPI returning `.ok` also needs `txDataAllocated ≤ MAX_TX_DATA_ALLOC`, and caller slot
    privileges that are either absent at key `0` or present for account 0's lamports.
    `RuntimeInputContract` pins neither these nor `cpiHandler`, so `sourceCorrespondence` over that
    domain does not hold for this program (nor for any program with a reachable CPI). -/
def invokeEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  let keyWord ← rawLoadU64 (input + 40)
  rawStoreU64 (input + 40) 0x100000000
  let buf ← rawStackAlloc 144
  rawStoreU64 buf 0
  rawStoreU64 (buf + 8) 0
  rawStoreU64 (buf + 16) 0
  rawStoreU64 (buf + 24) 0
  rawStoreU64 (buf + 32) (input + 16)
  rawStoreU64 (buf + 40) 0
  rawStoreU64 (buf + 48) (input + 16)
  rawStoreU64 (buf + 56) (input + 80)
  rawStoreU64 (buf + 72) (input + 96)
  rawStoreU64 (buf + 80) (input + 48)
  rawStoreU64 (buf + 104) buf
  rawStoreU64 (buf + 112) (buf + 32)
  rawStoreU64 (buf + 120) 1
  rawStoreU64 (buf + 128) (input + 44)
  rawStoreU64 (buf + 136) 36
  let _ ← sysInvokeSignedC (buf + 104) (buf + 48) 1 0 0
  rawStoreU64 (input + 40) keyWord

/-- `Clock.slot` (offset 0) and `Clock.unix_timestamp` (offset 32) from one syscall, the shape of
    Percolator's `getClockSlotAndTs`. -/
@[inline] def getClockSlotAndTs : SolanaM (UInt64 × UInt64) := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  let sl ← loadU64 buf 0
  let ts ← loadU64 buf 32
  return (sl, ts)

/-- Stores both clock words into account memory. The buffer is in the entry frame, where the
    certificate keeps one node per step. -/
def clockSlotAndTsEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  let (slot, ts) ← getClockSlotAndTs
  rawStoreU64 (input + 96) slot
  rawStoreU64 (input + 104) ts

@[noinline] def storeClockSlotAndTs (input : Ptr) : SolanaM Unit := do
  let (slot, ts) ← getClockSlotAndTs
  rawStoreU64 (input + 96) slot
  rawStoreU64 (input + 104) ts

/-- The same reads in a helper frame. The buffer must be displaced there, so one combined
    certificate node has to consume both loads. -/
def clockHelperEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  storeClockSlotAndTs input

end LeanSVM.Svm.CertSyscallProg
