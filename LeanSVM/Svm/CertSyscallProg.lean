/-
  LeanSVM.Svm.CertSyscallProg (`lean-svm#173`): smallest handlers reaching each dynamic-pointer
  syscall, plus two that read `Clock` offsets 0 and 32.
  `scripts/check-certify-kernel.sh` dumps their certificates and compiles them. `returnDataEntry`,
  `log64Entry`, `sha256Entry` and the `logUnits` entries also pass `--kernel-proof` with no premise.
  The dumped `invokeEntry` theorem keeps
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

/-- Two logs of the compute units: one between two stores, one at the end. `sol_log_compute_units_`
    takes no argument and reads and writes no memory. -/
def logUnitsEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  rawStoreU64 (input + 96) n
  logComputeUnits
  rawStoreU64 (input + 104) n
  logComputeUnits

@[noinline] def storeAndLogUnits (input : Ptr) (n : UInt64) : SolanaM Unit := do
  rawStoreU64 (input + 96) n
  logComputeUnits
  rawStoreU64 (input + 104) n

/-- The log of the compute units in a helper frame. -/
def logUnitsHelperEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  storeAndLogUnits input n

/-- The log of the compute units with a stack buffer of the program's own. -/
def logUnitsBufferEntry (input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  let n ← rawLoadU64 input
  storeU64 buf 0 n
  logComputeUnits
  let m ← loadU64 buf 0
  rawStoreU64 (input + 96) m

/-- Copies 16 bytes inside account memory via `sol_memcpy_`. -/
def memcpyEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  memcpy (input + 128) (input + 96) 16

/-- Fills 16 bytes inside account memory via `sol_memset_`, then stores a word after it. -/
def memsetEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  sysMemset (input + 96) 7 16
  rawStoreU64 (input + 120) n

/-- Compares two 16-byte slices in account memory via `sol_memcmp_` and stores the result. -/
def memcmpEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  sysMemcmp (input + 96) (input + 112) 16 (input + 128)
  let r ← loadU32 (input + 128) 0
  rawStoreU64 (input + 136) r.toUInt64

/-- Copies 16 bytes from account memory into a `stackAlloc` buffer via `sol_memcpy_`. -/
def memcpyBufferEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  let buf ← stackAlloc 16
  memcpy buf (input + 96) 16
  let w ← loadU64 buf 0
  rawStoreU64 (input + 128) w

/-- Fills a 16-byte `stackAlloc` buffer via `sol_memset_` and stores its first word. -/
def memsetBufferEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  let buf ← stackAlloc 16
  sysMemset buf 7 16
  let w ← loadU64 buf 0
  rawStoreU64 (input + 96) w

/-- Fills a `stackAlloc` buffer, compares it against account memory via `sol_memcmp_` into a second `stackAlloc` buffer. -/
def memcmpBufferEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  SolanaM.require (n != 0) 1
  let buf ← stackAlloc 16
  let res ← stackAlloc 8
  sysMemset buf 7 16
  sysMemcmp buf (input + 96) 16 res
  let r ← loadU32 res 0
  rawStoreU64 (input + 128) r.toUInt64

/-- Negative test: `sol_memcpy_` with an input-controlled length must be refused by `--kernel-proof`. -/
def memcpyUnboundedEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  memcpy (input + 128) (input + 96) n

/-- Negative test: `sol_memcpy_` overflowing an 8-byte `stackAlloc` buffer must be refused by `--kernel-proof`. -/
def memcpyBufferOverflowEntry (input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  memcpy buf (input + 96) 16
  let w ← loadU64 buf 0
  rawStoreU64 (input + 128) w

/-- Negative test: `sol_memcpy_` reading from an unchecked pointer into a `stackAlloc` buffer must be refused. -/
def memcpyBufferBadSrcEntry (input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 16
  let bad ← rawLoadU64 input
  memcpy buf bad 16
  let w ← loadU64 buf 0
  rawStoreU64 (input + 128) w

end LeanSVM.Svm.CertSyscallProg
