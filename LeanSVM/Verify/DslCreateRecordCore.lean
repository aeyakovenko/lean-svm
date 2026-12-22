import LeanSVM.CPI
import LeanSVM.RecordAction

/-!
# LeanSVM.Verify.DslCreateRecordCore

Executable step that creates a program-owned record at the account it is given
(`aeyakovenko/lean-svm#140`). It does not say which address that is: see `createRecord`.
This module has no proofs, so entry elaboration can import it cheaply. What a successful run does is
proved in `DslCreateRecordRun` (machine state) and `DslCreateRecordChain` (accounts).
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

/-- The checks before a creation. Not inlined, like the other steps here: with their branches in the middle
    of a larger entry point the strict certificate check fails. -/
@[noinline] def requireCreatable (sysProg payer target : AccountView) : SolanaM Unit := do
  CPI.checkSystemProg sysProg
  let payerW ← AccountView.isWritable payer
  let targetW ← AccountView.isWritable target
  SolanaM.require (payerW && targetW) Err.invalidAccountData
  let same ← pubkeyEq (AccountView.keyPtr payer) (AccountView.keyPtr target)
  SolanaM.require (!same) Err.invalidAccountData
  let len ← AccountView.dataLen target
  let unowned ← systemOwned target
  SolanaM.require (len == 0 && unowned) Err.accountAlreadyInitialized

/-- `payer` pays what `target` lacks to hold `lamports`. -/
@[noinline] def fundRecord (sysProg payer target : AccountView) (lamports : UInt64) : SolanaM Unit := do
  let held ← AccountView.lamports target
  if held < lamports then CPI.systemTransfer sysProg payer target (lamports - held)

/-- Turn `target` into an account of `space` zero bytes owned by the program whose id is at `pid`,
    holding at least `lamports`. `createRecord` below is this step plus the record's fields. -/
@[inline] def allocateRecord (sysProg payer target : AccountView) (pid : Ptr) (lamports space : UInt64)
    (signersPtr : Ptr) : SolanaM Unit := do
  requireCreatable sysProg payer target
  fundRecord sysProg payer target lamports
  cpiExecAllocate sysProg target space signersPtr
  cpiExecAssign sysProg target pid signersPtr

/-- The lamports that make an account of `space` bytes rent-exempt, from the Rent sysvar. The result is
    never 0. The program has no floating point, so it accepts the two exemption thresholds `1.0` and `2.0`
    and rejects any other. It also rejects a rate of 0 and a rate above `2^39`, far above any real one.
    24 stack bytes. -/
@[noinline] def rentMinimum (space : UInt64) (_bound : space ≤ 10240) : SolanaM UInt64 := do
  let buf ← stackAlloc 24
  let rc ← getRent buf
  SolanaM.require (rc == 0) rc
  let rate ← loadU64 buf 0
  let threshold ← loadU64 buf 8
  SolanaM.require (rate - 1 < 0x8000000000) Err.invalidArgument
  let base := (128 + space) * rate
  if threshold == 0x3ff0000000000000 then return base
  SolanaM.require (threshold == 0x4000000000000000) Err.invalidArgument
  return base + base

/-- INTERNAL, for the create handler. `allocateRecord` with the lamports from the Rent sysvar. It checks
    neither that `target` is at its canonical address nor that `payer` signed. This module is not on the
    audited surface, so the audit refuses a program that uses this directly. -/
@[inline] def allocateRentExempt (sysProg payer target : AccountView) (pid : Ptr) (space : UInt64)
    (bound : space ≤ 10240) (signersPtr : Ptr) : SolanaM Unit := do
  let lamports ← rentMinimum space bound
  allocateRecord sysProg payer target pid lamports space signersPtr

/-- Create a record of `space` bytes at the account `target`, owned by the program whose id is at `pid`,
    and write `fields` into it. All other bytes are zero. The record holds at least `lamports`. `payer`
    pays what is missing, so lamports sent to the address in advance do not block creation. `signersPtr`
    holds the signer seeds for `target`.

    **It does not say which address `target` is.** Neither this step nor `createRecord_commit` relates the
    address to the seeds, and a bump chosen by the caller does not make the record unique
    (`aeyakovenko/lean-svm#137`). Use the step directly only after a check that `target` is the canonical
    address of the seeds, and sign with those same seeds.

    The step rejects a substituted System program (it would receive both signatures), accounts that are
    not writable, `payer = target`, and a target that already has data or an owner. Fields outside the
    record do not type-check. For a `space` known only at run time, test it with `if h : _` and pass `h`.
    The System program itself rejects a payer that lacks the missing lamports or did not sign for them, and
    a `space` above 10240 bytes (`MAX_PERMITTED_DATA_INCREASE`).

    If `target` already holds `lamports`, nothing is transferred, and then nobody checks that `payer` signed.
    A handler must require that signature itself.

    For direct use only: it takes any `lamports`, and a record that ends the transaction with 0 lamports is
    removed. A handler should take the amount from the rent rule.

    `createRecord_commit` assumes that the three slots used here are full ones, not duplicate markers. It
    assumes nothing about the other slots, nor that the three differ. `payer` and `target` have different
    keys because the step checks it. `payer` can be the System program: that fails if lamports are missing,
    because the System program does not sign, and otherwise it pays nothing. -/
@[inline] def createRecord (sysProg payer target : AccountView) (pid : Ptr) (lamports space : UInt64)
    (signersPtr : Ptr) (fields : Writes)
    (_fits : ∀ w ∈ fields.words, w.1.toNat + 8 ≤ space.toNat := by simp [Writes.put, Writes.nil]) :
    SolanaM Unit := do
  allocateRecord sysProg payer target pid lamports space signersPtr
  fields.emit (AccountView.dataPtr target) (pure ())

end LeanSVM.Verify.DslCreateRecord
