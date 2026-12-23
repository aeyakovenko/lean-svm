import LeanSVM.Verify.DslCreateRecordCore
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.TransactionDsl
import LeanSVM.Verify.Hygiene
import LeanSVM.Compiler.CertifyDriver

/-!
# LeanSVM.Verify.CloseLifeTest

A program with a declared close, for the test in the VM (`svm-runner/tests/close_revival.rs`, `lean-svm#199`): it
creates a record at a program-derived address, uses it and closes it. The second data byte chooses the operation.

Accounts: System program, payer, record, and two accounts whose keys are seeds of the record's address.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.CloseLifeTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslCreateRecord LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.VerifiedCpiHandler

def TAG : UInt64 := 77

def closeRecord : VerifiedCloseHandler (Fin 5) 2 Unit Unit where
  target   := 2
  dest     := 1
  specs    := [(2, { writable := true, owner := .program, minSize := 64, magic := some (0, TAG) }),
               (1, { writable := true, signer := true })]
  distinct := [(2, 1)]
  read     := Pure.pure ()
  compute  := fun _ _ => Pure.pure ()
  event    := fun _ _ _ lam => ⟨99, lam, 0, 0, 0⟩

theorem closeRecord_safe : closeRecord.toClose.Safe := by dsl_safe closeRecord
theorem closeRecord_bounded : closeRecord.toClose.Bounded := by dsl_bounded closeRecord

@[noinline] def close (input : Ptr) : SolanaM Unit :=
  dsl_entry closeRecord noClock Err.invalidAccountData input

theorem close_eq : close = closeRecord.entryNoClock Err.invalidAccountData :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

/-- Create the record. Only its first word is written, so a leftover in the last one would be seen. -/
@[noinline] def create (sys payer record pid a b : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 88
  let sig ← CPI.writePdaSigner4 buf 7 (AccountView.keyPtr a) (AccountView.keyPtr b) bump
  allocateRentExempt sys payer record pid 64 (by decide) sig
  storeU64 (AccountView.dataPtr record) 0 TAG

/-- Use the record: it must be owned by the program and carry the tag. Counts in the last word. -/
@[noinline] def use (record pid : Ptr) : SolanaM Unit := do
  let own ← pubkeyEq (AccountView.ownerPtr record) pid
  SolanaM.require own Err.illegalOwner
  let len ← AccountView.dataLen record
  SolanaM.require (len == 64) Err.accountDataTooSmall
  let tag ← loadU64 (AccountView.dataPtr record) 0
  SolanaM.require (tag == TAG) Err.invalidAccountData
  let count ← loadU64 (AccountView.dataPtr record) 56
  storeU64 (AccountView.dataPtr record) 56 (count + 1)

@[inline] def body (input : Ptr) : SolanaM Unit := do
  let p ← parsePrefixStrict 5 input
  SolanaM.require (p.ix.len >= 2) Err.invalidInstructionData
  let bump ← loadU8 p.ix.ptr 0
  let op ← loadU8 p.ix.ptr 1
  if op == 0 then create (p.slot 0) (p.slot 1) (p.slot 2) p.pid (p.slot 3) (p.slot 4) bump
  else if op == 1 then use (p.slot 2) p.pid
  else close input

def entry (input : Ptr) : SolanaM Unit := unroll_entry [body] (body input)

/-- What a successful close leaves, before the transaction ends, whatever the other accounts are. -/
theorem close_leaves_nothing {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (bounds : AgaveTxBounds c ms sg ix) {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)} {post : SvmState}
    (ok : close ACC_MEM_LO { serializeTxWithCpi c ms sg ix pid cpi with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post) :
    ∃ count : 5 ≤ ms.length,
      ClosedAfter c (commitIx c ms sg post) pid (ms[(prefixIndex 5 count 2).val].key)
        (ms[(prefixIndex 5 count 1).val].key) := by
  obtain ⟨count, _, closed⟩ :=
    closeRecord.closed_of_entryNoClock closeRecord_safe closeRecord_bounded _ bounds (close_eq ▸ ok)
  exact ⟨count, closed⟩

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry with
  | .ok res => unless res.lowerValid && res.heapBytes == 0 do throwError "entry: not certified"
  | .error err => throwError "entry: {err}"

end LeanSVM.Verify.CloseLifeTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CloseLifeTest."
