import LeanSVM.Verify.DslCreateRecordCore
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerCloses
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
open LeanSVM.Verify.DslCreateRecord LeanSVM.Verify.DslGenericEntry LeanSVM.Verify.CallRecord
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslMultiWrite

def TAG : UInt64 := 77

/-- The payer who signs closes the record. -/
@[inline] def finish (_ : UInt64) : Handler 1 (Fin 5) 2 Unit Unit where
  targets := fun _ => 2
  specs := [(2, { writable := true, owner := .program, minSize := 64, magic := some (0, TAG) }),
    (1, { writable := true, signer := true })]
  errAlias := Err.invalidAccountData
  read := Pure.pure ()
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.nil
  event := fun _ slot _ => ⟨99, slot, 0, 0, 0⟩

/-- `finish`, after which the record is closed and its lamports go to the payer. -/
@[noinline] def close (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun now => (finish now).closes 0 1) getClockSlot Err.invalidAccountData input

theorem finish_safe (now : UInt64) : (finish now).toUpdateN.Safe :=
  (finish now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => { writable := true, owner := .program, minSize := 64, magic := some (0, TAG) })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => fun _ listed => nomatch listed)

theorem finish_bounded (now : UInt64) : (finish now).toUpdateN.Bounded := by
  refine (finish now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun _ _ _ _ => trivial)
  simp only [finish, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  all_goals decide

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

/-- What a successful close leaves, before the transaction ends, whatever the other accounts are: the record is closed,
    and its lamports are the payer's. `c₁` is what `finish` alone leaves. -/
theorem close_leaves_nothing {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix) (ran : RanCalling close c ms sg ix pid c' calls) :
    ∃ (c₁ : Chain) (count : 5 ≤ ms.length),
      let x := trailingInputs c ms sg ix pid (prefixIndex 5 count) 5
      RanCalling (Handler.entry finish getClockSlot Err.invalidAccountData) c ms sg ix pid c₁ calls ∧
        Handler.ClosedInto c c₁ c' (x.key 2) (x.key 1) :=
  Handler.ran_closes finish 0 1 (finish_safe _) (finish_bounded _) ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩
    (by change (2 : Fin 5) ≠ 1
        decide) bounds ran

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``entry with
  | .ok res => unless res.lowerValid && res.heapBytes == 0 do throwError "entry: not certified"
  | .error err => throwError "entry: {err}"

end LeanSVM.Verify.CloseLifeTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CloseLifeTest."
