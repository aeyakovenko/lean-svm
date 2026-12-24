import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerLamportsFixtures.Proofs
import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Svm.CheckerLamportsTest

A program-owned account must hold lamports:
1. a program that relies on the default of `owner := .program` passes `#audit_check`,
2. its handler, run on serialized transactions, refuses an empty account with the `errLamports` of that
   account, both for the writable and for the read-only one, and accepts one lamport,
3. `owner := .account j` and `owner := .ownerOf j` have the same check, `owner := .any` does not and can use
   `Query.requireLamports`,
4. a written account whose spec names no owner is not checked, although its handler is `Safe`.
-/

set_option autoImplicit false

#audit_check LeanSVM.Svm.CheckerLamportsFixtures

namespace LeanSVM.Svm.CheckerLamportsTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Svm.CheckerLamportsFixtures.Impl LeanSVM.Svm.CheckerLamportsFixtures.Proofs

/-! ### Serialized transactions -/

def chain (record config : UInt64) : Chain :=
  mkChain [(recordKey, account recordKey record), (configKey, account configKey config)]

def metas : List TxAccMeta := [⟨recordKey, true⟩, ⟨configKey, false⟩]

def count (_ : UInt64) : Handler 1 (Fin 2) 0 (UInt64 × UInt64) UInt64 := { countHandler with }

def entry (input : Ptr) : SolanaM Unit := dsl_entry count noClock Err.invalidAccountData input

def run (record config : UInt64) : SvmStep Unit :=
  entry ACC_MEM_LO (serializeTx (chain record config) metas [] ByteArray.empty progId)

/-- Error code of a run, `none` if it succeeds. -/
def errorOf : SvmStep Unit → Option UInt64
  | .ok _ _ => none
  | .err code _ => some code

/-! ### The handler refuses 0 lamports and accepts 1 -/

/-- Writable record, default error. -/
theorem empty_record_refused : errorOf (run 0 1) = some Err.accountNotRentExempt := by decide +kernel

/-- Read-only configuration, error code of its own spec. -/
theorem empty_config_refused : errorOf (run 1 0) = some 4242 := by decide +kernel

theorem one_lamport_accepted : errorOf (run 1 1) = none := by decide +kernel

/-! ### The other owner requirements, on serialized transactions -/

/-- Checks slot 0 with this owner requirement and then runs `read`. It writes nothing. -/
def reader (owner : OwnerReq (Fin 2)) (read : Query (Fin 2) 0 Unit) (_ : UInt64) : Handler 0 (Fin 2) 0 Unit Unit where
  targets := fun i => i.elim0
  specs := [(0, { owner := owner })]
  read := read
  compute := fun _ _ => Query.Scalar.pure ()
  fields := fun i => i.elim0
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

/-- Runs `reader`. Slot 1 is a funded account of the program, slot 0 belongs to `owner`. -/
def readerRun (req : OwnerReq (Fin 2)) (read : Query (Fin 2) 0 Unit) (owner : Pubkey) (lamports : UInt64) :
    Option UInt64 :=
  let accounts := mkChain [(recordKey, { account recordKey lamports with owner := owner }),
    (configKey, account configKey 1)]
  errorOf (Handler.entry (reader req read) noClock Err.invalidAccountData ACC_MEM_LO
    (serializeTx accounts metas [] ByteArray.empty progId))

/-- Both accounts belong to the program. -/
theorem ownerOf_needs_lamports :
    readerRun (.ownerOf 1) (Pure.pure ()) progId 0 = some Err.accountNotRentExempt ∧
    readerRun (.ownerOf 1) (Pure.pure ()) progId 1 = none := by
  decide +kernel

/-- Slot 0 belongs to the account in slot 1. With another owner the owner check fails first. -/
theorem account_needs_lamports :
    readerRun (.account 1) (Pure.pure ()) configKey 0 = some Err.accountNotRentExempt ∧
    readerRun (.account 1) (Pure.pure ()) configKey 1 = none ∧
    readerRun (.account 1) (Pure.pure ()) progId 0 = some Err.illegalOwner := by
  decide +kernel

theorem any_does_not : readerRun .any (Pure.pure ()) progId 0 = none := by
  decide +kernel

theorem any_with_requireLamports :
    readerRun .any (Query.requireLamports 0) progId 0 = some Err.accountNotRentExempt ∧
    readerRun .any (Query.requireLamports 0) progId 1 = none := by
  decide +kernel

/-! ### A written account whose spec names no owner -/

/-- Writes slot 0 and checks the owner in `read` instead of in the spec. -/
def ownerInRead (_ : UInt64) : Handler 1 (Fin 2) 0 Unit Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, minSize := 8 })]
  read := do
    let own ← Query.same (.owner 0) .program
    Query.check own Err.illegalOwner
  compute := fun _ _ => Query.Scalar.pure ()
  fields := fun _ _ _ _ => Writes.put 0 7 Writes.nil
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

/-- `Safe` does not include lamports. -/
theorem ownerInRead_safe (now : UInt64) : (ownerInRead now).toUpdateN.Safe := by
  intro x slot fs hOk
  rw [UpdateN.eval_ok] at hOk
  obtain ⟨_, a, hFull, b, _, rfl⟩ := hOk
  obtain ⟨hSat, _, hRead⟩ := (guardedRead_eval_ok_iff ..).mp hFull
  have h := hSat (0, { writable := true, minSize := 8 }) (by simp [ownerInRead])
  simp [ownerInRead, Query.same, Query.check, Bind.bind, Query.bind, Except.bind] at hRead
  refine ⟨fun i j ne => absurd (Subsingleton.elim i j) ne, fun _ => ⟨h.writable rfl, hRead, h.fitsWords fun f hf => ?_⟩⟩
  rw [List.mem_singleton.mp hf]
  decide

theorem ownerInRead_accepts_empty :
    errorOf (Handler.entry ownerInRead noClock Err.invalidAccountData ACC_MEM_LO
      (serializeTx (chain 0 1) metas [] ByteArray.empty progId)) = none := by
  decide +kernel

end LeanSVM.Svm.CheckerLamportsTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.CheckerLamportsTest."
