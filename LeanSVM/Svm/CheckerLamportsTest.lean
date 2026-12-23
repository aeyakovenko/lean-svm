import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerLamportsFixtures.Proofs
import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.DslStageCheckKit
import LeanSVM.Verify.DslTrailAndMatcherExt
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Svm.CheckerLamportsTest

A program-owned account must hold lamports:
1. a program that relies on the default of `owner := .program` passes `#audit_check`,
2. its handler, run on serialized transactions, refuses an empty account with the `errLamports` of that
   account, both for the writable and for the read-only one, and accepts one lamport,
3. `owner := .account j` and `owner := .ownerOf j` have the same check, `owner := .any` does not and can use
   `Query.requireLamports`,
4. a slot that repeats an earlier account is checked with the lamports of that account,
5. a written account whose spec names no owner is not checked, although its handler is `Safe`.
-/

set_option autoImplicit false

#audit_check LeanSVM.Svm.CheckerLamportsFixtures

namespace LeanSVM.Svm.CheckerLamportsTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit
open LeanSVM.Verify.VerifiedHandler
open LeanSVM.Svm.CheckerLamportsFixtures.Impl LeanSVM.Svm.CheckerLamportsFixtures.Proofs

/-! ### Serialized transactions -/

def chain (record config : UInt64) : Chain :=
  mkChain [(recordKey, account recordKey record), (configKey, account configKey config)]

def metas : List TxAccMeta := [⟨recordKey, true⟩, ⟨configKey, false⟩]

def entry (input : Ptr) : SolanaM Unit :=
  dsl_entry countHandler noClock Err.invalidAccountData input

theorem entry_eq : entry = countHandler.entry noClock Err.invalidAccountData :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

def run (record config : UInt64) : SvmStep Unit :=
  entry ACC_MEM_LO (serializeTx (chain record config) metas [] ByteArray.empty progId)

theorem setup (record config : UInt64) :
    LocalTxSetup (chain record config) metas [] ByteArray.empty progId := by
  refine ⟨fun m hm => ?_, by decide, by decide, by decide⟩
  simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  all_goals exact show 8 ≤ MAX_PERMITTED_DATA_LENGTH by decide

theorem bounded : countHandler.toUpdate.Bounded :=
  countHandler.bounded
    (fun p hp => by
      simp only [countHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide)
    (fun x _ hSat _ =>
      ⟨(hSat (0, recordSpec) (by simp [countHandler])).fits (by decide) (by decide), fun _ _ =>
        ⟨(hSat (1, configSpec) (by simp [countHandler])).fits (by decide) (by decide), fun _ _ => trivial⟩⟩)

abbrev index : Fin 2 → Fin metas.length := prefixIndex 2 (by decide)

theorem inputs_eq (record config : UInt64) :
    Query.inputs (chain record config) metas [] ByteArray.empty progId index = inputs record config := by
  have key : (fun i => metas[(index i).val].key) = fun i => if i = 0 then recordKey else configKey := by
    funext i
    revert i
    decide
  have acct : (fun i => (chain record config).acctOrEmpty (metas[(index i).val].key)) =
      fun i => if i = 0 then account recordKey record else account configKey config := by
    funext i
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    all_goals rfl
  have writable : (fun i => metaIsWritable metas (metas[(index i).val].key)) = fun i => i == 0 := by
    funext i
    revert i
    decide
  unfold Query.inputs inputs
  simp only [key, acct, writable, List.not_mem_nil, decide_false]

/-- The run on the serialized bytes follows the evaluation of the handler on the accounts. -/
theorem run_performs (record config : UInt64) :
    Query.Update.Performs (run record config)
      (serializeTx (chain record config) metas [] ByteArray.empty progId)
      (AccountView.dataPtr ((Query.slotCursor (setup record config).slots index).slot 0))
      (countHandler.toUpdate.eval (inputs record config) 0) := by
  let S := setup record config
  have full : ∀ j, S.slots.nonDup (index j) = true := fun j => S.nonDup (index j)
  have parsed : run record config =
      countHandler.run noClock (Query.slotCursor S.slots index) S.slots.sPre := by
    unfold run
    rw [entry_eq]
    change SolanaM.bind (parsePrefixStrict 2 ACC_MEM_LO Err.invalidAccountData)
      (fun cur => countHandler.run noClock cur) S.slots.sPre = _
    rw [SolanaM.bind, VerifiedHandler.parsePrefixStrict_valid_mem 2 _ S.slots (by decide) full rfl]
  rw [parsed, ← inputs_eq]
  exact countHandler.toUpdate.performs bounded S.slots.ixSlice_len_toNat
    (fun len => Query.decodeSlots S.slots index full (MemStackOr.refl _ _) len) rfl

/-! ### The handler refuses 0 lamports and accepts 1 -/

/-- Writable record, default error. -/
theorem empty_record_refused : ∃ post, run 0 1 = .err Err.accountNotRentExempt post :=
  run_performs 0 1

/-- Read-only configuration, error code of its own spec. -/
theorem empty_config_refused : ∃ post, run 1 0 = .err 4242 post :=
  run_performs 1 0

theorem one_lamport_accepted : ∃ post, run 1 1 = .ok () post := by
  obtain ⟨event, h⟩ := run_performs 1 1
  exact ⟨_, h.trans (DslStageCheckKit.wordStores_run_eq ..)⟩

/-! ### The other owner requirements, on serialized transactions -/

/-- Error code of a run, `none` if it succeeds. -/
def errorOf : SvmStep Unit → Option UInt64
  | .ok _ _ => none
  | .err code _ => some code

/-- Checks slot 0 with this owner requirement and then runs `read`. It writes nothing. -/
def reader (owner : OwnerReq (Fin 2)) (read : Query (Fin 2) 0 Unit) : VerifiedHandler (Fin 2) 0 Unit Unit where
  target := 0
  specs := [(0, { owner := owner })]
  read := read
  compute := fun _ _ => Query.Scalar.pure ()
  fields := fun _ _ _ => Writes.nil
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

/-- Runs `reader`. Slot 1 is a funded account of the program, slot 0 belongs to `owner`. -/
def readerRun (req : OwnerReq (Fin 2)) (read : Query (Fin 2) 0 Unit) (owner : Pubkey) (lamports : UInt64) :
    Option UInt64 :=
  let accounts := mkChain [(recordKey, { account recordKey lamports with owner := owner }),
    (configKey, account configKey 1)]
  errorOf ((reader req read).entry noClock Err.invalidAccountData ACC_MEM_LO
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

/-! ### A slot that repeats an earlier account -/

/-- Slot 1 must be program-owned and may repeat slot 0. -/
def repeated : DslMultiWrite.VerifiedHandlerN 1 (Fin 2) 0 Unit Unit where
  targets := fun _ => 0
  specs := [(1, { owner := .program })]
  read := Pure.pure ()
  compute := fun _ _ => Query.Scalar.pure ()
  fields := fun _ _ _ _ => Writes.nil
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

/-- The transaction names the record twice. -/
def repeatedRun (lamports : UInt64) : Option UInt64 :=
  errorOf (repeated.entryWithDup (fun i => if i = 0 then .distinct else .dupOf 0) noClock
    Err.invalidAccountData ACC_MEM_LO
    (serializeTx (chain lamports 1) [⟨recordKey, true⟩, ⟨recordKey, true⟩] [] ByteArray.empty progId))

/-- The lamports are read from the account that is repeated. -/
theorem repeated_needs_lamports :
    repeatedRun 0 = some Err.accountNotRentExempt ∧ repeatedRun 1 = none := by
  decide +kernel

/-! ### A written account whose spec names no owner -/

/-- Writes slot 0 and checks the owner in `read` instead of in the spec. -/
def ownerInRead : VerifiedHandler (Fin 2) 0 Unit Unit where
  target := 0
  specs := [(0, { writable := true, minSize := 8 })]
  read := do
    let own ← Query.same (.owner 0) .program
    Query.check own Err.illegalOwner
  compute := fun _ _ => Query.Scalar.pure ()
  fields := fun _ _ _ => Writes.put 0 7 Writes.nil
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

/-- `Safe` does not include lamports. -/
theorem ownerInRead_safe : ownerInRead.toUpdate.Safe := by
  intro x slot fs hOk
  rw [Query.Update.eval_ok] at hOk
  obtain ⟨_, a, hFull, b, _, rfl⟩ := hOk
  obtain ⟨hSat, _, hRead⟩ := (guardedRead_eval_ok_iff ..).mp hFull
  have h := hSat (0, { writable := true, minSize := 8 }) (by simp [ownerInRead])
  simp [ownerInRead, Query.same, Query.check, Bind.bind, Query.bind, Except.bind] at hRead
  refine ⟨h.writable rfl, hRead, h.fitsWords (fun f hf => ?_)⟩
  rw [List.mem_singleton.mp hf]
  decide

theorem ownerInRead_accepts_empty :
    errorOf (ownerInRead.entry noClock Err.invalidAccountData ACC_MEM_LO
      (serializeTx (chain 0 1) metas [] ByteArray.empty progId)) = none := by
  decide +kernel

end LeanSVM.Svm.CheckerLamportsTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.CheckerLamportsTest."
