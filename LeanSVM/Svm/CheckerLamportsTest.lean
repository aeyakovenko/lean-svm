import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerLamportsFixtures.Proofs
import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.DslStageCheckKit
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Svm.CheckerLamportsTest

A program-owned account must hold lamports:
1. a program that relies on the default of `owner := .program` passes `#audit_check`,
2. its handler, run on serialized transactions, refuses an empty account with the `errLamports` of that
   account, both for the writable and for the read-only one, and accepts one lamport,
3. `owner := .ownerOf j` has the same check, `owner := .any` and `owner := .account j` do not.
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

/-! ### The other owner requirements -/

/-- The result of checking `owner` on a record with this balance. The record is owned by the program, and
    slot 1 is the program's own account when `key 1 = progId`. -/
def checkOwner (owner : OwnerReq (Fin 2)) (lamports : UInt64) : Except UInt64 Unit :=
  (AccountSpec.check (l := 0) 0 { owner := owner }).eval { inputs lamports 1 with key := fun _ => progId }

/-- The configuration in slot 1 is owned by the program, so the record is too. -/
theorem ownerOf_needs_lamports :
    checkOwner (.ownerOf 1) 0 = .error Err.accountNotRentExempt ∧ checkOwner (.ownerOf 1) 1 = .ok () :=
  ⟨rfl, rfl⟩

theorem any_and_account_do_not : checkOwner .any 0 = .ok () ∧ checkOwner (.account 1) 0 = .ok () :=
  ⟨rfl, rfl⟩

end LeanSVM.Svm.CheckerLamportsTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.CheckerLamportsTest."
