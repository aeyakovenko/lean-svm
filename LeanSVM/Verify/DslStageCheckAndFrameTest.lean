import LeanSVM.Verify.DslStageCheckKit
import LeanSVM.Verify.DslFootprintFrame
import LeanSVM.Verify.DslCpiPolicyFrame
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslStageCheckAndFrameTest

Concrete non-vacuous execution & soundness witnesses for:
- `lean-svm#149` (`LeanSVM.Verify.DslStageCheckKit`): `AccountSpec.check_run_iff`,
  `Query.check_run_iff`, `findMapList_run_iff`, `findMapList_run_state_iff`,
  `writeU64_mem_byte`, and `wordStores_readU64_mem`.
- `lean-svm#150` (`LeanSVM.Verify.DslFootprintFrame`): `commitTx_unchanged_of_not_writable`,
  `cpi_unchanged_of_owner`, `Footprint` composition, `vhFootprint`, `vhCpi2Footprint`,
  `localContract_apply_lamports`, and `localContract_apply_other`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslStageCheckAndFrameTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslLoop LeanSVM.Verify.DslStageCheckKit LeanSVM.Verify.DslFootprintFrame

/-! ### 1. Concrete Non-Vacuous Witnesses for `#149` (`DslStageCheckKit`) -/

private def sampleState : SvmState :=
  { SvmState.empty with mem := fun _ => 0 }

private def sampleCursor : Query.Cursor (Fin 2) :=
  ⟨fun _ => ⟨0x100000000⟩, ⟨0x200000000, 16⟩, 0x200000020⟩

/-- Non-vacuous witness: `Query.check_run_iff` succeeds on `true` and rejects on `false`. -/
theorem witness_query_check_run :
    ((Query.check (ι := Fin 2) (l := 8) true 77).run sampleCursor sampleState =
      .ok () sampleState) ∧
    ((Query.check (ι := Fin 2) (l := 8) false 77).run sampleCursor sampleState =
      .err 77 sampleState) := by
  refine ⟨(Query.check_run_iff true 77 sampleCursor sampleState sampleState).mpr ⟨rfl, rfl⟩,
    (Query.check_run_err_iff false 77 77 sampleCursor sampleState sampleState).mpr
      ⟨rfl, rfl, rfl⟩⟩

/-- Non-vacuous witness: `findMapList_run_state_iff` hits the first matching element `2`. -/
theorem witness_findMapList_run_hit :
    let pred : Nat → Query (Fin 2) 8 Bool := fun n => Query.pure (decide (n == 2))
    (findMapList pred (fun n => n * 10) (queryFail 99) [0, 1, 2, 3]).run
      sampleCursor sampleState = .ok 20 sampleState := by
  intro pred
  have hPred : ∀ i ∈ [0, 1, 2, 3], (pred i).run sampleCursor sampleState =
      .ok (decide (i == 2)) sampleState := fun _ _ => rfl
  rw [findMapList_run_state_iff pred (fun n => n * 10) (queryFail 99)
    (fun n => decide (n == 2)) [0, 1, 2, 3] sampleCursor sampleState sampleState 20 hPred]
  exact ⟨rfl, rfl⟩

/-- Non-vacuous witness: `wordStores_readU64_mem` & `wordStores_readU64_outside` read back
    two distinct `u64` words while preserving a third untouched offset, plus byte-level
    `writeU64_mem_byte`. -/
theorem witness_wordStores_read_after_write :
    let base : Ptr := 0x400000000
    let fs : Contract.Words := [(0, 0x1122334455667788), (8, 0xAABBCCDDEEFF0011)]
    ∃ t, wordStores base fs (Pure.pure ()) sampleState = .ok () t ∧
      t.readU64 (base + 0) = 0x1122334455667788 ∧
      t.readU64 (base + 8) = 0xAABBCCDDEEFF0011 ∧
      t.readU64 (base + 16) = sampleState.readU64 (base + 16) ∧
      (sampleState.writeU64 base 0x1122334455667788).mem (base + 1) = 0x77 := by
  intro base fs
  refine ⟨Contract.writeWords base sampleState fs, ?_, ?_, ?_, ?_, ?_⟩
  · exact (wordStores_pure_run_iff base fs sampleState _).mpr rfl
  · exact wordStores_readU64_mem base [] [(8, 0xAABBCCDDEEFF0011)] 0 0x1122334455667788
      ((wordStores_pure_run_iff base fs sampleState _).mpr rfl)
      (by decide) (by intro f hf
                      simp only [List.mem_singleton] at hf
                      subst hf
                      decide)
      (by intro f hf
          simp only [List.mem_singleton] at hf
          subst hf
          exact Or.inr (by decide))
  · exact wordStores_readU64_mem base [(0, 0x1122334455667788)] [] 8 0xAABBCCDDEEFF0011
      ((wordStores_pure_run_iff base fs sampleState _).mpr rfl)
      (by decide) (fun _ hf => nomatch hf) (fun _ hf => nomatch hf)
  · exact wordStores_readU64_outside base fs (base + 16)
      ((wordStores_pure_run_iff base fs sampleState _).mpr rfl)
      (by decide)
      (by intro f hf
          rcases List.mem_cons.mp hf with rfl | hf2
          · decide
          · rw [List.mem_singleton.mp hf2]
            decide)
      (by intro f hf
          rcases List.mem_cons.mp hf with rfl | hf2
          · exact Or.inl (by decide)
          · rw [List.mem_singleton.mp hf2]
            exact Or.inl (by decide))
  · rw [writeU64_mem_byte sampleState base 0x1122334455667788 (base + 1) (by decide)]
    decide

/-! ### 2. Concrete Non-Vacuous Witnesses for `#150` (`DslFootprintFrame`) -/

private def pkA : Pubkey := ⟨1, 0, 0, 0⟩
private def pkB : Pubkey := ⟨2, 0, 0, 0⟩
private def pkC : Pubkey := ⟨3, 0, 0, 0⟩
private def pkProg : Pubkey := ⟨10, 0, 0, 0⟩
private def pkCallee : Pubkey := ⟨20, 0, 0, 0⟩

private def acctC : ChainAcct :=
  ⟨pkC, pkProg, 5000, ByteArray.mk #[1, 2, 3, 4], false⟩

private def sampleChain : Chain :=
  { accts := fun k => if k = pkC then some acctC else none
    slot := 42
    keysConsistent := fun k a h => by
      split at h
      · rename_i heq
        cases Option.some.inj h
        exact heq.symm
      · cases h }

/-- Non-vacuous witness: `commitTx_unchanged_of_not_writable` preserves a live read-only account
    `pkC` even when `pkA` is writable in `metas`. -/
theorem witness_commitTx_not_writable :
    let metas : List TxAccMeta := [⟨pkA, true⟩, ⟨pkC, false⟩]
    (commitTx sampleChain metas [] sampleState).accts pkC = some acctC := by
  intro metas
  have hNotWr : pkC ∉ writableKeys metas := by decide
  rw [commitTx_unchanged_of_not_writable sampleChain metas [] sampleState hNotWr]
  simp [sampleChain]

/-- Non-vacuous witness: `localContract_apply_lamports` preserves lamports on ALL keys
    (even written target `pkA`), and `localContract_apply_other` preserves untouched `pkC`. -/
theorem witness_localContract_frame :
    let ev : Except UInt64 (Unit × Unit × Contract.Words × Contract.Words) :=
      .ok ((), (), [(0, 123)], [(0, 456)])
    let db : AccountDb := sampleChain.acctOrEmpty
    ((Query.CpiUpdate2.localContract pkA pkB ev).apply db pkA).lamports = (db pkA).lamports ∧
    (Query.CpiUpdate2.localContract pkA pkB ev).apply db pkC = db pkC :=
  ⟨localContract_apply_lamports pkA pkB _ _ pkA,
   localContract_apply_other pkA pkB _ _ (by decide) (by decide)⟩

/-- Non-vacuous witness: `cpi_unchanged_of_owner` preserves `pkC` (owned by `pkProg ≠ pkCallee`)
    across an enabled CPI to `pkCallee` that stores into `pkA`. -/
theorem witness_cpi_unchanged_of_owner :
    let child : Scope := ⟨pkCallee, [⟨pkA, true⟩], []⟩
    let parent : Scope := ⟨pkProg, [⟨pkA, true⟩, ⟨pkC, true⟩], []⟩
    let body : Contract := .store pkA 0 [9, 8]
    let cpi : Contract := .invoke child body
    ∀ (pda : Pubkey → Pubkey → Prop) (ok : Bool) (result : Pubkey → Option ChainAcct),
      cpi.Outcome pda parent sampleChain ok result →
      result pkC = some acctC := by
  intro child parent body cpi pda ok result step
  have hLk : sampleChain.accts pkC = some acctC := by simp [sampleChain]
  have hFor : body.Foreign acctC.owner child.program := by
    change pkCallee ≠ pkProg
    decide
  have hNoLam : body.Enabled pda child sampleChain.acctOrEmpty →
      (body.apply sampleChain.acctOrEmpty pkC).lamports = acctC.lamports := fun _ => by
    have hNe : pkC ≠ pkA := by decide
    simp [body, Contract.apply, hNe, Chain.acctOrEmpty, hLk]
  rw [cpi_unchanged_of_owner step hLk hFor hNoLam (by decide), hLk]

/-- Non-vacuous witness: `Footprint.seq` + `Footprint.invoke` compose local + CPI footprints. -/
theorem witness_footprint_compose :
    let child : Scope := ⟨pkCallee, [⟨pkB, true⟩], []⟩
    let c : Contract := .seq (.words pkA [(0, 7)]) (.invoke child (.store pkB 0 [1]))
    let fp : Footprint c := Footprint.seq (Footprint.words pkA [(0, 7)])
      (Footprint.invoke child (Footprint.store pkB 0 [1]))
    fp.targets = [pkA, pkB] ∧ c.apply sampleChain.acctOrEmpty pkC = sampleChain.acctOrEmpty pkC := by
  intro child c fp
  exact ⟨rfl, Footprint.apply_eq fp sampleChain.acctOrEmpty (by decide)⟩

/-- Non-vacuous witnesses for `#150` SDK extensions: `decodeCpiInfos_mem_iff`,
    `cpiWritebackDataLen_le_max`, `cpiWritebackDataLen_le_realloc`, and
    `LocalTxSetup.slot_isDup_false`. -/
theorem witness_cpi_writeback_and_decode_sdk :
    let mem : UInt64 → UInt8 := fun _ => 0
    let base : UInt64 := 0x1000
    (decodeCpiInfoAt mem (base + UInt64.ofNat (56 * 1)) ∈ decodeCpiInfos mem base 3) ∧
    cpiWritebackDataLen 256 99999999 ≤ MAX_ACCOUNT_DATA_LEN ∧
    (cpiWritebackDataLen 256 99999999).toNat ≤ 256 + MAX_PERMITTED_DATA_INCREASE.toNat := by
  intro mem base
  refine ⟨(decodeCpiInfos_mem_iff mem base 3 _).mpr ⟨1, by decide, rfl⟩,
    cpiWritebackDataLen_le_max 256 99999999,
    cpiWritebackDataLen_le_realloc (origLen := 256) (newLen := 99999999) (by decide)⟩

theorem witness_localTxSetup_slot_isDup_false :
    let metas : List TxAccMeta := [⟨pkA, true⟩, ⟨pkC, false⟩]
    ConstructiveChainAuto.LocalTxSetup sampleChain metas [] ByteArray.empty pkProg →
      ((txAccSpecs sampleChain metas [])[1]'(by simp [txAccSpecs_length, metas])).isDup = false := by
  intro metas S
  exact ConstructiveChainAuto.LocalTxSetup.slot_isDup_false S (i := 1) (by decide)

/-- Non-vacuous witness: `token2022CpiHandler` satisfies `token2022CpiIsolated`. -/
theorem witness_token2022CpiIsolated :
    DslCpiPolicyFrame.token2022CpiIsolated token2022CpiHandler :=
  DslCpiPolicyFrame.token2022CpiHandler_isolated

end LeanSVM.Verify.DslStageCheckAndFrameTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslStageCheckAndFrameTest."
