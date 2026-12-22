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
- `lean-svm#150` (`LeanSVM.Verify.DslFootprintFrame` & `LeanSVM.Verify.DslCpiPolicyFrame`):
  `commitTx_unchanged_of_not_writable`, BOTH succeeding (mutating) and rejecting (rollback)
  `cpi_unchanged_of_owner` outcomes, `Footprint` composition, `vhFootprint`, `vhCpi2Footprint`,
  `localContract_apply_lamports`, `localContract_apply_other`, `decodeCpiInfos_mem_iff`,
  `cpiWritebackDataLen_le_max`, `cpiWritebackDataLen_le_realloc`, `LocalTxSetup.slot_isDup_false`,
  tight `token2022CpiIsolated` + writeback, and actual CPI writeback `ForeignLamLe`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslStageCheckAndFrameTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslLoop LeanSVM.Verify.DslStageCheckKit LeanSVM.Verify.DslFootprintFrame
open LeanSVM.Verify.DslCpiPolicyFrame

/-! ### 1. Shared Concrete Accounts & Populated Chain -/

private def pkA : Pubkey := ⟨1, 0, 0, 0⟩
private def pkB : Pubkey := ⟨2, 0, 0, 0⟩
private def pkC : Pubkey := ⟨3, 0, 0, 0⟩
private def pkProg : Pubkey := ⟨10, 0, 0, 0⟩
private def pkCallee : Pubkey := ⟨20, 0, 0, 0⟩

private def MAGIC_B : UInt64 := 0x1122334455667788

private def acctA : ChainAcct :=
  ⟨pkA, pkCallee, 2000, ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0], false⟩

private def acctB : ChainAcct :=
  ⟨pkB, pkProg, 3000, ByteArray.mk (u64ToLeBytes MAGIC_B).toArray, false⟩

private def acctC : ChainAcct :=
  ⟨pkC, pkProg, 5000, ByteArray.mk #[1, 2, 3, 4], false⟩

private def sampleChain : Chain :=
  { accts := fun k =>
      if k = pkA then some acctA
      else if k = pkB then some acctB
      else if k = pkC then some acctC
      else none
    slot := 42
    keysConsistent := fun k a h => by
      by_cases hA : k = pkA
      · simp [hA] at h
        cases h
        exact hA.symm
      · by_cases hB : k = pkB
        · simp [hB] at h
          cases h
          exact hB.symm
        · by_cases hC : k = pkC
          · simp [hC] at h
            cases h
            exact hC.symm
          · simp [hA, hB, hC] at h }

private def sampleState : SvmState :=
  { SvmState.empty with mem := fun _ => 0 }

private def sampleCursor : Query.Cursor (Fin 2) :=
  Query.Cursor.fixed (fun i => if i = 0 then ⟨0x100000000⟩ else ⟨0x100001000⟩) ⟨0x200000000, 0⟩ 0x200000020

private def sampleInputs : Query.Inputs (Fin 2) :=
  { key := fun i => if i = 0 then pkA else pkB
    acct := fun i => if i = 0 then acctA else acctB
    writable := fun _ => true
    signer := fun _ => false
    ix := ByteArray.empty
    pid := pkProg }

/-! ### 2. Concrete Non-Vacuous Witnesses for `#149` (`DslStageCheckKit`) -/

private def u64Byte (v : UInt64) (off : Nat) : UInt8 :=
  (v >>> UInt64.ofNat (off * 8)).toUInt8

private def pkByteAt (pk : Pubkey) (off : Nat) : UInt8 :=
  if off < 8 then u64Byte pk.w0 off
  else if off < 16 then u64Byte pk.w1 (off - 8)
  else if off < 24 then u64Byte pk.w2 (off - 16)
  else u64Byte pk.w3 (off - 24)

private def slotMem (base : Ptr) (key owner : Pubkey) (lamports word0 : UInt64) (a : Ptr) : Option UInt8 :=
  if a.toNat < base.toNat then none
  else
    let d := a.toNat - base.toNat
    if d == 2 then some 1
    else if 72 ≤ d ∧ d < 80 then some (u64Byte lamports (d - 72))
    else if 8 ≤ d ∧ d < 40 then some (pkByteAt key (d - 8))
    else if 40 ≤ d ∧ d < 72 then some (pkByteAt owner (d - 40))
    else if 80 ≤ d ∧ d < 88 then some (u64Byte 8 (d - 80))
    else if 88 ≤ d ∧ d < 96 then some (u64Byte word0 (d - 88))
    else none

private def decState : SvmState :=
  { sampleState with
    mem := fun a =>
      match slotMem 0x100000000 pkA pkCallee 2000 0 a with
      | some b => b
      | none =>
        match slotMem 0x100001000 pkB pkProg 3000 MAGIC_B a with
        | some b => b
        | none =>
          if 0x200000020 ≤ a.toNat ∧ a.toNat < 0x200000040 then
            pkByteAt pkProg (a.toNat - 0x200000020)
          else 0 }

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨k, hk⟩
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem decState_decodes : Query.Decodes 0 sampleInputs sampleCursor decState := by
  have hSz : ∀ i : Fin 2, (sampleInputs.acct i).data.size = 8 := by
    intro i
    rcases fin2_cases i with rfl | rfl
    all_goals decide
  have h8 : (UInt64.ofNat 8).toNat = 8 := rfl
  refine
    { key := fun k hFit => ?_
      writable := fun i => ?_
      signer := fun i => ?_
      size := fun i => ?_
      byte := fun i o hF => ?_
      tag := fun i o hF => ?_
      word := fun i o hF => ?_
      arg := fun o hO => by omega
      ixLen := rfl
      argByteAt := fun o hO => by simp [sampleInputs] at hO
      argAt := fun o hO => by simp [sampleInputs] at hO
      lamports := fun i => ?_
      restCount := rfl
      restWalk := trivial }
  · cases k with
    | program => rfl
    | account i =>
      rcases fin2_cases i with rfl | rfl
      all_goals rfl
    | owner i =>
      rcases fin2_cases i with rfl | rfl
      all_goals rfl
    | field i o =>
      dsimp only [Query.Key.fits, Query.Fits, AccountRegion.fits] at hFit
      rw [hSz i] at hFit
      omega
  · rcases fin2_cases i with rfl | rfl
    all_goals rfl
  · rcases fin2_cases i with rfl | rfl
    all_goals rfl
  · rcases fin2_cases i with rfl | rfl
    all_goals rfl
  · have ho : o.toNat < 8 := by
      dsimp only [Query.Fits, AccountRegion.fits] at hF
      rw [hSz i] at hF
      omega
    rcases fin2_cases i with rfl | rfl
    all_goals
      have hC : o.toNat = 0 ∨ o.toNat = 1 ∨ o.toNat = 2 ∨ o.toNat = 3 ∨
                o.toNat = 4 ∨ o.toNat = 5 ∨ o.toNat = 6 ∨ o.toNat = 7 := by omega
      rcases hC with h | h | h | h | h | h | h | h
      all_goals
        have hoEq : o = UInt64.ofNat o.toNat := (UInt64.ofNat_toNat).symm
        rw [hoEq, h]
        rfl
  · have ho : o.toNat ≤ 4 := by
      dsimp only [Query.Fits, AccountRegion.fits] at hF
      rw [hSz i] at hF
      omega
    rcases fin2_cases i with rfl | rfl
    all_goals
      have hC : o.toNat = 0 ∨ o.toNat = 1 ∨ o.toNat = 2 ∨ o.toNat = 3 ∨ o.toNat = 4 := by omega
      rcases hC with h | h | h | h | h
      all_goals
        have hoEq : o = UInt64.ofNat o.toNat := (UInt64.ofNat_toNat).symm
        rw [hoEq, h]
        rfl
  · have ho : o.toNat = 0 := by
      dsimp only [Query.Fits, AccountRegion.fits] at hF
      rw [hSz i] at hF
      omega
    have hoEq : o = 0 := UInt64.toNat_inj.mp ho
    subst hoEq
    rcases fin2_cases i with rfl | rfl
    all_goals rfl
  · rcases fin2_cases i with rfl | rfl
    all_goals rfl

/-- Non-vacuous witness: `AccountSpec.check_run_iff` succeeds on valid `pkB` (owned by `pkProg`,
    writable, size 8, magic `MAGIC_B`) and rejects on `pkA` (wrong owner `pkCallee ≠ pkProg`). -/
theorem witness_accountSpec_check_run :
    let specB : AccountSpec (Fin 2) :=
      { writable := true, owner := .program, minSize := 8, magic := some (0, MAGIC_B) }
    ((specB.check (l := 0) 1).run sampleCursor decState = .ok () decState) ∧
    (¬ ∃ u, (specB.check (l := 0) 0).run sampleCursor decState = .ok () u) := by
  intro specB
  have hWf : specB.WellFormed := by simp [specB, AccountSpec.WellFormed]
  refine ⟨?_, ?_⟩
  · rw [AccountSpec.check_run_iff (l := 0) (i := 1) (spec := specB) decState_decodes hWf]
    refine ⟨rfl, ?_⟩
    exact
      { writable := fun _ => rfl
        signer := fun h => nomatch h
        owner := rfl
        minSize := fun _ => by decide
        magic := fun off exp h => by
          cases h
          rfl
        tag := fun _ _ h => nomatch h
        lamports := fun _ => by decide }
  · rintro ⟨u, hu⟩
    have hSat := ((AccountSpec.check_run_iff (l := 0) (i := 0) (spec := specB)
      decState_decodes hWf).mp hu).2
    have hOwn : pkCallee = pkProg := hSat.owner
    exact absurd hOwn (by decide)

/-- Non-vacuous witness: `Query.check_run_iff` succeeds on `true` and rejects on `false`. -/
theorem witness_query_check_run :
    ((Query.check (ι := Fin 2) (l := 8) true 77).run sampleCursor sampleState =
      .ok () sampleState) ∧
    ((Query.check (ι := Fin 2) (l := 8) false 77).run sampleCursor sampleState =
      .err 77 sampleState) := by
  refine ⟨(Query.check_run_iff true 77 sampleCursor sampleState sampleState).mpr ⟨rfl, rfl⟩,
    (Query.check_run_err_iff false 77 77 sampleCursor sampleState sampleState).mpr
      ⟨rfl, rfl, rfl⟩⟩

/-- Non-vacuous witness: decoded `findMapList_run_iff` hits `idx = 1` (reading `MAGIC_B` from
    `decState`), alongside `findMapList_run_state_iff` hitting element `2`. -/
theorem witness_findMapList_run_hit :
    let predDec : Fin 2 → Query (Fin 2) 0 Bool := fun i => do
      let w ← Query.word i 0
      return w == MAGIC_B
    let predNat : Nat → Query (Fin 2) 8 Bool := fun n => Query.pure (decide (n == 2))
    ((findMapList predDec (fun i => i.val * 100) (queryFail 99) [0, 1]).run
        sampleCursor decState = .ok 100 decState) ∧
    ((findMapList predNat (fun n => n * 10) (queryFail 99) [0, 1, 2, 3]).run
        sampleCursor sampleState = .ok 20 sampleState) := by
  intro predDec predNat
  refine ⟨?_, ?_⟩
  · rw [findMapList_run_iff predDec (fun i => i.val * 100) (queryFail 99)
      (fun i => i == 1) [0, 1] decState_decodes
      (fun i _ => by
        refine ⟨?_, fun _ _ => trivial⟩
        rcases fin2_cases i with rfl | rfl
        all_goals
          show Query.Fits sampleInputs _ 0 8
          unfold Query.Fits
          decide)
      trivial
      (fun i _ => by
        rcases fin2_cases i with rfl | rfl
        all_goals rfl)]
    exact ⟨rfl, rfl⟩
  · have hPred : ∀ i ∈ [0, 1, 2, 3], (predNat i).run sampleCursor sampleState =
        .ok (decide (i == 2)) sampleState := fun _ _ => rfl
    rw [findMapList_run_state_iff predNat (fun n => n * 10) (queryFail 99)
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

/-! ### 3. Concrete Non-Vacuous Witnesses for `#150` (`DslFootprintFrame` & `DslCpiPolicyFrame`) -/

/-- Non-vacuous witness: `commitTx_unchanged_of_not_writable` preserves a live read-only account
    `pkC` even when `pkA` is writable in `metas`. -/
theorem witness_commitTx_not_writable :
    let metas : List TxAccMeta := [⟨pkA, true⟩, ⟨pkC, false⟩]
    (commitTx sampleChain metas [] sampleState).accts pkC = some acctC := by
  intro metas
  have hNotWr : pkC ∉ writableKeys metas := by decide
  rw [commitTx_unchanged_of_not_writable sampleChain metas [] sampleState hNotWr]
  simp [sampleChain, pkC, pkA, pkB]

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

/-- Non-vacuous SUCCEEDING CPI witness: `pkA` is populated, funded, writable, and owned by
    `pkCallee`, so `.invoke child (.store pkA 0 [9, 8])` ACTUALLY succeeds (`ok = true`),
    mutates `pkA`'s data bytes `[0, 0, ...] → [9, 8, ...]`, AND preserves `pkC` via
    `cpi_unchanged_of_owner`! -/
theorem witness_cpi_succeeds_mutates_and_preserves :
    let pda : Pubkey → Pubkey → Prop := fun _ _ => False
    let child : Scope := ⟨pkCallee, [⟨pkA, true⟩], []⟩
    let parent : Scope := ⟨pkProg, [⟨pkA, true⟩, ⟨pkC, true⟩], []⟩
    let body : Contract := .store pkA 0 [9, 8]
    let cpi : Contract := .invoke child body
    let result := cpi.commit parent sampleChain
    cpi.Outcome pda parent sampleChain true result ∧
    result pkA = some { acctA with data := ByteArray.mk #[9, 8, 0, 0, 0, 0, 0, 0] } ∧
    result pkC = some acctC := by
  intro pda child parent body cpi result
  have hEn : cpi.Enabled pda parent sampleChain.acctOrEmpty := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro k hk
        simp only [child, metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
          Bool.and_true, beq_iff_eq] at hk
        subst hk
        decide
      · intro s hs
        cases hs
    · refine ⟨by decide, ?_, ?_⟩
      · simp [sampleChain, Chain.acctOrEmpty, acctA, child]
      · decide
  have hOut : cpi.Outcome pda parent sampleChain true result :=
    ⟨iff_of_true rfl hEn, rfl⟩
  have hLkC : sampleChain.accts pkC = some acctC := by simp [sampleChain, pkC, pkA, pkB]
  have hFor : body.Foreign acctC.owner child.program := by
    change pkCallee ≠ pkProg
    decide
  have hNoLam : body.Enabled pda child sampleChain.acctOrEmpty →
      (body.apply sampleChain.acctOrEmpty pkC).lamports = acctC.lamports := fun _ => by
    have hNe : pkC ≠ pkA := by decide
    simp [body, Contract.apply, hNe, Chain.acctOrEmpty, hLkC]
  have hPresC : result pkC = some acctC := by
    rw [cpi_unchanged_of_owner hOut hLkC hFor hNoLam (by decide), hLkC]
  have hMutA : result pkA = some { acctA with data := ByteArray.mk #[9, 8, 0, 0, 0, 0, 0, 0] } :=
    rfl
  exact ⟨hOut, hMutA, hPresC⟩

/-- Non-vacuous REJECTING CPI witness: `pkCallee` attempts to store into `pkB` (owned by
    `pkProg ≠ pkCallee`), so `Enabled` fails, `Outcome` yields `ok = false` with full rollback,
    and both `pkB` and `pkC` remain unchanged. -/
theorem witness_cpi_rejects_rolls_back :
    let pda : Pubkey → Pubkey → Prop := fun _ _ => False
    let child : Scope := ⟨pkCallee, [⟨pkB, true⟩], []⟩
    let parent : Scope := ⟨pkProg, [⟨pkB, true⟩, ⟨pkC, true⟩], []⟩
    let cpiBad : Contract := .invoke child (.store pkB 0 [9, 8])
    cpiBad.Outcome pda parent sampleChain false sampleChain.accts ∧
    sampleChain.accts pkB = some acctB ∧
    sampleChain.accts pkC = some acctC := by
  intro pda child parent cpiBad
  have hNotEn : ¬ cpiBad.Enabled pda parent sampleChain.acctOrEmpty := by
    intro h
    have hOwn : (sampleChain.acctOrEmpty pkB).owner = pkCallee := h.2.2.1
    have hLkB : sampleChain.accts pkB = some acctB := by simp [sampleChain, pkB, pkA]
    simp [Chain.acctOrEmpty, hLkB, acctB] at hOwn
    exact absurd hOwn (by decide)
  exact ⟨⟨iff_of_false Bool.false_ne_true hNotEn, rfl⟩,
    by simp [sampleChain, pkB, pkA], by simp [sampleChain, pkC, pkA, pkB]⟩

/-- Non-vacuous witness: `Footprint.seq` + `Footprint.invoke`, plus `vhFootprint` and
    `vhCpi2Footprint` non-target preservation on `sampleChain`. -/
private def sampleVh : VerifiedHandler (Fin 2) 0 Unit UInt64 :=
  { target := 1
    specs := [(1, { writable := true, owner := .program, minSize := 8 })]
    distinct := []
    read := Query.pure ()
    compute := fun _ _ => Scalar.pure 42
    fields := fun _ _ v => Writes.put 0 v Writes.nil
    event := fun _ _ v => ⟨1, v, 0, 0, 0⟩ }

private def sampleVhCpi2 : VerifiedCpiHandler2 (Fin 2) 0 Unit UInt64 :=
  { first := 0
    second := 1
    specs := [(0, { writable := true, minSize := 8 }),
              (1, { writable := true, owner := .program, minSize := 8 })]
    distinct := [(0, 1)]
    read := Query.pure ()
    compute := fun _ _ => Scalar.pure 42
    fields₁ := fun _ _ _ => Writes.nil
    fields₂ := fun _ _ v => Writes.put 0 v Writes.nil
    after := fun _ _ _ _ => pure () }

theorem witness_footprint_vh_and_vhCpi2 :
    let child : Scope := ⟨pkCallee, [⟨pkA, true⟩], []⟩
    let body : Contract := .store pkA 0 [9, 8]
    let c : Contract := .seq (.words pkA [(0, 7)]) (.invoke child body)
    let fp : Footprint c := Footprint.seq (Footprint.words pkA [(0, 7)])
      (Footprint.invoke child (Footprint.store pkA 0 [9, 8]))
    (fp.targets = [pkA, pkA]) ∧
    (c.apply sampleChain.acctOrEmpty pkC = sampleChain.acctOrEmpty pkC) ∧
    ((vhFootprint sampleVh sampleInputs 0).targets = [pkB]) ∧
    ((vhCpi2Footprint sampleVhCpi2 sampleInputs 0 child (Footprint.store pkA 0 [9, 8])).targets =
      [pkA, pkB, pkA]) ∧
    (∀ (pda : Pubkey → Pubkey → Prop) (s : Scope) (ok : Bool) (res : Pubkey → Option ChainAcct),
      (sampleVh.model sampleInputs 0).Outcome pda s sampleChain ok res →
      res pkC = some acctC) ∧
    (∀ (pda : Pubkey → Pubkey → Prop) (s : Scope) (ok : Bool) (res : Pubkey → Option ChainAcct),
      (sampleVhCpi2.cpiModel sampleInputs 0 child body).Outcome pda s sampleChain ok res →
      res pkC = some acctC) := by
  intro child body c fp
  have hLiveC : ∀ r, sampleChain.accts pkC = some r → r.lamports ≠ 0 := by
    intro r hr
    simp [sampleChain, pkC, pkA, pkB] at hr
    cases hr
    decide
  have hLkC : sampleChain.accts pkC = some acctC := by simp [sampleChain, pkC, pkA, pkB]
  refine ⟨rfl, Footprint.apply_eq fp sampleChain.acctOrEmpty (by decide), rfl, rfl, ?_, ?_⟩
  · intro pda s ok res hOut
    rw [vh_nonTarget_unchanged sampleVh sampleInputs 0 hOut (by decide) hLiveC, hLkC]
  · intro pda s ok res hOut
    rw [vhCpi2_nonTarget_unchanged sampleVhCpi2 sampleInputs 0 (Footprint.store pkA 0 [9, 8])
      hOut (by decide) hLiveC, hLkC]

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

/-- Non-vacuous witnesses for tight `token2022CpiIsolated` (no `.toAgave` weakening) AND
    actual CPI writeback `ForeignLamLe` (`cpiWriteback_credit_word` on a concrete active writable
    `1000 → 1250` credit window). -/
theorem witness_token2022_and_writeback_foreignLamLe :
    let lamPtr : Ptr := 0x300000000
    let keyPtr : Ptr := 0x300000040
    let metasPtr : Ptr := 0x300000500
    let sPre : SvmState :=
      (((sampleState.writeU64 lamPtr 1000).writeU64 keyPtr 1).writeU64 metasPtr keyPtr).writeU8
        (metasPtr + 8) 1
    let sProp : SvmState := sPre.writeU64 lamPtr 1250
    let w : CpiAccountInfo :=
      { infoPtr := 0x300000100, keyPtr := keyPtr, lamportsPtr := lamPtr, dataLen := 8,
        dataPtr := 0x300000200, ownerPtr := 0x300000080, isSigner := false, isWritable := true }
    let inv : CpiInvocation :=
      { progKeyPtr := 0x300000300, metasPtr := metasPtr, metasLen := 1, dataPtr := 0x300000400,
        dataLen := 0, infos := [w], seedsPtr := 0, seedsLen := 0,
        callerSlotPrivileges := fun _ => some (false, true) }
    let sPost : SvmState :=
      { sPre with
        mem := fun x =>
          if cpiAddrWritable sPre.mem sProp.mem inv x (cpiModeOf sPre inv)
          then sProp.mem x else sPre.mem x }
    token2022CpiIsolated token2022CpiHandler ∧
    ForeignLamLe sPre sPost lamPtr ∧
    sPost.readU64 lamPtr = 1250 := by
  intro lamPtr keyPtr metasPtr sPre sProp w inv sPost
  have hAct : w ∈ cpiActiveInfos sPre.mem inv := by
    have hList : cpiActiveInfos sPre.mem inv = [w] := by
      dsimp only [sPre, inv, w, keyPtr, metasPtr, lamPtr]
      rfl
    rw [hList]
    exact List.mem_cons_self
  have hWr : cpiMetaAllowsWrite sPre.mem inv w = true := by decide
  have hLe : (memReadU64 sPre.mem lamPtr).toNat ≤ (memReadU64 sProp.mem lamPtr).toNat := by decide
  have hLam := cpiWriteback_credit_word (s := sPre) (t := sPost) (proposedMem := sProp.mem)
    (fun _ => rfl) hAct hWr (by decide) hLe
  have hRead : sPost.readU64 lamPtr = 1250 := by decide
  exact ⟨token2022CpiHandler_isolated, hLam, hRead⟩

end LeanSVM.Verify.DslStageCheckAndFrameTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslStageCheckAndFrameTest."
