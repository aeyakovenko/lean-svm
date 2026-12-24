import LeanSVM.Verify.DslStageCheckKit
import LeanSVM.Verify.Hygiene

/-!
Witnesses for `DslStageCheckKit` (`lean-svm#149`): the run lemmas of the checks, `findMapList` and `wordStores` apply to
concrete accounts and states.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslStageCheckKitTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslLoop LeanSVM.Verify.DslStageCheckKit

/-! ### 1. Accounts and states -/

private def pkA : Pubkey := ⟨1, 0, 0, 0⟩
private def pkB : Pubkey := ⟨2, 0, 0, 0⟩
private def pkProg : Pubkey := ⟨10, 0, 0, 0⟩
private def pkCallee : Pubkey := ⟨20, 0, 0, 0⟩

private def MAGIC_B : UInt64 := 0x1122334455667788

private def acctA : ChainAcct :=
  ⟨pkA, pkCallee, 2000, ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0], false⟩

private def acctB : ChainAcct :=
  ⟨pkB, pkProg, 3000, ByteArray.mk (u64ToLeBytes MAGIC_B).toArray, false⟩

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

/-! ### 2. Witnesses -/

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

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslStageCheckKitTest."

end LeanSVM.Verify.DslStageCheckKitTest
