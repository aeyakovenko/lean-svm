import LeanSVM.Svm.CheckerWalkFixtures.Audit
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.PassedWalkAttempt
import LeanSVM.Verify.CpiPolicyNested

/-!
# LeanSVM.Svm.CheckerWalkFixtures.Proofs

Proof half of the fixture.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerWalkFixtures.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.PassedWalk LeanSVM.Svm.CheckerWalkFixtures.Impl
open LeanSVM.Svm.CheckerWalkFixtures.Audit LeanSVM.Svm.CheckerWalkFixtures.Program

theorem walked (d : Collect) (h : d.ok) :
    RanCalling (walk.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  have ran := d.row (rows := rows) (bad := Err.invalidInstructionData) (run := collect.entry)
    (by rfl) (List.mem_cons_self ..) h
  rwa [collect.entry_eq] at ran

theorem exactlyTheBooks : Collect.ExactlyTheBooks := fun d h =>
  (walk.attempt_named collect.wellFormed d (walked d h) Item.readBytes).symm

/-- The step writes no used byte, id or key, so `Walk.attempt_settles` speaks about this walk. -/
theorem recordsKept : walk.RecordsKept := fun v f member => by
  cases List.mem_singleton.mp member
  change (48 + 8 ≤ 0 ∨ 0 + 1 ≤ 48) ∧ (48 + 8 ≤ 8 ∨ 8 + 8 ≤ 48) ∧ (48 + 8 ≤ 16 ∨ 16 + 32 ≤ 48)
  decide

theorem emptied : Collect.Emptied := fun d h item member => by
  obtain ⟨_, -, -, -, new⟩ := walk.attempt_settles_each collect.wellFormed recordsKept
    (fun _ _ => .put 8 0 .nil) (fun _ _ _ _ _ => rfl) d (walked d h) h Item.readBytes member
  obtain ⟨_, -, -, size⟩ := walk.attempt_passed collect.wellFormed d (walked d h) h Item.readBytes member
  have fit : 16 ≤ item.old.data.size := size
  have read : item.read = Item.readBytes := by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp member
    rfl
  have data : item.new.data = HandlerContract.patch item.old.data 8 (u64ToLeBytes 0) := by
    rw [new]
    rfl
  unfold AttemptAccount.after AttemptAccount.before
  rw [read, data]
  unfold Item.readBytes
  rw [HandlerCpiWriteback.byteArrayReadU64_patch_disjoint (by omega) (.inl (by omega)),
    HandlerContract.Contract.byteArrayReadU64_patch_u64 (by omega)]

/-! ### One call that succeeds, on a book with two records -/

private def pid : Pubkey := ⟨7, 0, 0, 0⟩
private def book : Pubkey := ⟨11, 0, 0, 0⟩
private def first : Pubkey := ⟨21, 0, 0, 0⟩
private def second : Pubkey := ⟨22, 0, 0, 0⟩

/-- 232 bytes: a total, then four records of 56; the first two are in use, with ids 1 and 2. -/
private def bookData : ByteArray :=
  ⟨((List.range 232).map fun i : Nat =>
    if i = 8 ∨ i = 16 ∨ i = 64 then (1 : UInt8) else if i = 72 then 2
    else if i = 24 then 21 else if i = 80 then 22 else 0).toArray⟩

/-- An item: its id and its amount. -/
private def itemData (id amount : UInt8) : ByteArray :=
  ⟨((List.range 16).map fun i : Nat => if i = 0 then id else if i = 8 then amount else 0).toArray⟩

private def holdings : List ChainAcct :=
  [{ key := book, owner := pid, lamports := 1, data := bookData },
   { key := first, owner := pid, lamports := 1, data := itemData 1 5 },
   { key := second, owner := pid, lamports := 1, data := itemData 2 7 }]

private def chain : Chain :=
  { slot := 100
    accts := fun k => holdings.find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def metas : List TxAccMeta := [⟨book, true⟩, ⟨first, true⟩, ⟨second, true⟩]

private def call : Collect :=
  { c := chain, pid := pid, sg := [], ix := ⟨#[0]⟩, metas := metas, cpi := defaultCpiHandler, linked := []
    returns := fun _ _ => none
    enough := by decide
    fits := by
      refine ⟨by decide, fun m member => ?_, by decide +kernel⟩
      simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> decide +kernel
    opcode := by decide +kernel
    policy := defaultCpiHandler_satisfies_cpiPolicyNested pid
    unlinked := unlinked_nil }

private theorem evaluates : (match walk.eval (LeanSVM.Verify.Query.trailingInputs call.c call.metas call.sg call.ix
    call.pid (LeanSVM.Verify.VerifiedHandler.prefixIndex 1 call.enough) 1) call.c.slot with
      | .ok _ => true
      | .error _ => false) = true := by
  decide +kernel

private theorem succeeds : call.ok := by
  have h := evaluates
  split at h
  case h_2 => cases h
  case h_1 out evaluated =>
    refine walk.attempt_ok collect.wellFormed call ?_ (by decide +kernel) evaluated
    have row := call.row_start (rows := rows) (bad := Err.invalidInstructionData) (run := collect.entry)
      (by rfl) (List.mem_cons_self ..)
    rwa [collect.entry_eq] at row

theorem exactlyTheBooksNV : Collect.ExactlyTheBooksNV := ⟨call, succeeds, by decide +kernel⟩

theorem emptiedNV : Collect.EmptiedNV := ⟨call, succeeds, by decide +kernel⟩

/-- The same call as a step of the transaction model, from `collect.works`. -/
theorem stepsNV : ∃ c', EntryStep (Deployment.anyone pid Program.entry ConcreteIsOffCurvePda fun _ => False)
    chain (.ours metas [] ⟨#[0]⟩ []) c' := by
  have h := evaluates
  split at h
  case h_2 => cases h
  case h_1 out evaluated =>
    obtain ⟨c', step, -, -⟩ := collect.works
      (Deployment.anyone pid Program.entry ConcreteIsOffCurvePda fun _ => False) (linked := [])
      (returns := fun _ _ => none) call.policy call.unlinked (by
        have row := call.row_start (rows := rows) (bad := Err.invalidInstructionData) (run := collect.entry)
          (by rfl) (List.mem_cons_self ..)
        exact row)
      (fun _ h => absurd h List.not_mem_nil) call.fits call.enough (by decide +kernel) evaluated
    exact ⟨c', step⟩

theorem audit_complete : AllPromises := ⟨exactlyTheBooks, exactlyTheBooksNV, emptied, emptiedNV⟩

end LeanSVM.Svm.CheckerWalkFixtures.Proofs
