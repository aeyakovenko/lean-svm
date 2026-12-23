import LeanSVM.Svm.CheckerWalkFixtures.Audit
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.PassedWalkAttempt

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

theorem onceEach : Collect.OnceEach := fun d h => by
  obtain ⟨nodup, count, each⟩ := walk.attempt_each collect.wellFormed d (walked d h) Item.readBytes
  refine ⟨nodup, ?_, fun key member => ?_⟩
  · refine count.trans ?_
    exact List.countP_eq_length_filter.trans (List.length_map _).symm
  · obtain ⟨j, used, rfl⟩ := List.mem_map.mp member
    obtain ⟨inside, used⟩ := List.mem_filter.mp used
    exact each j (List.mem_range.mp inside) used

theorem emptied : Collect.Emptied := fun d h item member => by
  obtain ⟨_, new, -, size⟩ := walk.attempt_passed collect.wellFormed d (walked d h) h Item.readBytes member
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

end LeanSVM.Svm.CheckerWalkFixtures.Proofs
