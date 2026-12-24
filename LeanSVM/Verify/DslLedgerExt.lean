import LeanSVM.Verify.DslMultiWrite

/-! Which members the list of a handler's targets (`slotsListN`) has. -/

set_option autoImplicit false

namespace LeanSVM.Verify.DslLedgerExt

open LeanSVM.Verify.DslMultiWrite

theorem mem_slotsListN_iff {α : Type} :
    ∀ {k : Nat} (f : Fin k → α) (y : α), y ∈ slotsListN k f ↔ ∃ i : Fin k, f i = y
  | 0, _, _ => by simp [slotsListN]
  | k + 1, f, y => by
    simp only [slotsListN, List.mem_cons, mem_slotsListN_iff]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
    · rintro ⟨i, rfl⟩
      refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i

end LeanSVM.Verify.DslLedgerExt
