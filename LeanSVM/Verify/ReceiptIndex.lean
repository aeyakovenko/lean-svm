import LeanSVM.Verify.ReceiptPoolTrace
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.ReceiptPoolTrace

/-- Index a pool by the receipt accounts in the database. Permanently locked
shares contribute to supply but cannot back a pending withdrawal. -/
structure Index (ι : Type) where
  member : ι → Prop
  balance : ι → Nat
  pending : ι → Nat
  supply : Nat

namespace Index
variable {ι : Type} {keys rest : List ι} {k : ι} {a b : Index ι} {locked : Nat}

/-- The lower bound on locked shares allows for additional unowned initial NAV. -/
structure Valid (a : Index ι) (keys : List ι) (locked : Nat) : Prop where
  unique : keys.Nodup
  complete : ∀ k, k ∈ keys ↔ a.member k
  supply : total keys a.balance + locked ≤ a.supply
  covered : ∀ k ∈ keys, a.pending k ≤ a.balance k

theorem Valid.cover (h : a.Valid keys locked) (p : keys.Perm (k :: rest)) :
    total rest a.pending + a.balance k + locked ≤ a.supply := by
  have supply := h.supply
  unfold total at *
  rw [(p.map _).sum_nat, List.map_cons, List.sum_cons, Nat.add_comm (a.balance k)] at supply
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _) supply
  have aux : ∀ j ∈ rest, a.pending j ≤ a.balance j :=
    fun j hj => h.covered j (p.mem_iff.mpr (List.mem_cons_of_mem _ hj))
  clear p supply
  induction rest with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    exact Nat.add_le_add (aux j List.mem_cons_self) (ih fun i hi => aux i (List.mem_cons_of_mem _ hi))

/-- A request, cancellation, mint or burn on an indexed receipt preserves the book if
the change in total supply matches the change in that receipt's balance. -/
theorem Valid.edit (h : a.Valid keys locked) (p : keys.Perm (k :: rest))
    (keep : ∀ j, j ≠ k → (a.member j ↔ b.member j) ∧ a.balance j = b.balance j ∧ a.pending j = b.pending j)
    (member : b.member k) (delta : b.supply + a.balance k = a.supply + b.balance k)
    (bound : b.pending k ≤ b.balance k) : b.Valid keys locked := by
  refine ⟨h.unique, fun j => ?_, ?_, fun j hj => ?_⟩
  · by_cases e : j = k
    · subst j
      exact iff_of_true (p.mem_iff.mpr List.mem_cons_self) member
    exact (h.complete _).trans (keep j e).1
  · have other := (List.nodup_cons.mp (p.nodup_iff.mp h.unique)).1
    have same : rest.map a.balance = rest.map b.balance :=
      List.map_congr_left fun j hj => (keep j fun eq => other (eq ▸ hj)).2.1
    have supply := h.supply
    unfold total at *
    rw [(p.map _).sum_nat, List.map_cons, List.sum_cons, same] at supply
    rw [(p.map _).sum_nat, List.map_cons, List.sum_cons]
    omega
  by_cases e : j = k
  · exact e.symm ▸ bound
  rw [← (keep j e).2.2, ← (keep j e).2.1]
  exact h.covered j hj

end Index
end LeanSVM.Verify.ReceiptPoolTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ReceiptPoolTrace.Index."
