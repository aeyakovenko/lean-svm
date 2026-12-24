import LeanSVM.Verify.QueryDecode

namespace LeanSVM.Verify.Query
open ConstructiveChainAuto HandlerContract TxForward TxCommitFrame

structure Event where
  id : UInt64
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64

@[inline] def Event.emit (e : Event) := log64 e.id e.a e.b e.c e.d

theorem run_bind {ι α β : Type} {l : Nat} {q : Query ι l α} {f : α → Query ι l β} {p : Query.Cursor ι} :
    (q >>= f).run p = (q.run p >>= fun a => (f a).run p) := rfl

theorem run_pure {ι α : Type} {l : Nat} {a : α} {p : Query.Cursor ι} :
    (Pure.pure a : Query ι l α).run p = Pure.pure a := rfl

theorem succeeds_bind {α β : Type} {x : Except UInt64 α} {f : α → Except UInt64 β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ v, x = .ok v ∧ f v = .ok y := by
  cases x
  all_goals simp [Bind.bind, Except.bind]

theorem succeeds_test {α : Type} {p : Prop} [Decidable p] {a : α} {e : UInt64} {b : α} :
    (if p then Except.ok a else .error e) = .ok b ↔ p ∧ a = b := by
  split
  all_goals simp_all

theorem query_bind {ι α β : Type} {l : Nat} {q : Query ι l α} {f : α → Query ι l β} {x : Query.Inputs ι} {b : β} :
    (q >>= f).eval x = .ok b ↔ ∃ a, q.eval x = .ok a ∧ (f a).eval x = .ok b := succeeds_bind

theorem query_pure {ι α : Type} {l : Nat} {a b : α} {x : Inputs ι} :
    (Pure.pure a : Query ι l α).eval x = .ok b ↔ a = b := by simp [Pure.pure, Query.pure]

theorem exists_unit (p : Unit → Prop) : (∃ a, p a) ↔ p () :=
  ⟨fun ⟨⟨⟩, h⟩ => h, fun h => ⟨(), h⟩⟩

/-- Expose the guard conditions without copying the handler's list of checks. -/
scoped macro "svm_query_ok " "[" ds:ident,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [$[$ds:ident],*, query_bind, query_pure, specialize, check, same, Key.get, size,
    writable, signer, tag, byte, word, arg, ixLen, argAt, satAdd, sub, min, Scalar.query,
    Scalar.eval_ok_bind, Scalar.eval_ok_pure, Scalar.eval_ok_require, Scalar.eval_ok_when,
    Scalar.eval_ite, Scalar.eval_satAdd, Scalar.sub, Scalar.min,
    succeeds_test, Except.ok.injEq, exists_eq_left',
    and_true, decide_eq_true_eq, beq_iff_eq, exists_unit] $[$loc]?)

theorem bounded_bind {ι α β : Type} {l : Nat} {q : Query ι l α} {f : α → Query ι l β} {x : Inputs ι} :
    (q >>= f).bounded x ↔ q.bounded x ∧ ∀ a, q.eval x = .ok a → (f a).bounded x := Iff.rfl

theorem bounds_if {p : Prop} [Decidable p] {a b : Prop} :
    (if p then a else b) ↔ (p → a) ∧ (¬p → b) := by
  split
  all_goals simp [*]

theorem u64_le_ofNat_le {a : UInt64} {n : Nat} (h : a ≤ UInt64.ofNat n) : a.toNat ≤ n := by
  have h1 := UInt64.le_iff_toNat_le.mp h
  rw [UInt64.toNat_ofNat'] at h1
  exact Nat.le_trans h1 (Nat.mod_le _ _)

/-- Compute the bounds required by the actual path, stopping at each failed check. -/
scoped macro "svm_query_bounds " "[" ds:ident,* "]" : tactic =>
  `(tactic| (
    simp only [$[$ds:ident],*, bounded_bind, Pure.pure, Query.pure, specialize, check, same, Key.fits, size,
    writable, signer, tag, byte, word, arg, ixLen, argAt, branch, satAdd, sub, min, Scalar.query,
    Scalar.satAdd, Scalar.sub, Scalar.min,
    succeeds_test, Except.ok.injEq,
    true_and, and_true, forall_const, implies_true, forall_eq', decide_eq_true_eq, beq_iff_eq,
    forall_and, Bool.and_eq_true, and_imp, Query.Fits, AccountRegion.fits]
    try simp only [query_bind, Except.ok.injEq, exists_eq_left', exists_unit, succeeds_test, and_true,
      and_imp, decide_eq_true_eq, bounds_if, implies_true]
    repeat' first
      | apply And.intro
      | intro _
      | exact True.intro
      | refine Nat.le_trans ?_ (UInt64.le_iff_toNat_le.mp (by assumption))
        decide
      | refine Nat.le_trans ?_ (UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq (Eq.symm (by assumption))))
        decide
      | refine Nat.le_trans ?_ (u64_le_ofNat_le (by assumption))
        decide
      | refine Nat.le_trans ?_ (u64_le_ofNat_le (UInt64.le_of_eq (Eq.symm (by assumption))))
        decide
      | refine Nat.le_trans ?_ (by assumption)
        decide))

end LeanSVM.Verify.Query
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Query."
