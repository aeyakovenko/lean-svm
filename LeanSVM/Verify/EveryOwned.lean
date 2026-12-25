import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.Hygiene

/-! What holds of the data of every account of a program, over any history, if the program's own instructions keep it.
Other programs, removals of empty accounts and time are done here once. -/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

/-- `P` holds of the address and data of every account that `pid` owns. -/
def EveryOwned (pid : Pubkey) (P : Pubkey → ByteArray → Prop) (c : Chain) : Prop :=
  ∀ k a, c.accts k = some a → a.owner = pid → P k a.data

/-- If `P` holds of all-zero data, and every instruction of this program keeps it, it holds in every reached chain. -/
theorem everyOwned_of_reached (entry : Ptr → SolanaM Unit) (P : Pubkey → Pubkey → ByteArray → Prop)
    (zeroed : ∀ pid k (data : ByteArray), (∀ i, i < data.size → byteArrayRead data i = 0) → P pid k data)
    (keeps : ∀ (dep : Deployment) c c' ms sg ix calls, dep.entrypoint = entry → dep.progId ≠ systemProgId →
      EntryStep dep c (.ours ms sg ix calls) c' → EveryOwned dep.progId (P dep.progId) c →
      EveryOwned dep.progId (P dep.progId) c')
    (dep : Deployment) (c : Chain) (reached : Reached entry dep c) : EveryOwned dep.progId (P dep.progId) c := by
  obtain ⟨is, notSystem, c₀, history, fresh, path⟩ := reached
  have start : EveryOwned dep.progId (P dep.progId) c₀ := fun k a get own => by
    refine absurd own (fun own => fresh.unowned k ?_)
    simp only [Chain.acctOrEmpty, get]
    exact own
  have carry {a b es} (path : HistoryPath (EntryStep dep) a es b) :
      EveryOwned dep.progId (P dep.progId) a → EveryOwned dep.progId (P dep.progId) b := by
    induction path with
    | nil => exact id
    | @entry c c' _ e _ step _ ih =>
      intro start
      refine ih ?_
      cases step with
      | ours policy signed bounds unlinked run recorded accepted =>
        exact keeps dep _ _ _ _ _ _ is notSystem (.ours policy signed bounds unlinked run recorded accepted) start
      | @other _ p notOurs rules _ =>
        intro k a' get own
        have new (h : c.accts k = none ∨ ∃ a, c.accts k = some a ∧ a.owner ≠ dep.progId) :
            P dep.progId k a'.data :=
          zeroed _ _ _ (rules.assignZeroInit dep.progId k a' (fun same => notOurs same.symm) h get own)
        cases had : c.accts k with
        | none => exact new (.inl had)
        | some a =>
          by_cases mine : a.owner = dep.progId
          · obtain ⟨lam, _, now⟩ := rules.ownerRule k a had (fun same => notOurs (same.symm.trans mine))
            rw [now] at get
            obtain rfl := Option.some.inj get
            exact start k a had mine
          · exact new (.inr ⟨a, had, mine⟩)
    | reap _ ih =>
      intro start
      refine ih fun k a get own => ?_
      exact start k a (reapZeroLamportAccounts_accts_some.mp get).1 own
    | time _ accts _ ih =>
      intro start
      exact ih fun k a get own => start k a (accts ▸ get) own
  exact carry path start

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.everyOwned_of_reached"

end LeanSVM.Verify
