import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.Hygiene

/-!
# What stays between two chains of a history (`lean-svm#137`)

`everyOwned_of_reached` speaks of one chain. `stays_of_history` compares an earlier and a later one: a record of a kind
that the program never closes is still there, and its fields that never change are the same. The author shows `Stays`
for each instruction. Other programs, removals of empty accounts and time are done here once.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

variable {c c' : Chain}

/-- Every account of `pid` that has lamports and is of the kind `is` in `c` is there in `c'` too: still of `pid`, with
lamports, of this kind, and `same` relates its data before and after. -/
def Stays (pid : Pubkey) (is : ByteArray → Prop) (same : ByteArray → ByteArray → Prop) (c c' : Chain) : Prop :=
  ∀ k a, c.accts k = some a → a.owner = pid → a.lamports ≠ 0 → is a.data →
    ∃ a', c'.accts k = some a' ∧ a'.owner = pid ∧ a'.lamports ≠ 0 ∧ is a'.data ∧ same a.data a'.data

theorem Reached.later {entry : Ptr → SolanaM Unit} {dep : Deployment} (reached : Reached entry dep c)
    {es : List TxEntry} (path : HistoryPath (EntryStep dep) c es c') : Reached entry dep c' := by
  obtain ⟨is, notSystem, c₀, history, fresh, first⟩ := reached
  refine ⟨is, notSystem, c₀, history ++ es, fresh, ?_⟩
  clear fresh
  induction first with
  | nil => exact path
  | entry step _ ih => exact .entry step (ih path)
  | reap _ ih => exact .reap (ih path)
  | time slot accts _ ih => exact .time slot accts (ih path)

/-- If every instruction of the program keeps such accounts, they stay through any part of a history. -/
theorem stays_of_history (entry : Ptr → SolanaM Unit) (is : ByteArray → Prop) (same : ByteArray → ByteArray → Prop)
    (refl : ∀ d, same d d) (trans : ∀ d₁ d₂ d₃, same d₁ d₂ → same d₂ d₃ → same d₁ d₃)
    (keeps : ∀ (dep : Deployment) c c' ms sg ix calls, Reached entry dep c →
      EntryStep dep c (.ours ms sg ix calls) c' → Stays dep.progId is same c c')
    (dep : Deployment) {es : List TxEntry} (reached : Reached entry dep c)
    (path : HistoryPath (EntryStep dep) c es c') : Stays dep.progId is same c c' := by
  have start : Stays dep.progId is same c c := fun k a get own lamports kind => ⟨a, get, own, lamports, kind, refl _⟩
  suffices carry : ∀ {b}, Reached entry dep b → HistoryPath (EntryStep dep) b es c' →
      Stays dep.progId is same c b → Stays dep.progId is same c c' from carry reached path start
  clear path start
  intro b at_ path before
  induction path with
  | nil => exact before
  | @entry b b' _ e _ step _ ih =>
    refine ih (at_.later (.entry step (.nil _))) fun k a get own lamports kind => ?_
    obtain ⟨a₁, get₁, own₁, lamports₁, kind₁, same₁⟩ := before k a get own lamports kind
    cases step with
    | ours policy signed bounds unlinked run recorded accepted =>
      obtain ⟨a₂, get₂, own₂, lamports₂, kind₂, same₂⟩ :=
        keeps dep _ _ _ _ _ _ at_ (.ours policy signed bounds unlinked run recorded accepted)
          k a₁ get₁ own₁ lamports₁ kind₁
      exact ⟨a₂, get₂, own₂, lamports₂, kind₂, trans _ _ _ same₁ same₂⟩
    | @other _ p notOurs rules _ =>
      obtain ⟨lam, more, now⟩ := rules.ownerRule k a₁ get₁ (fun e => notOurs (e.symm.trans own₁))
      refine ⟨_, now, own₁, fun zero => lamports₁ (UInt64.toNat_inj.mp ?_), kind₁, same₁⟩
      have : lam.toNat = 0 := congrArg UInt64.toNat zero
      exact Nat.le_zero.mp (this ▸ more)
  | reap _ ih =>
    refine ih (at_.later (.reap (.nil _))) fun k a get own lamports kind => ?_
    obtain ⟨a₁, get₁, own₁, lamports₁, rest⟩ := before k a get own lamports kind
    exact ⟨a₁, reapZeroLamportAccounts_accts_some.mpr ⟨get₁, lamports₁⟩, own₁, lamports₁, rest⟩
  | time slot accts _ ih =>
    refine ih (at_.later (.time slot accts (.nil _))) fun k a get own lamports kind => ?_
    rw [accts]
    exact before k a get own lamports kind

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.stays_of_history"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Reached.later"

end LeanSVM.Verify
