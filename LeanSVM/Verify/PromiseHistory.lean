import LeanSVM.Verify.PromiseWords

/-!
# Words for promises over a history (`lean-svm#192`)

Definitions only, and no import of proof machinery: this module is part of the statement surface. A history is any sequence of whole transactions, of this and other programs, and the passing of
time (`HistoryPath`). The program starts on a chain where it has no account.

Between any two instructions, also of one transaction, the Instructions sysvar account, if there is one, may get any data. So a
promise over a history covers a program that reads it, but cannot assume that the data names the instructions that run.
-/

set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

/-- The entries of a history in one row, with the removals of empty accounts and the passing of time between
    them. `R` is what one entry may do. -/
inductive HistoryPath (R : Chain → TxEntry → Chain → Prop) : Chain → List TxEntry → Chain → Prop where
  | nil (c : Chain) : HistoryPath R c [] c
  | entry {c c' c'' e es} (step : R c e c') (rest : HistoryPath R c' es c'') : HistoryPath R c (e :: es) c''
  | reap {c c'' es} (rest : HistoryPath R (reapZeroLamportAccounts c) es c'') : HistoryPath R c es c''
  | time {c c' c'' es} (slot : c.slot.toNat ≤ c'.slot.toNat) (accts : c'.accts = c.accts)
      (rest : HistoryPath R c' es c'') : HistoryPath R c es c''

variable {entry : Ptr → SolanaM Unit} {op op₁ op₂ : UInt8} {n n₁ n₂ : Nat}

/-- `c` is a chain that the deployed program `entry` can be in. -/
def Reached (entry : Ptr → SolanaM Unit) (dep : Deployment) (c : Chain) : Prop :=
  dep.entrypoint = entry ∧ dep.progId ≠ systemProgId ∧
  ∃ c₀ history, (∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) ∧ HistoryPath (EntryStep dep) c₀ history c

/-- `d` is one instruction of the deployed program that succeeded, run at `d.c`. -/
def Stepped (dep : Deployment) (d : Attempt entry op n) : Prop :=
  d.pid = dep.progId ∧ EntryStep dep d.c (.ours d.metas d.sg d.ix d.calls) d.committed

/-- The program ran `d₁`, and later `d₂`, maybe in the same transaction. -/
def Later (dep : Deployment) (d₁ : Attempt entry op₁ n₁) (d₂ : Attempt entry op₂ n₂) : Prop :=
  Reached entry dep d₁.c ∧ Stepped dep d₁ ∧ Stepped dep d₂ ∧
  ∃ between, HistoryPath (EntryStep dep) d₁.committed between d₂.c

/-- `ds` are instructions of one history from `c` to `c'`, in this order. -/
def InRow (dep : Deployment) : Chain → List (Attempt entry op n) → Chain → Prop
  | c, [], c' => ∃ between, HistoryPath (EntryStep dep) c between c'
  | c, d :: ds, c' =>
      (∃ between, HistoryPath (EntryStep dep) c between d.c) ∧ Stepped dep d ∧ InRow dep d.committed ds c'

end LeanSVM.Verify
