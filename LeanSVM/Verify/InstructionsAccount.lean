import LeanSVM.Verify.HistoryStays
import LeanSVM.Verify.Transaction

/-!
# The Instructions sysvar account in a history (`lean-svm#197`)

A program can read the instructions of its transaction from the data of the Instructions sysvar account. The runtime
moves the current index there before every instruction. In the model the account is an ordinary account of its owner,
which is neither the program nor SPL Token, so its data may change to anything between two entries: that is an entry of
the owner. These theorems say so. A promise over `Reached` or a history therefore covers programs that read it.

LIMITS: the account must exist in the chain, and nothing ties its data to the instructions that really run. A promise
that needs this tie cannot be proved from the model.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

variable {d : Deployment} {c : Chain} {k : Pubkey} {a : ChainAcct}

/-- `c`, with other data in the account at `k`. -/
def withData (c : Chain) (k : Pubkey) (data : ByteArray) : Chain :=
  { c with
    accts := fun x => if x = k then (c.accts k).map (fun a => { a with data := data }) else c.accts x
    keysConsistent := by
      intro x b h
      by_cases e : x = k
      · subst e
        simp only [ite_eq_left] at h
        cases g : c.accts x with
        | none => simp [g] at h
        | some a =>
          simp [g] at h
          subst h
          exact c.keysConsistent x a g
      · simp only [ite_eq_right e] at h
        exact c.keysConsistent x b h }

/-- The owner of an account may change its data to anything, as one entry of the history. -/
theorem EntryStep.owner_rewrites (get : c.accts k = some a) (notOurs : a.owner ≠ d.progId)
    (notToken : a.owner ≠ splTokenProgId) (data : ByteArray) :
    EntryStep d c (.other a.owner) (withData c k data) := by
  refine .other notOurs ⟨Nat.le_refl _, ?_, ?_, fun q own other => absurd (Eq.trans ?_ own) other,
    fun h => absurd h notToken⟩ rfl
  · intro x b h own
    have ne : x ≠ k := by
      intro e
      subst e
      rw [get] at h
      cases h
      exact own rfl
    exact ⟨b.lamports, Nat.le_refl _, by simp [withData, ne, h]⟩
  · intro t x b ne was now own
    exfalso
    by_cases e : x = k
    · subst e
      simp [withData, get] at now
      subst now
      exact ne own.symm
    · simp [withData, e] at now
      rcases was with none | ⟨b', some', other⟩
      · rw [none] at now
        cases now
      · rw [some'] at now
        cases now
        exact other own
  · unfold Chain.acctOrEmpty withData
    by_cases e : q = k
    · subst e
      simp [get]
    · simp [e]

/-- **From any chain that a program can be in, it can be in the one with any other content there.** -/
theorem Reached.withData {entry : Ptr → SolanaM Unit} (reached : Reached entry d c) (get : c.accts k = some a)
    (notOurs : a.owner ≠ d.progId) (notToken : a.owner ≠ splTokenProgId) (data : ByteArray) :
    Reached entry d (withData c k data) :=
  reached.later (.entry (.owner_rewrites get notOurs notToken data) (.nil _))

/-- The same inside one whole transaction: before the entries `rest`, the account gets other data. -/
theorem TransactionStep.rewritten {mid : Chain} {rest : List TxEntry} (get : c.accts k = some a)
    (notOurs : a.owner ≠ d.progId) (notToken : a.owner ≠ splTokenProgId) (data : ByteArray)
    (run : DslLiveness.ReachChain (EntryStep d) (Verify.withData c k data) mid rest) :
    TransactionStep d c (.other a.owner :: rest) (reapZeroLamportAccounts mid) :=
  .transaction (.cons (.owner_rewrites get notOurs notToken data) run)

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.EntryStep.owner_rewrites"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Reached.withData"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TransactionStep.rewritten"

end LeanSVM.Verify
