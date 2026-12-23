import LeanSVM.Verify.RecordAddress
import LeanSVM.Verify.TransactionHandlerCreate
import LeanSVM.Verify.HandlerCloses
import LeanSVM.Verify.TypedRecordLemmas

/-!
# Creating and closing a record keeps the addresses (`lean-svm#137`)

`RecordKind.KeepsAddresses` for the two instructions that `WroteBut.keepsAddresses` alone does not cover.

- `Created.keepsAddresses`: from what `Handler.ran_create` says. `PdaCheck.atCanonical` gives the address.
- `ClosedInto.keepsAddresses`: from what `Handler.ran_closes` says, and `KeepsAddresses` of the part before the close.
  `WroteBut.inLimit` gives its condition on sizes.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslLifecycle
open LeanSVM.Verify.DslCreateRecord LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.Handler

variable {c c₁ c' : Chain} {pid : Pubkey}

private theorem there_of_owned {k : Pubkey} (notSystem : pid ≠ systemProgId) (own : (c.acctOrEmpty k).owner = pid) :
    ∃ a, c.accts k = some a ∧ c.acctOrEmpty k = a := by
  cases had : c.accts k with
  | none =>
    refine absurd ?_ notSystem
    rw [← own]
    simp only [Chain.acctOrEmpty, had]
    rfl
  | some a => exact ⟨a, rfl, by simp only [Chain.acctOrEmpty, had]⟩

/-- A check of `PdaCheck` for the running program, as the sentence `AtCanonical`. -/
theorem DslPdaExt.PdaCheck.atCanonical {ι : Type} (check : PdaCheck ι) {x : Query.Inputs ι}
    (accepted : check.matchesPda x = true) (owned : check.prog = .program) :
    AtCanonical (check.flatBytes x) x.pid (x.key check.account) := by
  have found := (check.matchesPda_iff x).mp accepted
  unfold PdaSeeds.canonical at found
  rw [owned] at found
  exact ⟨_, found⟩

/-- Writes do not change the size of an account. Left are the accounts passed writable to a call. -/
theorem WroteBut.inLimit {writes : List (Pubkey × Contract.Words)} {passed : List Pubkey}
    (wrote : WroteBut c c' pid writes passed) (notSystem : pid ≠ systemProgId)
    (rest : ∀ k ∈ passed, InLimit c c' k) (k : Pubkey) : InLimit c c' k := by
  by_cases given : k ∈ passed
  · exact rest k given
  unfold InLimit
  by_cases written : k ∈ writes.map Prod.fst
  · obtain ⟨p, listed, rfl⟩ := List.mem_map.mp written
    obtain ⟨a, had, eq⟩ := there_of_owned notSystem (wrote.owned p listed)
    have now := wrote.written p listed given a had
    have size : (afterWrites a p.2).size = a.data.size := by
      rw [TypedRecord.afterWrites_eq]
      exact applyWordsBytes_size _ _
    simp only [Chain.acctOrEmpty, now, had, size]
    exact Nat.le_add_right _ _
  · rw [wrote.others k written given]
    exact Nat.le_add_right _ _

namespace RecordKind
variable {kind : RecordKind}

/-- An instruction that creates one account keeps the addresses, if the new contents name the seeds of the address
that was checked, and the other writes change no naming field. The hypotheses are what `ran_create` states. -/
theorem _root_.LeanSVM.Verify.Created.keepsAddresses {payer record : Pubkey} {size : UInt64}
    {contents : Contract.Words} {writes : List (Pubkey × Contract.Words)} {seeds : List UInt8}
    (created : Created c c' pid payer record size contents) (wrote : WroteBut c c' pid writes [payer, record])
    (notSystem : pid ≠ systemProgId) (address : AtCanonical seeds pid record)
    (new : kind.is (applyWordsBytes (zeroData size) contents) →
      kind.seeds (applyWordsBytes (zeroData size) contents) = seeds)
    (names : ∀ p ∈ writes, ∀ a, c.accts p.1 = some a → kind.SameNames a.data (afterWrites a p.2)) :
    kind.KeepsAddresses pid c c' := by
  refine wrote.keepsAddresses notSystem names fun key listed a' get own => ?_
  rcases List.mem_cons.mp listed with rfl | listed
  · have now : c'.acctOrEmpty key = a' := by simp only [Chain.acctOrEmpty, get]
    have kept := created.payerKept
    rw [now] at kept
    have mine : (c.acctOrEmpty key).owner = pid := by
      rw [kept] at own
      exact own
    obtain ⟨a, had, eq⟩ := there_of_owned notSystem mine
    have data : a'.data = a.data := by
      rw [kept, eq]
    exact .inl ⟨a, had, eq ▸ mine, fun is => ⟨data ▸ is, by rw [data]⟩⟩
  · obtain rfl := List.mem_singleton.mp listed
    rw [created.there] at get
    obtain rfl := Option.some.inj get
    exact .inr fun is => (new is).symm ▸ address

/-- The close of a record after an instruction that keeps the addresses keeps them too. -/
theorem _root_.LeanSVM.Verify.Handler.ClosedInto.keepsAddresses {target dest : Pubkey}
    (closed : ClosedInto c c₁ c' target dest) (before : kind.KeepsAddresses pid c c₁)
    (notSystem : pid ≠ systemProgId) (limit : ∀ k, InLimit c c₁ k) : kind.KeepsAddresses pid c c' := by
  intro key a' get own
  by_cases isTarget : key = target
  · subst isTarget
    rw [closed.gone] at get
    obtain rfl := Option.some.inj get
    exact absurd own.symm notSystem
  by_cases isDest : key = dest
  · subst isDest
    have now : c'.acctOrEmpty key = a' := by simp only [Chain.acctOrEmpty, get]
    have kept := closed.dest (limit key)
    rw [now] at kept
    have mine : (c₁.acctOrEmpty key).owner = pid := by
      rw [kept] at own
      exact own
    obtain ⟨a, had, eq⟩ := there_of_owned notSystem mine
    have data : a'.data = a.data := by
      rw [kept, eq]
    rw [data]
    exact before key a had (eq ▸ mine)
  · exact before key a' (closed.others key isTarget isDest (limit key) ▸ get) own

end RecordKind

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.RecordKind."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Created.keepsAddresses"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Handler.ClosedInto.keepsAddresses"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.WroteBut.inLimit"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt.PdaCheck.atCanonical"

end LeanSVM.Verify
