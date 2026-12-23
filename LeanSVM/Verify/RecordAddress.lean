import LeanSVM.Verify.EveryOwned
import LeanSVM.Verify.TransactionStepCpi

/-!
# A record stays at its address (`lean-svm#137`)

A program checks the address of a record when it creates it. Later instructions only check that the record is one of the
program. `atTheirAddress_of_reached` is why that is enough: in every chain that the program can be in, a record is at
the address that its own fields name. So two records with the same naming fields are the same account (`only_one`).

The author shows `KeepsAddresses` for each instruction: it creates such a record only at its address, and it never
changes the naming fields. `WroteBut.keepsAddresses` gets that from what `Handler.ran_call` and its variants say.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

/-- A kind of record of a program, by its bytes. -/
structure RecordKind where
  /-- These bytes are such a record: its marker and its size. -/
  is : ByteArray → Prop
  /-- The seeds that the record itself names, one after the other: its tag, and the fields that identify it. -/
  seeds : ByteArray → List UInt8

namespace RecordKind
variable {kind : RecordKind} {pid : Pubkey} {c c' : Chain}

/-- Every record of this kind of the program `pid` is at the address of its own fields. -/
def AtTheirAddress (kind : RecordKind) (pid : Pubkey) (c : Chain) : Prop :=
  EveryOwned pid (fun key data => kind.is data → AtCanonical (kind.seeds data) pid key) c

/-- `data'` is a record of this kind only if `data` was one, and then both name the same seeds. -/
def SameNames (kind : RecordKind) (data data' : ByteArray) : Prop :=
  kind.is data' → kind.is data ∧ kind.seeds data' = kind.seeds data

/-- What an author shows for one instruction, from `c` to `c'`: a record that is there afterwards was there before under
the same names, or it is at its address. -/
def KeepsAddresses (kind : RecordKind) (pid : Pubkey) (c c' : Chain) : Prop :=
  ∀ key a', c'.accts key = some a' → a'.owner = pid →
    (∃ a, c.accts key = some a ∧ a.owner = pid ∧ kind.SameNames a.data a'.data) ∨
      (kind.is a'.data → AtCanonical (kind.seeds a'.data) pid key)

/-- **Every record is at its address, at any time.** `zeroed`: zeros are no such record. That is needed, because anybody
can give the program an account of zeros. It holds for a record with a marker. -/
theorem atTheirAddress_of_reached {entry : Ptr → SolanaM Unit} (kind : RecordKind)
    (zeroed : ∀ data : ByteArray, (∀ i, i < data.size → byteArrayRead data i = 0) → ¬ kind.is data)
    (keeps : ∀ (dep : Deployment) c c' ms sg ix calls, dep.entrypoint = entry → dep.progId ≠ systemProgId →
      EntryStep dep c (.ours ms sg ix calls) c' → kind.KeepsAddresses dep.progId c c')
    (dep : Deployment) (c : Chain) (reached : Reached entry dep c) : kind.AtTheirAddress dep.progId c := by
  refine everyOwned_of_reached entry (fun pid key data => kind.is data → AtCanonical (kind.seeds data) pid key)
    (fun _ _ data zeros is => absurd is (zeroed data zeros))
    (fun dep c c' ms sg ix calls same notSystem step before => ?_) dep c reached
  intro key a' get own is
  rcases keeps dep c c' ms sg ix calls same notSystem step key a' get own with ⟨a, had, mine, names⟩ | created
  · obtain ⟨was, seeds⟩ := names is
    rw [seeds]
    exact before key a had mine was
  · exact created is

/-- An address stands for one set of names: the same seeds under the same program are the same address. -/
theorem _root_.LeanSVM.Verify.AtCanonical.unique {seeds : List UInt8} {k₁ k₂ : Pubkey}
    (h₁ : AtCanonical seeds pid k₁) (h₂ : AtCanonical seeds pid k₂) : k₁ = k₂ := by
  obtain ⟨_, first⟩ := h₁
  obtain ⟨_, second⟩ := h₂
  exact pubkeyToBytes_injective (congrArg Prod.fst (Option.some.inj (first.symm.trans second)))

/-- **There is one record for one set of names**, also at two different times of a history. -/
theorem only_one (at₁ : kind.AtTheirAddress pid c) (at₂ : kind.AtTheirAddress pid c') {k₁ k₂ : Pubkey}
    {a₁ a₂ : ChainAcct} (get₁ : c.accts k₁ = some a₁) (get₂ : c'.accts k₂ = some a₂) (own₁ : a₁.owner = pid)
    (own₂ : a₂.owner = pid) (is₁ : kind.is a₁.data) (is₂ : kind.is a₂.data)
    (names : kind.seeds a₁.data = kind.seeds a₂.data) : k₁ = k₂ :=
  (at₁ k₁ a₁ get₁ own₁ is₁).unique (names ▸ at₂ k₂ a₂ get₂ own₂ is₂)

/-- An instruction that writes no naming field keeps the addresses. `writes` and `passed` are those that `ran_call`,
`ran_signed` and the like state. What is left are the accounts passed writable to a call, such as a new record. -/
theorem _root_.LeanSVM.Verify.WroteBut.keepsAddresses {writes : List (Pubkey × HandlerContract.Contract.Words)}
    {passed : List Pubkey} (wrote : WroteBut c c' pid writes passed) (notSystem : pid ≠ systemProgId)
    (names : ∀ p ∈ writes, ∀ a, c.accts p.1 = some a → kind.SameNames a.data (afterWrites a p.2))
    (rest : ∀ key ∈ passed, ∀ a', c'.accts key = some a' → a'.owner = pid →
      (∃ a, c.accts key = some a ∧ a.owner = pid ∧ kind.SameNames a.data a'.data) ∨
        (kind.is a'.data → AtCanonical (kind.seeds a'.data) pid key)) : kind.KeepsAddresses pid c c' := by
  intro key a' get own
  by_cases given : key ∈ passed
  · exact rest key given a' get own
  have empty (none : c.accts key = none) : (c.acctOrEmpty key).owner ≠ pid := fun same => notSystem (by
    rw [← same]
    simp only [Chain.acctOrEmpty, none]
    rfl)
  refine .inl ?_
  by_cases written : key ∈ writes.map Prod.fst
  · obtain ⟨p, listed, rfl⟩ := List.mem_map.mp written
    have mine := wrote.owned p listed
    cases had : c.accts p.1 with
    | none => exact absurd mine (empty had)
    | some a =>
      rw [wrote.written p listed given a had] at get
      obtain rfl := Option.some.inj get
      exact ⟨a, rfl, own, names p listed a had⟩
  · cases had : c.accts key with
    | none =>
      have same := wrote.others key written given
      refine absurd ?_ (empty had)
      rw [← same]
      simpa only [Chain.acctOrEmpty, get] using own
    | some a =>
      rw [wrote.kept key a had written given] at get
      obtain rfl := Option.some.inj get
      exact ⟨a, rfl, own, fun is => ⟨is, rfl⟩⟩

end RecordKind

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.RecordKind."

end LeanSVM.Verify
