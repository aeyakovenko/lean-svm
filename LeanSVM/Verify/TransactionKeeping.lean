import LeanSVM.Verify.TransactionBetween

/-!
# Histories with an assumption about one other program (`lean-svm#196`)

`Transactions` lets another program do with its own accounts whatever the runtime lets it do. A promise that relies
on a record of one other program (a governance proposal, a price) says so in `TransactionsKeeping`: every time that
program runs, it keeps `keeps`. The assumption names one program, and nothing is assumed about the program of the
promise.

`KeptKeeping` is `Kept` for such a history. Its rule `KeptKeeping.other_record` adds a record of the other program.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslLiveness

/-- One entry, where an instruction of the program `other` also satisfies `keeps`. -/
def EntryStepKeeping (d : Deployment) (other : Pubkey) (keeps : Chain → Chain → Prop) (c : Chain) (e : TxEntry)
    (c' : Chain) : Prop :=
  EntryStep d c e c' ∧ (e = .other other → keeps c c')

/-- `TransactionStep` with `EntryStepKeeping` for its entries. -/
inductive TransactionStepKeeping (d : Deployment) (other : Pubkey) (keeps : Chain → Chain → Prop) :
    Chain → List TxEntry → Chain → Prop where
  | transaction {c mid entries} (run : ReachChain (EntryStepKeeping d other keeps) c mid entries) :
      TransactionStepKeeping d other keeps c entries (reapZeroLamportAccounts mid)
  | timePasses {c c'} (slot : c.slot.toNat ≤ c'.slot.toNat) (accts : c'.accts = c.accts) :
      TransactionStepKeeping d other keeps c [] c'

/-- `Transactions`, with one ASSUMPTION about the program `other`: every time it runs in this history, directly or
    called by a third program, the chain before and after are related by `keeps`. A call tree is written as
    consecutive entries, so this is assumed for EACH PIECE of that program's run between its own calls, not only
    from the start to the end of its instruction: a program that breaks the property for a moment before it makes a
    call does not satisfy it. Nothing is assumed about the program of the promise, or about any step that is not in
    this history.
    You trust that program and whoever can upgrade it. -/
abbrev TransactionsKeeping (d : Deployment) (other : Pubkey) (keeps : Chain → Chain → Prop) (c c' : Chain)
    (history : List (List TxEntry)) : Prop :=
  ReachChain (TransactionStepKeeping d other keeps) c c' history

/-- The usual `keeps`: the account at `key`, owned by `owner`, stays so and `P` stays true of its data. -/
def KeepsRecord (owner key : Pubkey) (size : Nat) (P : Nat → ByteArray → Prop) (c c' : Chain) : Prop :=
  Record owner key size P c → Record owner key size P c'

variable {d : Deployment} {other key : Pubkey} {keeps : Chain → Chain → Prop} {c c' : Chain} {size : Nat}
  {P : Nat → ByteArray → Prop} {allowed : List TxAccMeta → List Pubkey → ByteArray → Prop} {Inv Given : Chain → Prop}
  {history : List (List TxEntry)}

private theorem reach_map {R S : Chain → TxEntry → Chain → Prop} (imp : ∀ a e b, R a e b → S a e b) {a b : Chain}
    {entries : List TxEntry} (run : ReachChain R a b entries) : ReachChain S a b entries := by
  induction run with
  | nil => exact .nil _
  | cons one _ rest => exact .cons (imp _ _ _ one) rest

theorem TransactionsKeeping.transactions (run : TransactionsKeeping d other keeps c c' history) :
    Transactions d c c' history := by
  induction run with
  | nil => exact .nil _
  | cons step _ ih =>
    refine .cons ?_ ih
    cases step with
    | timePasses slot accts => exact .timePasses slot accts
    | transaction tx =>
      exact .transaction (reach_map (fun _ _ _ one => one.1) tx)

theorem Transactions.keeping (run : Transactions d c c' history) :
    TransactionsKeeping d other (fun _ _ => True) c c' history := by
  induction run with
  | nil => exact .nil _
  | cons step _ ih =>
    refine .cons ?_ ih
    cases step with
    | timePasses slot accts => exact .timePasses slot accts
    | transaction tx =>
      exact .transaction (reach_map (fun _ _ _ one => ⟨one, fun _ => trivial⟩) tx)

/-- `Kept` for a history with the assumption. -/
structure KeptKeeping (d : Deployment) (other : Pubkey) (keeps : Chain → Chain → Prop)
    (allowed : List TxAccMeta → List Pubkey → ByteArray → Prop) (Inv : Chain → Prop) : Prop where
  entry : ∀ c e c', e.Allowed allowed → Inv c → EntryStepKeeping d other keeps c e c' → Inv c'
  removeEmpty : ∀ c, Inv c → Inv (reapZeroLamportAccounts c)
  time : ∀ c c', c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Inv c → Inv c'

theorem Kept.keeping (kept : Kept d allowed Inv) : KeptKeeping d other keeps allowed Inv :=
  ⟨fun c e c' ok inv step => kept.entry c e c' ok inv step.1, kept.removeEmpty, kept.time⟩

/-- A record of the other program joins what is kept. Instructions of third programs are covered by the chain's
    owner rule. What is to be shown is that `keeps` keeps the record, and that the program of the promise does.
    LIMIT: the last premise is about our own instructions, which includes the calls they make. It can be shown only
    if no call passes the account at `key` as writable, and the program does not call itself. A program that hands
    the other program its account to write cannot use this rule. -/
theorem KeptKeeping.other_record (base : KeptKeeping d other keeps allowed Given) (third : other ≠ d.progId)
    (later : ∀ s s' data, s ≤ s' → P s data → P s' data)
    (follows : ∀ c c', keeps c c' → KeepsRecord other key size P c c')
    (ours : ∀ c ms sg ix calls c', allowed ms sg ix → Given c → Record other key size P c →
      EntryStep d c (.ours ms sg ix calls) c' → Record other key size P c') :
    KeptKeeping d other keeps allowed (fun c => Given c ∧ Record other key size P c) := by
  refine ⟨fun c e c' ok inv step => ⟨base.entry c e c' ok inv.1 step, ?_⟩, fun c inv => ?_,
    fun c c' slot accts inv => ?_⟩
  · obtain ⟨one, assumed⟩ := step
    cases one with
    | ours policy signed bounds unlinked run recorded =>
      exact ours c _ _ _ _ _ ok inv.1 inv.2 (.ours policy signed bounds unlinked run recorded)
    | @other _ p notOurs rules _ =>
      by_cases same : p = other
      · subst same
        exact follows _ _ (assumed rfl) inv.2
      · obtain ⟨a, get, own, sized, lam, holds⟩ := inv.2
        obtain ⟨lam', more, get'⟩ := rules.ownerRule key a get (by
          rw [own]
          exact fun h => same h.symm)
        refine ⟨_, get', own, sized, fun z => lam (UInt64.toNat_inj.mp ?_), later _ _ _ rules.slotMono holds⟩
        change lam' = 0 at z
        rw [z] at more
        exact Nat.le_zero.mp more
  · obtain ⟨a, get, own, sized, lam, holds⟩ := inv.2
    exact ⟨base.removeEmpty _ inv.1, a, reapZeroLamportAccounts_accts_some.mpr ⟨get, lam⟩, own, sized, lam, holds⟩
  · obtain ⟨a, get, own, sized, lam, holds⟩ := inv.2
    exact ⟨base.time _ _ slot accts inv.1, a, accts ▸ get, own, sized, lam, later _ _ _ slot holds⟩

private theorem HistoryPath.of_keeping (run : TransactionsKeeping d other keeps c c' history) :
    HistoryPath (EntryStepKeeping d other keeps) c history.flatten c' := by
  induction run with
  | nil => exact .nil _
  | cons step _ ih =>
    rw [List.flatten_cons]
    cases step with
    | transaction tx => exact HistoryPath.of_entries tx ih
    | timePasses slot accts => exact .time slot accts ih

/-- What is `KeptKeeping` holds at the end of the history. -/
theorem KeptKeeping.over {entries : List (List TxEntry)} (kept : KeptKeeping d other keeps allowed Inv)
    (run : TransactionsKeeping d other keeps c c' entries) (all : ∀ e ∈ entries.flatten, e.Allowed allowed)
    (start : Inv c) : Inv c' :=
  (HistoryPath.of_keeping run).carry kept.entry kept.removeEmpty kept.time all start

/-- `Transactions.between` for a history with the assumption. -/
theorem TransactionsKeeping.between (run : TransactionsKeeping d other keeps c c' history)
    {before middle after : List TxEntry} {first second : TxEntry}
    (split : history.flatten = before ++ [first] ++ middle ++ [second] ++ after) :
    ∃ c1 c1' c2 c2', EntryStep d c1 first c1' ∧ EntryStep d c2 second c2' ∧
      ∀ (allowed : List TxAccMeta → List Pubkey → ByteArray → Prop) (Inv : Chain → Prop),
        KeptKeeping d other keeps allowed Inv →
        ((∀ e ∈ before, e.Allowed allowed) → Inv c → Inv c1) ∧
        ((∀ e ∈ middle, e.Allowed allowed) → Inv c1' → Inv c2) := by
  obtain ⟨c1, c1', c2, c2', step1, step2, head, mid⟩ := (HistoryPath.of_keeping run).two split
  exact ⟨c1, c1', c2, c2', step1.1, step2.1, fun _ _ kept =>
    ⟨fun all start => head.carry kept.entry kept.removeEmpty kept.time all start,
      fun all start => mid.carry kept.entry kept.removeEmpty kept.time all start⟩⟩

end LeanSVM.Verify
