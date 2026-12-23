import LeanSVM.Verify.TransactionKept

/-!
# What holds between two instructions of a history (`lean-svm#196`)

`Kept d allowed Inv`: nothing a history may do breaks `Inv`. `Transactions.between` then gives, for two entries of a
history, that `Inv` carries from the start to right before the first one, and from right after the first to right
before the second.

An author gets `Kept` from three rules: `Kept.record` for one record, `Kept.and` for a further record whose steps may
use what is already kept, and `Kept.until` for a record that only has to hold before a slot.
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslLiveness

variable {d : Deployment} {c c' : Chain} {key : Pubkey} {size : Nat} {P : Nat → ByteArray → Prop}
  {allowed : List TxAccMeta → List Pubkey → ByteArray → Prop} {Inv Given : Chain → Prop}

/-- `Inv` is broken by no `allowed` entry, by no removal of empty accounts, and not by time passing. -/
structure Kept (d : Deployment) (allowed : List TxAccMeta → List Pubkey → ByteArray → Prop) (Inv : Chain → Prop) :
    Prop where
  entry : ∀ c e c', e.Allowed allowed → Inv c → EntryStep d c e c' → Inv c'
  removeEmpty : ∀ c, Inv c → Inv (reapZeroLamportAccounts c)
  time : ∀ c c', c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Inv c → Inv c'

/-! ### A history as one path -/

/-- The entries of a history in one row, with the removals of empty accounts and the passing of time between
    them. `R` is what one entry may do. -/
inductive HistoryPath (R : Chain → TxEntry → Chain → Prop) : Chain → List TxEntry → Chain → Prop where
  | nil (c : Chain) : HistoryPath R c [] c
  | entry {c c' c'' e es} (step : R c e c') (rest : HistoryPath R c' es c'') : HistoryPath R c (e :: es) c''
  | reap {c c'' es} (rest : HistoryPath R (reapZeroLamportAccounts c) es c'') : HistoryPath R c es c''
  | time {c c' c'' es} (slot : c.slot.toNat ≤ c'.slot.toNat) (accts : c'.accts = c.accts)
      (rest : HistoryPath R c' es c'') : HistoryPath R c es c''

variable {R : Chain → TxEntry → Chain → Prop}

/-- A whole transaction in front of a path. -/
theorem HistoryPath.of_entries {mid c'' : Chain} {entries es : List TxEntry} (run : ReachChain R c mid entries)
    (rest : HistoryPath R (reapZeroLamportAccounts mid) es c'') : HistoryPath R c (entries ++ es) c'' := by
  induction run with
  | nil => exact .reap rest
  | cons step _ ih => exact .entry step (ih rest)

private theorem HistoryPath.of_transactions {history : List (List TxEntry)} (run : Transactions d c c' history) :
    HistoryPath (EntryStep d) c history.flatten c' := by
  induction run with
  | nil => exact .nil _
  | cons step _ ih =>
    rw [List.flatten_cons]
    cases step with
    | transaction tx => exact HistoryPath.of_entries tx ih
    | timePasses slot accts => exact .time slot accts ih

private theorem HistoryPath.split {all : List TxEntry} (path : HistoryPath R c all c') :
    ∀ (xs : List TxEntry) (e : TxEntry) (ys : List TxEntry), all = xs ++ e :: ys →
      ∃ c1 c1', HistoryPath R c xs c1 ∧ R c1 e c1' ∧ HistoryPath R c1' ys c' := by
  induction path with
  | nil => exact fun xs e ys h => by simp at h
  | entry step rest ih =>
    intro xs e ys h
    cases xs with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact ⟨_, _, .nil _, step, rest⟩
    | cons x xs =>
      obtain ⟨same, tail⟩ := List.cons.inj h
      subst same
      obtain ⟨c1, c1', before, found, after⟩ := ih xs e ys tail
      exact ⟨c1, c1', .entry step before, found, after⟩
  | reap _ ih =>
    intro xs e ys h
    obtain ⟨c1, c1', before, found, after⟩ := ih xs e ys h
    exact ⟨c1, c1', .reap before, found, after⟩
  | time slot accts _ ih =>
    intro xs e ys h
    obtain ⟨c1, c1', before, found, after⟩ := ih xs e ys h
    exact ⟨c1, c1', .time slot accts before, found, after⟩

/-- What every entry, every removal of empty accounts and time keep holds at the end of a path. -/
theorem HistoryPath.carry {es : List TxEntry} (path : HistoryPath R c es c')
    (entry : ∀ c e c', e.Allowed allowed → Inv c → R c e c' → Inv c')
    (removeEmpty : ∀ c, Inv c → Inv (reapZeroLamportAccounts c))
    (time : ∀ c c', c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Inv c → Inv c')
    (all : ∀ e ∈ es, e.Allowed allowed) (start : Inv c) : Inv c' := by
  induction path with
  | nil => exact start
  | entry step _ ih =>
    exact ih (fun e member => all e (List.mem_cons_of_mem _ member))
      (entry _ _ _ (all _ List.mem_cons_self) start step)
  | reap _ ih => exact ih all (removeEmpty _ start)
  | time slot accts _ ih => exact ih all (time _ _ slot accts start)

/-- Two entries of a path, and the parts before and between them. -/
theorem HistoryPath.two {all before middle after : List TxEntry} {first second : TxEntry}
    (path : HistoryPath R c all c') (shape : all = before ++ [first] ++ middle ++ [second] ++ after) :
    ∃ c1 c1' c2 c2', R c1 first c1' ∧ R c2 second c2' ∧ HistoryPath R c before c1 ∧
      HistoryPath R c1' middle c2 := by
  have row : all = (before ++ first :: middle) ++ second :: after := by
    rw [shape]
    simp
  obtain ⟨c2, c2', early, step2, _⟩ := path.split _ _ _ row
  obtain ⟨c1, c1', head, step1, mid⟩ := early.split before first middle rfl
  exact ⟨c1, c1', c2, c2', step1, step2, head, mid⟩

/-- Two entries of one history. What is `Kept` carries from the start to right before the first one, and from right
    after the first to right before the second. Both may be in the middle of a transaction. -/
theorem Transactions.between {history : List (List TxEntry)} (run : Transactions d c c' history)
    {before middle after : List TxEntry} {first second : TxEntry}
    (split : history.flatten = before ++ [first] ++ middle ++ [second] ++ after) :
    ∃ c1 c1' c2 c2', EntryStep d c1 first c1' ∧ EntryStep d c2 second c2' ∧
      ∀ (allowed : List TxAccMeta → List Pubkey → ByteArray → Prop) (Inv : Chain → Prop), Kept d allowed Inv →
        ((∀ e ∈ before, e.Allowed allowed) → Inv c → Inv c1) ∧
        ((∀ e ∈ middle, e.Allowed allowed) → Inv c1' → Inv c2) := by
  obtain ⟨c1, c1', c2, c2', step1, step2, head, mid⟩ := (HistoryPath.of_transactions run).two split
  exact ⟨c1, c1', c2, c2', step1, step2, fun _ _ kept =>
    ⟨fun all start => head.carry kept.entry kept.removeEmpty kept.time all start,
      fun all start => mid.carry kept.entry kept.removeEmpty kept.time all start⟩⟩

/-! ### The three rules -/

theorem EntryStep.slot_eq {e : TxEntry} (step : EntryStep d c e c') : c'.slot = c.slot := by
  cases step with
  | ours => rfl
  | other _ _ same => rw [same]

private theorem record_step (later : ∀ s s' data, s ≤ s' → P s data → P s' data) {known : Chain → Prop}
    (keeps : EntryKeepsGiven known d.progId key size P d.entrypoint allowed) {e : TxEntry}
    (step : EntryStep d c e c') (ok : e.Allowed allowed) (now : known c)
    (record : Record d.progId key size P c) : Record d.progId key size P c' := by
  cases step with
  | ours _ _ bounds _ run _ =>
    exact keeps c _ _ _ _ _ now record ok bounds (by exact rfl) (by exact rfl) (by exact rfl) run
  | other notOurs rules _ =>
    obtain ⟨a, get, own, sized, lam, holds⟩ := record
    obtain ⟨lam', more, get'⟩ := rules.ownerRule key a get (by
      rw [own]
      exact fun h => notOurs h.symm)
    refine ⟨_, get', own, sized, fun z => lam (UInt64.toNat_inj.mp ?_), later _ _ _ rules.slotMono holds⟩
    change lam' = 0 at z
    rw [z] at more
    exact Nat.le_zero.mp more

private theorem record_reap (record : Record d.progId key size P c) :
    Record d.progId key size P (reapZeroLamportAccounts c) := by
  obtain ⟨a, get, own, sized, lam, holds⟩ := record
  exact ⟨a, reapZeroLamportAccounts_accts_some.mpr ⟨get, lam⟩, own, sized, lam, holds⟩

private theorem record_time (later : ∀ s s' data, s ≤ s' → P s data → P s' data)
    (slot : c.slot.toNat ≤ c'.slot.toNat) (accts : c'.accts = c.accts) (record : Record d.progId key size P c) :
    Record d.progId key size P c' := by
  obtain ⟨a, get, own, sized, lam, holds⟩ := record
  exact ⟨a, accts ▸ get, own, sized, lam, later _ _ _ slot holds⟩

/-- One record that every `allowed` instruction keeps. -/
theorem Kept.record (later : ∀ s s' data, s ≤ s' → P s data → P s' data)
    (keeps : EntryKeeps d.progId key size P d.entrypoint allowed) :
    Kept d allowed (Record d.progId key size P) where
  entry _ _ _ ok record step := step.keeps_record later keeps ok record
  removeEmpty _ record := record_reap record
  time _ _ slot accts record := record_time later slot accts record

/-- A further record, whose instruction steps may use what is already kept. -/
theorem Kept.and (base : Kept d allowed Given) (later : ∀ s s' data, s ≤ s' → P s data → P s' data)
    (keeps : EntryKeepsGiven Given d.progId key size P d.entrypoint allowed) :
    Kept d allowed (fun c => Given c ∧ Record d.progId key size P c) where
  entry c e c' ok both step :=
    ⟨base.entry c e c' ok both.1 step, record_step later keeps step ok both.1 both.2⟩
  removeEmpty c both := ⟨base.removeEmpty c both.1, record_reap both.2⟩
  time c c' slot accts both := ⟨base.time c c' slot accts both.1, record_time later slot accts both.2⟩

/-- A further record that only has to hold before slot `e`. Its instruction steps run before `e`. -/
theorem Kept.until (base : Kept d allowed Given) (e : Nat) (later : ∀ s s' data, s ≤ s' → P s data → P s' data)
    (keeps : EntryKeepsGiven (fun c => Given c ∧ c.slot.toNat < e) d.progId key size P d.entrypoint allowed) :
    Kept d allowed (fun c => Given c ∧ (e ≤ c.slot.toNat ∨ Record d.progId key size P c)) where
  entry c entry c' ok both step := by
    refine ⟨base.entry c entry c' ok both.1 step, ?_⟩
    rw [step.slot_eq]
    by_cases over : e ≤ c.slot.toNat
    · exact .inl over
    · exact .inr (record_step later keeps step ok ⟨both.1, Nat.lt_of_not_le over⟩ (both.2.resolve_left over))
  removeEmpty c both := ⟨base.removeEmpty c both.1, both.2.imp id record_reap⟩
  time c c' slot accts both :=
    ⟨base.time c c' slot accts both.1,
      both.2.elim (fun over => .inl (Nat.le_trans over slot))
        (fun record => .inr (record_time later slot accts record))⟩

/-- The record at `key` as a handler sees it when that address is its account `i`. -/
theorem Record.seen {pid : Pubkey} {ι : Type} {x : Query.Inputs ι} {i : ι} (record : Record pid key size P c)
    (acct : x.acct i = c.acctOrEmpty (x.key i)) (at_ : x.key i = key) :
    (x.acct i).owner = pid ∧ (x.acct i).data.size = size ∧ P c.slot.toNat (x.acct i).data := by
  obtain ⟨a, get, own, sized, _, holds⟩ := record
  have same : x.acct i = a := by
    rw [acct, at_]
    simp [Chain.acctOrEmpty, get]
  exact same ▸ ⟨own, sized, holds⟩

/-! ### What one successful instruction did -/

namespace VerifiedHandler.VerifiedHandler2
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract

variable {ι α β : Type} {len : UInt64} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- A two-account handler that succeeded as an entry: its accounts met the specs, it read `v`, computed `new`, and
    the accounts now hold what the first writes and then the second leave. -/
theorem ran {n : Nat} (h : VerifiedHandler2 (Fin n) len α β) (safe : h.toUpdate2.Safe) (bound : h.toUpdate2.Bounded)
    (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix) {st post : SvmState}
    (same : st.mem = (serializeTx c ms sg ix pid).mem) (stack : st.stackSp = STACK_MEM_HI) (now : st.slot = c.slot)
    (run : h.entry getClockSlot dupErr ACC_MEM_LO st = .ok () post) (fits : n < 2 ^ 64 := by decide) :
    ∃ count : n ≤ ms.length,
      let x := Query.inputs c ms sg ix pid (prefixIndex n count)
      ∃ v new, (∀ p ∈ h.specs, p.2.Sat x p.1) ∧ h.read.eval x = .ok v ∧ (h.compute v c.slot).eval = .ok new ∧
        x.key h.first ≠ x.key h.second ∧
        ∀ k, (commitIx c ms sg post).accts k =
          if metaIsWritable ms k then
            some (((Contract.words (x.key h.second) (h.fields₂ v c.slot new).words).apply
              ((Contract.words (x.key h.first) (h.fields₁ v c.slot new).words).apply c.acctOrEmpty)) k)
          else c.accts k := by
  obtain ⟨count, enabled, accts⟩ := h.holds_of_ok safe bound dupErr bounds same stack now run fits
  refine ⟨count, ?_⟩
  dsimp only
  generalize Query.inputs c ms sg ix pid (prefixIndex n count) = x at enabled accts ⊢
  change (Query.Update2.contract (x.key h.first) (x.key h.second) (h.toUpdate2.eval x c.slot)).Enabled _ _ _
    at enabled
  change ∀ k, (commitIx c ms sg post).accts k = if metaIsWritable ms k then
    some ((Query.Update2.contract (x.key h.first) (x.key h.second) (h.toUpdate2.eval x c.slot)).apply
      c.acctOrEmpty k) else c.accts k at accts
  cases eq : h.toUpdate2.eval x c.slot with
  | error e =>
    rw [eq] at enabled
    simp [Query.Update2.contract, Contract.Enabled] at enabled
  | ok fields =>
    obtain ⟨fields₁, fields₂⟩ := fields
    rw [eq] at accts
    have distinct := (safe x c.slot fields₁ fields₂ eq).1
    obtain ⟨_, v, read, new, compute, rfl, rfl⟩ := (Query.Update2.eval_ok ..).mp eq
    obtain ⟨sat, _, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ x v).mp read
    exact ⟨v, new, sat, read, compute, distinct, fun k => accts k⟩

end VerifiedHandler.VerifiedHandler2

end LeanSVM.Verify
