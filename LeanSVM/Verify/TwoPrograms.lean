import LeanSVM.Verify.TransactionBetween
import LeanSVM.Verify.TransactionStepWhere

/-!
# One history of two programs (`lean-svm#248`)

`EntryStep` follows one program: everybody else, also the program that it calls, is a stranger. A promise about the
records of two programs needs both views of the same history. `JointStep` is one instruction of a history in which the
programs `a` and `b` both run, with any others. It lists the instructions of each that ran in it:

* an instruction of `a`, with the instructions of `b` that its calls ran,
* an instruction of `b`, with the instructions of `a` that its calls ran,
* an instruction of a third program.

What one of them does looks to the other like instructions of strangers, with its own instructions in between
(`SeenBy`). So each view is a history of that program alone: `JointHistory.forFirst`, `JointHistory.forSecond`.

To show that a joint history keeps something, use `JointHistory.induct`. Its three cases stay with the two programs.
What strangers cannot do, removals of empty accounts and time are covered by what each program has for its own history.

An instruction of `a` that a third program calls is the first case. A third program that calls both is several steps:
its own parts, and one step for each call. Its parts in between may be steps of any program, `third`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

/-- One of the two programs, and what is ASSUMED of it besides that it is deployed. By default nothing. -/
structure Partner where
  dep : Deployment
  /-- What is assumed of the calls that it makes, such as that the other program is `Deployed` at its address. -/
  calls : VerifyCpiHandler → List (List UInt8) → Prop := fun _ _ => True
  /-- Addresses that only this program signs for: nobody has a private key for them. An instruction of the other program
  has the signature of one only through a call of this program that gives it. -/
  keys : Pubkey → Prop := fun _ => False
  /-- While it runs, no instruction of the other program calls it. Solana does not let a program be entered twice,
  except by itself. -/
  once : Prop := False

/-- One instruction that succeeded: the chain before and after it, its accounts, who signed, its data and its calls. -/
structure ProgramRun where
  before : Chain
  after : Chain
  metas : List TxAccMeta
  signers : List Pubkey
  data : ByteArray
  calls : List CpiCall

/-- The instruction as an entry of the history of its program. -/
def ProgramRun.entry (r : ProgramRun) : TxEntry := .ours r.metas r.signers r.data r.calls

/-- From `c` to `c'` as the program `d` sees it, with its own instructions `runs`, in this order. On Solana no time
passes within an instruction and no empty account is removed. Both are allowed here: a promise over more histories
says more. -/
inductive SeenBy (d : Deployment) : Chain → List ProgramRun → Chain → Prop where
  | nil (c : Chain) : SeenBy d c [] c
  | ours {r : ProgramRun} {runs c''} (run : EntryStep d r.before r.entry r.after) (rest : SeenBy d r.after runs c'') :
      SeenBy d r.before (r :: runs) c''
  | other {c c' c'' p runs} (run : EntryStep d c (.other p) c') (rest : SeenBy d c' runs c'') : SeenBy d c runs c''
  | reap {c c'' runs} (rest : SeenBy d (reapZeroLamportAccounts c) runs c'') : SeenBy d c runs c''
  | time {c c' c'' runs} (slot : c.slot.toNat ≤ c'.slot.toNat) (accts : c'.accts = c.accts)
      (rest : SeenBy d c' runs c'') : SeenBy d c runs c''

/-- The instruction `one` of `x`, with the instructions `inside` of `y` that its calls ran, directly or through other
programs. -/
structure CallStep (x y : Partner) (one : ProgramRun) (inside : List ProgramRun) : Prop where
  run : EntryStepWhere x.dep x.calls one.before one.entry one.after
  seen : SeenBy y.dep one.before inside one.after
  /-- The signer rule: `y` gets the signature of an address of `x` only from a call of `one` that signs for it. -/
  signed : ∀ r ∈ inside, ∀ k ∈ r.signers, x.keys k → ∃ call ∈ one.calls, ∃ writable, call.hasAccount k writable true
  /-- `one` is called by nobody that could sign for an address of `y`. -/
  unsigned : ∀ k ∈ one.signers, ¬ y.keys k
  once : x.once → ∀ r ∈ inside, ∀ call ∈ r.calls, ¬ call.programIs x.dep.progId

/-- One instruction of a history of `a`, `b` and any other programs, with the instructions of `a` and those of `b` that
ran in it. The entry is how `a` sees it. -/
inductive JointStep (a b : Partner) : Chain → TxEntry → List ProgramRun → List ProgramRun → Chain → Prop where
  | first {one inside} (step : CallStep a b one inside) : JointStep a b one.before one.entry [one] inside one.after
  | second {one inside} (step : CallStep b a one inside) :
      JointStep a b one.before (.other b.dep.progId) inside [one] one.after
  | third {c c' p} (forFirst : SeenBy a.dep c [] c') (forSecond : SeenBy b.dep c [] c') (slot : c'.slot = c.slot) :
      JointStep a b c (.other p) [] [] c'

/-- A `JointStep` where the instructions of `a` and of `b` in it satisfy `allowed`. -/
def JointStepWhere (a b : Partner) (allowed : List ProgramRun → List ProgramRun → Prop) (c : Chain) (e : TxEntry)
    (c' : Chain) : Prop := ∃ ofFirst ofSecond, JointStep a b c e ofFirst ofSecond c' ∧ allowed ofFirst ofSecond

/-- Nothing is asked of the instructions. -/
def AnyRuns (_ _ : List ProgramRun) : Prop := True

/-- Neither program runs inside an instruction of the other: the two do not call each other. -/
def NoCalls (ofFirst ofSecond : List ProgramRun) : Prop := ofFirst = [] ∨ ofSecond = []

/-- A history of both programs and any others, with the removals of empty accounts and the passing of time. -/
abbrev JointHistory (a b : Partner) (allowed : List ProgramRun → List ProgramRun → Prop) :
    Chain → List TxEntry → Chain → Prop := HistoryPath (JointStepWhere a b allowed)

/-! ### Each view is a history of one program -/

variable {d : Deployment} {a b x y : Partner} {c c' c'' : Chain} {runs inside ofFirst ofSecond : List ProgramRun}
  {one : ProgramRun} {allowed : List ProgramRun → List ProgramRun → Prop} {e : TxEntry} {es : List TxEntry}

private theorem HistoryPath.join {R : Chain → TxEntry → Chain → Prop} {fs : List TxEntry} (path : HistoryPath R c es c')
    (rest : HistoryPath R c' fs c'') : HistoryPath R c (es ++ fs) c'' := by
  induction path with
  | nil => exact rest
  | entry step _ ih => exact .entry step (ih rest)
  | reap _ ih => exact .reap (ih rest)
  | time slot accts _ ih => exact .time slot accts (ih rest)

/-- What a program sees is a history of it. Its own entries are those of `runs`. -/
theorem SeenBy.path (seen : SeenBy d c runs c') :
    ∃ es, HistoryPath (EntryStep d) c es c' ∧
      ∀ metas signers data calls, .ours metas signers data calls ∈ es ↔
        ∃ r ∈ runs, r.entry = .ours metas signers data calls := by
  induction seen with
  | nil => exact ⟨[], .nil _, fun _ _ _ _ => ⟨fun no => (nomatch no), fun ⟨_, no, _⟩ => (nomatch no)⟩⟩
  | @ours r _ _ run _ ih =>
    obtain ⟨es, path, own⟩ := ih
    refine ⟨r.entry :: es, .entry run path, fun metas signers data calls => ?_⟩
    rw [List.mem_cons, own]
    constructor
    · rintro (same | ⟨r', member, is⟩)
      · exact ⟨r, List.mem_cons_self, same.symm⟩
      · exact ⟨r', List.mem_cons_of_mem _ member, is⟩
    · rintro ⟨r', member, is⟩
      rcases List.mem_cons.mp member with rfl | later
      · exact .inl is.symm
      · exact .inr ⟨r', later, is⟩
  | other run _ ih =>
    obtain ⟨es, path, own⟩ := ih
    exact ⟨_, .entry run path, fun metas signers data calls =>
      ⟨fun member => (own _ _ _ _).mp ((List.mem_cons.mp member).resolve_left fun no => (nomatch no)),
        fun is => List.mem_cons_of_mem _ ((own _ _ _ _).mpr is)⟩⟩
  | reap _ ih =>
    obtain ⟨es, path, own⟩ := ih
    exact ⟨es, .reap path, own⟩
  | time slot accts _ ih =>
    obtain ⟨es, path, own⟩ := ih
    exact ⟨es, .time slot accts path, own⟩

/-- One of the instructions, and what the program sees before and after it. -/
theorem SeenBy.at_ (seen : SeenBy d c runs c') {r : ProgramRun} (member : r ∈ runs) :
    ∃ before after, runs = before ++ r :: after ∧ SeenBy d c before r.before ∧ EntryStep d r.before r.entry r.after ∧
      SeenBy d r.after after c' := by
  induction seen with
  | nil => exact nomatch member
  | @ours r' runs _ run rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨[], _, rfl, .nil _, run, rest⟩
    · obtain ⟨before, after, split, head, step, tail⟩ := ih later
      exact ⟨r' :: before, after, congrArg (r' :: ·) split, .ours run head, step, tail⟩
  | other run _ ih =>
    obtain ⟨before, after, split, head, step, tail⟩ := ih member
    exact ⟨before, after, split, .other run head, step, tail⟩
  | reap _ ih =>
    obtain ⟨before, after, split, head, step, tail⟩ := ih member
    exact ⟨before, after, split, .reap head, step, tail⟩
  | time slot accts _ ih =>
    obtain ⟨before, after, split, head, step, tail⟩ := ih member
    exact ⟨before, after, split, .time slot accts head, step, tail⟩

/-- What the instructions `runs`, strangers, removals of empty accounts and time keep, holds after them. -/
theorem SeenBy.carry {Inv : Chain → Prop} (seen : SeenBy d c runs c') (start : Inv c)
    (ours : ∀ r ∈ runs, EntryStep d r.before r.entry r.after → Inv r.before → Inv r.after)
    (other : ∀ c p c', EntryStep d c (.other p) c' → Inv c → Inv c')
    (removeEmpty : ∀ c, Inv c → Inv (reapZeroLamportAccounts c))
    (time : ∀ c c', c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Inv c → Inv c') : Inv c' := by
  induction seen with
  | nil => exact start
  | ours run _ ih =>
    exact ih (ours _ List.mem_cons_self run start) fun r member => ours r (List.mem_cons_of_mem _ member)
  | other run _ ih => exact ih (other _ _ _ run start) ours
  | reap _ ih => exact ih (removeEmpty _ start) ours
  | time slot accts _ ih => exact ih (time _ _ slot accts start) ours

/-- The instruction itself, as its program sees it. -/
theorem CallStep.own (step : CallStep x y one inside) : SeenBy x.dep one.before [one] one.after :=
  .ours step.run.step (.nil _)

theorem JointStep.forFirst (step : JointStep a b c e ofFirst ofSecond c') : SeenBy a.dep c ofFirst c' := by
  cases step with
  | first step => exact step.own
  | second step => exact step.seen
  | third forFirst _ _ => exact forFirst

theorem JointStep.forSecond (step : JointStep a b c e ofFirst ofSecond c') : SeenBy b.dep c ofSecond c' := by
  cases step with
  | first step => exact step.seen
  | second step => exact step.own
  | third _ forSecond _ => exact forSecond

/-- Whatever runs in it, an instruction takes no time. -/
theorem JointStep.slot_eq (step : JointStep a b c e ofFirst ofSecond c') : c'.slot = c.slot := by
  cases step with
  | first step => exact step.run.step.slot_eq
  | second step => exact step.run.step.slot_eq
  | third _ _ slot => exact slot

private theorem JointHistory.view {d : Deployment} (sees : ∀ c e c', JointStepWhere a b allowed c e c' →
    ∃ runs, SeenBy d c runs c') (history : JointHistory a b allowed c es c') :
    ∃ es', HistoryPath (EntryStep d) c es' c' := by
  induction history with
  | nil => exact ⟨[], .nil _⟩
  | entry step _ ih =>
    obtain ⟨_, seen⟩ := sees _ _ _ step
    obtain ⟨_, path, _⟩ := seen.path
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, path.join rest⟩
  | reap _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .reap rest⟩
  | time slot accts _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .time slot accts rest⟩

/-- A joint history is a history of the first program alone: what is proved of every history of it holds here. -/
theorem JointHistory.forFirst (history : JointHistory a b allowed c es c') :
    ∃ es', HistoryPath (EntryStep a.dep) c es' c' :=
  JointHistory.view (fun _ _ _ ⟨_, _, step, _⟩ => ⟨_, step.forFirst⟩) history

theorem JointHistory.forSecond (history : JointHistory a b allowed c es c') :
    ∃ es', HistoryPath (EntryStep b.dep) c es' c' :=
  JointHistory.view (fun _ _ _ ⟨_, _, step, _⟩ => ⟨_, step.forSecond⟩) history

/-! ### The induction rule -/

/-- What both programs keep together holds at the end of every joint history. Three cases stay with the programs: an
instruction of `a` with what its calls ran of `b`, the other way round, and a third program. `Inv` may use
`Reached` for both: by `SeenBy.path` and `Reached.later` it is kept too. -/
theorem JointHistory.induct {Inv : Chain → Prop} (history : JointHistory a b allowed c es c') (start : Inv c)
    (first : ∀ one inside, CallStep a b one inside → allowed [one] inside → Inv one.before → Inv one.after)
    (second : ∀ one inside, CallStep b a one inside → allowed inside [one] → Inv one.before → Inv one.after)
    (third : ∀ c c', SeenBy a.dep c [] c' → SeenBy b.dep c [] c' → c'.slot = c.slot → Inv c → Inv c')
    (removeEmpty : ∀ c, Inv c → Inv (reapZeroLamportAccounts c))
    (time : ∀ c c', c.slot.toNat ≤ c'.slot.toNat → c'.accts = c.accts → Inv c → Inv c') : Inv c' := by
  induction history with
  | nil => exact start
  | entry step _ ih =>
    obtain ⟨_, _, step, ok⟩ := step
    refine ih ?_
    cases step with
    | first step => exact first _ _ step ok start
    | second step => exact second _ _ step ok start
    | third forFirst forSecond slot => exact third _ _ forFirst forSecond slot start
  | reap _ ih => exact ih (removeEmpty _ start)
  | time slot accts _ ih => exact ih (time _ _ slot accts start)

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SeenBy."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CallStep."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.JointStep."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.JointHistory."

end LeanSVM.Verify
