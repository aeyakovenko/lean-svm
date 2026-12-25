import LeanSVM.Verify.PassedWalkNamed
import LeanSVM.Verify.PromiseHandler

/-!
# What a successful `Attempt` of a passed walk did (lean-svm#188, #192)

For proofs about promises. `Walk.attempt` is `Walk.ran` in the words of `PromiseWords`: the accounts that `eval`
folds over are `d.passed`, and `out` is what `d.committed` holds.
-/

set_option autoImplicit false
namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
  ConstructiveChainAuto

namespace Attempt
variable {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)

/-- The entries that start at position `n` are the passed accounts, as they were before the call. -/
theorem row_start {rows : CheckedDispatch.OpcodeRows} {bad : UInt64} {run : Ptr → SolanaM Unit}
    (table : entry = CheckedDispatch.dispatchRows rows bad) (member : (op, run) ∈ rows)
    (unique : (rows.map Prod.fst).Nodup := by decide) : entry ACC_MEM_LO d.start = run ACC_MEM_LO d.start := by
  refine (congrArg (fun f => f ACC_MEM_LO d.start) table).trans ?_
  have listed : (byteArrayRead d.ix 0, run) ∈ rows := by
    rw [d.opcode.2]
    exact member
  exact Handler.dispatchRows_run (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.fits d.opcode.1
    listed unique

theorem trailing_passed {R : Type} (read : ByteArray → R) :
    (trailingEntries d.c d.metas d.sg n).map (fun e => (e.key, e.acct)) =
      (d.passed read).map (fun a => (a.key, a.old)) := by
  have positions : (List.finRange d.metas.length).map (fun j => d.metas[j]) = d.metas := by
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp
  unfold trailingEntries Attempt.passed
  conv => rhs; rw [← positions]
  rw [← List.map_drop]
  simp only [List.map_map]
  exact List.map_congr_left fun _ _ => rfl

end Attempt

namespace PassedWalk.Walk
variable {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} {w : Walk n len la lr α γ δ ρ}
  {entry : Ptr → SolanaM Unit} {op : UInt8}

/-! ### What `eval = ok` says about the passed accounts -/

private theorem ok_bind {α β : Type} {a : Except UInt64 α} {f : α → Except UInt64 β} {b : β}
    (h : (a >>= f) = .ok b) : ∃ v, a = .ok v ∧ f v = .ok b := by
  cases a with
  | error e => cases h
  | ok v => exact ⟨v, rfl, h⟩

private theorem ok_forM {α : Type} {f : α → Except UInt64 Unit} :
    ∀ {l : List α}, l.forM f = .ok () → ∀ a ∈ l, f a = .ok ()
  | [], _, _, h => nomatch h
  | b :: l, h, a, member => by
    change (f b >>= fun _ => l.forM f) = .ok () at h
    obtain ⟨_, first, rest⟩ := ok_bind h
    rcases List.mem_cons.mp member with rfl | later
    · exact first
    · exact ok_forM rest a later

private theorem writeSteps : ∀ {es : List TrailEntry} {g g' : Walk.Done}, es.foldlM w.writeStep g = .ok g' →
    ∃ ps, g'.passed = g.passed ++ ps ∧ ps.map Prod.fst = es.map (·.key) ∧
      ∀ p ∈ ps, ∃ v, p.2 = (w.step.accWords v).words
  | [], g, g', h => by
    cases h
    exact ⟨[], by simp, rfl, fun _ m => nomatch m⟩
  | e :: es, g, g', h => by
    rw [List.foldlM_cons] at h
    obtain ⟨next, first, rest⟩ := ok_bind h
    unfold Walk.writeStep at first
    obtain ⟨j, -, first⟩ := ok_bind first
    obtain ⟨⟨s, av, rv⟩, one, first⟩ := ok_bind first
    unfold Walk.writeOne at one
    obtain ⟨v, -, one⟩ := ok_bind one
    cases one
    cases first
    obtain ⟨ps, passed, keys, words⟩ := writeSteps rest
    refine ⟨(e.key, (w.step.accWords v).words) :: ps, by simp [passed], by simp [keys], fun p m => ?_⟩
    rcases List.mem_cons.mp m with rfl | later
    · exact ⟨v, rfl⟩
    · exact words p later

/-- What a successful `eval` says about the list of passed accounts and the words written. -/
theorem eval_passed {x : Query.Inputs (Fin n)} {slot : UInt64} {out : List (Pubkey × Contract.Words)}
    (h : w.eval x slot = .ok out) :
    x.rest.length = (List.range w.table.count.toNat).countP (w.inUse (x.acct w.table.acc).data) ∧
    (∀ e ∈ x.rest, w.admit x e = .ok ()) ∧ w.rising x.rest = true ∧
    ∃ ps head, out = ps ++ [(x.key w.table.acc, head)] ∧ ps.map Prod.fst = x.rest.map (·.key) ∧
      ∀ p ∈ ps, ∃ v, p.2 = (w.step.accWords v).words := by
  unfold Walk.eval at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨a, -, h⟩ := ok_bind h
  split at h
  · cases h
  split at h
  · cases h
  next count =>
  obtain ⟨_, admits, h⟩ := ok_bind h
  split at h
  · cases h
  next rising =>
  obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨g, writes, h⟩ := ok_bind h
  obtain ⟨sums, -, h⟩ := ok_bind h
  cases h
  obtain ⟨ps, passed, keys, words⟩ := writeSteps writes
  rw [passed, List.nil_append]
  exact ⟨Decidable.not_not.mp count, ok_forM admits, by simpa using rising, ps, _, rfl, keys, words⟩

private theorem lookFolds {t : ByteArray} : ∀ {es : List TrailEntry} {s s' : State},
    es.foldlM (w.lookOne t) s = .ok s' →
    ∃ js : List Nat, js.map (fun j => byteArrayReadU64 t (w.recAt j + w.table.id.toNat)) = es.map w.idOf ∧
      ∀ j ∈ js, j ∈ (List.range w.table.count.toNat).filter (w.inUse t) ∧
        ∃ e ∈ es, byteArrayReadPubkey t (w.recAt j + w.table.key.toNat) = e.key
  | [], _, _, _ => ⟨[], rfl, fun _ m => nomatch m⟩
  | e :: es, s, s', h => by
    rw [List.foldlM_cons] at h
    obtain ⟨next, first, rest⟩ := ok_bind h
    unfold Walk.lookOne at first
    obtain ⟨j, place, -⟩ := ok_bind first
    obtain ⟨js, ids, each⟩ := lookFolds rest
    unfold Walk.place at place
    split at place
    · cases place
    next k found =>
    split at place
    next key =>
      cases place
      have holds := List.find?_some found
      rw [Bool.and_eq_true] at holds
      refine ⟨j :: js, by simp [ids, beq_iff_eq.mp holds.2], fun i m => ?_⟩
      rcases List.mem_cons.mp m with rfl | later
      · exact ⟨List.mem_filter.mpr ⟨List.mem_of_find?_eq_some found, holds.1⟩, e, List.mem_cons_self ..,
          beq_iff_eq.mp key⟩
      · obtain ⟨used, e', member, same⟩ := each i later
        exact ⟨used, e', List.mem_cons_of_mem _ member, same⟩
    · cases place

/-- Pigeonhole: distinct members of `l`, as many as `l` is long, are all of `l`. -/
private theorem covers : ∀ {js l : List Nat}, js.Nodup → (∀ j ∈ js, j ∈ l) → l.length ≤ js.length →
    ∀ x ∈ l, x ∈ js
  | [], l, _, _, long, x, member => by
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp long)] at member
    exact nomatch member
  | j :: js, l, distinct, inside, long, x, member => by
    rw [List.nodup_cons] at distinct
    by_cases same : x = j
    · exact same ▸ List.mem_cons_self ..
    have here := inside j (List.mem_cons_self ..)
    refine List.mem_cons_of_mem _ (covers distinct.2 (l := l.erase j) (fun i m => ?_) ?_ x
      ((List.mem_erase_of_ne same).mpr member))
    · exact (List.mem_erase_of_ne fun eq : i = j => distinct.1 (eq ▸ m)).mpr (inside i (List.mem_cons_of_mem _ m))
    · rw [List.length_erase_of_mem here]
      exact Nat.sub_le_of_le_add long

/-- Every record in use has its account among the passed ones. -/
theorem eval_each {x : Query.Inputs (Fin n)} {slot : UInt64} {out : List (Pubkey × Contract.Words)}
    (h : w.eval x slot = .ok out) {j : Nat} (inside : j < w.table.count.toNat)
    (used : w.inUse (x.acct w.table.acc).data j = true) :
    ∃ e ∈ x.rest, byteArrayReadPubkey (x.acct w.table.acc).data (w.recAt j + w.table.key.toNat) = e.key := by
  obtain ⟨count, -, rising, -⟩ := eval_passed h
  have folded : ∃ s s', x.rest.foldlM (w.lookOne (x.acct w.table.acc).data) s = .ok s' := by
    unfold Walk.eval at h
    dsimp only at h
    split at h
    · cases h
    obtain ⟨a, -, h⟩ := ok_bind h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨_, -, h⟩ := ok_bind h
    split at h
    · cases h
    obtain ⟨s, look, -⟩ := ok_bind h
    exact ⟨_, s, look⟩
  obtain ⟨s, s', folded⟩ := folded
  obtain ⟨js, ids, each⟩ := lookFolds folded
  have distinct : js.Nodup := by
    unfold Walk.rising at rising
    rw [Bool.and_eq_true] at rising
    have up := of_decide_eq_true rising.2
    rw [← ids, List.pairwise_map] at up
    refine up.imp ?_
    intro a b less same
    rw [same] at less
    exact Nat.lt_irrefl _ less
  have length : js.length = x.rest.length := by
    simpa using congrArg List.length ids
  have listed : j ∈ js := covers distinct (fun i m => (each i m).1)
    (by rw [← List.countP_eq_length_filter, ← count, length]; exact Nat.le_refl _) j
    (List.mem_filter.mpr ⟨List.mem_range.mpr inside, used⟩)
  obtain ⟨-, e, member, same⟩ := each j listed
  exact ⟨e, member, same⟩

/-! ### The successful call -/

/-- `ran` is what `d.ran h` gives, or `d.row` for a row of a dispatch table. -/
theorem attempt (wf : w.WellFormed) (d : Attempt entry op n)
    (ran : RanCalling (w.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    (fits : n < 2 ^ 64 := by decide) :
    let x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n
    ∃ out : List (Pubkey × Contract.Words), Saw x d.c d.metas d.sg d.ix d.pid ∧ (∀ p ∈ w.specs, p.2.Sat x p.1) ∧
      w.eval x d.c.slot = .ok out ∧ Wrote d.c d.committed d.pid out ∧
      (∀ {R : Type} (read : ByteArray → R), (d.passed read).map (·.key) = x.rest.map (·.key)) ∧
      (∀ {R : Type} (read : ByteArray → R), (d.passed read).map (·.old) = x.rest.map (·.acct)) ∧
      (x.rest.map (·.key)).Nodup ∧ (∀ e ∈ x.rest, ∀ i, e.key ≠ x.key i) := by
  intro x
  obtain ⟨st, post, same, stack, now, -, -, -, -, -, -, -, -, run, done, -⟩ := ran
  obtain ⟨_, out, saw, sat, -, nodup, apart, evaluated, wrote, -⟩ :=
    w.ran wf d.fits ⟨st, post, same, stack, now, run, done⟩ fits
  refine ⟨out, saw, sat, evaluated, wrote, fun read => ?_, fun read => ?_, nodup, apart⟩
  · have both := congrArg (List.map Prod.fst) (d.trailing_passed read)
    rw [List.map_map, List.map_map] at both
    exact both.symm
  · have both := congrArg (List.map Prod.snd) (d.trailing_passed read)
    rw [List.map_map, List.map_map] at both
    exact both.symm

/-! ### Each passed account of a successful call -/

/-- As many accounts were passed as records are in use, no account came twice, and every record in use has its
    account among them: each exactly once. -/
theorem attempt_each (wf : w.WellFormed) (d : Attempt entry op n)
    (ran : RanCalling (w.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    {R : Type} (read : ByteArray → R) (fits : n < 2 ^ 64 := by decide) :
    let t := (d.c.acctOrEmpty (d.key w.table.acc)).data
    ((d.passed read).map (·.key)).Nodup ∧
      (d.passed read).length = (List.range w.table.count.toNat).countP (w.inUse t) ∧
      ∀ j < w.table.count.toNat, w.inUse t j = true →
        byteArrayReadPubkey t (w.recAt j + w.table.key.toNat) ∈ (d.passed read).map (·.key) := by
  intro t
  obtain ⟨out, saw, -, evaluated, -, keys, -, nodup, -⟩ := w.attempt wf d ran fits
  obtain ⟨count, -⟩ := eval_passed evaluated
  have table : (d.c.acctOrEmpty (d.key w.table.acc)) =
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n).acct w.table.acc := by
    rw [saw.acct, d.key_eq saw]
  refine ⟨keys read ▸ nodup, ?_, fun j inside used => ?_⟩
  · have length := congrArg List.length (keys read)
    rw [List.length_map, List.length_map] at length
    rw [length, count]
    simp only [t, table]
  · simp only [t, table] at used ⊢
    obtain ⟨e, member, same⟩ := eval_each evaluated inside used
    rw [keys read, same]
    exact List.mem_map.mpr ⟨e, member, rfl⟩

/-- What `eval` lists for the address of a passed account is what that account holds. -/
private theorem holds_written (wf : w.WellFormed) (d : Attempt entry op n) (ok : d.ok)
    {x : Query.Inputs (Fin n)} {slot : UInt64} {out : List (Pubkey × Contract.Words)}
    (evaluated : w.eval x slot = .ok out) (wrote : Wrote d.c d.committed d.pid out)
    {R : Type} (read : ByteArray → R) (olds : (d.passed read).map (·.old) = x.rest.map (·.acct))
    {a : AttemptAccount R} (member : a ∈ d.passed read) {ws : Contract.Words} (listed : (a.key, ws) ∈ out) :
    a.new = { a.old with data := afterWrites a.old ws } ∧ a.old.lamports ≠ 0 ∧ la ≤ a.old.data.size := by
  obtain ⟨-, admits, -, -⟩ := eval_passed evaluated
  obtain ⟨m, inMetas, rfl⟩ := List.mem_map.mp member
  have met : (d.c.acctOrEmpty m.key).lamports ≠ 0 ∧ la ≤ (d.c.acctOrEmpty m.key).data.size := by
    have old : d.c.acctOrEmpty m.key ∈ (d.passed read).map (·.old) := List.mem_map.mpr ⟨_, member, rfl⟩
    rw [olds] at old
    obtain ⟨e, inRest, acct⟩ := List.mem_map.mp old
    have admitted := admits e inRest
    unfold Walk.admit at admitted
    dsimp only at admitted
    split at admitted
    · cases admitted
    obtain ⟨_, check, -⟩ := ok_bind admitted
    have sat := (AccountSpec.check_eval_ok_iff (l := len.toNat) none w.passed _).mp check
    rw [← acct]
    exact ⟨sat.lamports (by rw [wf.passed.2.1]; rfl), wf.passed.2.2.1 ▸ sat.minSize_le⟩
  obtain ⟨lamports, size⟩ := met
  have got : d.c.accts m.key = some (d.c.acctOrEmpty m.key) := by
    cases here : d.c.accts m.key with
    | none => exact absurd (by simp [Chain.acctOrEmpty, here]) lamports
    | some acct => simp [Chain.acctOrEmpty, here]
  have written := wrote.written (m.key, ws) listed _ got
  have committed : d.committed.acctOrEmpty m.key =
      { d.c.acctOrEmpty m.key with data := afterWrites (d.c.acctOrEmpty m.key) ws } := by
    simp only [Chain.acctOrEmpty, written]
  have after : d.after.acctOrEmpty m.key = d.committed.acctOrEmpty m.key :=
    d.after_acct ok (.inl (by rw [committed]; exact lamports))
  refine ⟨?_, lamports, size⟩
  change d.after.acctOrEmpty m.key = _
  rw [after, committed]
  rfl

/-- A passed account holds what `step` wrote into it, and nothing else of it changes. -/
theorem attempt_passed (wf : w.WellFormed) (d : Attempt entry op n)
    (ran : RanCalling (w.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    (ok : d.ok) {R : Type} (read : ByteArray → R) {a : AttemptAccount R} (member : a ∈ d.passed read)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ v, a.new = { a.old with data := afterWrites a.old (w.step.accWords v).words } ∧ a.old.lamports ≠ 0 ∧
      la ≤ a.old.data.size := by
  obtain ⟨out, -, -, evaluated, wrote, keys, olds, -, -⟩ := w.attempt wf d ran fits
  obtain ⟨-, -, -, ps, head, outIs, psKeys, words⟩ := eval_passed evaluated
  have keyIn : a.key ∈ ps.map Prod.fst := by
    rw [psKeys, ← keys read]
    exact List.mem_map.mpr ⟨_, member, rfl⟩
  obtain ⟨p, inPs, same⟩ := List.mem_map.mp keyIn
  obtain ⟨v, fields⟩ := words p inPs
  refine ⟨v, holds_written wf d ok evaluated wrote read (olds read) member ?_⟩
  rw [← fields, ← same]
  exact outIs ▸ List.mem_append_left _ inPs

/-! ### Which accounts, and where each write comes from -/

/-- **The accounts passed are exactly the ones in the table**: the keys held by the records in use are the keys of
    `d.passed`, each as often. So, with `attempt_each`, each record in use names one passed account and each passed
    account is named by one record. -/
theorem attempt_named (wf : w.WellFormed) (d : Attempt entry op n)
    (ran : RanCalling (w.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    {R : Type} (read : ByteArray → R) (fits : n < 2 ^ 64 := by decide) :
    let t := (d.c.acctOrEmpty (d.key w.table.acc)).data
    (((List.range w.table.count.toNat).filter (w.inUse t)).map fun j =>
      byteArrayReadPubkey t (w.recAt j + w.table.key.toNat)).Perm ((d.passed read).map (·.key)) := by
  intro t
  obtain ⟨out, saw, -, evaluated, -, keys, -, nodup, -⟩ := w.attempt wf d ran fits
  have table : (d.c.acctOrEmpty (d.key w.table.acc)) =
      (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n).acct w.table.acc := by
    rw [saw.acct, d.key_eq saw]
  simp only [t, table, keys read]
  exact eval_named evaluated nodup

/-- **Each passed account got what `step` computes from its own record.** For the `p`-th passed account `b` there
    is a record in use that holds `b`'s key and id, and `b` holds what `step` wrote for that record, `b` as it was,
    and the state `state p`. `decide` gives `state 0` and each turn gives the next. The record is read from the table
    as the call found it. -/
theorem attempt_settles (wf : w.WellFormed) (kept : w.RecordsKept) (d : Attempt entry op n)
    (ran : RanCalling (w.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    (ok : d.ok) {R : Type} (read : ByteArray → R) (fits : n < 2 ^ 64 := by decide) :
    let t := (d.c.acctOrEmpty (d.key w.table.acc)).data
    let x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n
    ∃ (a : α) (s1 : State) (state : Nat → State),
      (guardedRead w.specs Err.invalidAccountData w.distinct w.read).eval x = .ok a ∧
      x.rest.foldlM (w.lookOne t) (w.start a d.c.slot) = .ok s1 ∧ (w.decide a s1).eval = .ok (state 0) ∧
      ∀ (p : Nat) (lt : p < (d.passed read).length), ∃ j v,
        j < w.table.count.toNat ∧ w.inUse t j = true ∧
        byteArrayReadU64 t (w.recAt j + w.table.id.toNat) =
          byteArrayReadU64 (d.passed read)[p].old.data w.table.accId.toNat ∧
        byteArrayReadPubkey t (w.recAt j + w.table.key.toNat) = (d.passed read)[p].key ∧
        (w.step.compute (state p) ((w.step.acc (w.step.row.eval (w.record t j))).eval (d.passed read)[p].old.data)
          (w.step.row.eval (w.record t j))).eval = .ok v ∧ state (p + 1) = w.step.next v ∧
        (d.passed read)[p].new =
          { (d.passed read)[p].old with data := afterWrites (d.passed read)[p].old (w.step.accWords v).words } := by
  intro t x
  obtain ⟨out, saw, -, evaluated, wrote, keys, olds, nodup, -⟩ := w.attempt wf d ran fits
  have table : (d.c.acctOrEmpty (d.key w.table.acc)) = x.acct w.table.acc := by
    rw [saw.acct, d.key_eq saw]
  have same : t = (x.acct w.table.acc).data := congrArg ChainAcct.data table
  obtain ⟨a, s1, state, readOk, looked, decided, each⟩ := eval_settles wf kept evaluated nodup
  refine ⟨a, s1, state, readOk, same ▸ looked, decided, fun p lt => ?_⟩
  have length := congrArg List.length (keys read)
  rw [List.length_map, List.length_map] at length
  have ltRest : p < x.rest.length := length ▸ lt
  have keyIs : (d.passed read)[p].key = x.rest[p].key := by
    have h := congrArg (fun l => l[p]?) (keys read)
    simp only [List.getElem?_map, List.getElem?_eq_getElem lt] at h
    rw [List.getElem?_eq_getElem ltRest] at h
    exact Option.some.inj h
  have oldIs : (d.passed read)[p].old = x.rest[p].acct := by
    have h := congrArg (fun l => l[p]?) (olds read)
    simp only [List.getElem?_map, List.getElem?_eq_getElem lt] at h
    rw [List.getElem?_eq_getElem ltRest] at h
    exact Option.some.inj h
  obtain ⟨j, v, inside, used, id, key, computed, next, listed⟩ := each p ltRest
  refine ⟨j, v, inside, same ▸ used, ?_, same ▸ keyIs ▸ key, ?_, next, ?_⟩
  · rw [same, oldIs]
    exact id
  · rw [same, oldIs]
    exact computed
  · exact (holds_written wf d ok evaluated wrote read (olds read) (List.getElem_mem lt) (keyIs ▸ listed)).1

/-- `attempt_settles` for a walk whose account writes do not depend on the running state: each passed account got
`f` of the value `step` reads of its record and of the value it reads of the account, as they were before the call.
For most walks `only` is `fun _ _ _ _ _ => rfl`. -/
theorem attempt_settles_each (wf : w.WellFormed) (kept : w.RecordsKept) (f : γ → δ → LeanSVM.Writes)
    (only : ∀ s g r v, (w.step.compute s g r).eval = .ok v → w.step.accWords v = f g r) (d : Attempt entry op n)
    (ran : RanCalling (w.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    (ok : d.ok) {R : Type} (read : ByteArray → R) {a : AttemptAccount R} (member : a ∈ d.passed read)
    (fits : n < 2 ^ 64 := by decide) :
    let t := (d.c.acctOrEmpty (d.key w.table.acc)).data
    ∃ j, j < w.table.count.toNat ∧ w.inUse t j = true ∧
      byteArrayReadPubkey t (w.recAt j + w.table.key.toNat) = a.key ∧
      let row := w.step.row.eval (w.record t j)
      a.new = { a.old with data := afterWrites a.old (f ((w.step.acc row).eval a.old.data) row).words } := by
  intro t
  obtain ⟨-, -, state, -, -, -, each⟩ := w.attempt_settles wf kept d ran ok read fits
  obtain ⟨p, lt, rfl⟩ := List.mem_iff_getElem.mp member
  obtain ⟨j, v, inside, used, -, key, computed, -, new⟩ := each p lt
  refine ⟨j, inside, used, key, ?_⟩
  intro row
  rw [← only _ _ _ _ computed]
  exact new

/-- The converse of `attempt`: the call succeeds when `eval` does. `runs` says that the program runs this walk on
this call (`d.row_start` with a dispatch table). -/
theorem attempt_ok (wf : w.WellFormed) (d : Attempt entry op n)
    (runs : entry ACC_MEM_LO d.start = w.entry getClockSlot ACC_MEM_LO d.start)
    (unique : ((d.metas.take n).map TxAccMeta.key).Nodup) {out : List (Pubkey × Contract.Words)}
    (evaluated : w.eval (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n) d.c.slot = .ok out) :
    d.ok := by
  obtain ⟨post, succeeds, calls, frame⟩ := entry_runs wf d.fits d.enough unique (st := d.start) rfl rfl rfl evaluated
  exact d.ok_of_run (runs.trans succeeds) (Synced.of_data_region frame (fun J nd => by
    have whole := (PassedCall.every (HandlerContract.canonical d.fits d.pid)).hNonDup J nd
    simp [HandlerContract.canonical, whole]) (calls.trans rfl))

end PassedWalk.Walk
end LeanSVM.Verify
