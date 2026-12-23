import LeanSVM.Verify.PassedWalkRan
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

/-- `ran` is what `d.ran h` gives, or `d.row` for a row of a dispatch table. -/
theorem attempt (wf : w.WellFormed) (d : Attempt entry op n)
    (ran : RanCalling (w.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    (fits : n < 2 ^ 64 := by decide) :
    let x := trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) n
    ∃ out : List (Pubkey × Contract.Words), Saw x d.c d.metas d.sg d.ix d.pid ∧ (∀ p ∈ w.specs, p.2.Sat x p.1) ∧
      w.eval x d.c.slot = .ok out ∧ Wrote d.c d.committed d.pid out ∧ (d.passed id).map (·.key) = x.rest.map (·.key) ∧
      (∀ read : ByteArray → ByteArray, (d.passed read).map (·.old) = x.rest.map (·.acct)) ∧
      (x.rest.map (·.key)).Nodup ∧ (∀ e ∈ x.rest, ∀ i, e.key ≠ x.key i) := by
  intro x
  obtain ⟨st, post, same, stack, now, -, -, -, -, -, -, run, done, -⟩ := ran
  obtain ⟨_, out, saw, sat, -, nodup, apart, evaluated, wrote, -⟩ :=
    w.ran wf d.fits ⟨st, post, same, stack, now, run, done⟩ fits
  refine ⟨out, saw, sat, evaluated, wrote, ?_, fun read => ?_, nodup, apart⟩
  · have both := congrArg (List.map Prod.fst) (d.trailing_passed id)
    rw [List.map_map, List.map_map] at both
    exact both.symm
  · have both := congrArg (List.map Prod.snd) (d.trailing_passed read)
    rw [List.map_map, List.map_map] at both
    exact both.symm

/-! ### Each passed account of a successful call -/

/-- As many accounts were passed as records are in use, and no account came twice. -/
theorem attempt_count (wf : w.WellFormed) (d : Attempt entry op n)
    (ran : RanCalling (w.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    (fits : n < 2 ^ 64 := by decide) :
    ((d.passed id).map (·.key)).Nodup ∧ (d.passed id).length = (List.range w.table.count.toNat).countP
      (w.inUse (d.c.acctOrEmpty (d.key w.table.acc)).data) := by
  obtain ⟨out, saw, -, evaluated, -, keys, -, nodup, -⟩ := w.attempt wf d ran fits
  obtain ⟨count, -⟩ := eval_passed evaluated
  refine ⟨keys ▸ nodup, ?_⟩
  have length := congrArg List.length keys
  rw [List.length_map, List.length_map] at length
  rw [length, count, saw.acct, d.key_eq saw]

/-- A passed account holds what `step` wrote into it, and nothing else of it changes. -/
theorem attempt_passed (wf : w.WellFormed) (d : Attempt entry op n)
    (ran : RanCalling (w.entry getClockSlot) d.c d.metas d.sg d.ix d.pid d.committed d.calls)
    (ok : d.ok) {R : Type} (read : ByteArray → R) {a : AttemptAccount R} (member : a ∈ d.passed read)
    (fits : n < 2 ^ 64 := by decide) :
    ∃ v, a.new = { a.old with data := afterWrites a.old (w.step.accWords v).words } ∧ a.old.lamports ≠ 0 ∧
      la ≤ a.old.data.size := by
  obtain ⟨out, saw, -, evaluated, wrote, keys, olds, -, -⟩ := w.attempt wf d ran fits
  obtain ⟨-, admits, -, ps, head, outIs, psKeys, words⟩ := eval_passed evaluated
  obtain ⟨m, listed, rfl⟩ := List.mem_map.mp member
  have keyIn : m.key ∈ ps.map Prod.fst := by
    rw [psKeys, ← keys]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨m, listed, rfl⟩, rfl⟩
  obtain ⟨p, inPs, same⟩ := List.mem_map.mp keyIn
  obtain ⟨v, fields⟩ := words p inPs
  have met : (d.c.acctOrEmpty m.key).lamports ≠ 0 ∧ la ≤ (d.c.acctOrEmpty m.key).data.size := by
    have old : d.c.acctOrEmpty m.key ∈ (d.passed id).map (·.old) :=
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨m, listed, rfl⟩, rfl⟩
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
  have written := wrote.written p (outIs ▸ List.mem_append_left _ inPs) _ (same ▸ got)
  have committed : d.committed.acctOrEmpty m.key =
      { d.c.acctOrEmpty m.key with data := afterWrites (d.c.acctOrEmpty m.key) p.2 } := by
    rw [← same]
    simp only [Chain.acctOrEmpty, written]
  have after : d.after.acctOrEmpty m.key = d.committed.acctOrEmpty m.key :=
    d.after_acct ok (.inl (by rw [committed]; exact lamports))
  refine ⟨v, ?_, lamports, size⟩
  change d.after.acctOrEmpty m.key = _
  rw [after, committed, fields]
  rfl

end PassedWalk.Walk
end LeanSVM.Verify
