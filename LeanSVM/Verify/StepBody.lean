import LeanSVM.Verify.StepEntry

/-!
# Handlers that declare their accounts (lean-svm#191)

`Body S` is a handler body over the accounts `S`, the same `AccountSpec` list that `Query` handlers
use. The list is checked once, before the body. `word` and `write` ask for the fact that the offset
lies inside the declared `minSize` (and `write` that the account is a writable account of this
program). It is an automatic argument, so a missing or too small declaration does not type-check, and a
proof gets the lengths from the run, not from a hypothesis.

`step name` takes a successful run apart, one operation at a time.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.StepSpike

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

variable {ι : Type} [DecidableEq ι] {α β : Type}

/-- The declared least length of account `i`, `0` if it is not declared. -/
@[reducible] def minOf (S : List (ι × AccountSpec ι)) (i : ι) : UInt64 :=
  match S.lookup i with
  | some s => s.minSize
  | none => 0

/-- Account `i` is declared writable and owned by this program. -/
@[reducible] def ours (S : List (ι × AccountSpec ι)) (i : ι) : Bool :=
  match S.lookup i with
  | some s => s.writable && (match s.owner with | .program => true | _ => false)
  | none => false

structure Body (S : List (ι × AccountSpec ι)) (α : Type) where
  step : Step ι α

namespace Body

variable {S : List (ι × AccountSpec ι)}

@[inline] instance monad : Monad (Body S) where
  pure a := ⟨Pure.pure a⟩
  bind m k := ⟨m.step >>= fun a => (k a).step⟩

omit [DecidableEq ι] in
theorem step_bind (m : Body S α) (k : α → Body S β) : (m >>= k).step = m.step >>= fun a => (k a).step := rfl
omit [DecidableEq ι] in
theorem step_pure (a : α) : (Pure.pure a : Body S α).step = Pure.pure a := rfl

/-- Check the declarations, then run the body. -/
@[inline] def run (b : Body S α) : Step ι α :=
  Step.look (checkSpecs S) >>= fun _ => b.step

@[inline] def arg0 : Body S UInt64 := ⟨Step.arg0⟩

/-- A word of account `i`. A called program can shrink an account it owns, so for an account that is not
this program's the length is checked again here, every time. -/
@[inline] def word (i : ι) (o : UInt64) (_inside : o.toNat + 8 ≤ (minOf S i).toNat := by decide) :
    Body S UInt64 :=
  if ours S i then ⟨Step.word i o⟩
  else ⟨Step.look (Query.size i) >>= fun n =>
    Step.guard (decide (o + 8 ≤ n)) Err.invalidAccountData >>= fun _ => Step.word i o⟩

@[inline] def write (i : ι) (o v : UInt64) (_mine : ours S i = true := by decide)
    (_inside : o.toNat + 8 ≤ (minOf S i).toNat := by decide) : Body S Unit :=
  ⟨Step.write i (LeanSVM.Writes.put o v .nil)⟩

@[inline] def guard (b : Bool) (err : UInt64) : Body S Unit := ⟨Step.guard b err⟩

@[inline] def onlyIf (b : Bool) (m : Body S α) (otherwise : α) : Body S α :=
  ⟨Step.onlyIf b m.step otherwise⟩

/-! ### What the declarations give -/

/-- What stays true while the body runs: lengths, rights and owners of the declared accounts. -/
structure Kept (S : List (ι × AccountSpec ι)) (x : Inputs ι) : Prop where
  long : ∀ i, (minOf S i).toNat ≤ (x.acct i).data.size
  own : ∀ i, ours S i = true → x.writable i = true ∧ (x.acct i).owner = x.pid

theorem lookup_mem {S : List (ι × AccountSpec ι)} {i : ι} {s : AccountSpec ι} (h : S.lookup i = some s) :
    (i, s) ∈ S := by
  induction S with
  | nil => cases h
  | cons head rest ih =>
    obtain ⟨j, t⟩ := head
    rw [List.lookup_cons] at h
    split at h
    next same =>
      cases h
      rw [beq_iff_eq.mp same]
      exact List.mem_cons_self
    next => exact List.mem_cons_of_mem _ (ih h)

theorem kept_of_sat {x : Inputs ι} (sat : ∀ e ∈ S, e.2.Sat x e.1) : Kept S x := by
  constructor
  · intro i
    unfold minOf
    split
    next s found => exact (sat _ (lookup_mem found)).minSize_le
    next => exact Nat.zero_le _
  · intro i mine
    unfold ours at mine
    split at mine
    next s found =>
      have facts := sat _ (lookup_mem found)
      rw [Bool.and_eq_true] at mine
      refine ⟨facts.writable mine.1, ?_⟩
      have owner := facts.owner
      cases req : s.owner <;> simp only [req] at mine owner
      case program => exact owner
      all_goals exact absurd mine.2 Bool.false_ne_true
    next => cases mine

theorem Kept.setWord {x : Inputs ι} (k : Kept S x) (i : ι) (o : Nat) (v : UInt64) :
    Kept S (setWord x i o v) :=
  ⟨fun j => by rw [setWord_size]; exact k.long j,
   fun j mine => by
    rw [setWord_writable, setWord_owner, setWord_pid]
    exact k.own j mine⟩

/-! ### Reading what was written -/

theorem read_setWord_same (x : Inputs ι) (i : ι) (o : Nat) (v : UInt64) (fit : o + 8 ≤ (x.acct i).data.size) :
    byteArrayReadU64 ((setWord x i o v).acct i).data o = v := by
  rw [setWord_acct_same]; exact readU64_patch_self _ _ _ fit

theorem read_setWord_apart (x : Inputs ι) (i : ι) (o o' : Nat) (v : UInt64) (sep : o + 8 ≤ o' ∨ o' + 8 ≤ o)
    (fit : o' + 8 ≤ (x.acct i).data.size) :
    byteArrayReadU64 ((setWord x i o v).acct i).data o' = byteArrayReadU64 (x.acct i).data o' := by
  rw [setWord_acct_same]; exact readU64_patch_ne _ _ _ _ sep fit

/-! ### One step -/

variable {p : Cursor ι} {sc : Ptr} {x : Inputs ι} {s s' : SvmState} {b : β}

/-- The checks of the declarations hold, and the body ran. -/
theorem start {m : Body S β} (r : Rel 16 p x s) (ok : m.run.run p sc s = .ok b s')
    (formed : ∀ e ∈ S, e.2.WellFormed) :
    ∃ t, (∀ e ∈ S, e.2.Sat x e.1) ∧ Kept S x ∧ Rel 16 p x t ∧ m.step.run p sc t = .ok b s' := by
  obtain ⟨_, t, first, rest⟩ := run_bind_ok ok
  obtain ⟨_, ⟨checked, same⟩, r'⟩ :=
    Sound.use (Sound.look (checkSpecs (l := 16) S)) r (checkSpecs_bounded S formed x) first
  rw [same] at r'
  have sat := (checkSpecs_eval_ok_iff S x).mp checked
  exact ⟨t, sat, kept_of_sat sat, r', rest⟩

private theorem look_next {γ : Type} {q : Query ι 16 γ} {k : γ → Step ι β} (r : Rel 16 p x s)
    (ok : (Step.look q >>= k).run p sc s = .ok b s') (bounded : q.bounded x) :
    ∃ v t, q.eval x = .ok v ∧ Rel 16 p x t ∧ (k v).run p sc t = .ok b s' := by
  obtain ⟨v, t, first, rest⟩ := run_bind_ok ok
  obtain ⟨_, ⟨value, same⟩, r'⟩ := Sound.use (Sound.look q) r bounded first
  rw [same] at r'
  exact ⟨v, t, value, r', rest⟩

theorem arg0_next {k : UInt64 → Body S β} (r : Rel 16 p x s)
    (ok : (arg0 >>= k).step.run p sc s = .ok b s') :
    ∃ v t, v = byteArrayReadU64 x.ix 0 ∧ Rel 16 p x t ∧ (k v).step.run p sc t = .ok b s' := by
  obtain ⟨v, t, value, r', rest⟩ := look_next r ok trivial
  exact ⟨v, t, (Except.ok.inj value).symm, r', rest⟩

theorem word_next {i : ι} {o : UInt64} {inside} {k : UInt64 → Body S β} (r : Rel 16 p x s) (kept : Kept S x)
    (ok : (word i o inside >>= k).step.run p sc s = .ok b s') :
    ∃ v t, v = byteArrayReadU64 (x.acct i).data o.toNat ∧ Rel 16 p x t ∧ (k v).step.run p sc t = .ok b s' := by
  unfold word at ok
  split at ok
  · obtain ⟨v, t, value, r', rest⟩ :=
      look_next r ok ((Fits.iff_le_size (r.apart.size i)).mpr (Nat.le_trans inside (kept.long i)))
    exact ⟨v, t, (Except.ok.inj value).symm, r', rest⟩
  · obtain ⟨v, w, first, rest⟩ := run_bind_ok ok
    obtain ⟨n, t, size, first⟩ := run_bind_ok first
    obtain ⟨_, u, long, first⟩ := run_bind_ok first
    obtain ⟨_, ⟨_, same1⟩, r'⟩ := Sound.use (Sound.look (Query.size i)) r trivial size
    rw [same1] at r'
    obtain ⟨_, ⟨_, same2⟩, r''⟩ := Sound.use (Sound.look (Query.check (l := 16) _ _)) r' trivial long
    rw [same2] at r''
    have inBounds := (Fits.iff_le_size (r.apart.size i)).mpr (Nat.le_trans inside (kept.long i))
    obtain ⟨_, ⟨value, same⟩, r3⟩ := Sound.use (Sound.look (Query.word (l := 16) i o)) r'' inBounds first
    rw [same] at r3
    exact ⟨v, w, (Except.ok.inj value).symm, r3, rest⟩

theorem write_next {i : ι} {o v : UInt64} {mine inside} {k : Unit → Body S β} (r : Rel 16 p x s)
    (kept : Kept S x) (ok : (write i o v mine inside >>= k).step.run p sc s = .ok b s') :
    ∃ x' t, x' = setWord x i o.toNat v ∧ Rel 16 p x' t ∧ Kept S x' ∧ (k ()).step.run p sc t = .ok b s' := by
  obtain ⟨_, t, first, rest⟩ := run_bind_ok ok
  obtain ⟨can, owner⟩ := kept.own i mine
  have safe : x.writable i = true ∧ (x.acct i).owner = x.pid ∧
      ∀ w ∈ (LeanSVM.Writes.put o v .nil).words, w.1.toNat + 8 ≤ (x.acct i).data.size :=
    ⟨can, owner, fun w h => by
      rw [words_put, List.mem_singleton] at h
      subst h
      exact Nat.le_trans inside (kept.long i)⟩
  obtain ⟨x', done, r'⟩ := Sound.use (Sound.write i _) r safe first
  rw [done, setWords_one] at r'
  exact ⟨_, t, rfl, r', kept.setWord i _ v, rest⟩

theorem guard_next {c : Bool} {err : UInt64} {k : Unit → Body S β} (r : Rel 16 p x s)
    (ok : (guard c err >>= k).step.run p sc s = .ok b s') :
    ∃ t, c = true ∧ Rel 16 p x t ∧ (k ()).step.run p sc t = .ok b s' := by
  obtain ⟨_, t, value, r', rest⟩ := look_next r ok trivial
  exact ⟨t, (eval_check c err _ x).mp value, r', rest⟩

theorem onlyIf_word_next {c : Bool} {i : ι} {o d : UInt64} {inside} {k : UInt64 → Body S β}
    (r : Rel 16 p x s) (kept : Kept S x) (ok : (onlyIf c (word i o inside) d >>= k).step.run p sc s = .ok b s') :
    ∃ v t, v = (if c then byteArrayReadU64 (x.acct i).data o.toNat else d) ∧ Rel 16 p x t ∧
      (k v).step.run p sc t = .ok b s' := by
  cases c with
  | true => exact word_next (i := i) (o := o) (inside := inside) (k := k) r kept ok
  | false =>
    obtain ⟨v, t, first, rest⟩ := run_bind_ok ok
    cases first
    exact ⟨_, _, rfl, r, rest⟩

/-- A last operation is a step followed by nothing. -/
theorem then_pure (m : Body S Unit) : m.step.run p sc = (m >>= fun _ => Pure.pure ()).step.run p sc := by
  change m.step.run p sc = m.step.run p sc >>= fun _ => Pure.pure ()
  funext t
  show _ = SolanaM.bind (m.step.run p sc) (fun _ => SolanaM.pure ()) t
  unfold SolanaM.bind
  cases m.step.run p sc t <;> rfl

/-- After the last operation the state is the final one. -/
theorem done {a b : α} {t : SvmState} {p : Cursor ι} {sc : Ptr} {s' : SvmState}
    (ok : (Pure.pure a : Body S α).step.run p sc t = .ok b s') : s' = t := by
  cases ok
  rfl

end Body

/-- Simplify reads of what `write` wrote. Side conditions: another account, another offset, or
within the declared length (`kept`). -/
syntax "reads" (Lean.Parser.Tactic.location)? : tactic

open Lean in
macro_rules
  | `(tactic| reads $[$loc]?) => do
    let kept := mkIdent `kept
    `(tactic| simp (disch := first
          | decide
          | (have inside := fun i => Body.Kept.long $kept i
             simp only [setWord_size] at inside ⊢
             refine Nat.le_trans ?_ (inside _)
             decide))
        only [Body.read_setWord_same, Body.read_setWord_apart, setWord_acct_ne, UInt64.reduceToNat] $[$loc]?)

open Lean Elab Tactic Meta in
/-- `step name` takes the next operation off the run `ok`: the value it gives is called `name`, the
fact about it `name_eq`; a `write` needs no name. Uses the hypotheses `r`, `kept` and `ok`. The
operation is told by its name in `ok`; comparing by unfolding would be very slow. -/
elab "step" name:(ppSpace colGt ident)? : tactic => do
  let r := mkIdent `r
  let kept := mkIdent `kept
  let ok := mkIdent `ok
  let t := mkIdent `t
  evalTactic (← `(tactic| try dsimp only at $ok:ident))
  let chain ← withMainContext do
    let some hyp := (← getLCtx).findFromUserName? `ok | throwError "step: there is no hypothesis `ok`"
    pure ((← instantiateMVars hyp.type).find? fun e => e.isAppOfArity `Bind.bind 6)
  -- the last operation of the body is followed by nothing
  if chain.isNone then
    evalTactic (← `(tactic| rw [Body.then_pure] at $ok:ident))
  withMainContext do
    let some hyp := (← getLCtx).findFromUserName? `ok | throwError "step: there is no hypothesis `ok`"
    let type ← instantiateMVars hyp.type
    let some chain := type.find? fun e => e.isAppOfArity `Bind.bind 6
      | throwError "step: `ok` is not the run of an operation:{indentExpr type}"
    let op := chain.getArg! 4
    let is (n : Name) := op.getAppFn.isConstOf n
    let value : Ident := match name with
      | some n => n
      | none => mkIdent `written
    let fact := mkIdent (value.getId.appendAfter "_eq")
    if is ``Body.arg0 then
      evalTactic (← `(tactic| obtain ⟨$value, $t, $fact, $r, $ok⟩ := Body.arg0_next $r $ok))
    else if is ``Body.word then
      evalTactic (← `(tactic| obtain ⟨$value, $t, $fact, $r, $ok⟩ := Body.word_next $r $kept $ok))
    else if is ``Body.onlyIf then
      evalTactic (← `(tactic| obtain ⟨$value, $t, $fact, $r, $ok⟩ := Body.onlyIf_word_next $r $kept $ok))
    else if is ``Body.write then
      -- what was written is put back into the state
      let next := mkIdent `written
      let same := mkIdent `written_eq
      evalTactic (← `(tactic| obtain ⟨$next, $t, $same, $r, $kept, $ok⟩ := Body.write_next $r $kept $ok))
      evalTactic (← `(tactic| (try simp only [UInt64.reduceToNat] at $same:ident); subst $same:ident))
    else if is ``Body.guard then
      evalTactic (← `(tactic| obtain ⟨$t, $value, $r, $ok⟩ := Body.guard_next $r $ok))
    else throwError "step: no rule for the operation{indentExpr op}"
    if is ``Body.arg0 || is ``Body.word || is ``Body.onlyIf then
      evalTactic (← `(tactic| try reads at $fact:ident))
  -- after the last operation `ok` says what the final state is
  let same := mkIdent `final
  evalTactic (← `(tactic| try (with_reducible have $same:ident := Body.done $ok; subst $same:ident)))

end LeanSVM.Verify.StepSpike
