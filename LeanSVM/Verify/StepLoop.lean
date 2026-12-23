import LeanSVM.Verify.TxUnpack

/-!
# A loop of `k` steps, each over a table of records (lean-svm#188)

`steps body 0 k` runs `body j` for every `j` below `k`, one after the other. `scan one count 0 err` tries `one i` for
every record `i` below `count` and stops at the first that says it took the step. State lives in memory, so each step
and each record see what the earlier ones stored.

Each loop is proved against a pure function on a model `σ` of the memory it uses, chosen by the program through a
relation `R`. `Runs` says exactly what a computation does: it succeeds with the model's answer, or fails with the
model's error. So one theorem gives both directions, "success gives the fold" and "the fold succeeds, so the call
does".
-/
set_option autoImplicit false

namespace LeanSVM.Verify.StepLoop
open LeanSVM

variable {σ α : Type}

/-- The first of `count` records, from `i` on, that `one` accepts. Fails with `err` if none does. -/
@[specialize] def scan (one : UInt64 → SolanaM Bool) (count i : UInt64) (err : UInt64) : SolanaM Unit := do
  if h : i < count then
    if ← one i then return ()
    else scan one count (i + 1) err
  else
    SolanaM.fail err
termination_by (count.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
  have hk := count.toNat_lt
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)
  omega

/-- `body j` for every `j` from `j` below `k`. -/
@[specialize] def steps (body : UInt64 → SolanaM Unit) (j k : UInt64) : SolanaM Unit := do
  if h : j < k then
    body j
    steps body (j + 1) k
  else
    return ()
termination_by (k.toNat - j.toNat)
decreasing_by
  have hlt : j.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp h
  have hk := k.toNat_lt
  have hadd : (j + 1).toNat = j.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)
  omega

/-! ## The model -/

/-- The model of `scan`: the first record whose step succeeds. `f i` is `none` if record `i` does not answer. -/
def find (f : Nat → Except UInt64 (Option σ)) (err : UInt64) : List Nat → Except UInt64 σ
  | [] => .error err
  | i :: rest =>
    match f i with
    | .error e => .error e
    | .ok (some next) => .ok next
    | .ok none => find f err rest

/-- `m` from `s` does what the model says: it returns `a` and leaves memory that holds `next`, or fails with `e`. -/
def Runs (R : σ → SvmState → Prop) (m : SolanaM α) (s : SvmState) : Except UInt64 (α × σ) → Prop
  | .ok (a, next) => ∃ post, m s = .ok a post ∧ R next post
  | .error e => ∃ post, m s = .err e post

/-- One record. An answer of `false` leaves the model as it was. -/
def Tries (R : σ → SvmState → Prop) (one : SolanaM Bool) (model : σ) (s : SvmState) :
    Except UInt64 (Option σ) → Prop
  | .ok (some next) => Runs R one s (.ok (true, next))
  | .ok none => Runs R one s (.ok (false, model))
  | .error e => Runs R one s (.error e)

/-! ## The two loops do what the model says -/

theorem list_from (n i : Nat) (h : i < n) : List.range' i (n - i) = i :: List.range' (i + 1) (n - (i + 1)) := by
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ]

theorem next_toNat {i k : UInt64} (h : i < k) : (i + 1).toNat = i.toNat + 1 := by
  have := UInt64.lt_iff_toNat_lt.mp h
  have := k.toNat_lt
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)

theorem scan_runs (R : σ → SvmState → Prop) (one : UInt64 → SolanaM Bool) (count err : UInt64)
    (f : σ → Nat → Except UInt64 (Option σ))
    (each : ∀ i, i < count → ∀ model s, R model s → Tries R (one i) model s (f model i.toNat))
    (model : σ) (s : SvmState) (holds : R model s) :
    Runs R (scan one count 0 err) s ((find (f model) err (List.range count.toNat)).map (((), ·))) := by
  have all : ∀ (n : Nat) (i : UInt64), count.toNat - i.toNat = n → ∀ s, R model s →
      Runs R (scan one count i err) s
        ((find (f model) err (List.range' i.toNat (count.toNat - i.toNat))).map (((), ·))) := by
    intro n
    induction n with
    | zero =>
      intro i left s _
      have done : ¬ i < count := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
      rw [left]
      exact ⟨s, by rw [scan, dite_eq_right done]; rfl⟩
    | succ n ih =>
      intro i left s holds
      have more : i < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
      have step := next_toNat more
      have tried := each i more model s holds
      rw [list_from _ _ (by omega)]
      unfold find
      have run : scan one count i err s =
          (match one i s with
           | .ok hit post => (if hit then Pure.pure () else scan one count (i + 1) err) post
           | .err e post => .err e post) := by
        conv => lhs; rw [scan, dite_eq_left more]
        simp only [Bind.bind, SolanaM.bind]
        cases one i s <;> rfl
      cases answer : f model i.toNat with
      | error e =>
        rw [answer] at tried
        obtain ⟨post, failed⟩ := tried
        exact ⟨post, by rw [run, failed]⟩
      | ok hit =>
        rw [answer] at tried
        cases hit with
        | some next =>
          obtain ⟨post, took, held⟩ := tried
          exact ⟨post, by rw [run, took]; rfl, held⟩
        | none =>
          obtain ⟨post, passed, held⟩ := tried
          have rest := ih (i + 1) (by omega) post held
          rw [step] at rest
          have same : scan one count i err s = scan one count (i + 1) err post := by rw [run, passed]; rfl
          dsimp only
          revert rest
          unfold Runs
          rw [same]
          exact id
  have := all _ 0 rfl s holds
  simpa [List.range_eq_range'] using this

theorem steps_runs (R : σ → SvmState → Prop) (body : UInt64 → SolanaM Unit) (k : UInt64)
    (g : σ → Nat → Except UInt64 σ)
    (each : ∀ j, j < k → ∀ model s, R model s → Runs R (body j) s ((g model j.toNat).map (((), ·))))
    (model : σ) (s : SvmState) (holds : R model s) :
    Runs R (steps body 0 k) s (((List.range k.toNat).foldlM g model).map (((), ·))) := by
  have all : ∀ (n : Nat) (j : UInt64), k.toNat - j.toNat = n → ∀ model s, R model s →
      Runs R (steps body j k) s (((List.range' j.toNat (k.toNat - j.toNat)).foldlM g model).map (((), ·))) := by
    intro n
    induction n with
    | zero =>
      intro j left model s holds
      have done : ¬ j < k := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
      rw [left]
      exact ⟨s, by rw [steps, dite_eq_right done]; rfl, holds⟩
    | succ n ih =>
      intro j left model s holds
      have more : j < k := UInt64.lt_iff_toNat_lt.mpr (by omega)
      have step := next_toNat more
      have one := each j more model s holds
      rw [list_from _ _ (by omega), List.foldlM_cons]
      have run : steps body j k s =
          (match body j s with
           | .ok () post => steps body (j + 1) k post
           | .err e post => .err e post) := by
        conv => lhs; rw [steps, dite_eq_left more]
        simp only [Bind.bind, SolanaM.bind]
        cases body j s <;> rfl
      cases answer : g model j.toNat with
      | error e =>
        rw [answer] at one
        obtain ⟨post, failed⟩ := one
        exact ⟨post, by rw [run, failed]⟩
      | ok next =>
        rw [answer] at one
        obtain ⟨post, done, held⟩ := one
        have rest := ih (j + 1) (by omega) next post held
        rw [step] at rest
        have same : steps body j k s = steps body (j + 1) k post := by rw [run, done]
        change Runs R (steps body j k) s (((List.range' (j.toNat + 1) (k.toNat - (j.toNat + 1))).foldlM g next).map _)
        revert rest
        unfold Runs
        rw [same]
        exact id
  have := all _ 0 rfl model s holds
  simpa [List.range_eq_range'] using this

end LeanSVM.Verify.StepLoop
