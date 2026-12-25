import Fix
import Prog

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open LeanSVM LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.Meaning Spike

def T : Calls := fun n args mc =>
  if n = `Spike.bump then
    match args with
    | [.scalar p, .erased] => liftStep (fun _ => .erased) (bump p) mc
    | _ => none
  else if n = `Spike.sum then
    match args with
    | [.scalar p, .scalar k, .scalar a, .erased] => liftStep .scalar (Spike.sum p k a) mc
    | _ => none
  else if n = `Spike.entry then
    match args with
    | [.scalar p] => liftStep (fun _ => .erased) (entry p) mc
    | _ => none
  else none

/-! Per program, and generated: no primitive's name is a declaration, and each callee's arity. -/
theorem no_load : findDecl prog `LeanSVM.rawLoadU64 = none := rfl
theorem no_load8 : findDecl prog `LeanSVM.rawLoadU8 = none := rfl
theorem no_store : findDecl prog `LeanSVM.rawStoreU64 = none := rfl
theorem no_add : findDecl prog `UInt64.add = none := rfl
theorem no_sub : findDecl prog `UInt64.sub = none := rfl
theorem no_land : findDecl prog `UInt64.land = none := rfl
theorem no_eq : findDecl prog `UInt64.decEq = none := rfl
theorem no_lt : findDecl prog `UInt64.decLt = none := rfl
theorem call_bump (x y : MonoVal) : applyFn prog [] T `Spike.bump [x, y] = T `Spike.bump [x, y] :=
  apply_call prog [] T rfl rfl
theorem call_sum (x y z w : MonoVal) :
    applyFn prog [] T `Spike.sum [x, y, z, w] = T `Spike.sum [x, y, z, w] :=
  apply_call prog [] T rfl rfl
theorem T_bump (p : UInt64) :
    T `Spike.bump [.scalar p, .erased] = liftStep (fun _ => .erased) (bump p) := rfl
theorem T_sum (p k a : UInt64) :
    T `Spike.sum [.scalar p, .scalar k, .scalar a, .erased] = liftStep .scalar (Spike.sum p k a) := rfl

theorem sub_lt (k : UInt64) (h : ¬ k = 0) : (k - 1).toNat + 1 < k.toNat + 1 := by
  have : k.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  have : (k - 1).toNat = k.toNat - 1 := UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega)
  omega

/-- The loop never fails: the compiler knows it, and drops the error arm at its caller. -/
theorem sum_total (p k a : UInt64) (s : SvmState) : ∃ v s', Spike.sum p k a s = .ok v s' := by
  induction h : k.toNat using Nat.strongRecOn generalizing p k a s with
  | ind m ih =>
    rw [Spike.sum]
    split
    · exact ⟨_, _, rfl⟩
    · rename_i hk
      have := sub_lt k hk
      exact ih (k - 1).toNat (by omega) (p + 8) (k - 1) _ s rfl

def μ (n : Lean.Name) (args : List MonoVal) : Nat :=
  if n = `Spike.sum then
    match args with
    | [_, .scalar k, _, _] => k.toNat + 1
    | _ => 0
  else if n = `Spike.entry then 2 ^ 65 else 0

theorem b_bump (p : UInt64) (b : Nat) (h : 0 < b) :
    below T μ b `Spike.bump [.scalar p, .erased] = liftStep (fun _ => .erased) (bump p) := by
  funext mc
  have : μ `Spike.bump [.scalar p, .erased] = 0 := rfl
  simp only [below, this, h, ↓reduceIte, T_bump]
theorem b_sum (p k a : UInt64) (b : Nat) (h : k.toNat + 1 < b) :
    below T μ b `Spike.sum [.scalar p, .scalar k, .scalar a, .erased]
      = liftStep .scalar (Spike.sum p k a) := by
  funext mc
  have : μ `Spike.sum [.scalar p, .scalar k, .scalar a, .erased] = k.toNat + 1 := rfl
  simp only [below, this, h, ↓reduceIte, T_sum]
theorem cb_bump (c : Calls) (x y : MonoVal) : applyFn prog [] c `Spike.bump [x, y] = c `Spike.bump [x, y] :=
  apply_call prog [] c rfl rfl
theorem cb_sum (c : Calls) (x y z w : MonoVal) :
    applyFn prog [] c `Spike.sum [x, y, z, w] = c `Spike.sum [x, y, z, w] :=
  apply_call prog [] c rfl rfl


theorem p_load (c : Calls) (a : UInt64) : applyFn prog [] c `LeanSVM.rawLoadU64 [.scalar a, .erased] = liftStep .scalar (rawLoadU64 a) :=
  apply_loadU64 prog [] c no_load
theorem p_store (c : Calls) (a v : UInt64) : applyFn prog [] c `LeanSVM.rawStoreU64 [.scalar a, .scalar v, .erased]
      = liftStep (fun _ => .erased) (rawStoreU64 a v) :=
  apply_storeU64 prog [] c no_store
theorem p_add (c : Calls) (a b : UInt64) : applyFn prog [] c `UInt64.add [.scalar a, .scalar b] = fun mc => some (.scalar (a + b), mc) :=
  apply_add prog [] c no_add
theorem p_sub (c : Calls) (a b : UInt64) : applyFn prog [] c `UInt64.sub [.scalar a, .scalar b] = fun mc => some (.scalar (a - b), mc) :=
  apply_sub prog [] c no_sub
theorem p_land (c : Calls) (a b : UInt64) : applyFn prog [] c `UInt64.land [.scalar a, .scalar b] = fun mc => some (.scalar (a &&& b), mc) :=
  apply_land prog [] c no_land
theorem p_eq (c : Calls) (a b : UInt64) : applyFn prog [] c `UInt64.decEq [.scalar a, .scalar b]
      = fun mc => some (.scalar (boolW (decide (a = b))), mc) :=
  apply_decEq prog [] c no_eq
theorem p_lt (c : Calls) (a b : UInt64) : applyFn prog [] c `UInt64.decLt [.scalar a, .scalar b]
      = fun mc => some (.scalar (boolW (decide (a < b))), mc) :=
  apply_decLt prog [] c no_lt

theorem eq_bump (p : UInt64) (mc : MonoMach) :
    denote prog [] (below T μ 0) d1.body
      [(1, .erased), (0, .scalar p)] [] mc
      = liftStep (fun _ => .erased) (bump p) mc := by
  unfold bump
  dsimp only [d1]
  have := no_load
  have := no_store
  have := no_add
  repeat (any_goals (first
    | (with_reducible_and_instances refine bind_total ?total (fun _ _ => ?_)
       case total => first | exact fun _ => ⟨_, _, rfl⟩ | exact sum_total _ _ _)
    | with_reducible_and_instances refine bind_liftStep (fun _ _ => ?_) (fun _ _ => ?_)
    | simp (disch := first | assumption | exact sub_lt _ (by assumption) | omega) only [denote, denoteDflt, scrutinee, bindL, List.cons.injEq, lookupJ, rhs_app, rhs_lit, rhs_erased, atoms, atom, look,
        p_load, p_store, p_add, p_sub, p_land, p_eq, p_lt,
        cb_bump, cb_sum, b_bump, b_sum, litVal, ite_self, ↓reduceIte,
        Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, Option.bind_eq_bind, Option.bind_some, bind_ret,
        rhs_ctor, liftStep_pure,
        Option.pure_def, bind_some, decide_eq_true_eq, beq_iff_eq, dite_eq_left, dite_eq_right]
    | simp only [alts_bool]
    | simp only [denoteAlts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))

theorem eq_sum (p k a : UInt64) (mc : MonoMach) :
    denote prog [] (below T μ (k.toNat + 1)) d2.body
      [(3, .erased), (2, .scalar a), (1, .scalar k), (0, .scalar p)] [] mc
      = liftStep .scalar (Spike.sum p k a) mc := by
  rw [Spike.sum]
  dsimp only [d2]
  have := no_load
  have := no_add
  have := no_sub
  have := no_eq
  repeat (any_goals (first
    | (with_reducible_and_instances refine bind_total ?total (fun _ _ => ?_)
       case total => first | exact fun _ => ⟨_, _, rfl⟩ | exact sum_total _ _ _)
    | with_reducible_and_instances refine bind_liftStep (fun _ _ => ?_) (fun _ _ => ?_)
    | simp (disch := first | assumption | exact sub_lt _ (by assumption) | omega) only [denote, denoteDflt, scrutinee, bindL, List.cons.injEq, lookupJ, rhs_app, rhs_lit, rhs_erased, atoms, atom, look,
        p_load, p_store, p_add, p_sub, p_land, p_eq, p_lt,
        cb_bump, cb_sum, b_bump, b_sum, litVal, ite_self, ↓reduceIte,
        Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, Option.bind_eq_bind, Option.bind_some, bind_ret,
        rhs_ctor, liftStep_pure,
        Option.pure_def, bind_some, decide_eq_true_eq, beq_iff_eq, dite_eq_left, dite_eq_right]
    | simp only [alts_bool]
    | simp only [denoteAlts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))

/-! The continuations of the lowered code, typed. A generator writes these from the join points. -/
def K6 (p n a b c : UInt64) : SolanaM Unit := do
  rawStoreU64 (p + 80) c
  rawStoreU64 (p + 56) (a + b)
  bump (p + 24)
  bump (p + 32)
  let t ← Spike.sum (p + 64) (n &&& 7) 0
  rawStoreU64 (p + 40) t

def K12 (p n a b : UInt64) : SolanaM Unit := do
  if n == 9 then
    let c ← rawLoadU64 (p + 72)
    K6 p n a b c
  else K6 p n a b 3

def K17 (p n a : UInt64) : SolanaM Unit := do
  rawStoreU64 (p + 8) a
  if n == 5 then
    let b ← rawLoadU64 (p + 16)
    K12 p n a b
  else K12 p n a 7

def typed (p : UInt64) : SolanaM Unit := do
  let n ← rawLoadU64 p
  if 3 < n then
    rawStoreU64 (p + 48) n
    K17 p n (n + 1)
  else K17 p n 2

theorem entry_typed : entry = typed := by
  unfold entry typed K17 K12 K6
  rfl

theorem eq_entry (p : UInt64) (mc : MonoMach) :
    denote prog [] (below T μ (2 ^ 65)) d0.body [(0, .scalar p)] [] mc
      = liftStep (fun _ => .erased) (entry p) mc := by
  rw [entry_typed]
  unfold typed
  dsimp only [d0]
  have := no_load
  have := no_store
  have := no_add
  have := no_land
  have := no_eq
  have := no_lt
  have hk : ∀ k : UInt64, (k &&& 7).toNat + 1 < 2 ^ 65 := fun k => by
    have := (k &&& 7).toNat_lt
    omega
  simp (disch := assumption) only [denote.eq_1, rhs_app, rhs_lit, rhs_erased, atoms, atom, look,
    p_load, litVal, ↓reduceIte, Nat.reduceEqDiff, bind_some]
  refine bind_total (fun _ => ⟨_, _, rfl⟩) (fun n mc₁ => ?_)
  simp only [denote.eq_4, look, ↓reduceIte, Nat.reduceEqDiff, scrutinee]
  simp only [denoteAlts, bindL, ↓reduceIte, Nat.reduceBEq]
  simp only [denote.eq_1, rhs_lit, litVal, bind_some]
  rw [denote_jp]
  generalize h6 : joinFn prog [] (below T μ (2 ^ 65)) _ _ _ _ = f6
  have e6 : ∀ (a b c : UInt64) (mc : MonoMach),
      f6 [.scalar 7, .scalar a, .scalar b, .scalar c, .erased] mc
        = liftStep (fun _ => .erased) (K6 p n a b c) mc := by
    intro a b c mc
    subst h6
    unfold joinFn K6
    repeat (any_goals (first
    | (with_reducible_and_instances refine bind_total ?total (fun _ _ => ?_)
       case total => first | exact fun _ => ⟨_, _, rfl⟩ | exact sum_total _ _ _)
    | with_reducible_and_instances refine bind_liftStep (fun _ _ => ?_) (fun _ _ => ?_)
      | simp (disch := first | assumption | exact sub_lt _ (by assumption) | exact hk _ | omega) only [denote, denoteDflt, scrutinee, bindL, List.cons.injEq, lookupJ, rhs_app, rhs_lit, rhs_erased, atoms, atom, look,
          p_load, p_store, p_add, p_sub, p_land, p_eq, p_lt,
          cb_bump, cb_sum, b_bump, b_sum, litVal, ite_self, ↓reduceIte,
          Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, Option.bind_eq_bind, Option.bind_some, bind_ret,
          rhs_ctor, liftStep_pure,
          Option.pure_def, bind_some, decide_eq_true_eq, beq_iff_eq, dite_eq_left, dite_eq_right]
      | simp only [alts_bool]
      | simp only [denoteAlts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
          | rw [denote_jp]
      | split))
  clear h6
  rw [denote_jp]
  generalize h12 : joinFn prog [] (below T μ (2 ^ 65)) _ _ _ _ = f12
  have e12 : ∀ (a b : UInt64) (mc : MonoMach),
      f12 [.scalar a, .scalar 7, .scalar b, .erased] mc
        = liftStep (fun _ => .erased) (K12 p n a b) mc := by
    intro a b mc
    subst h12
    unfold joinFn K12
    repeat (any_goals (first
    | (with_reducible_and_instances refine bind_total ?total (fun _ _ => ?_)
       case total => first | exact fun _ => ⟨_, _, rfl⟩ | exact sum_total _ _ _)
    | with_reducible_and_instances refine bind_liftStep (fun _ _ => ?_) (fun _ _ => ?_)
      | simp (disch := first | assumption | exact sub_lt _ (by assumption) | exact hk _ | omega) only [denote, denoteDflt, scrutinee, bindL, List.cons.injEq, lookupJ, rhs_app, rhs_lit, rhs_erased, atoms, atom, look,
          p_load, p_store, p_add, p_sub, p_land, p_eq, p_lt,
          cb_bump, cb_sum, b_bump, b_sum, litVal, ite_self, ↓reduceIte,
          Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, Option.bind_eq_bind, Option.bind_some, bind_ret,
          rhs_ctor, liftStep_pure,
          Option.pure_def, bind_some, decide_eq_true_eq, beq_iff_eq, dite_eq_left, dite_eq_right, e6]
      | simp only [alts_bool]
      | simp only [denoteAlts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
          | rw [denote_jp]
      | split))
  clear h12
  rw [denote_jp]
  generalize h17 : joinFn prog [] (below T μ (2 ^ 65)) _ _ _ _ = f17
  have e17 : ∀ (a : UInt64) (mc : MonoMach),
      f17 [.scalar a, .erased] mc = liftStep (fun _ => .erased) (K17 p n a) mc := by
    intro a mc
    subst h17
    unfold joinFn K17
    repeat (any_goals (first
    | (with_reducible_and_instances refine bind_total ?total (fun _ _ => ?_)
       case total => first | exact fun _ => ⟨_, _, rfl⟩ | exact sum_total _ _ _)
    | with_reducible_and_instances refine bind_liftStep (fun _ _ => ?_) (fun _ _ => ?_)
      | simp (disch := first | assumption | exact sub_lt _ (by assumption) | exact hk _ | omega) only [denote, denoteDflt, scrutinee, bindL, List.cons.injEq, lookupJ, rhs_app, rhs_lit, rhs_erased, atoms, atom, look,
          p_load, p_store, p_add, p_sub, p_land, p_eq, p_lt,
          cb_bump, cb_sum, b_bump, b_sum, litVal, ite_self, ↓reduceIte,
          Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, Option.bind_eq_bind, Option.bind_some, bind_ret,
          rhs_ctor, liftStep_pure,
          Option.pure_def, bind_some, decide_eq_true_eq, beq_iff_eq, dite_eq_left, dite_eq_right, e12]
      | simp only [alts_bool]
      | simp only [denoteAlts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
          | rw [denote_jp]
      | split))
  clear h17
  repeat (any_goals (first
    | (with_reducible_and_instances refine bind_total ?total (fun _ _ => ?_)
       case total => first | exact fun _ => ⟨_, _, rfl⟩ | exact sum_total _ _ _)
    | with_reducible_and_instances refine bind_liftStep (fun _ _ => ?_) (fun _ _ => ?_)
    | simp (disch := first | assumption | exact sub_lt _ (by assumption) | exact hk _ | omega) only [denote, denoteDflt, scrutinee, bindL, List.cons.injEq, lookupJ, rhs_app, rhs_lit, rhs_erased, atoms, atom, look,
        p_load, p_store, p_add, p_sub, p_land, p_eq, p_lt,
        cb_bump, cb_sum, b_bump, b_sum, litVal, ite_self, ↓reduceIte,
        Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, Option.bind_eq_bind, Option.bind_some, bind_ret,
        rhs_ctor, liftStep_pure,
        Option.pure_def, bind_some, decide_eq_true_eq, beq_iff_eq, dite_eq_left, dite_eq_right, e17]
    | simp only [alts_bool]
    | simp only [denoteAlts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | rw [denote_jp]
    | split))

/-! ## Closing the loop: the table is what the source machine computes -/

theorem hT : ∀ n d args l mc r, findDecl prog n = some d → bindL [] d.params args = some l →
    T n args mc = some r → denote prog [] (below T μ (μ n args)) d.body l [] mc = some r := by
  intro n d args l mc r hd hl hr
  unfold T at hr
  split at hr
  · rename_i hn
    subst hn
    split at hr
    · rename_i p
      cases (show some d = some d1 from hd.symm.trans rfl)
      cases (show some l = some [(1, .erased), (0, .scalar p)] from hl.symm.trans rfl)
      rw [show μ `Spike.bump [.scalar p, .erased] = 0 from rfl, eq_bump]
      exact hr
    · cases hr
  · split at hr
    · rename_i hn
      subst hn
      split at hr
      · rename_i p k a
        cases (show some d = some d2 from hd.symm.trans rfl)
        cases (show some l = some [(3, .erased), (2, .scalar a), (1, .scalar k), (0, .scalar p)]
          from hl.symm.trans rfl)
        rw [show μ `Spike.sum [.scalar p, .scalar k, .scalar a, .erased] = k.toNat + 1 from rfl, eq_sum]
        exact hr
      · cases hr
    · split at hr
      · rename_i hn
        subst hn
        split at hr
        · rename_i p
          cases (show some d = some d0 from hd.symm.trans rfl)
          cases (show some l = some [(0, .scalar p)] from hl.symm.trans rfl)
          rw [show μ `Spike.entry [.scalar p] = 2 ^ 65 from rfl, eq_entry]
          exact hr
        · cases hr
      · cases hr

theorem table_ok : CallsOk prog [] T := sound prog [] T μ hT
theorem source_ok : LeanSVM.Compiler.EntrypointSemantics.SourceCorrespondence entry prog [] :=
  sourceCorrespondence prog [] T table_ok entry d0 0 rfl rfl (fun _ => rfl)
#print axioms source_ok
