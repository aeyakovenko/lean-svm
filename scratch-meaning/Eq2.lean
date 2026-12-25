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

theorem sub_lt (k : UInt64) (h : ¬ k = 0) : (k - 1).toNat + 1 < k.toNat + 1 := by
  have : k.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  have : (k - 1).toNat = k.toNat - 1 := UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega)
  omega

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
    | simp (disch := first | assumption | exact sub_lt _ (by assumption) | omega) only [denote, denoteDflt, scrutinee, bindL, List.cons.injEq, lookupJ, rhs_app, rhs_lit, rhs_erased, atoms, atom, look,
        apply_loadU64, apply_storeU64, apply_add, apply_sub, apply_land, apply_decEq, apply_decLt,
        cb_bump, cb_sum, b_bump, b_sum, litVal, ite_self, ↓reduceIte,
        Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, Option.bind_eq_bind, Option.bind_some, bind_ret,
        rhs_ctor, liftStep_pure,
        Option.pure_def, bind_some, decide_eq_true_eq, dite_eq_left, dite_eq_right]
    | simp only [alts_bool]
    | simp only [denoteAlts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | with_reducible exact rfl
    | refine bind_loadU64 (fun _ => ?_)
    | refine bind_liftStep (fun _ _ => ?_) (fun _ _ => ?_)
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
    | simp (disch := first | assumption | exact sub_lt _ (by assumption) | omega) only [denote, denoteDflt, scrutinee, bindL, List.cons.injEq, lookupJ, rhs_app, rhs_lit, rhs_erased, atoms, atom, look,
        apply_loadU64, apply_storeU64, apply_add, apply_sub, apply_land, apply_decEq, apply_decLt,
        cb_bump, cb_sum, b_bump, b_sum, litVal, ite_self, ↓reduceIte,
        Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, Option.bind_eq_bind, Option.bind_some, bind_ret,
        rhs_ctor, liftStep_pure,
        Option.pure_def, bind_some, decide_eq_true_eq, dite_eq_left, dite_eq_right]
    | simp only [alts_bool]
    | simp only [denoteAlts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | with_reducible exact rfl
    | refine bind_loadU64 (fun _ => ?_)
    | refine bind_liftStep (fun _ _ => ?_) (fun _ _ => ?_)
    | split))

set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
theorem eq_entry (p : UInt64) (mc : MonoMach) :
    denote prog [] (below T μ (2 ^ 65)) d0.body
      [(0, .scalar p)] [] mc
      = liftStep (fun _ => .erased) (entry p) mc := by
  unfold entry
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
  repeat (any_goals (first
    | simp (disch := first | assumption | exact sub_lt _ (by assumption) | exact hk _ | omega) only [denote, denoteDflt, scrutinee, bindL, List.cons.injEq, lookupJ, rhs_app, rhs_lit, rhs_erased, atoms, atom, look,
        apply_loadU64, apply_storeU64, apply_add, apply_sub, apply_land, apply_decEq, apply_decLt,
        cb_bump, cb_sum, b_bump, b_sum, litVal, ite_self, ↓reduceIte,
        Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, Option.bind_eq_bind, Option.bind_some, bind_ret,
        rhs_ctor, liftStep_pure,
        Option.pure_def, bind_some, decide_eq_true_eq, dite_eq_left, dite_eq_right]
    | simp only [alts_bool]
    | simp only [denoteAlts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | with_reducible exact rfl
    | refine bind_loadU64 (fun _ => ?_)
    | refine bind_liftStep (fun _ _ => ?_) (fun _ _ => ?_)
    | split))
