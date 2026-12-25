import Fix
import Prog
import Abs

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open LeanSVM LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.Meaning Spike
open LeanSVM.Compiler.LowerReachEndToEnd LeanSVM.Compiler.SourceSimExec

/-! ## The source side with loads that may have no meaning

Generated with the typed continuations: the same code over these. -/

def gstore (a v : UInt64) : Guarded Unit := fun s => some (rawStoreU64 a v s)

def gbump (p : Ptr) : Guarded Unit := Guarded.bind (gload p) fun x => gstore p (x + 1)

def gsum (p : Ptr) (n acc : UInt64) : Guarded UInt64 :=
  if h : n = 0 then fun s => some (.ok acc s)
  else Guarded.bind (gload p) fun x => gsum (p + 8) (n - 1) (acc + x)
termination_by n.toNat
decreasing_by
  have : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  have : (n - 1).toNat = n.toNat - 1 := UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega)
  omega

def gops : Ops :=
  { S := Guarded, sbind := Guarded.bind, load := gload, store := gstore, bump := gbump,
    sum := gsum, add := fun a b => a + b, land := fun a b => a &&& b,
    eq := fun a b => decide (a = b), lt := fun a b => a < b, decLt := fun a b => inferInstance }

def T : Calls := fun n args mc =>
  if n = `Spike.bump then
    match args with
    | [.scalar p, .erased] => liftG (fun _ => .erased) (gbump p) mc
    | _ => none
  else if n = `Spike.sum then
    match args with
    | [.scalar p, .scalar k, .scalar a, .erased] => liftG .scalar (gsum p k a) mc
    | _ => none
  else if n = `Spike.entry then
    match args with
    | [.scalar p] => liftG (fun _ => .erased) (KEntry gops p) mc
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
  apply_call prog [] T rfl rfl rfl
theorem call_sum (x y z w : MonoVal) :
    applyFn prog [] T `Spike.sum [x, y, z, w] = T `Spike.sum [x, y, z, w] :=
  apply_call prog [] T rfl rfl rfl
theorem T_bump (p : UInt64) :
    T `Spike.bump [.scalar p, .erased] = liftG (fun _ => .erased) (gbump p) := rfl
theorem T_sum (p k a : UInt64) :
    T `Spike.sum [.scalar p, .scalar k, .scalar a, .erased] = liftG .scalar (gsum p k a) := rfl

theorem sub_lt (k : UInt64) (h : ¬ k = 0) : (k - 1).toNat + 1 < k.toNat + 1 := by
  have : k.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  have : (k - 1).toNat = k.toNat - 1 := UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega)
  omega

def NoErr {α : Type} (g : Guarded α) : Prop := ∀ s c s', g s ≠ some (.err c s')

theorem noErr_load (a : UInt64) : NoErr (gload a) := by
  intro s c s' h
  unfold gload at h
  split at h <;> cases h

theorem noErr_store (a v : UInt64) : NoErr (gstore a v) := fun _ _ _ h => by cases h

/-- The loop never fails: the compiler knows it, and drops the error arm at its caller. -/
theorem sum_total (p k a : UInt64) : NoErr (gsum p k a) := by
  induction h : k.toNat using Nat.strongRecOn generalizing p k a with
  | ind m ih =>
    intro s c s'
    rw [gsum]
    split
    · intro h; cases h
    · rename_i hk
      have := sub_lt k hk
      unfold Guarded.bind gload
      split
      · rename_i heq
        split at heq
        · exact ih (k - 1).toNat (by omega) _ (k - 1) _ rfl _ _ _
        · cases heq
      · rename_i heq
        split at heq <;> cases heq
      · intro h; cases h

theorem bind_liftG {α β : Type} {enc : α → MonoVal} {enc' : β → MonoVal} {g : Guarded α}
    {f : α → Guarded β} {K : MonoVal → M} {mc : MonoMach}
    (hok : ∀ a mc', K (.ctor 0 [enc a, .erased]) mc' = liftG enc' (f a) mc')
    (herr : ∀ c mc', K (.ctor 1 [.scalar c, .erased]) mc'
      = some (.ctor 1 [.scalar c, .erased], mc')) :
    M.bind (liftG enc g) K mc = liftG enc' (Guarded.bind g f) mc := by
  unfold M.bind liftG Guarded.bind
  cases h : g (SvmState.ofMemMeta mc.mem mc.host) with
  | none => rfl
  | some r =>
    cases r with
    | ok a s =>
      simp only [hok, liftG]
      rw [SvmState.ofMemMeta_toMeta]
    | err c s => simp only [herr]

theorem bind_liftG_total {α β : Type} {enc : α → MonoVal} {enc' : β → MonoVal} {g : Guarded α}
    {f : α → Guarded β} {K : MonoVal → M} {mc : MonoMach} (h : NoErr g)
    (hok : ∀ a mc', K (.ctor 0 [enc a, .erased]) mc' = liftG enc' (f a) mc') :
    M.bind (liftG enc g) K mc = liftG enc' (Guarded.bind g f) mc := by
  unfold M.bind liftG Guarded.bind
  cases e : g (SvmState.ofMemMeta mc.mem mc.host) with
  | none => rfl
  | some r =>
    cases r with
    | ok a s =>
      simp only [hok, liftG]
      rw [SvmState.ofMemMeta_toMeta]
    | err c s => exact absurd e (h _ _ _)

theorem liftG_pure {α : Type} (enc : α → MonoVal) (a : α) (mc : MonoMach) :
    liftG enc (fun s => some (.ok a s)) mc = some (.ctor 0 [enc a, .erased], mc) :=
  (congrFun (liftG_some enc (pure a)) mc).trans (liftStep_pure enc a mc)

def μ (n : Lean.Name) (args : List MonoVal) : Nat :=
  if n = `Spike.sum then
    match args with
    | [_, .scalar k, _, _] => k.toNat + 1
    | _ => 0
  else if n = `Spike.entry then 2 ^ 65 else 0

theorem b_bump (p : UInt64) (b : Nat) (h : 0 < b) :
    below T μ b `Spike.bump [.scalar p, .erased] = liftG (fun _ => .erased) (gbump p) := by
  funext mc
  have : μ `Spike.bump [.scalar p, .erased] = 0 := rfl
  simp only [below, this, h, ↓reduceIte, T_bump]
theorem b_sum (p k a : UInt64) (b : Nat) (h : k.toNat + 1 < b) :
    below T μ b `Spike.sum [.scalar p, .scalar k, .scalar a, .erased]
      = liftG .scalar (gsum p k a) := by
  funext mc
  have : μ `Spike.sum [.scalar p, .scalar k, .scalar a, .erased] = k.toNat + 1 := rfl
  simp only [below, this, h, ↓reduceIte, T_sum]
theorem cb_bump (c : Calls) (x y : MonoVal) : applyFn prog [] c `Spike.bump [x, y] = c `Spike.bump [x, y] :=
  apply_call prog [] c rfl rfl rfl
theorem cb_sum (c : Calls) (x y z w : MonoVal) :
    applyFn prog [] c `Spike.sum [x, y, z, w] = c `Spike.sum [x, y, z, w] :=
  apply_call prog [] c rfl rfl rfl


theorem p_load (c : Calls) (a : UInt64) : applyFn prog [] c `LeanSVM.rawLoadU64 [.scalar a, .erased]
    = liftG .scalar (gload a) :=
  apply_loadU64 prog [] c no_load
theorem p_store (c : Calls) (a v : UInt64) : applyFn prog [] c `LeanSVM.rawStoreU64 [.scalar a, .scalar v, .erased]
      = liftG (fun _ => .erased) (gstore a v) :=
  (apply_storeU64 prog [] c no_store).trans (liftG_some _ (rawStoreU64 a v)).symm
theorem p_add (c : Calls) (a b : UInt64)
    : applyFn prog [] c `UInt64.add [.scalar a, .scalar b] = fun mc => some (.scalar (a + b), mc) :=
  apply_add prog [] c no_add
theorem p_sub (c : Calls) (a b : UInt64)
    : applyFn prog [] c `UInt64.sub [.scalar a, .scalar b] = fun mc => some (.scalar (a - b), mc) :=
  apply_sub prog [] c no_sub
theorem p_land (c : Calls) (a b : UInt64)
    : applyFn prog [] c `UInt64.land [.scalar a, .scalar b] = fun mc => some (.scalar (a &&& b), mc) :=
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
      = liftG (fun _ => .erased) (gbump p) mc := by
  unfold gbump
  dsimp only [d1]
  have := no_load
  have := no_store
  have := no_add
  repeat (any_goals (first
    | (with_reducible_and_instances refine bind_liftG_total ?total (fun _ _ => ?_)
       case total => first | exact noErr_load _ | exact noErr_store _ _ | exact sum_total _ _ _)
    | with_reducible_and_instances refine bind_liftG (fun _ _ => ?_) (fun _ _ => ?_)
    | simp (disch := first | assumption | exact sub_lt _ (by assumption) | omega) only [denote, denoteDflt,
        scrutinee, bindL, List.cons.injEq, lookupJ, rhs_app, rhs_lit, rhs_erased, atoms, atom, look,
        p_load, p_store, p_add, p_sub, p_land, p_eq, p_lt,
        cb_bump, cb_sum, b_bump, b_sum, litVal, ite_self, ↓reduceIte,
        Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, Option.bind_eq_bind, Option.bind_some, bind_ret,
        rhs_ctor, liftStep_pure, liftG_pure,
        Option.pure_def, bind_some, decide_eq_true_eq, beq_iff_eq, dite_eq_left, dite_eq_right]
    | simp only [alts_bool]
    | simp only [denoteAlts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))

theorem eq_sum (p k a : UInt64) (mc : MonoMach) :
    denote prog [] (below T μ (k.toNat + 1)) d2.body
      [(3, .erased), (2, .scalar a), (1, .scalar k), (0, .scalar p)] [] mc
      = liftG .scalar (gsum p k a) mc := by
  rw [gsum]
  dsimp only [d2]
  have := no_load
  have := no_add
  have := no_sub
  have := no_eq
  repeat (any_goals (first
    | (with_reducible_and_instances refine bind_liftG_total ?total (fun _ _ => ?_)
       case total => first | exact noErr_load _ | exact noErr_store _ _ | exact sum_total _ _ _)
    | with_reducible_and_instances refine bind_liftG (fun _ _ => ?_) (fun _ _ => ?_)
    | simp (disch := first | assumption | exact sub_lt _ (by assumption) | omega) only [denote, denoteDflt,
        scrutinee, bindL, List.cons.injEq, lookupJ, rhs_app, rhs_lit, rhs_erased, atoms, atom, look,
        p_load, p_store, p_add, p_sub, p_land, p_eq, p_lt,
        cb_bump, cb_sum, b_bump, b_sum, litVal, ite_self, ↓reduceIte,
        Nat.reduceEqDiff, Nat.reduceBEq, Bool.false_eq_true, Option.bind_eq_bind, Option.bind_some, bind_ret,
        rhs_ctor, liftStep_pure, liftG_pure,
        Option.pure_def, bind_some, decide_eq_true_eq, beq_iff_eq, dite_eq_left, dite_eq_right]
    | simp only [alts_bool]
    | simp only [denoteAlts, bindL, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true]
    | split))

/-! ## The operations, instantiated once -/

theorem hk (k : UInt64) : k.toNat + 1 < 2 ^ 65 := by
  have := k.toNat_lt
  omega

def realOps : Ops :=
  { S := SolanaM, sbind := SolanaM.bind, load := rawLoadU64, store := rawStoreU64, bump := bump,
    sum := Spike.sum, add := fun a b => a + b, land := fun a b => a &&& b,
    eq := fun a b => decide (a = b), lt := fun a b => a < b, decLt := fun a b => inferInstance }

def realW : World :=
  { I := concrete prog [] (below T μ (2 ^ 65)), o := gops, lift := fun enc g => liftG enc g
    bind_val := fun _ _ => rfl
    bind_ret := fun x => bind_ret x
    app_load := fun a => p_load (below T μ (2 ^ 65)) a
    app_store := fun a v => p_store (below T μ (2 ^ 65)) a v
    app_add := fun a b => p_add (below T μ (2 ^ 65)) a b
    app_land := fun a b => p_land (below T μ (2 ^ 65)) a b
    app_eq := fun a b => p_eq (below T μ (2 ^ 65)) a b
    app_lt := fun a b => p_lt (below T μ (2 ^ 65)) a b
    app_bump := fun p => (cb_bump _ _ _).trans (b_bump p _ (by omega))
    app_sum := fun p n a => (cb_sum _ _ _ _ _).trans (b_sum p n a _ (hk n))
    bind_load := fun enc a f K h => by
      funext mc
      exact bind_liftG_total (noErr_load _) (fun v mc' => congrFun (h v) mc')
    bind_store := fun enc a v f K h => by
      funext mc
      exact bind_liftG_total (noErr_store _ _) (fun u mc' => congrFun (h u) mc')
    bind_sum := fun enc p n a f K h => by
      funext mc
      exact bind_liftG_total (sum_total _ _ _) (fun v mc' => congrFun (h v) mc')
    bind_bump := fun enc p f K h he => by
      funext mc
      exact bind_liftG (g := gbump p) (fun u mc' => congrFun (h u) mc') (fun c mc' => congrFun (he c) mc') }

theorem code_eq : codeEntry = d0.body := rfl

theorem typed_eq (p : UInt64) : entry p = KEntry realOps p := by
  unfold entry KEntry
  rfl

theorem eq_entry (p : UInt64) (mc : MonoMach) :
    denote prog [] (below T μ (2 ^ 65)) d0.body [(0, .scalar p)] [] mc
      = liftG (fun _ => .erased) (KEntry gops p) mc := by
  have h : gdenote (concrete prog [] (below T μ (2 ^ 65))) codeEntry [(0, .scalar p)] []
      = liftG (fun _ => .erased) (KEntry gops p) := entryBlock realW p
  have c := gdenote_concrete prog [] (below T μ (2 ^ 65)) codeEntry [(0, .scalar p)] []
  rw [← code_eq]
  exact congrFun (c.symm.trans h) mc

/-! ## The loads are in account memory

The one part that is about this program and not about its lowering: per block, the source with
guarded loads is the source. -/

/-- On every state `g` has a meaning, and it is `f`. -/
def Safe {α : Type} (g : Guarded α) (f : SolanaM α) : Prop := ∀ s, g s = some (f s)

theorem safe_bind {α β : Type} {g : Guarded α} {f : SolanaM α} {g' : α → Guarded β}
    {f' : α → SolanaM β} (h : Safe g f) (h' : ∀ a, Safe (g' a) (f' a)) :
    Safe (Guarded.bind g g') (SolanaM.bind f f') := by
  intro s
  unfold Guarded.bind SolanaM.bind
  rw [h s]
  cases f s with
  | ok a s' => exact h' a s'
  | err c s' => rfl

theorem safe_gload {a : UInt64} (h : BytesInAccountMem a 8) : Safe (gload a) (rawLoadU64 a) :=
  fun _ => by simp only [gload, h, ite_true]

theorem safe_gstore (a v : UInt64) : Safe (gstore a v) (rawStoreU64 a v) := fun _ => rfl

theorem safe_gbump {p : UInt64} (h : BytesInAccountMem p 8) : Safe (gbump p) (bump p) :=
  safe_bind (safe_gload h) fun _ => safe_gstore _ _

/-- The loop's loads: the loop's own invariant, by hand. -/
theorem safe_gsum (p k a : UInt64) (h : BytesInAccountMem p (8 * k.toNat)) :
    Safe (gsum p k a) (Spike.sum p k a) := by
  induction hm : k.toNat using Nat.strongRecOn generalizing p k a with
  | ind m ih =>
    rw [gsum, Spike.sum]
    split
    · exact fun _ => rfl
    · rename_i hk
      have h0 : k.toNat ≠ 0 := fun e => hk (UInt64.toNat_inj.mp e)
      have h1 : (k - 1).toNat = k.toNat - 1 := UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega)
      obtain ⟨hlo, hhi⟩ := h
      refine safe_bind (safe_gload ⟨hlo, by omega⟩) fun x => ?_
      cases k0 : k.toNat - 1 with
      | zero =>
        have : k - 1 = 0 := UInt64.toNat_inj.mp (by rw [h1, k0]; rfl)
        rw [this, gsum, Spike.sum]
        exact fun _ => rfl
      | succ j =>
        have hp : (p + 8).toNat = p.toNat + 8 := by
          rw [UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
        refine ih (k - 1).toNat (by omega) (p + 8) (k - 1) _ ⟨by omega, by omega⟩ rfl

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
/-- `svm_safe_exec`'s statement, which the certificate takes as `frontendSafe`. -/
theorem source_safe (hs : Safe (KEntry gops ACC_MEM_LO) (KEntry realOps ACC_MEM_LO)) :
    SafeEntry prog [] 0 d0.body (fun _ => True) entry :=
  safeEntry prog [] T table_ok entry 0 d0.body rfl rfl (fun s => by
    have h : liftG (fun _ => .erased) (KEntry gops ACC_MEM_LO) (machOf s)
        = liftStep (fun _ => .erased) (entry ACC_MEM_LO) (machOf s) := by
      rw [typed_eq]
      unfold liftG liftStep
      rw [hs]
      cases KEntry realOps ACC_MEM_LO (SvmState.ofMemMeta (machOf s).mem (machOf s).host) <;> rfl
    exact h)
