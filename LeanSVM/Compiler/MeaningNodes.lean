import LeanSVM.Compiler.Meaning

/-!
What a generated module proves its equations with: one lemma per shape of lowered node
(lean-svm#173).
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.Meaning

open LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.ExecutionContract
open LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.LowerObservation

/-- A block of a declaration, by the way down to it: `0` is the body of a `let`, `k + 1` the `k`th
    arm of a `cases`; in a join point, `0` is what follows and `1` the join's body.
    Generated modules name their blocks with it instead of repeating the code. -/
def subCode : List Nat → MonoCode → MonoCode
  | [], c => c
  | 0 :: p, .letBind _ _ b => subCode p b
  | 0 :: p, .jp _ _ _ b => subCode p b
  | 1 :: p, .jp _ _ j _ => subCode p j
  | (k + 1) :: p, .cases _ alts _ => subCode p ((alts.drop k).headD (0, [], .unreach)).2.2
  | _, _ => .unreach

section Nodes

variable {m : MonoProgram} {ro : MonoRodata} {call : Calls} {α β : Type} {enc : α → MonoVal}
variable {l : Vars} {J : Jps} {mc : MonoMach} {B B0 B1 : MonoCode}

theorem atoms_nil (l : Vars) : atoms l [] = some [] := rfl

theorem atoms_cons {a : MonoVar} {as : List MonoAtom} {x : MonoVal} {xs : List MonoVal}
    (h : look l a = some x) (hs : atoms l as = some xs) : atoms l (.var a :: as) = some (x :: xs) := by
  simp only [atoms, atom, h, hs]

theorem node_lit {v : MonoVar} {c : MonoLit} {g : M}
    (h : denote m ro call B ((v, litVal c) :: l) J mc = g mc) :
    denote m ro call (.letBind v (.atom (.lit c)) B) l J mc = g mc := by
  simp only [denote, rhs_lit, M.bind]
  exact h

theorem node_erased {v : MonoVar} {g : M} (h : denote m ro call B ((v, .erased) :: l) J mc = g mc) :
    denote m ro call (.letBind v (.atom .erased) B) l J mc = g mc := by
  simp only [denote, rhs_erased, M.bind]
  exact h

theorem node_ctor {v : MonoVar} {tag : Nat} {args : List MonoAtom} {xs : List MonoVal} {g : M}
    (ha : atoms l args = some xs) (h : denote m ro call B ((v, .ctor tag xs) :: l) J mc = g mc) :
    denote m ro call (.letBind v (.ctor tag args) B) l J mc = g mc := by
  simp only [denote, rhs_ctor, ha, M.bind]
  exact h

/-- What a pure function's code computes: its value, encoded by `enc`, and the memory as it was. -/
def pureStep {α : Type} (enc : α → MonoVal) (x : α) : M := fun mc => some (enc x, mc)

/-- A call of a pure function. -/
theorem node_app {v : MonoVar} {fn : Lean.Name} {args : List MonoAtom} {xs : List MonoVal} {w : α}
    {g : M} (hc : applyFn m ro call fn xs = pureStep enc w) (ha : atoms l args = some xs)
    (h : denote m ro call B ((v, enc w) :: l) J mc = g mc) :
    denote m ro call (.letBind v (.app fn args) B) l J mc = g mc := by
  have hr : denoteRhs m ro call l (.app fn args) = pureStep enc w := by
    rw [rhs_app]
    simp only [ha]
    exact hc
  simp only [denote, hr, M.bind, pureStep]
  exact h

/-- A pure function returns. -/
theorem node_value {v : MonoVar} {x : α} (h : look l v = some (enc x)) :
    denote m ro call (.ret v) l J mc = pureStep enc x mc := by
  simp only [denote, h, pureStep]

theorem node_add (hd : findDecl m `UInt64.add = none) {v a b : MonoVar} {x y : UInt64} {g : M}
    (ha : look l a = some (.scalar x)) (hb : look l b = some (.scalar y))
    (h : denote m ro call B ((v, .scalar (x + y)) :: l) J mc = g mc) :
    denote m ro call (.letBind v (.app `UInt64.add [.var a, .var b]) B) l J mc = g mc := by
  have hr : denoteRhs m ro call l (.app `UInt64.add [.var a, .var b])
      = fun mc => some (.scalar (x + y), mc) := by
    rw [rhs_app]
    simp only [atoms, atom, ha, hb]
    exact apply_add m ro call hd
  simp only [denote, hr, M.bind]
  exact h

/-- A load and the match on its result, whose error arm the compiler dropped. -/
theorem node_load64 (hd : findDecl m ``rawLoadU64 = none) {v a st x y : MonoVar} {p : UInt64}
    {f : UInt64 → SolanaM α} (ha : look l a = some (.scalar p)) (hs : look l st = some .erased)
    (h : ∀ w mc', denote m ro call B
      ((y, .erased) :: (x, .scalar w) :: (v, .ctor 0 [.scalar w, .erased]) :: l) J mc'
        = liftStep enc (f w) mc') :
    denote m ro call (.letBind v (.app ``rawLoadU64 [.var a, .var st])
        (.cases v [(0, [x, y], B), (1, [x, y], .unreach)] none)) l J mc
      = liftStep enc (SolanaM.bind (rawLoadU64 p) f) mc := by
  have hr : denoteRhs m ro call l (.app ``rawLoadU64 [.var a, .var st])
      = liftStep .scalar (rawLoadU64 p) := by
    rw [rhs_app]
    simp only [atoms, atom, ha, hs]
    exact apply_loadU64 m ro call hd
  have hk : ∀ z : MonoVal, look ((v, z) :: l) v = some z := fun z => by simp [look]
  simp only [denote, hr]
  refine bind_total (fun s => ⟨_, _, rfl⟩) (fun w mc' => ?_)
  simp only [hk, scrutinee, denoteAlts, beq_self_eq_true, ↓reduceIte, bindL]
  exact h w mc'

/-- A word comparison and the match on it. -/
theorem node_ifEq (hd : findDecl m `UInt64.decEq = none) {v a b : MonoVar} {x y : UInt64}
    {g1 g0 : SolanaM α} (ha : look l a = some (.scalar x)) (hb : look l b = some (.scalar y))
    (h1 : x = y → denote m ro call B1 ((v, .scalar (boolW true)) :: l) J mc = liftStep enc g1 mc)
    (h0 : ¬x = y → denote m ro call B0 ((v, .scalar (boolW false)) :: l) J mc = liftStep enc g0 mc) :
    denote m ro call (.letBind v (.app `UInt64.decEq [.var a, .var b])
        (.cases v [(0, [], B0), (1, [], B1)] none)) l J mc
      = liftStep enc (if x = y then g1 else g0) mc := by
  have hr : denoteRhs m ro call l (.app `UInt64.decEq [.var a, .var b])
      = fun mc => some (.scalar (boolW (decide (x = y))), mc) := by
    rw [rhs_app]
    simp only [atoms, atom, ha, hb]
    exact apply_decEq m ro call hd
  have hk : ∀ z : MonoVal, look ((v, z) :: l) v = some z := fun z => by simp [look]
  simp only [denote, hr, M.bind, hk, scrutinee, alts_bool]
  by_cases e : x = y
  · simp only [e, decide_true, ↓reduceIte]
    subst e
    exact h1 rfl
  · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact h0 e

theorem node_sub (hd : findDecl m `UInt64.sub = none) {v a b : MonoVar} {x y : UInt64} {g : M}
    (ha : look l a = some (.scalar x)) (hb : look l b = some (.scalar y))
    (h : denote m ro call B ((v, .scalar (x - y)) :: l) J mc = g mc) :
    denote m ro call (.letBind v (.app `UInt64.sub [.var a, .var b]) B) l J mc = g mc := by
  have hr : denoteRhs m ro call l (.app `UInt64.sub [.var a, .var b])
      = fun mc => some (.scalar (x - y), mc) := by
    rw [rhs_app]
    simp only [atoms, atom, ha, hb]
    exact apply_sub m ro call hd
  simp only [denote, hr, M.bind]
  exact h

theorem node_land (hd : findDecl m `UInt64.land = none) {v a b : MonoVar} {x y : UInt64} {g : M}
    (ha : look l a = some (.scalar x)) (hb : look l b = some (.scalar y))
    (h : denote m ro call B ((v, .scalar (x &&& y)) :: l) J mc = g mc) :
    denote m ro call (.letBind v (.app `UInt64.land [.var a, .var b]) B) l J mc = g mc := by
  have hr : denoteRhs m ro call l (.app `UInt64.land [.var a, .var b])
      = fun mc => some (.scalar (x &&& y), mc) := by
    rw [rhs_app]
    simp only [atoms, atom, ha, hb]
    exact apply_land m ro call hd
  simp only [denote, hr, M.bind]
  exact h

/-- A match on a `Bool` computed into `v`. -/
theorem node_ifBool {v a b : MonoVar} {fn : Lean.Name} {c : Prop} [Decidable c] {g1 g0 : SolanaM α}
    (hr : denoteRhs m ro call l (.app fn [.var a, .var b]) = fun mc => some (.scalar (boolW (decide c)), mc))
    (h1 : c → denote m ro call B1 ((v, .scalar (boolW true)) :: l) J mc = liftStep enc g1 mc)
    (h0 : ¬c → denote m ro call B0 ((v, .scalar (boolW false)) :: l) J mc = liftStep enc g0 mc) :
    denote m ro call (.letBind v (.app fn [.var a, .var b]) (.cases v [(0, [], B0), (1, [], B1)] none)) l J mc
      = liftStep enc (if c then g1 else g0) mc := by
  have hk : ∀ z : MonoVal, look ((v, z) :: l) v = some z := fun z => by simp [look]
  simp only [denote, hr, M.bind, hk, scrutinee, alts_bool]
  by_cases e : c
  · simp only [e, decide_true, ↓reduceIte]
    exact h1 e
  · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact h0 e

theorem node_ifEq8 (hd : findDecl m `UInt8.decEq = none) {v a b : MonoVar} {x y : UInt8}
    {g1 g0 : SolanaM α} (ha : look l a = some (.scalar x.toUInt64))
    (hb : look l b = some (.scalar y.toUInt64))
    (h1 : x = y → denote m ro call B1 ((v, .scalar (boolW true)) :: l) J mc = liftStep enc g1 mc)
    (h0 : ¬x = y → denote m ro call B0 ((v, .scalar (boolW false)) :: l) J mc = liftStep enc g0 mc) :
    denote m ro call (.letBind v (.app `UInt8.decEq [.var a, .var b])
        (.cases v [(0, [], B0), (1, [], B1)] none)) l J mc
      = liftStep enc (if x = y then g1 else g0) mc := by
  refine node_ifBool ?_ h1 h0
  rw [rhs_app]
  simp only [atoms, atom, ha, hb]
  exact apply_decEq8 m ro call hd

theorem node_load8 (hd : findDecl m ``rawLoadU8 = none) {v a st x y : MonoVar} {p : UInt64}
    {f : UInt8 → SolanaM α} {R : List (Nat × List MonoVar × MonoCode)}
    (ha : look l a = some (.scalar p)) (hs : look l st = some .erased)
    (h : ∀ w mc', denote m ro call B
      ((y, .erased) :: (x, .scalar w.toUInt64) :: (v, .ctor 0 [.scalar w.toUInt64, .erased]) :: l) J mc'
        = liftStep enc (f w) mc') :
    denote m ro call (.letBind v (.app ``rawLoadU8 [.var a, .var st]) (.cases v ((0, [x, y], B) :: R) none)) l J mc
      = liftStep enc (SolanaM.bind (rawLoadU8 p) f) mc := by
  have hr : denoteRhs m ro call l (.app ``rawLoadU8 [.var a, .var st])
      = liftStep (fun w : UInt8 => .scalar w.toUInt64) (rawLoadU8 p) := by
    rw [rhs_app]
    simp only [atoms, atom, ha, hs]
    exact apply_loadU8 m ro call hd
  have hk : ∀ z : MonoVal, look ((v, z) :: l) v = some z := fun z => by simp [look]
  simp only [denote, hr]
  refine bind_total (fun s => ⟨_, _, rfl⟩) (fun w mc' => ?_)
  simp only [hk, scrutinee, denoteAlts, beq_self_eq_true, ↓reduceIte, bindL]
  exact h w mc'

/-- A call of a function that does not fail: the error arm is not looked at. -/
theorem node_call {v x y : MonoVar} {fn : Lean.Name} {args : List MonoAtom} {xs : List MonoVal}
    {β : Type} {enc' : β → MonoVal} {act : SolanaM β} {f : β → SolanaM α}
    {R : List (Nat × List MonoVar × MonoCode)} (hc : applyFn m ro call fn xs = liftStep enc' act)
    (ha : atoms l args = some xs) (ht : ∀ s, ∃ a s', act s = .ok a s')
    (h : ∀ w mc', denote m ro call B
      ((y, .erased) :: (x, enc' w) :: (v, .ctor 0 [enc' w, .erased]) :: l) J mc' = liftStep enc (f w) mc') :
    denote m ro call (.letBind v (.app fn args) (.cases v ((0, [x, y], B) :: R) none)) l J mc
      = liftStep enc (SolanaM.bind act f) mc := by
  have hr : denoteRhs m ro call l (.app fn args) = liftStep enc' act := by
    rw [rhs_app]
    simp only [ha]
    exact hc
  have hk : ∀ z : MonoVal, look ((v, z) :: l) v = some z := fun z => by simp [look]
  simp only [denote, hr]
  refine bind_total ht (fun w mc' => ?_)
  simp only [hk, scrutinee, denoteAlts, beq_self_eq_true, ↓reduceIte, bindL]
  exact h w mc'

theorem node_tail {v : MonoVar} {fn : Lean.Name} {args : List MonoAtom} {xs : List MonoVal}
    {act : SolanaM α} (hc : applyFn m ro call fn xs = liftStep enc act) (ha : atoms l args = some xs) :
    denote m ro call (.letBind v (.app fn args) (.ret v)) l J mc = liftStep enc act mc := by
  have hr : denoteRhs m ro call l (.app fn args) = liftStep enc act := by
    rw [rhs_app]
    simp only [ha]
    exact hc
  have hk : ∀ z : MonoVal, look ((v, z) :: l) v = some z := fun z => by simp [look]
  simp only [denote, hr, M.bind, hk]
  cases liftStep enc act mc <;> rfl

theorem node_ret {v : MonoVar} {x : α} (h : look l v = some (.ctor 0 [enc x, .erased])) :
    denote m ro call (.ret v) l J mc = liftStep enc (SolanaM.pure x) mc := by
  simp only [denote, h, liftStep, SolanaM.pure, SvmState.toMeta_ofMemMeta]
  rfl

/-- `sol_log_64_` followed by the success that the compiler builds after it. -/
theorem node_log {v : MonoVar} {args : List MonoAtom} {a b c d e : UInt64}
    (ha : atoms l args = some [.scalar a, .scalar b, .scalar c, .scalar d, .scalar e]) :
    denote m ro call (.letBind v (.externCall "sol_log_64_" args)
        (.letBind v (.ctor 0 [.erased, .erased]) (.ret v))) l J mc
      = liftStep (fun _ : Unit => .erased) (sysLog64 a b c d e) mc := by
  have h : evalAtoms ⟨look l, []⟩ args = atoms l args := atoms_eq (e := ⟨look l, []⟩) (l := l) rfl args
  have hx : externOk "sol_log_64_" = true := by decide
  have hr : denoteRhs m ro call l (.externCall "sol_log_64_" args) mc
      = some (.scalar 0, ⟨(sysLog64 a b c d e (SvmState.ofMemMeta mc.mem mc.host) |> fun
          | .ok _ s => s.mem
          | .err _ s => s.mem),
          (sysLog64 a b c d e (SvmState.ofMemMeta mc.mem mc.host) |> fun
          | .ok _ s => s.toMeta
          | .err _ s => s.toMeta), mc.sp⟩) := by
    simp only [denoteRhs, hx, Bool.true_eq_false, ite_false, evalRhs, h, ha]
    rfl
  have hk : ∀ z : MonoVal, ∀ u : Vars, look ((v, z) :: u) v = some z := fun z u => by simp [look]
  simp only [denote, M.bind, hr, rhs_ctor, atoms, atom, hk, liftStep]
  rfl

/-! ### What goes down at a recursive call -/

theorem down_lt {n : UInt64} (h : ¬n = 0) : (n - 1).toNat < n.toNat := by
  have h0 : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega),
    UInt64.toNat_one]
  omega

theorem up_lt {i n : UInt64} (h : i < n) : (n - (i + 1)).toNat < (n - i).toNat := by
  rw [UInt64.lt_iff_toNat_lt] at h
  have hn := n.toNat_lt
  have h1 : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]; omega
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega),
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), h1]
  omega

theorem ne_zero_of_pos {b : UInt64} (h : 0 < b) : ¬b = 0 := fun e => by
  subst e
  exact absurd h (by decide)

theorem half_lt {b : UInt64} (h : ¬b = 0) : (b >>> 1).toNat < b.toNat := by
  have h0 : b.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_shiftRight]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

/-- The match on a structure of one constructor. -/
theorem node_record {v : MonoVar} {tag : Nat} {ps : List MonoVar} {xs : List MonoVal} {l' : Vars}
    {r : Option (MonoVal × MonoMach)} (hv : look l v = some (.ctor tag xs)) (hb : bindL l ps xs = some l')
    (h : denote m ro call B l' J mc = r) : denote m ro call (.cases v [(tag, ps, B)] none) l J mc = r := by
  simp only [denote, hv, scrutinee, denoteAlts, beq_self_eq_true, ↓reduceIte, hb]
  exact h

/-! ### `Bool` -/

/-- A `Bool` as the condition that `if` makes of it. -/
theorem look_bool {v : MonoVar} {b : Bool} (h : look l v = some (.scalar (boolW b))) :
    look l v = some (.scalar (boolW (decide (b = true)))) := by
  rw [h, Bool.decide_eq_true]

theorem boolW_ne_zero (b : Bool) : (boolW b != 0) = b := by
  cases b
  · rfl
  · rfl

/-! ### Join points -/

/-- What `denote` makes of a join point. -/
def joinOf (m : MonoProgram) (ro : MonoRodata) (call : Calls) (l : Vars) (ps : List MonoVar) (jb : MonoCode)
    (J : Jps) : List MonoVal → M := fun args mc =>
  match bindL l ps args with
  | some l' => denote m ro call jb l' J mc
  | none => none

theorem node_jp {j : MonoVar} {ps : List MonoVar} {jb : MonoCode} {r : Option (MonoVal × MonoMach)}
    (h : ∀ g, g = joinOf m ro call l ps jb J → denote m ro call B l ((j, g) :: J) mc = r) :
    denote m ro call (.jp j ps jb B) l J mc = r := by
  simp only [denote]
  exact h _ rfl

theorem node_jmp {j : MonoVar} {args : List MonoAtom} {xs : List MonoVal} {g : List MonoVal → M}
    {r : Option (MonoVal × MonoMach)} (hj : lookupJ J j = some g) (ha : atoms l args = some xs)
    (h : g xs mc = r) : denote m ro call (.jmp j args) l J mc = r := by
  simp only [denote, hj, ha]
  exact h

theorem atoms_erased {as : List MonoAtom} {xs : List MonoVal} (hs : atoms l as = some xs) :
    atoms l (.erased :: as) = some (.erased :: xs) := by
  simp only [atoms, atom, hs]

/-- A join that is known outside another one is known inside it. -/
theorem join_cons {j k : MonoVar} {g : List MonoVal → M} {P : (List MonoVal → M) → Prop}
    (h : ∃ f, lookupJ J k = some f ∧ P f) (hne : (j == k) = false) :
    ∃ f, lookupJ ((j, g) :: J) k = some f ∧ P f := by
  obtain ⟨f, hf, hp⟩ := h
  exact ⟨f, by simp only [lookupJ, hne, Bool.false_eq_true, ↓reduceIte, hf], hp⟩

/-- A call of a function that may fail, whose error the compiler passes on. -/
theorem node_bind {v x y z : MonoVar} {fn : Lean.Name} {args : List MonoAtom} {xs : List MonoVal}
    {β : Type} {enc' : β → MonoVal} {act : SolanaM β} {f : β → SolanaM α}
    (hc : applyFn m ro call fn xs = liftStep enc' act) (ha : atoms l args = some xs) (hxy : x ≠ y)
    (h : ∀ w mc', denote m ro call B
      ((y, .erased) :: (x, enc' w) :: (v, .ctor 0 [enc' w, .erased]) :: l) J mc' = liftStep enc (f w) mc') :
    denote m ro call (.letBind v (.app fn args) (.cases v [(0, [x, y], B),
        (1, [x, y], .letBind z (.ctor 1 [.var x, .var y]) (.ret z))] none)) l J mc
      = liftStep enc (SolanaM.bind act f) mc := by
  have hr : denoteRhs m ro call l (.app fn args) = liftStep enc' act := by
    rw [rhs_app]
    simp only [ha]
    exact hc
  have hk : ∀ z : MonoVal, look ((v, z) :: l) v = some z := fun z => by simp [look]
  simp only [denote, hr]
  refine bind_liftStep (fun w mc' => ?_) (fun c mc' => ?_)
  · simp only [hk, scrutinee, denoteAlts, beq_self_eq_true, ↓reduceIte, bindL]
    exact h w mc'
  · simp [scrutinee, denoteAlts, bindL, denote, M.bind, rhs_ctor, atoms, atom, look, hxy]

/-- `node_bind` where the compiler returns the whole result of the call for an error. -/
theorem node_bindRet {v x y : MonoVar} {fn : Lean.Name} {args : List MonoAtom} {xs : List MonoVal}
    {β : Type} {enc' : β → MonoVal} {act : SolanaM β} {f : β → SolanaM α}
    (hc : applyFn m ro call fn xs = liftStep enc' act) (ha : atoms l args = some xs) (hx : x ≠ v) (hy : y ≠ v)
    (h : ∀ w mc', denote m ro call B
      ((y, .erased) :: (x, enc' w) :: (v, .ctor 0 [enc' w, .erased]) :: l) J mc' = liftStep enc (f w) mc') :
    denote m ro call (.letBind v (.app fn args) (.cases v [(0, [x, y], B), (1, [x, y], .ret v)] none)) l J mc
      = liftStep enc (SolanaM.bind act f) mc := by
  have hr : denoteRhs m ro call l (.app fn args) = liftStep enc' act := by
    rw [rhs_app]
    simp only [ha]
    exact hc
  have hk : ∀ z : MonoVal, look ((v, z) :: l) v = some z := fun z => by simp [look]
  simp only [denote, hr]
  refine bind_liftStep (fun w mc' => ?_) (fun c mc' => ?_)
  · simp only [hk, scrutinee, denoteAlts, beq_self_eq_true, ↓reduceIte, bindL]
    exact h w mc'
  · simp [scrutinee, denoteAlts, bindL, denote, look, hx.symm, hy.symm]

/-- A failure with a given code as the function's result. -/
theorem node_fail {w a st : MonoVar} {c : UInt64} (ha : look l a = some (.scalar c))
    (hs : look l st = some .erased) :
    denote m ro call (.letBind w (.ctor 1 [.var a, .var st]) (.ret w)) l J mc
      = liftStep enc (SolanaM.fail c) mc := by
  have hk : ∀ z : MonoVal, look ((w, z) :: l) w = some z := fun z => by simp [look]
  simp only [denote, M.bind, rhs_ctor, atoms, atom, ha, hs, hk, liftStep, SolanaM.fail,
    SvmState.toMeta_ofMemMeta]
  rfl

/-- A success as the function's result. -/
theorem node_ok {w a st : MonoVar} {x : α} (ha : look l a = some (enc x))
    (hs : look l st = some .erased) :
    denote m ro call (.letBind w (.ctor 0 [.var a, .var st]) (.ret w)) l J mc
      = liftStep enc (SolanaM.pure x) mc := by
  have hk : ∀ z : MonoVal, look ((w, z) :: l) w = some z := fun z => by simp [look]
  simp only [denote, M.bind, rhs_ctor, atoms, atom, ha, hs, hk, liftStep, SolanaM.pure,
    SvmState.toMeta_ofMemMeta]
  rfl

/-- A comparison as the function's `Bool` result. -/
theorem node_retEq (hd : findDecl m `UInt64.decEq = none) {v w a b st : MonoVar} {x y : UInt64}
    (ha : look l a = some (.scalar x)) (hb : look l b = some (.scalar y))
    (hs : look ((v, .scalar (boolW (decide (x = y)))) :: l) st = some .erased)
    (hv : look ((v, .scalar (boolW (decide (x = y)))) :: l) v
      = some (.scalar (boolW (decide (x = y))))) :
    denote m ro call (.letBind v (.app `UInt64.decEq [.var a, .var b])
        (.letBind w (.ctor 0 [.var v, .var st]) (.ret w))) l J mc
      = liftStep id (SolanaM.pure (.scalar (boolW (decide (x = y))))) mc := by
  have hr : denoteRhs m ro call l (.app `UInt64.decEq [.var a, .var b])
      = fun mc => some (.scalar (boolW (decide (x = y))), mc) := by
    rw [rhs_app]
    simp only [atoms, atom, ha, hb]
    exact apply_decEq m ro call hd
  rw [denote, hr]
  exact node_ok (enc := id) (J := J) hv hs

end Nodes

end LeanSVM.Compiler.Meaning
