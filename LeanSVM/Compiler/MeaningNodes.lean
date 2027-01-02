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
  rw [denote_let_done (rhsR_lit c)]
  exact h

theorem node_erased {v : MonoVar} {g : M} (h : denote m ro call B ((v, .erased) :: l) J mc = g mc) :
    denote m ro call (.letBind v (.atom .erased) B) l J mc = g mc := by
  rw [denote_let_done rhsR_erased]
  exact h

theorem node_ctor {v : MonoVar} {tag : Nat} {args : List MonoAtom} {xs : List MonoVal} {g : M}
    (ha : atoms l args = some xs) (h : denote m ro call B ((v, .ctor tag xs) :: l) J mc = g mc) :
    denote m ro call (.letBind v (.ctor tag args) B) l J mc = g mc := by
  rw [denote_let_done (rhsR_ctor tag args)]
  simp only [M.bind, ha]
  exact h

/-- What a pure function's code computes: its value, encoded by `enc`, and the memory as it was. -/
def pureStep {α : Type} (enc : α → MonoVal) (x : α) : M := fun mc => some (enc x, mc)

/-- A call of a pure function. -/
theorem node_app {v : MonoVar} {fn : Lean.Name} {args : List MonoAtom} {xs : List MonoVal} {w : α}
    {g : M} (hc : applyFn m ro call fn xs = pureStep enc w) (ha : atoms l args = some xs)
    (h : denote m ro call B ((v, enc w) :: l) J mc = g mc)
    -- No value of a pure function looks like the error that a refused syscall leaves.
    (hv : ∀ c, enc w ≠ .ctor 1 [.scalar c, .erased] := by intro _ e; cases e) :
    denote m ro call (.letBind v (.app fn args) B) l J mc = g mc := by
  have hr : denoteRhs m ro call l (.app fn args) = pureStep enc w := by
    rw [rhs_app]
    simp only [ha]
    exact hc
  rw [denote_let_val hr (fun _ c _ e => by
    simp only [pureStep, Option.some.injEq, Prod.mk.injEq] at e
    exact hv c e.1)]
  exact h

/-- A pure function returns. -/
theorem node_value {v : MonoVar} {x : α} (h : look l v = some (enc x)) :
    denote m ro call (.ret v) l J mc = pureStep enc x mc := by
  simp only [denote, denoteR, Meaning.R.out, h, pureStep, Option.map_some, Out.erase]

theorem node_add (hd : findDecl m `UInt64.add = none) {v a b : MonoVar} {x y : UInt64} {g : M}
    (ha : look l a = some (.scalar x)) (hb : look l b = some (.scalar y))
    (h : denote m ro call B ((v, .scalar (x + y)) :: l) J mc = g mc) :
    denote m ro call (.letBind v (.app `UInt64.add [.var a, .var b]) B) l J mc = g mc := by
  have hr : denoteRhs m ro call l (.app `UInt64.add [.var a, .var b])
      = fun mc => some (.scalar (x + y), mc) := by
    rw [rhs_app]
    simp only [atoms, atom, ha, hb]
    exact apply_add m ro call hd
  rw [denote_let_val hr (fun _ _ _ e => by cases e)]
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
  rw [denote_let_total hr (fun s => ⟨_, _, rfl⟩)]
  refine bind_total (fun s => ⟨_, _, rfl⟩) (fun w mc' => ?_)
  simp only [denote, denoteR, R.out, hk, scrutinee, denoteAlts, beq_self_eq_true, ↓reduceIte, bindL]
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
  rw [denote_let_val hr (fun _ _ _ e => by cases e)]
  simp only [M.bind, denote, denoteR, Meaning.R.out, hk, scrutinee, alts_bool]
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
  rw [denote_let_val hr (fun _ _ _ e => by cases e)]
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
  rw [denote_let_val hr (fun _ _ _ e => by cases e)]
  exact h

/-- A match on a `Bool` computed into `v`. -/
theorem node_ifBool {v a b : MonoVar} {fn : Lean.Name} {c : Prop} [Decidable c] {g1 g0 : SolanaM α}
    (hr : denoteRhs m ro call l (.app fn [.var a, .var b]) = fun mc => some (.scalar (boolW (decide c)), mc))
    (h1 : c → denote m ro call B1 ((v, .scalar (boolW true)) :: l) J mc = liftStep enc g1 mc)
    (h0 : ¬c → denote m ro call B0 ((v, .scalar (boolW false)) :: l) J mc = liftStep enc g0 mc) :
    denote m ro call (.letBind v (.app fn [.var a, .var b]) (.cases v [(0, [], B0), (1, [], B1)] none)) l J mc
      = liftStep enc (if c then g1 else g0) mc := by
  have hk : ∀ z : MonoVal, look ((v, z) :: l) v = some z := fun z => by simp [look]
  rw [denote_let_val hr (fun _ _ _ e => by cases e)]
  simp only [M.bind, denote, denoteR, R.out, hk, scrutinee, alts_bool]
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
  rw [denote_let_total hr (fun s => ⟨_, _, rfl⟩)]
  refine bind_total (fun s => ⟨_, _, rfl⟩) (fun w mc' => ?_)
  simp only [denote, denoteR, Meaning.R.out, hk, scrutinee, denoteAlts, beq_self_eq_true, ↓reduceIte, bindL]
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
  rw [denote_let_total hr ht]
  refine bind_total ht (fun w mc' => ?_)
  simp only [denote, denoteR, Meaning.R.out, hk, scrutinee, denoteAlts, beq_self_eq_true, ↓reduceIte, bindL]
  exact h w mc'

theorem node_tail {v : MonoVar} {fn : Lean.Name} {args : List MonoAtom} {xs : List MonoVal}
    {act : SolanaM α} (hc : applyFn m ro call fn xs = liftStep enc act) (ha : atoms l args = some xs) :
    denote m ro call (.letBind v (.app fn args) (.ret v)) l J mc = liftStep enc act mc := by
  have hr : denoteRhs m ro call l (.app fn args) = liftStep enc act := by
    rw [rhs_app]
    simp only [ha]
    exact hc
  have hk : ∀ z : MonoVal, look ((v, z) :: l) v = some z := fun z => by simp [look]
  have ret : ∀ z mc', denote m ro call (.ret v) ((v, z) :: l) J mc' = some (z, mc') := fun z mc' => by
    simp only [denote, denoteR, R.out, hk, Option.map_some, Out.erase]
  rw [denote_let hr (fun _ _ mc' _ => ret _ mc')]
  unfold M.bind
  cases liftStep enc act mc with
  | none => rfl
  | some p => exact ret _ _

/-- An action that returns `()`, with the lowered value for it as its result. -/
theorem lift_unit {β : Type} (u : MonoVal) (act : SolanaM β) (mc : MonoMach) :
    liftStep (fun _ => u) act mc = liftStep (fun r => r) (act >>= fun _ => SolanaM.pure u) mc := by
  show _ = liftStep (fun r => r) (SolanaM.bind act fun _ => SolanaM.pure u) mc
  simp only [liftStep, SolanaM.bind]
  cases act (SvmState.ofMemMeta mc.mem mc.host)
  · rfl
  · rfl

theorem node_ret {v : MonoVar} {x : α} (h : look l v = some (.ctor 0 [enc x, .erased])) :
    denote m ro call (.ret v) l J mc = liftStep enc (SolanaM.pure x) mc := by
  simp only [denote, denoteR, R.out, h, liftStep, SolanaM.pure, SvmState.toMeta_ofMemMeta]
  rfl

/-- `sol_log_64_` followed by the success that the compiler builds after it. -/
theorem node_log {v : MonoVar} {args : List MonoAtom} {a b c d e : UInt64}
    (ha : atoms l args = some [.scalar a, .scalar b, .scalar c, .scalar d, .scalar e]) :
    denote m ro call (.letBind v (.externCall "sol_log_64_" args)
        (.letBind v (.ctor 0 [.erased, .erased]) (.ret v))) l J mc
      = liftStep (fun _ : Unit => .erased) (sysLog64 a b c d e) mc := by
  have h : evalAtoms ⟨look l, []⟩ args = atoms l args := atoms_eq (e := ⟨look l, []⟩) (l := l) rfl args
  have hr : denoteRhsR m ro call l (.externCall "sol_log_64_" args) mc
      = some (.done (.scalar 0) ⟨(sysLog64 a b c d e (SvmState.ofMemMeta mc.mem mc.host) |> fun
          | .ok _ s => s.mem
          | .err _ s => s.mem),
          (sysLog64 a b c d e (SvmState.ofMemMeta mc.mem mc.host) |> fun
          | .ok _ s => s.toMeta
          | .err _ s => s.toMeta)⟩) := by
    simp only [denoteRhsR, evalRhs, h, ha,
      refusal_other (show refusalSyms.contains "sol_log_64_" = false by decide)]
    rfl
  have hk : ∀ z : MonoVal, ∀ u : Vars, look ((v, z) :: u) v = some z := fun z u => by simp [look]
  simp only [denote, denoteR, R.out, R.bind, hr, rhsR_ctor, R.ofM, atoms, atom, hk, liftStep,
    Option.map_some, Out.erase]
  rfl

/-- `sol_log_64_` followed by the rest of the function. -/
theorem node_logThen {v x y : MonoVar} {args : List MonoAtom} {a b c d e : UInt64} {f : Unit → SolanaM α}
    {Rs : List (Nat × List MonoVar × MonoCode)}
    (ha : atoms l args = some [.scalar a, .scalar b, .scalar c, .scalar d, .scalar e])
    (h : ∀ mc', denote m ro call B
      ((y, .erased) :: (x, .erased) :: (v, .ctor 0 [.erased, .erased]) :: (v, .scalar 0) :: l) J mc'
        = liftStep enc (f ()) mc') :
    denote m ro call (.letBind v (.externCall "sol_log_64_" args)
        (.letBind v (.ctor 0 [.erased, .erased]) (.cases v ((0, [x, y], B) :: Rs) none))) l J mc
      = liftStep enc (SolanaM.bind (sysLog64 a b c d e) f) mc := by
  have hev : evalAtoms ⟨look l, []⟩ args = atoms l args := atoms_eq (e := ⟨look l, []⟩) (l := l) rfl args
  obtain ⟨s, hs⟩ : ∃ s, sysLog64 a b c d e (SvmState.ofMemMeta mc.mem mc.host) = .ok () s := ⟨_, rfl⟩
  have hsem : LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_log_64_" (a, b, c, d, e) mc.mem mc.host
      = some (0, s.mem, s.toMeta) := by
    cases hs
    rfl
  have hr : denoteRhsR m ro call l (.externCall "sol_log_64_" args) mc
      = some (.done (.scalar 0) ⟨s.mem, s.toMeta⟩) := by
    simp only [denoteRhsR, ha, refusal_other (show refusalSyms.contains "sol_log_64_" = false by decide),
      evalRhs, hev, sysArgs, hsem]
  have hk : ∀ z : MonoVal, ∀ u : Vars, look ((v, z) :: u) v = some z := fun z u => by simp [look]
  have hR : liftStep enc (SolanaM.bind (sysLog64 a b c d e) f) mc = liftStep enc (f ()) ⟨s.mem, s.toMeta⟩ := by
    simp only [liftStep, SolanaM.bind, hs, SvmState.ofMemMeta_toMeta]
  rw [hR, ← h ⟨s.mem, s.toMeta⟩]
  simp only [denote, denoteR, Meaning.R.out, R.bind, hr, rhsR_ctor, R.ofM, atoms, atom, hk, scrutinee,
    denoteAlts, beq_self_eq_true, ↓reduceIte, bindL, Option.map_some]

/-- `sol_log_compute_units_` followed by the success that the compiler builds after it. It takes no
    argument and changes neither memory nor the host state. -/
theorem node_logUnits {v : MonoVar} {args : List MonoAtom} (ha : atoms l args = some []) :
    denote m ro call (.letBind v (.externCall "sol_log_compute_units_" args)
        (.letBind v (.ctor 0 [.erased, .erased]) (.ret v))) l J mc
      = liftStep (fun _ : Unit => .erased) sysLogComputeUnits mc := by
  have h : evalAtoms ⟨look l, []⟩ args = atoms l args := atoms_eq (e := ⟨look l, []⟩) (l := l) rfl args
  have hr : denoteRhsR m ro call l (.externCall "sol_log_compute_units_" args) mc
      = some (.done (.scalar 0) ⟨(sysLogComputeUnits (SvmState.ofMemMeta mc.mem mc.host) |> fun
          | .ok _ s => s.mem
          | .err _ s => s.mem),
          (sysLogComputeUnits (SvmState.ofMemMeta mc.mem mc.host) |> fun
          | .ok _ s => s.toMeta
          | .err _ s => s.toMeta)⟩) := by
    simp only [denoteRhsR, evalRhs, h, ha,
      refusal_other (show refusalSyms.contains "sol_log_compute_units_" = false by decide)]
    rfl
  have hk : ∀ z : MonoVal, ∀ u : Vars, look ((v, z) :: u) v = some z := fun z u => by simp [look]
  simp only [denote, denoteR, R.out, R.bind, hr, rhsR_ctor, R.ofM, atoms, atom, hk, liftStep,
    Option.map_some, Out.erase]
  rfl

/-- `sol_log_compute_units_` followed by the rest of the function. -/
theorem node_logUnitsThen {v x y : MonoVar} {args : List MonoAtom} {f : Unit → SolanaM α}
    {Rs : List (Nat × List MonoVar × MonoCode)}
    (ha : atoms l args = some [])
    (h : ∀ mc', denote m ro call B
      ((y, .erased) :: (x, .erased) :: (v, .ctor 0 [.erased, .erased]) :: (v, .scalar 0) :: l) J mc'
        = liftStep enc (f ()) mc') :
    denote m ro call (.letBind v (.externCall "sol_log_compute_units_" args)
        (.letBind v (.ctor 0 [.erased, .erased]) (.cases v ((0, [x, y], B) :: Rs) none))) l J mc
      = liftStep enc (SolanaM.bind sysLogComputeUnits f) mc := by
  have hev : evalAtoms ⟨look l, []⟩ args = atoms l args := atoms_eq (e := ⟨look l, []⟩) (l := l) rfl args
  obtain ⟨s, hs⟩ : ∃ s, sysLogComputeUnits (SvmState.ofMemMeta mc.mem mc.host) = .ok () s := ⟨_, rfl⟩
  have hsem : LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_log_compute_units_" (0, 0, 0, 0, 0)
      mc.mem mc.host = some (0, s.mem, s.toMeta) := by
    cases hs
    rfl
  have hr : denoteRhsR m ro call l (.externCall "sol_log_compute_units_" args) mc
      = some (.done (.scalar 0) ⟨s.mem, s.toMeta⟩) := by
    simp only [denoteRhsR, ha, refusal_other (show refusalSyms.contains "sol_log_compute_units_" = false by decide),
      evalRhs, hev, sysArgs, hsem]
  have hk : ∀ z : MonoVal, ∀ u : Vars, look ((v, z) :: u) v = some z := fun z u => by simp [look]
  have hR : liftStep enc (SolanaM.bind sysLogComputeUnits f) mc = liftStep enc (f ()) ⟨s.mem, s.toMeta⟩ := by
    simp only [liftStep, SolanaM.bind, hs, SvmState.ofMemMeta_toMeta]
  rw [hR, ← h ⟨s.mem, s.toMeta⟩]
  simp only [denote, denoteR, Meaning.R.out, R.bind, hr, rhsR_ctor, R.ofM, atoms, atom, hk, scrutinee,
    denoteAlts, beq_self_eq_true, ↓reduceIte, bindL, Option.map_some]

/-- A unit-returning syscall that can refuse, as the last statement. The syscall the source refuses
    is one the machine traps on. -/
theorem node_unitRefusal {sym : String} {act : SolanaM Unit}
    {args : List MonoAtom} {xs : List MonoVal} {t : UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
    (hargs : sysArgs xs = some t)
    (href : ∀ (mc : MonoMach), refusal sym xs mc
      = match act (SvmState.ofMemMeta mc.mem mc.host) with
      | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
      | .ok _ _ => none)
    (hsem : ∀ (mc : MonoMach),
      LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call sym t mc.mem mc.host
      = match act (SvmState.ofMemMeta mc.mem mc.host) with
      | .ok () s => some (0, s.mem, s.toMeta)
      | .err _ _ => none)
    {v : MonoVar} (ha : atoms l args = some xs) :
    denote m ro call (.letBind v (.externCall sym args)
        (.letBind v (.ctor 0 [.erased, .erased]) (.ret v))) l J mc
      = liftStep (fun _ : Unit => .erased) act mc := by
  have hev : evalAtoms ⟨look l, []⟩ args = atoms l args := atoms_eq (e := ⟨look l, []⟩) (l := l) rfl args
  have hk : ∀ z : MonoVal, ∀ u : Vars, look ((v, z) :: u) v = some z := fun z u => by simp [look]
  have href := href mc
  have hsem := hsem mc
  cases hs : act (SvmState.ofMemMeta mc.mem mc.host) with
  | err c s =>
    rw [hs] at href
    have hr : denoteRhsR m ro call l (.externCall sym args) mc = some (.refused c ⟨s.mem, s.toMeta⟩) := by
      simp only [denoteRhsR, ha, href]
    simp only [denote, denoteR, Meaning.R.out, R.bind, hr, liftStep, hs, Option.map_some, Out.erase]
  | ok u s =>
    rw [hs] at href hsem
    have hr : denoteRhsR m ro call l (.externCall sym args) mc
        = some (.done (.scalar 0) ⟨s.mem, s.toMeta⟩) := by
      simp only [denoteRhsR, ha, href, evalRhs, hev, hargs, hsem]
    simp only [denote, denoteR, Meaning.R.out, R.bind, hr, rhsR_ctor, R.ofM, atoms, atom, hk, liftStep, hs,
      Option.map_some, Out.erase]

/-- A unit-returning syscall that can refuse, followed by the rest of the function. -/
theorem node_unitRefusalThen {sym : String} {act : SolanaM Unit}
    {args : List MonoAtom} {xs : List MonoVal} {t : UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
    (hargs : sysArgs xs = some t)
    (href : ∀ (mc : MonoMach), refusal sym xs mc
      = match act (SvmState.ofMemMeta mc.mem mc.host) with
      | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
      | .ok _ _ => none)
    (hsem : ∀ (mc : MonoMach),
      LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call sym t mc.mem mc.host
      = match act (SvmState.ofMemMeta mc.mem mc.host) with
      | .ok () s => some (0, s.mem, s.toMeta)
      | .err _ _ => none)
    {v x y : MonoVar} {f : Unit → SolanaM α}
    {Rs : List (Nat × List MonoVar × MonoCode)} (ha : atoms l args = some xs)
    (h : ∀ mc', denote m ro call B
      ((y, .erased) :: (x, .erased) :: (v, .ctor 0 [.erased, .erased]) :: (v, .scalar 0) :: l) J mc'
        = liftStep enc (f ()) mc') :
    denote m ro call (.letBind v (.externCall sym args)
        (.letBind v (.ctor 0 [.erased, .erased]) (.cases v ((0, [x, y], B) :: Rs) none))) l J mc
      = liftStep enc (SolanaM.bind act f) mc := by
  have hev : evalAtoms ⟨look l, []⟩ args = atoms l args := atoms_eq (e := ⟨look l, []⟩) (l := l) rfl args
  have hk : ∀ z : MonoVal, ∀ u : Vars, look ((v, z) :: u) v = some z := fun z u => by simp [look]
  have href := href mc
  have hsem := hsem mc
  cases hs : act (SvmState.ofMemMeta mc.mem mc.host) with
  | err c s =>
    rw [hs] at href
    have hr : denoteRhsR m ro call l (.externCall sym args) mc = some (.refused c ⟨s.mem, s.toMeta⟩) := by
      simp only [denoteRhsR, ha, href]
    simp only [denote, denoteR, Meaning.R.out, R.bind, hr, liftStep, SolanaM.bind, hs, Option.map_some,
      Out.erase]
  | ok u s =>
    rw [hs] at href hsem
    have hr : denoteRhsR m ro call l (.externCall sym args) mc
        = some (.done (.scalar 0) ⟨s.mem, s.toMeta⟩) := by
      simp only [denoteRhsR, ha, href, evalRhs, hev, hargs, hsem]
    have h' := h ⟨s.mem, s.toMeta⟩
    have hR : liftStep enc (SolanaM.bind act f) mc = liftStep enc (f ()) ⟨s.mem, s.toMeta⟩ := by
      simp only [liftStep, SolanaM.bind, hs, SvmState.ofMemMeta_toMeta]
    rw [hR, ← h']
    simp only [denote, denoteR, Meaning.R.out, R.bind, hr, rhsR_ctor, R.ofM, atoms, atom, hk, scrutinee,
      denoteAlts, beq_self_eq_true, ↓reduceIte, bindL, Option.map_some]

theorem memcpy_refusal (dst src len : UInt64) (mc : MonoMach) :
    refusal "sol_memcpy_" [.scalar dst, .scalar src, .scalar len] mc
      = match sysMemcpy dst src len (SvmState.ofMemMeta mc.mem mc.host) with
      | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
      | .ok _ _ => none := by
  have hl : refusalSyms.contains "sol_memcpy_" = true := by decide
  simp only [refusal, hl, Bool.true_eq_false, ite_false]
  rfl

theorem memcpy_call (dst src len : UInt64) (mc : MonoMach) :
    LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_memcpy_" (dst, src, len, 0, 0) mc.mem mc.host
      = match sysMemcpy dst src len (SvmState.ofMemMeta mc.mem mc.host) with
      | .ok () s => some (0, s.mem, s.toMeta)
      | .err _ _ => none := rfl

theorem memset_refusal (dst val len : UInt64) (mc : MonoMach) :
    refusal "sol_memset_" [.scalar dst, .scalar val, .scalar len] mc
      = match sysMemset dst val len (SvmState.ofMemMeta mc.mem mc.host) with
      | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
      | .ok _ _ => none := by
  have hl : refusalSyms.contains "sol_memset_" = true := by decide
  simp only [refusal, hl, Bool.true_eq_false, ite_false]
  rfl

theorem memset_call (dst val len : UInt64) (mc : MonoMach) :
    LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_memset_" (dst, val, len, 0, 0) mc.mem mc.host
      = match sysMemset dst val len (SvmState.ofMemMeta mc.mem mc.host) with
      | .ok () s => some (0, s.mem, s.toMeta)
      | .err _ _ => none := rfl

theorem memcmp_refusal (a b len res : UInt64) (mc : MonoMach) :
    refusal "sol_memcmp_" [.scalar a, .scalar b, .scalar len, .scalar res] mc
      = match sysMemcmp a b len res (SvmState.ofMemMeta mc.mem mc.host) with
      | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
      | .ok _ _ => none := by
  have hl : refusalSyms.contains "sol_memcmp_" = true := by decide
  simp only [refusal, hl, Bool.true_eq_false, ite_false]
  rfl

theorem memcmp_call (a b len res : UInt64) (mc : MonoMach) :
    LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_memcmp_" (a, b, len, res, 0) mc.mem mc.host
      = match sysMemcmp a b len res (SvmState.ofMemMeta mc.mem mc.host) with
      | .ok () s => some (0, s.mem, s.toMeta)
      | .err _ _ => none := rfl

/-- `sol_set_return_data` as the last statement: the syscall the source refuses is one the machine
    traps on. -/
theorem node_returnData {v : MonoVar} {args : List MonoAtom} {p len : UInt64}
    (ha : atoms l args = some [.scalar p, .scalar len]) :
    denote m ro call (.letBind v (.externCall "sol_set_return_data" args)
        (.letBind v (.ctor 0 [.erased, .erased]) (.ret v))) l J mc
      = liftStep (fun _ : Unit => .erased) (sysSetReturnData p len) mc := by
  have h : evalAtoms ⟨look l, []⟩ args = atoms l args := atoms_eq (e := ⟨look l, []⟩) (l := l) rfl args
  have hk : ∀ z : MonoVal, ∀ u : Vars, look ((v, z) :: u) v = some z := fun z u => by simp [look]
  cases hs : sysSetReturnData p len (SvmState.ofMemMeta mc.mem mc.host) with
  | err c s =>
    have hr : denoteRhsR m ro call l (.externCall "sol_set_return_data" args) mc
        = some (.refused c ⟨s.mem, s.toMeta⟩) := by
      have hl : refusalSyms.contains "sol_set_return_data" = true := by decide
      simp only [denoteRhsR, Bool.true_eq_false, ite_false, ha, refusal, hl, hs]
    simp only [denote, denoteR, Meaning.R.out, R.bind, hr, liftStep, hs, Option.map_some, Out.erase]
  | ok u s =>
    have hr : denoteRhsR m ro call l (.externCall "sol_set_return_data" args) mc
        = some (.done (.scalar 0) ⟨s.mem, s.toMeta⟩) := by
      have hsem : LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_set_return_data" (p, len, 0, 0, 0)
          mc.mem mc.host = some (0, s.mem, s.toMeta) := by
        simp only [LeanSVM.Compiler.CompileProofs.solanaSyscallSem, hs]
      have hl : refusalSyms.contains "sol_set_return_data" = true := by decide
      simp only [denoteRhsR, Bool.true_eq_false, ite_false, ha, refusal, hl, hs, evalRhs, h, sysArgs, hsem]
    simp only [denote, denoteR, Meaning.R.out, R.bind, hr, rhsR_ctor, R.ofM, atoms, atom, hk, liftStep, hs,
      Option.map_some, Out.erase]

/-- A syscall that answers a word, with the success that the compiler builds after it. The syscall the source refuses
is one the machine traps on. -/
theorem node_answer {sym : String} {act : SolanaM UInt64}
    {args : List MonoAtom} {xs : List MonoVal} {t : UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
    (hargs : sysArgs xs = some t)
    (href : ∀ (mc : MonoMach), refusal sym xs mc
      = match act (SvmState.ofMemMeta mc.mem mc.host) with
      | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
      | .ok _ _ => none)
    (hsem : ∀ (mc : MonoMach),
      LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call sym t mc.mem mc.host
      = match act (SvmState.ofMemMeta mc.mem mc.host) with
      | .ok w s => some (w, s.mem, s.toMeta)
      | .err _ _ => none)
    {v x y : MonoVar} {f : UInt64 → SolanaM α}
    {Rs : List (Nat × List MonoVar × MonoCode)} (ha : atoms l args = some xs)
    (h : ∀ w mc', denote m ro call B
      ((y, .erased) :: (x, .scalar w) :: (v, .ctor 0 [.scalar w, .erased]) :: (v, .scalar w) :: l) J mc'
        = liftStep enc (f w) mc') :
    denote m ro call (.letBind v (.externCall sym args)
        (.letBind v (.ctor 0 [.var v, .erased]) (.cases v ((0, [x, y], B) :: Rs) none))) l J mc
      = liftStep enc (SolanaM.bind act f) mc := by
  have hev : evalAtoms ⟨look l, []⟩ args = atoms l args := atoms_eq (e := ⟨look l, []⟩) (l := l) rfl args
  have hk : ∀ z : MonoVal, ∀ u : Vars, look ((v, z) :: u) v = some z := fun z u => by simp [look]
  have href := href mc
  have hsem := hsem mc
  cases hs : act (SvmState.ofMemMeta mc.mem mc.host) with
  | err c s =>
    rw [hs] at href
    have hr : denoteRhsR m ro call l (.externCall sym args) mc = some (.refused c ⟨s.mem, s.toMeta⟩) := by
      simp only [denoteRhsR, ha, href]
    simp only [denote, denoteR, Meaning.R.out, R.bind, hr, liftStep, SolanaM.bind, hs, Option.map_some,
      Out.erase]
  | ok w s =>
    rw [hs] at href hsem
    have hr : denoteRhsR m ro call l (.externCall sym args) mc
        = some (.done (.scalar w) ⟨s.mem, s.toMeta⟩) := by
      simp only [denoteRhsR, ha, href, evalRhs, hev, hargs, hsem]
    have h' := h w ⟨s.mem, s.toMeta⟩
    have hR : liftStep enc (SolanaM.bind act f) mc = liftStep enc (f w) ⟨s.mem, s.toMeta⟩ := by
      simp only [liftStep, SolanaM.bind, hs, SvmState.ofMemMeta_toMeta]
    rw [hR, ← h']
    simp only [denote, denoteR, Meaning.R.out, R.bind, hr, rhsR_ctor, R.ofM, atoms, atom, hk, scrutinee,
      denoteAlts, beq_self_eq_true, ↓reduceIte, bindL, Option.map_some]

/-- `node_answer` for a syscall that writes a sysvar to an address. -/
theorem node_sysvar {sym : String} {act : UInt64 → SolanaM UInt64}
    (href : ∀ (p : UInt64) (mc : MonoMach), refusal sym [.scalar p] mc
      = match act p (SvmState.ofMemMeta mc.mem mc.host) with
      | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
      | .ok _ _ => none)
    (hsem : ∀ (p : UInt64) (mc : MonoMach),
      LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call sym (p, 0, 0, 0, 0) mc.mem mc.host
      = match act p (SvmState.ofMemMeta mc.mem mc.host) with
      | .ok w s => some (w, s.mem, s.toMeta)
      | .err _ _ => none)
    {v x y : MonoVar} {a : MonoAtom} {p : UInt64} {f : UInt64 → SolanaM α}
    {Rs : List (Nat × List MonoVar × MonoCode)} (ha : atoms l [a] = some [.scalar p])
    (h : ∀ w mc', denote m ro call B
      ((y, .erased) :: (x, .scalar w) :: (v, .ctor 0 [.scalar w, .erased]) :: (v, .scalar w) :: l) J mc'
        = liftStep enc (f w) mc') :
    denote m ro call (.letBind v (.externCall sym [a])
        (.letBind v (.ctor 0 [.var v, .erased]) (.cases v ((0, [x, y], B) :: Rs) none))) l J mc
      = liftStep enc (SolanaM.bind (act p) f) mc :=
  node_answer (act := act p) (t := (p, 0, 0, 0, 0)) rfl (href p) (hsem p) ha h

/-- A call: `sol_invoke_signed_c`, with the success that the compiler builds after it. The call the source refuses
is one the machine traps on. -/
theorem node_invoke {v x y : MonoVar} {a b c d e : MonoAtom} {ix infos n seeds k : UInt64}
    {f : UInt64 → SolanaM α} {Rs : List (Nat × List MonoVar × MonoCode)}
    (ha : atoms l [a, b, c, d, e] = some [.scalar ix, .scalar infos, .scalar n, .scalar seeds, .scalar k])
    (h : ∀ w mc', denote m ro call B
      ((y, .erased) :: (x, .scalar w) :: (v, .ctor 0 [.scalar w, .erased]) :: (v, .scalar w) :: l) J mc'
        = liftStep enc (f w) mc') :
    denote m ro call (.letBind v (.externCall "sol_invoke_signed_c" [a, b, c, d, e])
        (.letBind v (.ctor 0 [.var v, .erased]) (.cases v ((0, [x, y], B) :: Rs) none))) l J mc
      = liftStep enc (SolanaM.bind (sysInvokeSignedC ix infos n seeds k) f) mc := by
  have hev : evalAtoms ⟨look l, []⟩ [a, b, c, d, e] = atoms l [a, b, c, d, e] :=
    atoms_eq (e := ⟨look l, []⟩) (l := l) rfl _
  have hk : ∀ z : MonoVal, ∀ u : Vars, look ((v, z) :: u) v = some z := fun z u => by simp [look]
  have href : refusal "sol_invoke_signed_c"
      [.scalar ix, .scalar infos, .scalar n, .scalar seeds, .scalar k] mc
      = match sysInvokeSignedC ix infos n seeds k (SvmState.ofMemMeta mc.mem mc.host) with
        | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
        | .ok _ _ => none := rfl
  have hsem : LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_invoke_signed_c"
      (ix, infos, n, seeds, k) mc.mem mc.host
      = match sysInvokeSignedC ix infos n seeds k (SvmState.ofMemMeta mc.mem mc.host) with
        | .ok w s => some (w, s.mem, s.toMeta)
        | .err _ _ => none := rfl
  cases hs : sysInvokeSignedC ix infos n seeds k (SvmState.ofMemMeta mc.mem mc.host) with
  | err code s =>
    rw [hs] at href
    have hr : denoteRhsR m ro call l (.externCall "sol_invoke_signed_c" [a, b, c, d, e]) mc
        = some (.refused code ⟨s.mem, s.toMeta⟩) := by
      simp only [denoteRhsR, ha, href]
    simp only [denote, denoteR, Meaning.R.out, R.bind, hr, liftStep, SolanaM.bind, hs, Option.map_some,
      Out.erase]
  | ok w s =>
    rw [hs] at href hsem
    have hr : denoteRhsR m ro call l (.externCall "sol_invoke_signed_c" [a, b, c, d, e]) mc
        = some (.done (.scalar w) ⟨s.mem, s.toMeta⟩) := by
      simp only [denoteRhsR, ha, href, evalRhs, hev, sysArgs, hsem]
    have h' := h w ⟨s.mem, s.toMeta⟩
    have hR : liftStep enc (SolanaM.bind (sysInvokeSignedC ix infos n seeds k) f) mc
        = liftStep enc (f w) ⟨s.mem, s.toMeta⟩ := by
      simp only [liftStep, SolanaM.bind, hs, SvmState.ofMemMeta_toMeta]
    rw [hR, ← h']
    simp only [denote, denoteR, Meaning.R.out, R.bind, hr, rhsR_ctor, R.ofM, atoms, atom, hk, scrutinee,
      denoteAlts, beq_self_eq_true, ↓reduceIte, bindL, Option.map_some]

theorem clock_refusal (p : UInt64) (mc : MonoMach) : refusal "sol_get_clock_sysvar" [.scalar p] mc
    = match sysGetClock p (SvmState.ofMemMeta mc.mem mc.host) with
      | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
      | .ok _ _ => none := rfl

theorem rent_refusal (p : UInt64) (mc : MonoMach) : refusal "sol_get_rent_sysvar" [.scalar p] mc
    = match sysGetRent p (SvmState.ofMemMeta mc.mem mc.host) with
      | .err c s => some (c, ⟨s.mem, s.toMeta⟩)
      | .ok _ _ => none := rfl

theorem clock_call (p : UInt64) (mc : MonoMach) :
    LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_get_clock_sysvar" (p, 0, 0, 0, 0) mc.mem mc.host
      = match sysGetClock p (SvmState.ofMemMeta mc.mem mc.host) with
      | .ok w s => some (w, s.mem, s.toMeta)
      | .err _ _ => none := rfl

theorem rent_call (p : UInt64) (mc : MonoMach) :
    LeanSVM.Compiler.CompileProofs.solanaSyscallSem.call "sol_get_rent_sysvar" (p, 0, 0, 0, 0) mc.mem mc.host
      = match sysGetRent p (SvmState.ofMemMeta mc.mem mc.host) with
      | .ok w s => some (w, s.mem, s.toMeta)
      | .err _ _ => none := rfl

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
    {others : List (Nat × List MonoVar × MonoCode)}
    {r : Option (MonoVal × MonoMach)} (hv : look l v = some (.ctor tag xs)) (hb : bindL l ps xs = some l')
    (h : denote m ro call B l' J mc = r) :
    denote m ro call (.cases v ((tag, ps, B) :: others) none) l J mc = r := by
  simp only [denote, denoteR, R.out, hv, scrutinee, denoteAlts, beq_self_eq_true, ↓reduceIte, hb]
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

/-- The `Bool` that a lowered value stands for: a literal is a constructor, what the program computed
is a scalar. -/
def flag (o : Option MonoVal) : Option Bool :=
  match o.bind scrutinee with
  | some (0, []) => some false
  | some (1, []) => some true
  | _ => none

theorem flag_of {x : MonoVal} {b : Bool} (h : scrutinee x = some (b.toNat, [])) : flag (some x) = some b := by
  simp only [flag, Option.bind_some, h]
  cases b
  · rfl
  · rfl

theorem flag_bool (b : Bool) : flag (some (.scalar (boolW b))) = some b := by
  cases b
  · rfl
  · rfl

/-- The `Bool` that a function of the table takes from its argument. -/
def isTrue (x : MonoVal) : Bool := flag (some x) == some true

theorem isTrue_of {x : MonoVal} {b : Bool} (h : flag (some x) = some b) : isTrue x = b := by
  rw [isTrue, h]
  cases b
  · rfl
  · rfl

/-- The case that a match on such a value takes. -/
theorem scrutinee_of {x : MonoVal} {b : Bool} (h : flag (some x) = some b) :
    scrutinee x = some ((boolW b).toNat, []) := by
  simp only [flag, Option.bind_some] at h
  split at h
  · rename_i e
    cases h
    exact e
  · rename_i e
    cases h
    exact e
  · cases h

theorem node_ifFlag {v : MonoVar} {x : MonoVal} {b : Bool} {g1 g0 : SolanaM α} (hx : look l v = some x)
    (hb : flag (some x) = some b)
    (h1 : b = true → denote m ro call B1 l J mc = liftStep enc g1 mc)
    (h0 : ¬b = true → denote m ro call B0 l J mc = liftStep enc g0 mc) :
    denote m ro call (.cases v [(0, [], B0), (1, [], B1)] none) l J mc
      = liftStep enc (if b = true then g1 else g0) mc := by
  have hs := scrutinee_of hb
  simp only [denote, denoteR, R.out, hx, hs, alts_bool]
  cases b
  · exact h0 Bool.false_ne_true
  · exact h1 rfl

theorem node_ifFlagPure {β : Type} {f : β → MonoVal} {v : MonoVar} {x : MonoVal} {b : Bool} {g1 g0 : β}
    (hx : look l v = some x) (hb : flag (some x) = some b)
    (h1 : b = true → denote m ro call B1 l J mc = pureStep f g1 mc)
    (h0 : ¬b = true → denote m ro call B0 l J mc = pureStep f g0 mc) :
    denote m ro call (.cases v [(0, [], B0), (1, [], B1)] none) l J mc
      = pureStep f (if b = true then g1 else g0) mc := by
  have hs := scrutinee_of hb
  simp only [denote, denoteR, R.out, hx, hs, alts_bool]
  cases b
  · exact h0 Bool.false_ne_true
  · exact h1 rfl

/-! ### Join points -/

/-- What `denote` makes of a join point. -/
def joinOf (m : MonoProgram) (ro : MonoRodata) (call : Calls) (l : Vars) (ps : List MonoVar) (jb : MonoCode)
    (J : Jps) : List MonoVal → R := fun args mc =>
  match bindL l ps args with
  | some l' => denoteR m ro call jb l' J mc
  | none => none

/-- The code of a join point under the name it has as a block. The two are compared alone: together with the
variables the unifier runs the code. -/
theorem join_code {code code' : MonoCode} {J : Jps} {r : Option (MonoVal × MonoMach)} (hc : code = code')
    (h : denote m ro call code' l J mc = r) : R.out (fun mc => denoteR m ro call code l J mc) mc = r := by
  subst hc
  exact h

theorem node_jp {j : MonoVar} {ps : List MonoVar} {jb : MonoCode} {r : Option (MonoVal × MonoMach)}
    (h : ∀ g, g = joinOf m ro call l ps jb J → denote m ro call B l ((j, g) :: J) mc = r) :
    denote m ro call (.jp j ps jb B) l J mc = r := by
  exact h _ rfl

theorem node_jmp {j : MonoVar} {args : List MonoAtom} {xs : List MonoVal} {g : List MonoVal → R}
    {r : Option (MonoVal × MonoMach)} (hj : lookupJ J j = some g) (ha : atoms l args = some xs)
    (h : (g xs).out mc = r) : denote m ro call (.jmp j args) l J mc = r := by
  simp only [denote, denoteR, R.out, hj, ha]
  exact h

theorem atoms_erased {as : List MonoAtom} {xs : List MonoVal} (hs : atoms l as = some xs) :
    atoms l (.erased :: as) = some (.erased :: xs) := by
  simp only [atoms, atom, hs]

/-- A join that is known outside another one is known inside it. -/
theorem join_cons {j k : MonoVar} {g : List MonoVal → R} {P : (List MonoVal → R) → Prop}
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
  have pass : ∀ (c : UInt64) mc', denote m ro call (.cases v [(0, [x, y], B),
        (1, [x, y], .letBind z (.ctor 1 [.var x, .var y]) (.ret z))] none)
        ((v, .ctor 1 [.scalar c, .erased]) :: l) J mc' = some (.ctor 1 [.scalar c, .erased], mc') := fun c mc' => by
    simp [denote, denoteR, R.out, R.bind, rhsR_ctor, R.ofM, scrutinee, denoteAlts, bindL, atoms, atom, look,
      hxy, Out.erase]
  rw [denote_let hr (fun _ c mc' _ => pass c mc')]
  refine bind_liftStep (fun w mc' => ?_) pass
  simp only [denote, denoteR, R.out, hk, scrutinee, denoteAlts, beq_self_eq_true, ↓reduceIte, bindL]
  exact h w mc'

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
  have pass : ∀ (c : UInt64) mc', denote m ro call (.cases v [(0, [x, y], B), (1, [x, y], .ret v)] none)
        ((v, .ctor 1 [.scalar c, .erased]) :: l) J mc' = some (.ctor 1 [.scalar c, .erased], mc') := fun c mc' => by
    simp [denote, denoteR, R.out, scrutinee, denoteAlts, bindL, look, hx.symm, hy.symm, Out.erase]
  rw [denote_let hr (fun _ c mc' _ => pass c mc')]
  refine bind_liftStep (fun w mc' => ?_) pass
  simp only [denote, denoteR, R.out, hk, scrutinee, denoteAlts, beq_self_eq_true, ↓reduceIte, bindL]
  exact h w mc'

/-- A call whose whole result is passed to a join point, which passes on its error. -/
theorem node_callJmp {v j : MonoVar} {fn : Lean.Name} {args as : List MonoAtom} {xs : List MonoVal}
    {β : Type} {enc' : β → MonoVal} {act : SolanaM β} {f : β → SolanaM α} {g : List MonoVal → R}
    (hc : applyFn m ro call fn xs = liftStep enc' act) (ha : atoms l args = some xs) (hj : lookupJ J j = some g)
    (h : ∀ w mc', ∃ ys, atoms ((v, .ctor 0 [enc' w, .erased]) :: l) as = some ys ∧
      (g ys).out mc' = liftStep enc (f w) mc')
    (he : ∀ c mc', ∃ ys, atoms ((v, .ctor 1 [.scalar c, .erased]) :: l) as = some ys ∧
      (g ys).out mc' = some (.ctor 1 [.scalar c, .erased], mc')) :
    denote m ro call (.letBind v (.app fn args) (.jmp j as)) l J mc = liftStep enc (SolanaM.bind act f) mc := by
  have hr : denoteRhs m ro call l (.app fn args) = liftStep enc' act := by
    rw [rhs_app]
    simp only [ha]
    exact hc
  have pass : ∀ (c : UInt64) mc', denote m ro call (.jmp j as) ((v, .ctor 1 [.scalar c, .erased]) :: l) J mc'
      = some (.ctor 1 [.scalar c, .erased], mc') := fun c mc' => by
    obtain ⟨ys, hy, hg⟩ := he c mc'
    exact node_jmp hj hy hg
  rw [denote_let hr (fun _ c mc' _ => pass c mc')]
  refine bind_liftStep (fun w mc' => ?_) pass
  obtain ⟨ys, hy, hg⟩ := h w mc'
  exact node_jmp hj hy hg

/-- What such a join point does with an error. -/
theorem join_error {ps : List MonoVar} {args : List MonoVal} {l' : Vars} {r x y z : MonoVar} {c : UInt64}
    {A : Nat × List MonoVar × MonoCode} (hb : bindL l ps args = some l')
    (hr : look l' r = some (.ctor 1 [.scalar c, .erased])) (h : A.1 = 0 ∧ x ≠ y) :
    (joinOf m ro call l ps (.cases r [A, (1, [x, y], .letBind z (.ctor 1 [.var x, .var y]) (.ret z))] none) J
      args).out mc = some (.ctor 1 [.scalar c, .erased], mc) := by
  obtain ⟨tag, qs, B⟩ := A
  obtain ⟨rfl, hxy⟩ := h
  simp [joinOf, hb, denoteR, denoteRhsR, evalRhs, evalAtoms, evalAtom, R.out, R.bind, hr, scrutinee, denoteAlts, bindL,
    look, hxy, Out.erase]

/-- A failure with a given code as the function's result. -/
theorem node_fail {w a st : MonoVar} {c : UInt64} (ha : look l a = some (.scalar c))
    (hs : look l st = some .erased) :
    denote m ro call (.letBind w (.ctor 1 [.var a, .var st]) (.ret w)) l J mc
      = liftStep enc (SolanaM.fail c) mc := by
  have hk : ∀ z : MonoVal, look ((w, z) :: l) w = some z := fun z => by simp [look]
  simp only [denote, denoteR, R.out, R.bind, rhsR_ctor, R.ofM, atoms, atom, ha, hs, hk, liftStep, SolanaM.fail,
    SvmState.toMeta_ofMemMeta, Option.map_some, Out.erase]
  rfl

/-- A success as the function's result. -/
theorem node_ok {w a st : MonoVar} {x : α} (ha : look l a = some (enc x))
    (hs : look l st = some .erased) :
    denote m ro call (.letBind w (.ctor 0 [.var a, .var st]) (.ret w)) l J mc
      = liftStep enc (SolanaM.pure x) mc := by
  have hk : ∀ z : MonoVal, look ((w, z) :: l) w = some z := fun z => by simp [look]
  simp only [denote, denoteR, R.out, R.bind, rhsR_ctor, R.ofM, atoms, atom, ha, hs, hk, liftStep, SolanaM.pure,
    SvmState.toMeta_ofMemMeta, Option.map_some, Out.erase]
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
  rw [denote_let_val hr (fun _ _ _ e => by cases e)]
  exact node_ok (enc := id) (J := J) hv hs

end Nodes

end LeanSVM.Compiler.Meaning
