import LeanSVM.Compiler.FrontendDischarge
import LeanSVM.Compiler.MeaningSdk
import LeanSVM.Compiler.MeaningOrder
import LeanSVM.Compiler.MeaningZero
import LeanSVM.Verify.DslEvent

/-!
The generated function has the shape of the lowered code; a program's own `def` is written with
`require`, account views and `storeU64`. `svm_same` compares the two block by block (lean-svm#173).
-/

set_option autoImplicit false

initialize Lean.registerTraceClass `svm.same
initialize Lean.registerTraceClass `svm.same.ring
initialize Lean.registerTraceClass `svm.same.refused

/-- For tests only: `svm_same` leaves out its first attempt, the plain joins, and does the function with all joins at
once. So a test can state what a rule of the second attempt makes of a function that the plain joins prove too. -/
register_option svm_same.skipPlain : Bool := {
  defValue := false
  descr := "for tests only: svm_same leaves out its first attempt, with the plain joins" }

/-- How many statements of a block `svm_same` proves at the same time. The proof is the same for every number. -/
register_option svm_same.threads : Nat := {
  defValue := 1
  descr := "svm_same: how many statements of a block are proved at the same time. More of them take less time on a \
    function with many statements and more memory; the proof is the same." }

register_option svm_same.segmentJoin : Nat := {
  defValue := 0
  descr := "svm_same: in `svm_segment`, stop also before a join of this many jumps or more where the segment has \
    proved a statement, so that a large join starts a segment of its own. 0 for none. A join that comes first in a \
    segment is made there." }

register_option svm_same.segment : Nat := {
  defValue := 0
  descr := "svm_same: the most statements that one process proves, or 0 for no limit. A count, so that it is reached \
    at the same place for every number of threads. `svm_segment` stops before the next join or batch of statements once it is reached, and `svm_same` fails there, and \
    says so." }

register_option svm_same.attempt : Nat := {
  defValue := 0
  descr := "svm_segment: which attempt the segments of a proof are made with: 0 the plain one, 1 with every passed \
    condition split, 2 with all joins. The same for all segments of one proof." }

namespace LeanSVM.Compiler.Meaning

/-- Every word is at most the largest one. -/
theorem le_u64Max (a : UInt64) : (a ≤ 18446744073709551615) = True :=
  eq_true (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt_succ a.toNat_lt))

theorem src_bind_assoc {α β γ : Type} (x : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) :
    (x >>= f) >>= g = x >>= fun a => f a >>= g := by
  funext s
  show SolanaM.bind (SolanaM.bind x f) g s = SolanaM.bind x (fun a => SolanaM.bind (f a) g) s
  unfold SolanaM.bind
  cases x s <;> rfl

/-! These three are not proved by `rfl` alone: `simp` would leave such a step out of the proof, and the kernel
would run both programs to compare them. -/

theorem src_pure_bind {α β : Type} (a : α) (f : α → SolanaM β) : (Pure.pure a : SolanaM α) >>= f = f a := by
  funext s
  rfl

theorem src_pure_bind' {α β : Type} (a : α) (f : α → SolanaM β) : SolanaM.pure a >>= f = f a := by
  funext s
  rfl

theorem src_fail_bind {α β : Type} (c : UInt64) (f : α → SolanaM β) :
    (SolanaM.fail c : SolanaM α) >>= f = SolanaM.fail c := by
  funext s
  rfl

theorem src_ite_bind {α β : Type} (c : Prop) [Decidable c] (x y : SolanaM α) (f : α → SolanaM β) :
    (if c then x else y) >>= f = if c then x >>= f else y >>= f := by split <;> rfl

-- What follows an `if` is written into its branches. A branch that only fails does not go on, so it is written
-- without it, and what follows stays written once.
theorem src_ite_bind_arms {α β : Type} (c : Prop) [Decidable c] (x y : SolanaM α) (x' y' : SolanaM β)
    (f : α → SolanaM β) (hx : x >>= f = x') (hy : y >>= f = y') :
    (if c then x else y) >>= f = if c then x' else y' := by
  split
  next => exact hx
  next => exact hy

theorem src_bind_fails {α β γ : Type} (x : SolanaM α) (g : α → SolanaM β) (g' : α → SolanaM γ) (f : β → SolanaM γ)
    (h : ∀ a, g a >>= f = g' a) : (x >>= g) >>= f = x >>= g' := by
  rw [src_bind_assoc]
  exact congrArg (x >>= ·) (funext h)

theorem src_fail_bind_bind {α β γ : Type} (n : UInt64) (g : α → SolanaM β) (f : β → SolanaM γ) :
    ((SolanaM.fail n : SolanaM α) >>= g) >>= f = SolanaM.fail n := by
  rw [src_fail_bind, src_fail_bind]

theorem src_bind_of_fails {α β : Type} (n : UInt64) (x : SolanaM α) (g : α → SolanaM β) (h : x = SolanaM.fail n) :
    x >>= g = SolanaM.fail n := by
  rw [h, src_fail_bind]

/-- An action can be written as what it does in a state. -/
theorem fun_ite {β : Type} {c : Prop} [Decidable c] (x y : SolanaM β) :
    (fun s => if c then x s else y s : SolanaM β) = if c then x else y := by split <;> rfl

theorem bind_same {α β : Type} (a : SolanaM α) {f g : α → SolanaM β} (h : ∀ x, f x = g x) :
    (a >>= f) = (a >>= g) := by
  rw [funext h]

theorem ite_same {α : Type} {c d : Prop} [Decidable c] [Decidable d] {a a' b b' : α} (h : c ↔ d)
    (ha : c → a = b) (hb : ¬c → a' = b') : (if c then a else a') = if d then b else b' := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left (h.mp hc), ha hc]
  · rw [ite_eq_right hc, ite_eq_right (fun hd => hc (h.mpr hd)), hb hc]

theorem ite_swap {α : Type} {c d : Prop} [Decidable c] [Decidable d] {a a' b b' : α} (h : c ↔ ¬d)
    (ha : c → a = b') (hb : ¬c → a' = b) : (if c then a else a') = if d then b else b' := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_right (h.mp hc), ha hc]
  · rw [ite_eq_right hc, ite_eq_left (Classical.byContradiction fun hd => hc (h.mpr hd)), hb hc]

/-! `&&`, `||`, `==` and `xor` on `Bool` compile to matches on their operands; `!` swaps the arms. -/

theorem ite_band {α : Type} (a b : Bool) (x y : α) :
    (if (a && b) = true then x else y) = if a = true then (if b = true then x else y) else y := by
  cases a <;> rfl

theorem ite_bor {α : Type} (a b : Bool) (x y : α) :
    (if (a || b) = true then x else y) = if a = true then x else (if b = true then x else y) := by
  cases a <;> rfl

/-- The second operand is matched first. -/
theorem ite_beq {α : Type} (a b : Bool) (x y : α) :
    (if (a == b) = true then x else y)
      = if b = true then (if a = true then x else y) else (if a = true then y else x) := by
  cases a <;> cases b <;> rfl

theorem ite_bxor {α : Type} (a b : Bool) (x y : α) :
    (if (Bool.xor a b) = true then x else y)
      = if b = true then (if a = true then y else x) else (if a = true then x else y) := by
  cases a <;> cases b <;> rfl

section Powers
open Lean Meta

/-! The compiler writes `*`, `/` and `%` by a power of two as `<<<`, `>>>` and `&&&`. Both sides are
brought to that form. -/

private theorem one_shl {k : UInt64} (hk : k < 64) : ((1 : UInt64) <<< k).toNat = 2 ^ k.toNat := by
  have hk' : k.toNat < 64 := hk
  have : 2 ^ k.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk'
  simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt this]

theorem mul_shl (x : UInt64) {c k : UInt64} (h : (1 : UInt64) <<< k = c ∧ k < 64) : x * c = x <<< k := by
  obtain ⟨rfl, hk⟩ := h
  have hk' : k.toNat < 64 := hk
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mul, one_shl hk, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hk']

theorem div_shr (x : UInt64) {c k : UInt64} (h : (1 : UInt64) <<< k = c ∧ k < 64) : x / c = x >>> k := by
  obtain ⟨rfl, hk⟩ := h
  have hk' : k.toNat < 64 := hk
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div, one_shl hk, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hk']

theorem mod_and (x : UInt64) {c k d : UInt64} (h : ((1 : UInt64) <<< k = c ∧ k < 64) ∧ c - 1 = d) :
    x % c = x &&& d := by
  obtain ⟨⟨rfl, hk⟩, rfl⟩ := h
  apply UInt64.toNat_inj.mp
  have h1 : (1 : UInt64) ≤ (1 : UInt64) <<< k := by
    rw [UInt64.le_iff_toNat_le, one_shl hk]; exact Nat.one_le_two_pow
  rw [UInt64.toNat_mod, UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ h1, one_shl hk]
  exact (Nat.and_two_pow_sub_one_eq_mod _ _).symm

/-- The `k` with `c = 2 ^ k`. -/
private def powerOf (c : UInt64) : Option UInt64 :=
  let k := c.toNat.log2
  if c != 0 && 2 ^ k == c.toNat then some k.toUInt64 else none

/-- Rewrites `e`, whose last operand is the literal, to `rhs literal operand exponent`. -/
private def viaShift (lemmaName : Name) (e : Expr) (rhs : UInt64 → Expr → Expr → MetaM Expr) :
    SimpM Simp.Step := do
  let x := e.appFn!.appArg!
  let some (n, _) ← getOfNatValue? e.appArg! ``UInt64 | return .continue
  let c := n.toUInt64
  let some k := powerOf c | return .continue
  let r ← rhs c x (toExpr k)
  let thm ← mkConstWithFreshMVarLevels lemmaName
  let (args, _, ty) ← forallMetaTelescope (← inferType thm)
  unless ← isDefEq ty (← mkEq e r) do return .continue
  -- For a remainder the exponent only occurs in the premise.
  for a in args.pop do
    unless ← a.mvarId!.isAssigned do a.mvarId!.assign (toExpr k)
  let h := args.back!
  h.mvarId!.assign (← mkDecideProof (← instantiateMVars (← inferType h)))
  return .visit { expr := r, proof? := ← instantiateMVars (mkAppN thm args) }

simproc_decl mulPower ((_ : UInt64) * _) := fun e =>
  viaShift ``mul_shl e fun _ x k => mkAppM ``HShiftLeft.hShiftLeft #[x, k]
/-- The factor can also stand on the left. -/
simproc_decl powerMul ((_ : UInt64) * _) := fun e => do
  let (c, x) := (e.appFn!.appArg!, e.appArg!)
  if (← getOfNatValue? c ``UInt64).isNone || (← getOfNatValue? x ``UInt64).isSome then return .continue
  return .visit { expr := ← mkAppM ``HMul.hMul #[x, c], proof? := mkApp2 (mkConst ``UInt64.mul_comm) c x }
simproc_decl divPower ((_ : UInt64) / _) := fun e =>
  viaShift ``div_shr e fun _ x k => mkAppM ``HShiftRight.hShiftRight #[x, k]
simproc_decl modPower ((_ : UInt64) % _) := fun e =>
  viaShift ``mod_and e fun c x _ => mkAppM ``HAnd.hAnd #[x, toExpr (c - 1)]

dsimproc_decl widen8 (UInt8.toUInt64 _) := fun e => do
  let some v ← getUInt8Value? e.appArg! | return .continue
  return .done (toExpr v.toUInt64)
dsimproc_decl widen16 (UInt16.toUInt64 _) := fun e => do
  let some v ← getUInt16Value? e.appArg! | return .continue
  return .done (toExpr v.toUInt64)
dsimproc_decl widen32 (UInt32.toUInt64 _) := fun e => do
  let some v ← getUInt32Value? e.appArg! | return .continue
  return .done (toExpr v.toUInt64)

/-- The smaller of two number literals: compiled code has the result, as of the limit of a call's further accounts. -/
dsimproc_decl minNat (min (_ : Nat) _) := fun e => do
  let some a ← getNatValue? e.appFn!.appArg! | return .continue
  let some b ← getNatValue? e.appArg! | return .continue
  return .done (toExpr (min a b))

/-- Two literals of the same width. -/
private def literals? (a b : Expr) : MetaM (Option (Nat × Nat)) := do
  let value (e : Expr) : MetaM (Option (Nat × Nat)) := do
    if let some v ← getUInt64Value? e then return some (64, v.toNat)
    if let some v ← getUInt32Value? e then return some (32, v.toNat)
    if let some v ← getUInt16Value? e then return some (16, v.toNat)
    return (← getUInt8Value? e).map fun v => (8, v.toNat)
  let some (w, x) ← value a | return none
  let some (w', y) ← value b | return none
  return if w == w' then some (x, y) else none

/-- `a == b` is a call of the function that a `deriving BEq` made, as in the generated code. -/
dsimproc_decl derivedBeq (_ == _) := fun e => do
  let some i := e.getAppFn.constName? | return .continue
  unless i == ``BEq.beq && e.getAppNumArgs == 4 do return .continue
  let some n := (e.getArg! 1).constName? | return .continue
  let some v := ((← getEnv).find? n).bind (·.value?) | return .continue
  unless v.isAppOfArity ``BEq.mk 2 && v.appArg!.isConst do return .continue
  return .visit (mkAppN v.appArg! #[e.getArg! 2, e.getArg! 3])

simproc_decl literalEq (_ = _) := fun e => do
  let some (_, a, b) := e.eq? | return .continue
  let some (x, y) ← literals? a b | return .continue
  Lean.Meta.Simp.evalPropStep e (x == y)
simproc_decl literalLt (_ < _) := fun e => do
  let some (x, y) ← literals? e.appFn!.appArg! e.appArg! | return .continue
  Lean.Meta.Simp.evalPropStep e (x < y)
simproc_decl literalLe (_ ≤ _) := fun e => do
  let some (x, y) ← literals? e.appFn!.appArg! e.appArg! | return .continue
  Lean.Meta.Simp.evalPropStep e (x ≤ y)

end Powers

/-- A function that is private in its module, which no other module can name: the module and the name. -/
syntax "private_fn% " ident ident : term

elab_rules : term
  | `(private_fn% $m $f) => do
    let n := Lean.mkPrivateNameCore m.getId f.getId
    Lean.executeReservedNameAction n
    Lean.Meta.mkConstWithFreshMVarLevels n

/-! ### The comparison -/

section Compare
open Lean Meta Elab Tactic

theorem ite_bnot {α : Type} (b : Bool) (x y : α) : (if (!b) = true then x else y) = if b = true then y else x := by
  cases b <;> rfl

theorem ite_andP {α : Type} (p q : Prop) [Decidable p] [Decidable q] (x y : α) :
    (if p ∧ q then x else y) = if p then (if q then x else y) else y := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-! A computed `Bool` is written as an `if`, so that a condition that is known decides it. -/

theorem bool_and (a b : Bool) : (a && b) = if a = true then b else false := by cases a <;> rfl

theorem bool_or (a b : Bool) : (a || b) = if a = true then true else b := by cases a <;> rfl

theorem bool_not (a : Bool) : (!a) = if a = true then false else true := by cases a <;> rfl

theorem bool_beq (a b : Bool) : (a == b) = if b = true then a else if a = true then false else true := by
  cases a <;> cases b <;> rfl

theorem ite_iteBool {α : Type} (c : Prop) [Decidable c] (a b : Bool) (x y : α) :
    (if (if c then a else b) = true then x else y)
      = if c then (if a = true then x else y) else (if b = true then x else y) := by
  by_cases h : c <;> simp [h]

theorem ite_bne {α β : Type} [BEq α] (a b : α) (x y : β) :
    (if (a != b) = true then x else y) = if (a == b) = true then y else x := ite_bnot _ _ _

theorem ite_iteProp {α : Type} (c p q : Prop) [Decidable c] [Decidable p] [Decidable q]
    [Decidable (if c then p else q)] (x y : α) :
    (if (if c then p else q) then x else y) = if c then (if p then x else y) else (if q then x else y) := by
  by_cases h : c <;> simp [h]

theorem decide_as_ite (p : Prop) (i j : Decidable p) : @decide p i = @ite Bool p j true false := by
  by_cases h : p <;> simp [h]

theorem beq_known {α : Type} [BEq α] [LawfulBEq α] {a b : α} {c : Bool} (h : (a = b) = (c = true)) :
    (a == b) = c := by
  cases c <;> simp_all

theorem bne_known {α : Type} [BEq α] [LawfulBEq α] {a b : α} {c : Bool} (h : (a = b) = (c = true)) :
    (a != b) = !c := by
  cases c <;> simp_all

theorem decide_known_true (p : Prop) [Decidable p] (h : p = True) : decide p = true := by simp [h]

theorem decide_known_false (p : Prop) [Decidable p] (h : p = False) : decide p = false := by simp [h]

/-- What is left of `a - a - x` is `0 - x`. Where that is known to be zero, `x` is. -/
theorem zeroSubEqZero64 (x : UInt64) : (0 - x = 0) = (x = 0) :=
  propext ⟨fun h => ((UInt64.sub_eq_iff_eq_add.mp h).trans (UInt64.zero_add x)).symm, fun h => by simp [h]⟩

/-- A word that is taken off and added again, with another one still off. Code and source can differ in this alone. -/
theorem subAddAddCancel64 (x a b : UInt64) : x - (a + b) + b = x - a := by
  have h : x - (a + b) + b + a = x := by rw [UInt64.add_assoc, UInt64.add_comm b a, UInt64.sub_add_cancel]
  exact (UInt64.sub_eq_iff_eq_add.mpr h.symm).symm

theorem subAddAddCancelLeft64 (x a b : UInt64) : x - (b + a) + b = x - a := by
  rw [UInt64.add_comm b a]; exact subAddAddCancel64 x a b

/-- A word that is kept only where it is 0 is 0: what `x ≤ 0` leaves once it is read as `x = 0`. -/
theorem atMostZeroOrNone64 (a : UInt64) : (if a = 0 then a else 0) = 0 := by
  split
  · assumption
  · rfl

theorem zeroLe64 (a : UInt64) : (0 ≤ a) = True := eq_true (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
theorem ltZero64 (a : UInt64) : (a < 0) = False := eq_false fun h => Nat.not_lt_zero _ (UInt64.lt_iff_toNat_lt.mp h)

theorem beq64 (a b : UInt64) : (a == b) = decide (a = b) := rfl
theorem beq32 (a b : UInt32) : (a == b) = decide (a = b) := rfl
theorem beq16 (a b : UInt16) : (a == b) = decide (a = b) := rfl
theorem beq8 (a b : UInt8) : (a == b) = decide (a = b) := rfl

theorem walk_ite {α : Type} {c : Prop} [Decidable c] {a b r : α} (h1 : c → a = r) (h0 : ¬c → b = r) :
    (if c then a else b) = r := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact h1 hc
  · rw [ite_eq_right hc]; exact h0 hc

theorem walk_cases {α : Type} (c : Prop) [Decidable c] {a r : α} (h1 : c → a = r) (h0 : ¬c → a = r) : a = r := by
  by_cases hc : c
  · exact h1 hc
  · exact h0 hc

theorem walk_bind {α β : Type} {a b : SolanaM α} {f g : α → SolanaM β} (h : a = b) (hf : ∀ x, f x = g x) :
    (a >>= f) = (b >>= g) := by
  subst h
  exact bind_same a hf

theorem ite_cond_congr {α : Type} {c d : Prop} [ic : Decidable c] [id : Decidable d] (x y : α) (h : c = d) :
    (if c then x else y) = if d then x else y := by
  subst h
  congr

theorem ite_app {α β : Type} {c : Prop} [Decidable c] {f g : α → β} {a b : α} :
    (if c then f a else g b) = (if c then f else g) (if c then a else b) := by
  split <;> rfl

theorem ite_arms {α : Type} {c : Prop} [Decidable c] {x x' y y' : α} (hx : x = x') (hy : y = y') :
    (if c then x else y) = if c then x' else y' := by
  rw [hx, hy]

theorem flag_known_true {α : Type} (F : (p : Prop) → [Decidable p] → α) (c : Prop) [i : Decidable c]
    (h : c = True) : F c = F True := by
  subst h
  congr

theorem flag_known_false {α : Type} (F : (p : Prop) → [Decidable p] → α) (c : Prop) [i : Decidable c]
    (h : c = False) : F c = F False := by
  subst h
  congr

theorem default64 : (default : UInt64) = 0 := rfl
theorem default32 : (default : UInt32) = 0 := rfl
theorem default16 : (default : UInt16) = 0 := rfl
theorem default8 : (default : UInt8) = 0 := rfl

-- The compiled code has the `if`s that `max` and `min` are.
theorem max64 (a b : UInt64) : max a b = if a ≤ b then b else a := rfl
theorem min64 (a b : UInt64) : min a b = if a ≤ b then a else b := rfl

theorem or_known_left (a b : Prop) (h : a = True) : (a ∨ b) = True := by
  simp [h]

theorem or_known_right (a b : Prop) (h : b = True) : (a ∨ b) = True := by
  simp [h]

theorem or_known_false (a b : Prop) (ha : a = False) (hb : b = False) : (a ∨ b) = False := by
  simp [ha, hb]

theorem and_known_left (a b : Prop) (h : a = False) : (a ∧ b) = False := by
  simp [h]

theorem and_known_right (a b : Prop) (h : b = False) : (a ∧ b) = False := by
  simp [h]

theorem and_known_true (a b : Prop) (ha : a = True) (hb : b = True) : (a ∧ b) = True := by
  simp [ha, hb]

theorem ite_known_true {α : Type} (c : Prop) [Decidable c] (x y : α) (h : c = True) : (if c then x else y) = x :=
  ite_eq_left (of_eq_true h)

theorem ite_known_false {α : Type} (c : Prop) [Decidable c] (x y : α) (h : c = False) :
    (if c then x else y) = y :=
  ite_eq_right (of_eq_false h)

theorem ite_then_same {α : Type} (c : Prop) [i : Decidable c] [j : Decidable c] (a b d : α) :
    @ite α c i (@ite α c j a b) d = @ite α c i a d := by
  by_cases h : c <;> simp [h]

theorem ite_else_same {α : Type} (c : Prop) [i : Decidable c] [j : Decidable c] (a b d : α) :
    @ite α c i a (@ite α c j b d) = @ite α c i a d := by
  by_cases h : c <;> simp [h]

theorem ite_instance {α : Type} (c : Prop) (i j : Decidable c) (x y : α) : @ite α c i x y = @ite α c j x y := by
  cases Subsingleton.elim i j
  rfl

theorem dite_instance {α : Type} (c : Prop) (i j : Decidable c) (x : c → α) (y : ¬c → α) :
    @dite α c i x y = @dite α c j x y := by
  have : i = j := Subsingleton.elim i j
  subst this
  rfl

theorem decide_instance (p : Prop) (i j : Decidable p) : @decide p i = @decide p j := by
  rw [Subsingleton.elim i j]

-- A fact may name a word where another one has what the condition says that it is.
theorem written64 (x y k : UInt64) : (if x = k then x else y) = if x = k then k else y := by
  split
  next h => exact h
  next => rfl

theorem written8 (x y k : UInt8) : (if x = k then x else y) = if x = k then k else y := by
  split
  next h => exact h
  next => rfl

theorem bind_congr {α β : Type} {a b : SolanaM α} (h : a = b) (f : α → SolanaM β) : (a >>= f) = (b >>= f) := by
  rw [h]

namespace Same

/-- An application whose arguments fit up to unfolding: a step that only unfolds has no proof of its own. -/
private def app (n : Name) (args : Array (Option Expr)) : MetaM Expr := withDefault <| mkAppOptM n args

/-- See `Env.stood`. -/
abbrev Stood := Std.HashMap (Array Expr × Expr) Simp.Result

structure Env where
  /-- The generated blocks. -/
  blocks : NameSet
  /-- Those that are reached in several ways. -/
  joins : NameSet
  /-- The definitions that are unfolded. -/
  defs : NameSet
  /-- Rewrites conditions and values. -/
  rules : Simp.Context
  simprocs : Simp.SimprocsArray
  /-- What `testsOf` has found, for the whole run: it goes through every block that can follow. -/
  tests : IO.Ref (Std.HashMap (Name × Array (Option Bool)) (Array Nat))
  /-- What `byCommon` has found, by the proofs of the equations that it had and the term: the attempts of a join ask
  the same again for every fact of every jump. -/
  stood : Option (IO.Ref Stood) := none
  /-- What `valueEquations` has found, by the hypotheses that there were. -/
  named : Option (IO.Ref (Std.HashMap (Array FVarId) (Array (Expr × Expr × Expr)))) := none
  /-- How often a comparison or a search has been stopped, by a budget or by the depth of recursion, and was taken as
  one that found nothing. -/
  stopped : Option (IO.Ref Nat) := none
  /-- Whether the joins use all of their ways to one statement, see `svm_same`. -/
  allJoins : Bool
  /-- Whether every condition that a jump passes on is decided there, also an equation that the block only hands on. -/
  splitPassed : Bool := false
  /-- The count of heartbeats at which the attempt with all joins gives up. -/
  deadline : Nat
  /-- The threads of `svm_same.threads` that are free, for all that runs apart, also from a piece that runs apart
  itself. `none`: each `apart` takes the number of threads that it is given. -/
  spare : Option (IO.Ref Int) := none

/-- A condition that was matched, whether it holds, and the proof of `c = True` or `c = False`. -/
structure Fact where
  cond : Expr
  holds : Bool
  proof : Expr

/-- A settled form of a condition, as `settledConditions` keeps it. It is about the condition, not about one proof of
it: a branch beside another one has the same conditions with other proofs. -/
structure Form where
  /-- The other facts that it was settled with: the condition, whether it holds, and the proof there. -/
  used : Array (Expr × Bool × Expr)
  /-- The condition settled, and the proof that the condition it is about says the same. `none`: nothing changes. -/
  cond : Expr
  rewrite : Option Expr
  /-- The terms in `cond`: asked for at every later split, and long to walk. -/
  parts : Std.HashSet Expr

/-- A jump to a join point. -/
structure Jump where
  /-- Its source is as it is written. -/
  goal : MVarId
  known : Array Fact
  /-- The source where all that is known holds. -/
  source : Simp.Result
  /-- Which statement the jump comes from, by a number: jumps with the same one differ only in what the splits of one
  statement have decided. A block that is reached in one way keeps the number, and so does the statement of a join that
  is the only one from that number there. 0 for a jump that a join has made. -/
  family : Nat := 0

/-- Settled sources of fewer nodes are compared, however much they have grown. -/
def grownFrom : Nat := 16384

/-- What a jump is made of: its two sides and what it knows. -/
abbrev JumpKey := Array Expr × Array Bool

/-- Statements that exclude each other, as a proof of `False` showed it: `proof` takes a proof of each of `props`, in
their order. `others` are the variables and constants it stands on besides. -/
structure Learned where
  props : Array Expr
  others : Array FVarId
  constants : Array Name
  proof : Expr

/-- What a search of `closeOrFail` is about: the hypotheses in order, with the names that say what one is for, and the
splits that are left. The goal is not part of it: the search closes a goal only by a contradiction in the hypotheses.
Variables are numbered by their place, so that the same question is known again after a restore, where a variable that
was introduced since has another name. -/
structure Asked where
  hyps : Array (Name × Expr × Option Expr)
  splits : Nat
  deriving BEq, Hashable

structure State where
  /-- The `family` of the jumps of the statement that is being walked, and the last number given. -/
  family : Nat := 0
  families : Nat := 0
  /-- Blocks that are reached in one way, each still to be opened, with the `family` of where they are reached from. -/
  opened : Array (Name × MVarId × Nat) := #[]
  /-- The jumps to join points that are still to be proved, by the constants `true` and `false` among their
  arguments: a computed `Bool` goes into a join point as one or the other, and the source has taken that
  branch already. -/
  jumps : Array (Name × Array Bool × Array Jump) := #[]
  /-- What becomes a theorem of its own, with its proof. A proof uses only later ones. -/
  lemmas : Array (MVarId × MVarId) := #[]
  /-- How many statements of the joins have been proved, for `svm_same.segment`. -/
  proved : Nat := 0
  /-- Why attempts at a join failed, other than by their budget. -/
  failed : Array MessageData := #[]
  /-- How many joins have left their jumps apart because their room was used up. -/
  gaveUp : Nat := 0
  /-- The source of a jump in its settled form, or that there is none to work with. A split joins the same jumps again,
  and what did not work at the first of these joins does not work at the next. -/
  settled : Std.HashMap JumpKey (Option Simp.Result) := {}
  /-- The settled form of a word of a source, by the word and the proofs of the facts it was settled with. The attempts
  at a join, and the joins after a split, ask for the same. -/
  words : Std.HashMap (Expr × Array Expr) Simp.Result := {}
  /-- What the facts about named values decide of a condition, in the same way. -/
  decided : Std.HashMap (Expr × Array Expr) (Option Fact) := {}
  /-- The pairs of a general jump and another that could not be written as an instance of it. -/
  apart : Std.HashSet (JumpKey × JumpKey) := {}
  /-- The settled forms of a fact with an `if`, by its condition and whether it holds. The latest is first. -/
  nested : Std.HashMap (Expr × Bool) (List Form) := {}
  /-- Whether two words are the same number by some facts, with the proof, by the words and the proofs of the facts:
  all that `sameNumber?` reads. `byWords?` asks for each condition and fact, and each jump of a join asks again. -/
  equalWords : Std.HashMap (Expr × Expr × Array Expr) (Option Expr) := {}
  /-- What `withDecided` has made of a jump, by the variables of its goal, its source and the proofs of its facts. A
  join asks again for each of the jumps at every level. Emptied after the outermost join. -/
  jumpDecided : Std.HashMap (Array FVarId × Expr × Array Expr) (Array Fact × Option Simp.Result) := {}
  /-- Whether two words that two opposite facts have at one place are equal, with the proof. The same words come back
  at many places that cannot be reached. -/
  sameAt : Std.HashMap (Expr × Expr) (Option Expr) := {}
  /-- What has been found to be contradictory, by the last of its statements. -/
  learned : Std.HashMap Expr (Array Learned) := {}
  /-- What `closeOrFail` has refused in the statement that is being proved. A refused attempt restores the goals but
  not this, and the next way to the statement comes to the same leaves. -/
  refused : Std.HashSet Asked := {}
  /-- The questions, both terms and the number of splits left, for which `byTests?` has found no proof in the
  statement that is being proved. It looks at nothing else of the walk, and a search asks the same again on most of
  its way: 19179 of 20621 questions in one statement. -/
  untested : Std.HashSet (Expr × Expr × Nat) := {}

abbrev SameM := ReaderT Env <| StateRefT State TacticM

/-- Whether `p` holds of a variable in `e`. `Expr.hasAnyFVar` looks at a shared part once for each use. -/
def mentions (p : FVarId → Bool) (e : Expr) : Bool :=
  (e.find? fun x => x.isFVar && p x.fvarId!).isSome

/-- Keeps what the proof `wrong` of `False` uses of the hypotheses here: the same statements exclude each other in
every branch that has all of them. -/
def learn (wrong : Expr) : SameM Unit := do
  if wrong.hasExprMVar then return
  let lctx ← getLCtx
  let mut todo := (collectFVars {} wrong).fvarIds
  let mut seen : FVarIdHashSet := {}
  let mut used : Array LocalDecl := #[]
  while !todo.isEmpty do
    let f := todo.back!
    todo := todo.pop
    if seen.contains f then continue
    seen := seen.insert f
    let some d := lctx.find? f | return
    used := used.push d
    todo := todo ++ (collectFVars {} (← instantiateMVars d.type)).fvarIds
    if let some v := d.value? then todo := todo ++ (collectFVars {} (← instantiateMVars v)).fvarIds
  let mut hyps : Array Expr := #[]
  let mut props : Array Expr := #[]
  let mut others : Array LocalDecl := #[]
  for d in used.qsort (·.index < ·.index) do
    let type ← instantiateMVars d.type
    if d.value?.isNone && (← isProp type) then
      hyps := hyps.push d.toExpr
      props := props.push type
    else others := others.push d
  -- A variable that depends on one of the hypotheses would not be there without it.
  for d in others do
    let type ← instantiateMVars d.type
    let value ← d.value?.mapM instantiateMVars
    if hyps.any fun h => (mentions (· == h.fvarId!) type) || value.any (mentions (· == h.fvarId!)) then return
  let some key := props.back? | return
  let proof ← mkLambdaFVars hyps wrong
  let entry : Learned := ⟨props, others.map (·.fvarId), proof.getUsedConstants, proof⟩
  modify fun s => { s with learned := s.learned.insert key (s.learned.getD key #[] |>.push entry) }

/-- A proof of `False` here from statements that are known to exclude each other. -/
def learned? : SameM (Option Expr) := do
  let entries := (← get).learned
  if entries.isEmpty then return none
  let lctx ← getLCtx
  let mut present : Std.HashMap Expr Expr := {}
  let mut order : Array Expr := #[]
  for d in lctx do
    let type ← instantiateMVars d.type
    present := present.insert type d.toExpr
    order := order.push type
  let env ← getEnv
  for type in order do
    for e in entries.getD type #[] do
      -- An attempt that was given up can have taken back a variable or a constant.
      if e.props.all present.contains && e.others.all lctx.contains && e.constants.all env.contains then
        return some (mkAppN e.proof (e.props.map (present[·]!)))
  return none

/-- Closes `g` if what it has is known to be contradictory already. -/
def closeAsLearned (g : MVarId) : SameM Bool := g.withContext do
  let some wrong ← learned? | return false
  g.assign (← mkFalseElim (← g.getType) wrong)
  return true

/-- The word and the number of an equation `word = number`. -/
def wordIsNumber? (t : Expr) : Option (FVarId × Expr) := do
  let some (_, .fvar x, k) := t.eq? | none
  guard (k.isAppOf ``OfNat.ofNat)
  some (x, k)

/-- The word and the number of an equation `number = word`. -/
def numberIsWord? (t : Expr) : Option (FVarId × Expr) := do
  let some (_, k, .fvar x) := t.eq? | none
  guard (k.isAppOf ``OfNat.ofNat)
  some (x, k)

/-- Closes `g` if, once the words that the hypotheses set to numbers are those numbers, one of the hypotheses is the
opposite of another or is wrong by itself: the path cannot happen, and nothing on it has to be proved. A word has a
number also by an equation with a word that has one. With `new`, the hypothesis that has just come in, only what it can
have made is looked at: where it is an equation of words, the hypotheses that mention a word with a number, and else its
own. -/
def closeByNumbers (g : MVarId) (new : Option FVarId := none) : SameM Bool := g.withContext do
  let mut numbers : Std.HashMap FVarId (Expr × Expr) := {}
  let mut hyps : Array (Expr × Expr) := #[]
  -- The equations of two words, with their proofs.
  let mut links : Array (FVarId × FVarId × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    hyps := hyps.push (t, d.toExpr)
    if let some (x, k) := wordIsNumber? t then numbers := numbers.insert x (k, d.toExpr)
    else if let some (_, .fvar x, .fvar y) := t.eq? then links := links.push (x, y, d.toExpr)
    else if let some (x, k) := numberIsWord? t then numbers := numbers.insert x (k, ← mkEqSymm d.toExpr)
  repeat
    let before := numbers.size
    for (x, y, h) in links do
      match numbers[x]?, numbers[y]? with
      | none, some (k, hy) => numbers := numbers.insert x (k, ← mkEqTrans h hy)
      | some (k, hx), none => numbers := numbers.insert y (k, ← mkEqTrans (← mkEqSymm h) hx)
      | _, _ => pure ()
    if numbers.size == before then break
  if numbers.isEmpty then return false
  let written (e : Expr) : Expr :=
    if mentions numbers.contains e then
      e.replace fun s => match s with
        | .fvar x => numbers[x]?.map (·.1)
        | _ => none
    else e
  let opposite (t : Expr) : Expr := t.not?.getD (mkNot t)
  -- The hypotheses that can be at fault.
  let looked : Array (Expr × Expr) ← match new with
    | none => pure hyps
    | some new =>
      let t ← instantiateMVars (← new.getType)
      if (wordIsNumber? t).isSome || (numberIsWord? t).isSome || (t.eq?.any fun (_, a, b) => a.isFVar && b.isFVar) then
        pure (hyps.filter fun (t, _) => mentions numbers.contains t)
      else pure #[(t, .fvar new)]
  -- What a hypothesis would have to say, with that hypothesis.
  let mut wanted : Std.HashMap Expr (Expr × Expr) := {}
  for (t, h) in looked do
    if new.isNone && t.not?.isNone then continue
    wanted := wanted.insert (opposite (written t)) (t, h)
  -- `c = written c`, one word after the other.
  let rewritten (c : Expr) : MetaM Expr := do
    let mut now := c
    let mut proof ← mkEqRefl c
    for x in (collectFVars {} c).fvarIds do
      let some (k, h) := numbers[x]? | continue
      let motive := mkLambda `y .default (← x.getType) (now.abstract #[.fvar x])
      proof ← mkEqTrans proof (← mkCongrArg motive h)
      now := motive.bindingBody!.instantiate1 k
    return proof
  -- A proof that rewrites a word on which another part of the condition depends is not type correct: without it the
  -- path is walked like any other.
  let ended (proof : MetaM Expr) : SameM Bool := do
    let built : Option Expr ← try
        let wrong ← proof
        check wrong
        pure (some wrong)
      catch e =>
        IO.eprintln s!"svm_same: a path was not ended by its numbers: {← e.toMessageData.toString}"
        pure none
    let some wrong := built | return false
    learn wrong
    g.assign (← mkFalseElim (← g.getType) wrong)
    return true
  -- Wrong by itself: a condition on numbers alone that does not hold.
  for (t, h) in looked do
    let c := written t
    if c == t || c.hasFVar || c.hasExprMVar then continue
    let some inst ← synthInstance? (mkApp (mkConst ``Decidable) c) | continue
    unless (← withDefault <| whnf (mkApp2 (mkConst ``Decidable.decide) c inst)).isConstOf ``Bool.false do continue
    if ← ended (do
        let no := mkApp3 (mkConst ``of_decide_eq_false) c inst (← mkEqRefl (mkConst ``Bool.false))
        return mkApp no (← mkEqMP (← rewritten t) h)) then return true
  if wanted.isEmpty then return false
  for (t, h) in hyps do
    let some (t', h') := wanted[written t]? | continue
    -- The one of the two that says `not q`, and the one that says `q` in other words.
    let found : Option (Expr × Expr × Expr × Expr) :=
      match t.not?, t'.not? with
      | some q, _ => if written q == written t' then some (h, q, h', t') else
          t'.not?.bind fun q' => if written q' == written t then some (h', q', h, t) else none
      | none, some q' => if written q' == written t then some (h', q', h, t) else none
      | none, none => none
    let some (no, denied, yes, yesType) := found | continue
    if ← ended (do
        let here ← mkEqMP (← rewritten yesType) yes
        return mkApp no (← mkEqMPR (← rewritten denied) here)) then return true
  return false

/-- Closes `g` if the order of words that the hypotheses state cannot be, see `orderWrong?`. -/
def closeByOrder (g : MVarId) (new : Option FVarId := none) : SameM Bool := g.withContext do
  let some wrong ← orderWrong? new | return false
  check wrong
  learn wrong
  g.assign (← mkFalseElim (← g.getType) wrong)
  return true

/-- Closes `g` where one fact cannot be, see `armsWrong?`. -/
def closeByArms (g : MVarId) : SameM Bool := g.withContext do
  let some wrong ← armsWrong? | return false
  check wrong
  learn wrong
  g.assign (← mkFalseElim (← g.getType) wrong)
  return true

/-- What is left of the limit that holds here, if there is one. -/
def heartbeatsLeft : SameM (Option Nat) := do
  let c ← readThe Core.Context
  if c.maxHeartbeats == 0 then return none
  return some (c.maxHeartbeats - ((← IO.getNumHeartbeats) - c.initHeartbeats))

/-- `x` with a count of its own that ends at `thousands` of heartbeats, or at what is left outside if that is less:
otherwise many small attempts run far past the limit that they are part of. -/
def withLimit {α : Type} (thousands : Nat) (x : SameM α) : SameM α := do
  let own := thousands * 1000 * 1000
  let limit := match ← heartbeatsLeft with
    -- 0 would be no limit.
    | some rest => max 1 (min own rest)
    | none => own
  withTheReader Core.Context (fun c => { c with maxHeartbeats := limit }) (withCurrHeartbeats x)

/-- `x` with a count of its own and room for a long source: following a block in step, and stating what jumps have in
common, are many small steps, as many as the source is long. -/
def withRoom {α : Type} (x : SameM α) : SameM α :=
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 4000 * 1000 * 1000 }) (withCurrHeartbeats x)

/-- `g` with the same variables, and what is written twice in its target or in what is known held once. Lean looks
again at a part for each copy of it: in a long function a statement was measured to take 20 s without this and 1.5 s
with it. -/
def heldOnce (g : MVarId) : MetaM MVarId := g.withContext do
  let old ← getLCtx
  let decls := old.foldl (fun a d => a.push d) (#[] : Array LocalDecl)
  let parts ← decls.mapM fun d => return (← instantiateMVars d.type, ← d.value?.mapM instantiateMVars)
  let (parts, target) := ShareCommon.shareCommon (parts, ← instantiateMVars (← g.getType))
  let mut lctx := old
  for d in decls, (type, value) in parts do
    lctx := lctx.modifyLocalDecl d.fvarId fun d =>
      let d := d.setType type
      match value with
      | some v => d.setValue v
      | none => d
  let own ← withLCtx lctx (← getLocalInstances) <| mkFreshExprSyntheticOpaqueMVar target (← g.getTag)
  g.assign own
  return own.mvarId!

/-- A goal like `g` whose proof becomes a theorem of its own. -/
def asLemma (g : MVarId) : SameM MVarId := g.withContext do
  let proved ← mkFreshExprSyntheticOpaqueMVar (← g.getType)
  modify fun s => { s with lemmas := s.lemmas.push (g, proved.mvarId!) }
  return proved.mvarId!

/-- The parts of a bind of `SolanaM`. One of another monad, such as `Query`, is unfolded like any definition. -/
private def bindParts? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Bind.bind 6 && (e.getArg! 0).isConstOf ``SolanaM then some (e.appFn!.appArg!, e.appArg!)
  else if e.isAppOfArity ``SolanaM.bind 4 then some (e.appFn!.appArg!, e.appArg!) else none

/-- `m >>= k` with the types of the bind `e` that it comes from. -/
private def bindLike (e m k : Expr) (α? : Option Expr := none) : MetaM Expr := do
  let n := e.getAppNumArgs
  app ``Bind.bind #[mkConst ``SolanaM, none, α?.getD (e.getArg! (n - 4)), e.getArg! (n - 3), m, k]

private def pureArg? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Pure.pure 4 || e.isAppOfArity ``SolanaM.pure 2 then some e.appArg! else none

/-- `r`, to which `e` was rewritten, with a proof also if both are the same by definition. The kernel then compares
only what this step has changed. Otherwise it would compare what stands around it as well, by computing. -/
def stated (e : Expr) (r : Simp.Result) : MetaM Simp.Result := do
  if r.proof?.isSome || r.expr == e then return r
  return { r with proof? := ← mkExpectedTypeHint (← mkEqRefl r.expr) (← mkEq e r.expr) }

/-- Reduces a match whose values are all constructors or literals. A pair that is not known yet would
otherwise be copied to every place where a part of it is used.

The proof is about variables in place of the fields and the arms. Between two large terms the kernel could unfold
the wrong side. -/
def reduceKnown? (e : Expr) : MetaM (Option Simp.Result) := do
  let some info ← matchMatcherApp? e | return none
  for d in info.discrs do
    let d := d.consumeMData
    unless (← isConstructorApp d) || (← getOfNatValue? d ``UInt64).isSome do return none
  match ← reduceMatcher? e with
  | .reduced e' =>
    let mut fields := #[]
    for d in info.discrs do
      if let some c ← isConstructorApp? d.consumeMData then
        fields := fields ++ d.consumeMData.getAppArgs.extract c.numParams (c.numParams + c.numFields)
    let values := fields ++ info.alts
    let types ← values.mapM inferType
    let proof? ← observing? <| withLocalDeclsDND (types.map (`x, ·)) fun xs => do
      let mut left := xs.toList
      let mut discrs := #[]
      for d in info.discrs do
        let d := d.consumeMData
        if let some c ← isConstructorApp? d then
          let params := d.getAppArgs.extract 0 c.numParams
          discrs := discrs.push (mkAppN d.getAppFn (params ++ left.toArray.extract 0 c.numFields))
          left := left.drop c.numFields
        else discrs := discrs.push d
      let general := { info with discrs, alts := left.toArray }.toExpr
      let .reduced general' ← reduceMatcher? general | failure
      let proof ← mkLambdaFVars xs (← mkExpectedTypeHint (← mkEqRefl general') (← mkEq general general'))
      check proof
      return mkAppN proof values
    return some { expr := e', proof? }
  | _ => return none

/-- `e`, a bind, with the outcome `r` of rewriting its first action `m`. -/
private def bindAfter (e m k : Expr) (r : Simp.Result) : MetaM Simp.Result := do
  let n := e.getAppNumArgs
  let whole ← bindLike e r.expr k
  let some h := (← stated m r).proof? | return { expr := whole }
  let h ← mkExpectedTypeHint h (← mkEq m r.expr)
  return { expr := whole, proof? := ← app ``bind_congr #[e.getArg! (n - 4), e.getArg! (n - 3), m, r.expr, h, k] }

/-- `e` with every field that is taken of a written structure as the field itself. -/
partial def takeFields (env : Environment) (e : Expr) : Expr := e.replace fun t => do
  let .const n _ := t.getAppFn | none
  let info ← env.getProjectionFnInfo? n
  let args := t.getAppArgs
  -- It can be a field of a field.
  let s := takeFields env (← args[info.numParams]?)
  let .const c _ := s.getAppFn | none
  guard (!info.fromClass && c == info.ctorName && args.size == info.numParams + 1)
  let field ← s.getAppArgs[info.numParams + info.i]?
  return takeFields env field

/-- The code and the proof, for an `x` that fails before it does anything else. -/
partial def failsFirst? (x : Expr) : MetaM (Option (Expr × Expr)) := do
  let x := x.consumeMData
  if x.isAppOfArity ``SolanaM.fail 2 then return some (x.appArg!, ← mkEqRefl x)
  let some (m, g) := bindParts? x | return none
  let some (n, h) ← failsFirst? m | return none
  let α := x.getArg! (x.getAppNumArgs - 4)
  let β := x.getArg! (x.getAppNumArgs - 3)
  return some (n, ← app ``src_bind_of_fails #[α, β, n, m, g, h])

/-- `x` followed by `k`, where every path through `x` fails, so that the result does not mention `k`: the result and
the proof that it is that. `e` is the bind that `k` comes from. -/
partial def stopped? (e k x : Expr) : MetaM (Option (Expr × Expr)) := do
  let β := e.getArg! (e.getAppNumArgs - 3)
  let x := x.consumeMData
  let α := (← whnf (← inferType k)).bindingDomain!
  if x.isAppOfArity ``SolanaM.fail 2 then
    let n := x.appArg!
    return some (← app ``SolanaM.fail #[β, n], ← app ``src_fail_bind #[α, β, n, k])
  if x.isAppOfArity ``ite 5 then
    let a := x.getAppArgs
    let some (y, hy) ← stopped? e k a[3]! | return none
    let some (z, hz) ← stopped? e k a[4]! | return none
    let r ← app ``ite #[← mkAppM ``SolanaM #[β], a[1]!, a[2]!, y, z]
    return some (r, ← app ``src_ite_bind_arms #[α, β, a[1]!, a[2]!, a[3]!, a[4]!, y, z, k, hy, hz])
  let some (m, g) := bindParts? x | return none
  let γ := x.getArg! (x.getAppNumArgs - 4)
  if m.consumeMData.isAppOfArity ``SolanaM.fail 2 then
    let n := m.consumeMData.appArg!
    return some (← app ``SolanaM.fail #[β, n], ← app ``src_fail_bind_bind #[γ, α, β, n, g, k])
  let .lam n σ body info := g | return none
  withLocalDecl n info σ fun y => do
    let some (r, h) ← stopped? e k (body.instantiate1 y) | return none
    let g' ← mkLambdaFVars #[y] r
    let proof ← app ``src_bind_fails #[γ, α, β, m, g, g', k, ← mkLambdaFVars #[y] h]
    return some (← bindLike e m g' γ, proof)

/-- The first step of `e` that is not a `pure`, a `let` or a match on a known constructor.
`value` brings a value to its form before it is copied to where it is used. Without `copies`, what follows an `if`
is not copied into its arms, unless one of them ends there. -/
partial def head (value : Expr → MetaM Simp.Result) (e : Expr) (copies := true) : MetaM Simp.Result := do
  let e := e.consumeMData.headBeta.eta
  if let .lam s σ b info := e then
    if b.isAppOfArity ``ite 5 && !(b.getArg! 1).hasLooseBVars && σ.isConstOf ``SvmState then
      let a := b.getAppArgs
      let arms := #[a[3]!, a[4]!].map fun x => (Expr.lam s σ x info).eta
      let rhs ← app ``ite #[← mkAppM ``SolanaM #[a[0]!.appArg!], a[1]!, a[2]!, arms[0]!, arms[1]!]
      let proof ← mkExpectedTypeHint (← app ``fun_ite #[none, a[1]!, a[2]!, arms[0]!, arms[1]!]) (← mkEq e rhs)
      return ← ({ expr := rhs, proof? := proof } : Simp.Result).mkEqTrans (← head value rhs copies)
  let within (d : Expr) (put : Expr → Expr) : MetaM Simp.Result := do
    let r ← value d
    let some h := (← stated d r).proof? | return { expr := put r.expr }
    let f ← withLocalDeclD `d (← inferType d) fun x => mkLambdaFVars #[x] (put x)
    return { expr := put r.expr, proof? := ← mkCongrArg f (← mkExpectedTypeHint h (← mkEq d r.expr)) }
  if let .letE _ t v b _ := e then
    if t.isProp then return ← head value (b.instantiate1 v) copies
    let r ← within v b.instantiate1
    return ← r.mkEqTrans (← head value r.expr copies)
  if let some (m₀, k) := bindParts? e then
    let n := e.getAppNumArgs
    let α := e.getArg! (n - 4)
    let β := e.getArg! (n - 3)
    let r ← head value m₀ copies
    let m := r.expr
    let start ← bindAfter e m₀ k r
    let onwards (rhs proof : Expr) : MetaM Simp.Result :=
      return ← start.mkEqTrans { expr := rhs, proof? := ← mkExpectedTypeHint proof (← mkEq start.expr rhs) }
    if let some (a, f) := bindParts? m then
      let α' := m.getArg! (m.getAppNumArgs - 4)
      let rest ← withLocalDeclD `a α' fun x => do mkLambdaFVars #[x] (← bindLike e (f.beta #[x]) k)
      return ← onwards (← bindLike e a rest α') (← app ``src_bind_assoc #[α', α, β, a, f, k])
    if let some a := pureArg? m then
      let rule := if m.isAppOf ``SolanaM.pure then ``src_pure_bind' else ``src_pure_bind
      let next ← onwards (k.beta #[a]) (← app rule #[α, β, a, k])
      let r ← within a fun a => k.beta #[a]
      -- A structure would be written out wherever one of its fields is used.
      let r := { r with expr := takeFields (← getEnv) r.expr }
      return ← next.mkEqTrans (← r.mkEqTrans (← head value r.expr copies))
    if m.isAppOf ``SolanaM.fail then
      return ← onwards (← app ``SolanaM.fail #[β, m.appArg!]) (← app ``src_fail_bind #[α, β, m.appArg!, k])
    if m.isAppOfArity ``ite 5 then
      let a := m.getAppArgs
      let ends (e : Expr) : Bool := e.consumeMData.isAppOf ``SolanaM.fail
      unless copies || ends a[3]! || ends a[4]! do return start
      let arm (x : Expr) : MetaM (Expr × Expr) := do
        if let some r ← stopped? e k x then return r
        let y ← bindLike e x k
        return (y, ← mkEqRefl y)
      let (x, hx) ← arm a[3]!
      let (y, hy) ← arm a[4]!
      let rhs ← app ``ite #[← mkAppM ``SolanaM #[β], a[1]!, a[2]!, x, y]
      return ← onwards rhs (← app ``src_ite_bind_arms #[α, β, a[1]!, a[2]!, a[3]!, a[4]!, x, y, k, hx, hy])
    return start
  -- An arm that fails before anything else is written as that: what follows it is in the other arm as well, so that
  -- it stays written once.
  if e.isAppOfArity ``ite 5 && (e.getArg! 0).isAppOf ``SolanaM then
    let a := e.getAppArgs
    let β := a[0]!.appArg!
    let arm (x : Expr) : MetaM (Expr × Expr × Bool) := do
      if x.consumeMData.isAppOfArity ``SolanaM.fail 2 then return (x, ← mkEqRefl x, false)
      let some (n, h) ← failsFirst? x | return (x, ← mkEqRefl x, false)
      return (← app ``SolanaM.fail #[β, n], h, true)
    let (x, hx, cx) ← arm a[3]!
    let (y, hy, cy) ← arm a[4]!
    if cx || cy then
      let rhs ← app ``ite #[a[0]!, a[1]!, a[2]!, x, y]
      let proof ← app ``ite_arms #[a[0]!, a[1]!, a[2]!, a[3]!, x, a[4]!, y, hx, hy]
      return { expr := rhs, proof? := ← mkExpectedTypeHint proof (← mkEq e rhs) }
  if let some a := pureArg? e then return { expr := ← app ``SolanaM.pure #[e.getArg! (e.getAppNumArgs - 2), a] }
  if let some info ← matchMatcherApp? e then
    if h : info.discrs.size = 1 then
      let r ← within info.discrs[0] fun d => { info with discrs := #[d] }.toExpr
      if let some r' ← reduceKnown? r.expr then return ← (← r.mkEqTrans r').mkEqTrans (← head value r'.expr copies)
    else if let some r ← reduceKnown? e then return ← r.mkEqTrans (← head value r.expr copies)
    -- A match on an `if`: the `if` goes outside.
    if h : info.discrs.size = 1 then
      let d := info.discrs[0].consumeMData
      if d.isAppOfArity ``ite 5 then
        let args := d.getAppArgs
        let f ← withLocalDeclD `d (← inferType d) fun x => do
          mkLambdaFVars #[x] ({ info with discrs := #[x] }.toExpr)
        let proof ← app ``apply_ite #[none, none, f, args[1]!, args[2]!, args[3]!, args[4]!]
        let some (_, _, rhs) := (← inferType proof).eq? | return { expr := e }
        let bs := rhs.getAppArgs
        let rhs := mkAppN rhs.getAppFn (bs.modify 3 (·.headBeta) |>.modify 4 (·.headBeta))
        return { expr := rhs, proof? := proof }
  return { expr := e }

def factOf (c h : Expr) (holds : Bool) : MetaM Fact :=
  return ⟨c, holds, ← mkAppOptM (if holds then ``eq_true else ``eq_false) #[c, h]⟩

/-- The name of a hypothesis `a → b` that a join has kept: the jumps where `a` holds know `b`. -/
def impliedName : Name := `implied

/-- The fact that `h : e` states. -/
def factBy (e h : Expr) : MetaM Fact :=
  match e.not? with
  | some c => factOf c h false
  | none => factOf e h true

/-- What follows from `h : a → b` with the facts known: `b` if `a` holds, and `¬a` if `b` does not. Where `b` is an
implication too, what follows from that. -/
partial def implied? (facts : Array Fact) (h a b : Expr) : MetaM (Option Fact) := do
  let decided? (e : Expr) : MetaM (Option (Bool × Expr)) := do
    let c := e.not?.getD e
    let some f := facts.find? (·.cond == c) | return none
    let p ← if f.holds then mkOfEqTrue f.proof else mkOfEqFalse f.proof
    if e.not?.isNone then return some (f.holds, p)
    return some (!f.holds, ← if f.holds then mkAppM ``not_not_intro #[p] else pure p)
  if let some (true, p) ← decided? a then
    if let .forallE _ a' b' _ := b then return ← implied? facts (mkApp h p) a' b'
    return some (← factBy b (mkApp h p))
  if let some (false, p) ← decided? b then
    let p ← mkAppM ``mt #[h, p]
    match a.not? with
    | some c => return some (← factOf c (← mkAppOptM ``Classical.byContradiction #[c, p]) true)
    | none => return some (← factOf a p false)
  return none

/-- Where `f` says that `a ∨ b` does not hold: that `a` does not and that `b` does not, and so on inside them. A
premise can ask for one of them. -/
partial def neither (f : Fact) : MetaM (Array Fact) := do
  if f.holds then return #[]
  let some (a, b) := f.cond.app2? ``Or | return #[]
  let both ← mkAppM ``Iff.mp #[← mkAppOptM ``not_or #[a, b], ← mkOfEqFalse f.proof]
  let left ← factOf a (← mkAppM ``And.left #[both]) false
  let right ← factOf b (← mkAppM ``And.right #[both]) false
  return #[left] ++ (← neither left) ++ #[right] ++ (← neither right)

/-- The conditions that were matched so far. -/
def conditions : MetaM (Array Fact) := do
  let mut out := #[]
  let mut implications := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isProp d.type then
      let t ← instantiateMVars d.type
      if d.userName.eraseMacroScopes == impliedName then
        if let .forallE _ a b _ := t then implications := implications.push (d.toExpr, a, b)
      else
        let f ← factBy t d.toExpr
        out := (out.push f) ++ (← neither f)
  for (h, a, b) in implications do
    if let some f ← implied? out h a b then out := out.push f
  return out

/-- An `if` on `true = true` or `false = true`. -/
def constantIf? (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``ite 5 do return none
  let a := e.getAppArgs
  let some (_, b, t) := a[1]!.eq? | return none
  unless t.isConstOf ``true do return none
  if b.isConstOf ``true then
    let h ← mkEqTrue (← mkEqRefl b)
    return some { expr := a[3]!, proof? := ← app ``ite_known_true (a.map some |>.push h) }
  if b.isConstOf ``false then
    let h := mkConst ``Bool.false_eq_true
    return some { expr := a[4]!, proof? := ← app ``ite_known_false (a.map some |>.push h) }
  return none

/-- Whether `e` decides a comparison of two words. -/
def comparesWords (e : Expr) : Bool :=
  [``UInt64.decLe, ``UInt64.decLt, ``instDecidableEqUInt64].any (e.isAppOfArity · 2)

/-- The two words that `e` compares, a condition or what decides it. -/
def comparedWords (e : Expr) : Array Expr := e.getAppArgs.extract (e.getAppNumArgs - 2)

/-- The `if` or `decide` with the usual instance, where its own is still about a condition with an `if` on `true` or
`false` in it, or has a variable that the condition has lost, or compares words that are written in another way: with a
definition that is unfolded in the condition.
Both conditions are the same by computing, and then `simp` keeps the instance. A join would put variables into only one
of them. -/
def withUsualInstance? (e : Expr) : MetaM (Option Simp.Result) := do
  let isIf := e.isAppOfArity ``ite 5
  unless isIf || e.isAppOfArity ``Decidable.decide 2 do return none
  -- The condition and its instance, as the two last arguments before the branches.
  let a := if isIf then e.getAppArgs else #[mkConst ``Bool] ++ e.getAppArgs
  let constant (t : Expr) : Bool := t.isAppOfArity ``ite 5 && (t.getArg! 1).eq?.any fun (_, b, t) =>
    t.isConstOf ``true && (b.isConstOf ``true || b.isConstOf ``false)
  let other := comparesWords a[2]! && !a[1]!.hasLooseBVars && comparedWords a[1]! != comparedWords a[2]!
  let kept := (collectFVars {} a[1]!).fvarSet
  let lost := !a[1]!.hasLooseBVars && (a[2]!.find? fun t => t.isFVar && !kept.contains t.fvarId!).isSome
  if !other && !lost && (a[2]!.find? constant).isNone then return none
  let some inst ← synthInstance? (mkApp (mkConst ``Decidable) a[1]!) | return none
  if inst == a[2]! then return none
  if !isIf then
    return some { expr := mkApp2 e.getAppFn a[1]! inst, proof? := mkApp3 (mkConst ``decide_instance) a[1]! a[2]! inst }
  let proof ← app ``ite_instance #[a[0]!, a[1]!, a[2]!, inst, a[3]!, a[4]!]
  return some { expr := mkAppN e.getAppFn (a.set! 2 inst), proof? := proof }

/-- Takes the known branch of every `if` on a condition in `facts`, and changes nothing else: an `if` that comes
later in the source has to stay as it is written, since the jumps to a join point are compared. -/
def takeBranches (facts : Array Fact) (e : Expr) : MetaM Simp.Result := do
  -- Looked at for every part of `e`, so what is known is found by its hash, not one fact after the other.
  let mut conds : Std.HashMap Expr Fact := {}
  let mut lefts : Std.HashSet Expr := {}
  let mut bools : Std.HashMap Expr Fact := {}
  for f in facts do
    conds := conds.insertIfNew f.cond f
    if let some (_, b, t) := f.cond.eq? then
      lefts := lefts.insert b
      if t.isConstOf ``true && !b.isConst then bools := bools.insertIfNew b f
  -- An `and` or an `or` follows from its sides: the compiled code tests them one after the other, so only they are
  -- known. A rule of `split` turns such an `if` into two only where a proof is closed, not here.
  let rec known? (c : Expr) : MetaM (Option (Bool × Expr)) := do
    let said (holds : Bool) (h : Expr) : MetaM (Option (Bool × Expr)) := do
      return some (holds, ← mkExpectedTypeHint h (← mkEq c (mkConst (if holds then ``True else ``False))))
    -- The source may still have `b ≥ a` where `a ≤ b` is known.
    let plain := match c.getAppFnArgs with
      | (``GE.ge, #[α, i, a, b]) => mkApp4 (.const ``LE.le c.getAppFn.constLevels!) α i b a
      | (``GT.gt, #[α, i, a, b]) => mkApp4 (.const ``LT.lt c.getAppFn.constLevels!) α i b a
      | _ => c
    if let some f := conds[plain]? then return ← said f.holds f.proof
    match c with
    | .app (.app (.const ``Or _) a) b =>
      let left ← known? a
      if let some (true, h) := left then return ← said true (← app ``or_known_left #[a, b, h])
      let right ← known? b
      if let some (true, h) := right then return ← said true (← app ``or_known_right #[a, b, h])
      let (some (_, ha), some (_, hb)) := (left, right) | return none
      said false (← app ``or_known_false #[a, b, ha, hb])
    | .app (.app (.const ``And _) a) b =>
      let left ← known? a
      if let some (false, h) := left then return ← said false (← app ``and_known_left #[a, b, h])
      let right ← known? b
      if let some (false, h) := right then return ← said false (← app ``and_known_right #[a, b, h])
      let (some (_, ha), some (_, hb)) := (left, right) | return none
      said true (← app ``and_known_true #[a, b, ha, hb])
    | _ => return none
  -- Nothing is known about a value that is bound further in. So most of what follows is not entered, which can be
  -- too deep for Lean.
  let concerned (e : Expr) : Bool := (e.find? fun e =>
    e.isAppOf ``ite && e.getAppNumArgs ≥ 2 && !(e.getArg! 1).hasLooseBVars ||
      e.isAppOf ``Decidable.decide && e.getAppNumArgs ≥ 1 && !(e.getArg! 0).hasLooseBVars ||
      lefts.contains e).isSome
  let pre (e : Expr) : SimpM Simp.Step := do
    if e.isLambda && !concerned e then return .done { expr := e }
    let a := e.getAppArgs
    if e.isAppOfArity ``ite 5 then
      let some (holds, h) ← known? a[1]! | return .continue
      let proof ← app (if holds then ``ite_known_true else ``ite_known_false) (a.map some |>.push h)
      return .visit { expr := a[if holds then 3 else 4]!, proof? := proof }
    -- What is known may stand in a part that is not reached yet, and a join point does not carry it there.
    if e.isAppOfArity ``Decidable.decide 2 then
      let some (holds, h) ← known? a[0]! | return .continue
      let proof ← mkAppOptM (if holds then ``decide_known_true else ``decide_known_false) #[a[0]!, a[1]!, h]
      return .done { expr := mkConst (if holds then ``true else ``false), proof? := proof }
    if e.isAppOfArity ``BEq.beq 4 || e.isAppOfArity ``bne 4 then
      let equation ← mkEq a[2]! a[3]!
      let some (holds, h) ← known? equation | return .continue
      let c := mkConst (if holds then ``true else ``false)
      let decided ← mkAppM (if holds then ``eq_true else ``eq_false)
        #[← if holds then mkEqRefl c else pure (mkConst ``Bool.false_ne_true)]
      let h ← mkExpectedTypeHint (← mkEqTrans h (← mkEqSymm decided)) (← mkEq equation (← mkEq c (mkConst ``true)))
      if e.isAppOf ``BEq.beq then
        return .done { expr := c, proof? := ← mkAppOptM ``beq_known #[none, a[1]!, none, a[2]!, a[3]!, c, h] }
      return .done {
        expr := mkConst (if holds then ``false else ``true)
        proof? := ← mkAppOptM ``bne_known #[none, a[1]!, none, a[2]!, a[3]!, c, h] }
    -- A `Bool` that was matched is a constant from there on.
    if let some f := bools[e]? then
      if f.holds then return .done { expr := mkConst ``true, proof? := ← mkOfEqTrue f.proof }
      return .done { expr := mkConst ``false, proof? := ← mkAppM ``eq_false_of_ne_true #[← mkOfEqFalse f.proof] }
    return .continue
  let ctx ← Simp.mkContext { zeta := false, iota := false, beta := false, proj := false }
  let post (e : Expr) : SimpM Simp.Step := do
    if let some r ← constantIf? e then return .visit r
    -- An arm that asks the same again has only one of its own arms left.
    if e.isAppOfArity ``ite 5 && !(e.getArg! 0).isAppOf ``SolanaM then
      let a := e.getAppArgs
      for (arm, lemmaName, taken) in [(3, ``ite_then_same, 3), (4, ``ite_else_same, 4)] do
        let inner := a[arm]!
        unless inner.isAppOfArity ``ite 5 && inner.getArg! 1 == a[1]! do continue
        let b := inner.getAppArgs
        let args := if arm == 3 then #[b[3]!, b[4]!, a[4]!] else #[a[3]!, b[3]!, b[4]!]
        let proof ← mkAppOptM lemmaName ((#[a[0]!, a[1]!, a[2]!, b[2]!] ++ args).map some)
        return .visit { expr := mkAppN e.getAppFn (a.set! arm b[taken]!), proof? := proof }
    -- What is known can leave a value that no longer depends on the other conditions.
    if e.isAppOfArity ``ite 5 && !(e.getArg! 0).isAppOf ``SolanaM && e.getArg! 3 == e.getArg! 4 then
      return .done { expr := e.getArg! 3, proof? := ← mkAppOptM ``ite_self ((e.getAppArgs.extract 0 4).map some) }
    if let some r ← withUsualInstance? e then return .done r
    return .done { expr := e }
  return (← Simp.main e ctx {} { pre, post }).1

/-- The known branches of `e`, an `if`, down to what it does first. What comes later stays as it is written: jumps
to one join point know different things, and what they have in common has to be seen there. -/
partial def takeFirst (facts : Array Fact) (e : Expr) : MetaM Simp.Result := do
  unless e.isAppOfArity ``ite 5 do return { expr := e }
  let a := e.getAppArgs
  let r ← withLocalDeclsDND #[(`x, a[0]!), (`y, a[0]!)] fun xs => do
    let e := mkAppN e.getAppFn (a.extract 0 3 ++ xs)
    let r ← takeBranches facts e
    let arms := a.extract 3 5
    return { expr := r.expr.replaceFVars xs arms, proof? := ← r.proof?.mapM fun h => do
      return mkAppN (← mkLambdaFVars xs (← mkExpectedTypeHint h (← mkEq e r.expr))) arms : Simp.Result }
  if r.expr.isAppOfArity ``ite 5 then return r
  r.mkEqTrans (← takeFirst facts r.expr)

/-- Whether one of the rules of `split` can be about the condition `c`: only those are tried there, since matching
each rule with each `if` costs far more than looking at the condition once. -/
def splitCondition (c : Expr) : MetaM Bool := do
  let c ← whnfR c
  if c.isAppOf ``And || c.isAppOf ``Not || c.isAppOf ``ite then return true
  unless c.isAppOfArity ``Eq 3 && c.appArg!.isConstOf ``true do return false
  let b ← whnfR c.appFn!.appArg!
  return [``and, ``or, ``BEq.beq, ``Bool.xor, ``not, ``ite, ``bne].any b.getAppFn.isConstOf

/-- An `if` on `&&`, `||`, `!` and the like as `if`s on their operands, in all of its branches. The source has
copies of a branch, and all of them have to come out the same. -/
partial def split (e : Expr) : MetaM Simp.Result := do
  unless e.isAppOfArity ``ite 5 do return { expr := e }
  let a := e.getAppArgs
  if let some r ← constantIf? e then return ← r.mkEqTrans (← split r.expr)
  let rules : List Name := if ← splitCondition a[1]! then [``ite_band, ``ite_bor, ``ite_beq, ``ite_bxor,
    ``ite_bnot, ``ite_andP, ``ite_not, ``ite_iteBool, ``ite_iteProp, ``ite_bne] else []
  for rule in rules do
    let thm ← mkConstWithFreshMVarLevels rule
    let (xs, _, t) ← forallMetaTelescope (← inferType thm)
    let some (_, lhs, rhs) := t.eq? | continue
    if ← withReducible <| isDefEq lhs e then
      for x in xs do
        if (← isClass? (← inferType x)).isSome && !(← instantiateMVars x).getAppFn.isConst then
          discard <| isDefEq x (← synthInstance (← instantiateMVars (← inferType x)))
      let r : Simp.Result := { expr := ← instantiateMVars rhs, proof? := ← instantiateMVars (mkAppN thm xs) }
      return ← r.mkEqTrans (← split r.expr)
  -- The arms of a value are brought to their form by themselves, each only once.
  unless a[0]!.isAppOf ``SolanaM do return { expr := e }
  let x ← split a[3]!
  let y ← split a[4]!
  if x.expr == a[3]! && y.expr == a[4]! then return { expr := e }
  let proof ← app ``ite_arms #[none, a[1]!, a[2]!, a[3]!, x.expr, a[4]!, y.expr, ← x.getProof, ← y.getProof]
  return { expr := ← app ``ite #[a[0]!, a[1]!, a[2]!, x.expr, y.expr], proof? := proof }

/-- An `if` between two values of a structure as one value, with the `if` in its fields. Then a match on it goes on,
whether the condition is known or not. -/
def structOf? (e : Expr) : MetaM (Option Simp.Result) := do
  let a := e.getAppArgs
  let (some x, some y) := (← isConstructorApp? a[3]!, ← isConstructorApp? a[4]!) | return none
  unless x.name == y.name && x.numFields > 0 && isStructure (← getEnv) x.induct do return none
  let n := x.numParams
  let (xs, ys) := (a[3]!.getAppArgs, a[4]!.getAppArgs)
  let f := mkAppN a[3]!.getAppFn (xs.extract 0 n)
  unless xs.size == ys.size && f == mkAppN a[4]!.getAppFn (ys.extract 0 n) do return none
  let arms (u v : Expr) : MetaM Expr := app ``ite #[none, a[1]!, a[2]!, u, v]
  let mut (g, h) := (f, f)
  let mut out := f
  let mut proof ← mkAppOptM ``ite_self #[none, a[1]!, a[2]!, f]
  for u in xs.extract n xs.size, v in ys.extract n ys.size do
    unless (← whnfR (← inferType g)).isArrow do return none
    let step ← app ``ite_app #[none, none, a[1]!, a[2]!, g, h, u, v]
    let (w, same) ← if u == v then pure (u, ← mkAppOptM ``ite_self #[none, a[1]!, a[2]!, u]) else do
      let w ← arms u v
      pure (w, ← mkEqRefl w)
    proof ← mkEqTrans step (← mkCongr proof same)
    (g, h, out) := (.app g u, .app h v, .app out w)
  return some { expr := out, proof? := proof }

/-- `>>=` and `pure` of another monad than `SolanaM`, such as a reader of a record, as its instance says. -/
def otherMonad? (e : Expr) : MetaM (Option Expr) := do
  unless (e.isAppOfArity ``Bind.bind 6 || e.isAppOfArity ``Pure.pure 4) && !(e.getArg! 0).isConstOf ``SolanaM do
    return none
  let some e' ← withReducibleAndInstances <| unfoldDefinition? e | return none
  return if e'.getAppFn.isConst then some e' else none

/-- One step towards the field of the structure that `e` takes. A reader also has a specification and its proof, and
these are not to be brought to any form. -/
def field? (defs : NameSet) (e : Expr) : MetaM (Option Expr) := do
  let .const n _ := e.getAppFn | return none
  let some info := (← getEnv).getProjectionFnInfo? n | return none
  let args := e.getAppArgs
  let some s := args[info.numParams]? | return none
  if info.fromClass then return none
  let s := s.consumeMData.headBeta
  if let some c ← isConstructorApp? s then
    let some field := s.getAppArgs[c.numParams + info.i]? | return none
    return some (mkAppN field (args.extract (info.numParams + 1) args.size)).headBeta
  let onwards (s' : Expr) : Expr := mkAppN e.getAppFn (args.set! info.numParams s'.headBeta)
  if let some s' ← otherMonad? s then return some (onwards s')
  let .const d us := s.getAppFn | return none
  unless defs.contains d do return none
  let some (.defnInfo d) := (← getEnv).find? d | return none
  return some (onwards ((d.value.instantiateLevelParams d.levelParams us).beta s.getAppArgs))

/-- Whether `e` is a structure with functions as fields, such as a `Query`: a description of what to do, of which only
the fields that are asked for matter. The others can be large, such as its model without memory. -/
def isDescription (e : Expr) : MetaM Bool := do
  let .const n _ := e.getAppFn | return false
  let env ← getEnv
  let some info := env.find? n | return false
  unless e.getAppNumArgs == info.type.getNumHeadForalls do return false
  let .const s _ := info.type.getForallBody.getAppFn | return false
  unless isStructure env s && !isClass env s do return false
  let ctor := getStructureCtor env s
  let rec anyFunction : Nat → Expr → Bool
    | 0, .forallE _ t b _ => t.isForall || anyFunction 0 b
    | k + 1, .forallE _ _ b _ => anyFunction k b
    | _, _ => false
  return anyFunction ctor.numParams ctor.type

/-- The usual instance for the condition of `e`, an `ite`, `dite` or `decide`, where the type of its instance does
not say the condition as it is written. -/
def ownInstance? (e : Expr) : MetaM (Option Simp.Result) := do
  let branching := e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5
  unless branching || e.isAppOfArity ``Decidable.decide 2 do return none
  let first := if branching then 1 else 0
  let condition := e.getArg! first
  let instance' := e.getArg! (first + 1)
  if (← instantiateMVars (← inferType instance')).appArg! == condition then return none
  let some usual ← synthInstance? (mkApp (mkConst ``Decidable) condition) | return none
  if usual == instance' then return none
  let a := e.getAppArgs
  if !branching then
    return some
      { expr := mkApp2 e.getAppFn condition usual
        proof? := mkApp3 (mkConst ``decide_instance) condition instance' usual }
  let exchange := if e.isAppOf ``ite then ``ite_instance else ``dite_instance
  let proof ← app exchange #[a[0]!, condition, instance', usual, a[3]!, a[4]!]
  return some { expr := mkAppN e.getAppFn (a.set! 2 usual), proof? := proof }

/-- `e` with `ownInstance?` done in all of its parts.

The handler language unfolds constants in conditions and not in their instances. This is done where a body comes in,
before anything rewrites the conditions: the kernel still sees at once that both say the same, and from then on every
rewrite changes a condition and its instance together. -/
def usualEverywhere (e : Expr) : MetaM Simp.Result := do
  let ctx ← Simp.mkContext (config := { zeta := false, beta := false, eta := false, iota := false, proj := false })
    (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let post (t : Expr) : SimpM Simp.Step := do
    if let some r ← ownInstance? t then return .done r
    return .continue
  return (← Simp.main e ctx (methods := { post })).1

/-- Does not go below what is not decided yet: the arms of a match or `if` on an unknown value, and what
follows an operation. The walk comes there with less left open. -/
def stopEarly (defs : NameSet) (whole copies : Bool) (e : Expr) : SimpM Simp.Step := do
  let below (d : Expr) (put : Expr → MetaM Expr) (settled : Expr → MetaM Bool) : SimpM Simp.Step := do
    let r ← Simp.simp d
    let e' := (← put r.expr).headBeta
    let result : Simp.Result ← match (← stated d r).proof? with
      | none => pure { expr := e' }
      | some h =>
        let f ← withLocalDeclD `d (← inferType d) fun x => do mkLambdaFVars #[x] (← put x)
        pure { expr := e', proof? := ← mkCongrArg f (← mkExpectedTypeHint h (← mkEq d r.expr)) }
    if ← settled r.expr then return .visit result
    if whole then return .continue (some result)
    return .done result
  if let .letE _ t v b _ := e then
    -- An instance in `b` can be about the proposition as it is written.
    if t.isProp then return .visit { expr := b.instantiate1 v }
    return ← below v (fun v => return b.instantiate1 v) fun _ => return true
  if let some (m, k) := bindParts? e then
    let r ← Simp.simp m
    let result ← bindAfter e m k r
    let next ← head (fun e => return { expr := e }) result.expr copies
    unless next.expr == result.expr do return .visit (← result.mkEqTrans next)
    unless whole do return .done result
    let k' ← Simp.simp k
    let f := result.expr.appFn!
    let rest : Simp.Result := { expr := .app f k'.expr, proof? := ← k'.proof?.mapM (mkCongrArg f ·) }
    return .done (← result.mkEqTrans rest)
  -- By delta: its equation would have `simp` check the proof that it takes, which computes the source.
  if e.getAppFn.isConstOf `LeanSVM.Verify.DslEvent.verifiedBody && e.getAppNumArgs ≥ 4 then
    let a := e.getAppArgs
    let body := (mkAppN a[1]! (a.extract 4 a.size)).headBeta
    let r ← usualEverywhere body
    let some h := r.proof? | return .visit { expr := body }
    return .visit { expr := r.expr, proof? := some (← mkExpectedTypeHint h (← mkEq e r.expr)) }
  if let some e' ← field? defs e then return .visit { expr := e' }
  if ← isDescription e then return .done { expr := e }
  if let some e' ← otherMonad? e then return .visit { expr := e' }
  if e.isAppOfArity ``Decidable.decide 2 then
    -- The instance can be about a constant that is unfolded by now, so the usual one is put in its place.
    let (p, i) := (e.getArg! 0, e.getArg! 1)
    let j := (← synthInstance? (mkApp (mkConst ``Decidable) p)).getD i
    let e' ← app ``ite #[mkConst ``Bool, p, j, mkConst ``true, mkConst ``false]
    return .visit { expr := e', proof? := mkAppN (mkConst ``decide_as_ite) #[p, i, j] }
  if e.isAppOfArity ``ite 5 then
    let parts ← split e
    unless parts.expr == e do return .visit parts
    let a := e.getAppArgs
    let r ← Simp.simp a[1]!
    if r.expr.isTrue then
      let h ← mkExpectedTypeHint (← r.getProof) (← mkEq a[1]! (mkConst ``True))
      return .visit { expr := a[3]!, proof? := ← app ``ite_known_true (a.map some |>.push h) }
    if r.expr.isFalse then
      let h ← mkExpectedTypeHint (← r.getProof) (← mkEq a[1]! (mkConst ``False))
      return .visit { expr := a[4]!, proof? := ← app ``ite_known_false (a.map some |>.push h) }
    if r.expr == a[1]! then
      if a[0]!.isAppOf ``SolanaM && !whole then return .done { expr := e }
      -- A value is copied to where it is used, so all of it is brought to its form first.
      let x ← Simp.simp a[3]!
      let y ← Simp.simp a[4]!
      if x.expr == y.expr && !a[0]!.isAppOf ``SolanaM then
        let proof ← app ``ite_arms #[none, a[1]!, a[2]!, a[3]!, x.expr, a[4]!, x.expr, ← x.getProof, ← y.getProof]
        let proof ← mkEqTrans proof (← mkAppOptM ``ite_self #[none, a[1]!, a[2]!, x.expr])
        return .done { expr := x.expr, proof? := proof }
      let result : Simp.Result ← if x.expr == a[3]! && y.expr == a[4]! then pure { expr := e } else
        let proof ← app ``ite_arms #[none, a[1]!, a[2]!, a[3]!, x.expr, a[4]!, y.expr, ← x.getProof, ← y.getProof]
        pure { expr := ← app ``ite #[a[0]!, a[1]!, a[2]!, x.expr, y.expr], proof? := proof }
      if let some r ← structOf? result.expr then return .visit (← result.mkEqTrans r)
      return .done result
    let h ← r.getProof
    let h ← mkExpectedTypeHint h (← mkEq a[1]! r.expr)
    -- The rules about conditions are stated with the usual instances.
    let inst ← match ← synthInstance? (mkApp (mkConst ``Decidable) r.expr) with
      | some inst => pure inst
      | none => app ``decidable_of_decidable_of_eq #[a[1]!, r.expr, a[2]!, h]
    let proof ← app ``ite_cond_congr #[none, a[1]!, r.expr, a[2]!, inst, a[3]!, a[4]!, h]
    return .visit { expr := ← app ``ite #[a[0]!, r.expr, inst, a[3]!, a[4]!], proof? := proof }
  if let some info ← matchMatcherApp? e then
    if h : info.discrs.size = 1 then
      if let some r ← reduceKnown? e then return .visit r
      return ← below info.discrs[0] (fun d => return { info with discrs := #[d] }.toExpr) fun d => do
        return (← reduceKnown? ({ info with discrs := #[d] }.toExpr)).isSome
  return .continue

/-- `e` in the form in which it is compared, as far as it is reached, or all of it. -/
def Env.normal (env : Env) (e : Expr) (whole := false) (copies := true) : MetaM Simp.Result := do
  let methods := Simp.mkDefaultMethodsCore env.simprocs
  let explicit (e : Expr) : Simp.Step → MetaM Simp.Step
    | .done r => return .done (← stated e r)
    | .visit r => return .visit (← stated e r)
    | .continue (some r) => return .continue (some (← stated e r))
    | step => return step
  let methods := { methods with post := fun e => do
    if let some r ← withUsualInstance? e then return .visit r
    explicit e (← methods.post e) }
  let methods := { methods with pre := fun e => do
    match ← explicit e (← stopEarly env.defs whole copies e) with
    | .continue none => explicit e (← methods.pre e)
    | .done r =>
      -- A rule may be about the whole, such as the theorem about a call whose result is dropped.
      match ← methods.post r.expr with
      | .done r' | .visit r' | .continue (some r') =>
        if r'.expr == r.expr then return .done r else return .visit (← r.mkEqTrans r')
      | .continue none => return .done r
    | step => return step }
  return (← Simp.main e env.rules {} methods).1

/-- The most operations that `Env.inOrder` goes through. -/
def maxOperations : Nat := 4096

/-- The action `e` with every operation and condition in its form, one after the other. `Env.normal` goes a level
deeper with every operation, and Lean limits the depth. What follows an `if` is not copied into its arms. -/
partial def Env.inOrder (env : Env) (e : Expr) : StateT Nat MetaM Simp.Result := withCurrHeartbeats do
  checkSystem "svm_same"
  modify (· + 1)
  if (← get) > maxOperations then throwError "svm_same: too many operations"
  let r ← env.normal e (copies := false)
  let e := r.expr
  if let some (m, k) := bindParts? e then
    let start ← if m.isAppOfArity ``ite 5 then do
        let m' ← env.inOrder m
        bindAfter e m k m'
      else pure { expr := e }
    let r ← r.mkEqTrans start
    let e := r.expr
    let .lam x α _ info := k | return r
    withLocalDecl x info α fun x => do
      let b ← env.inOrder (k.beta #[x])
      let h ← mkExpectedTypeHint (← b.getProof) (← mkEq (k.beta #[x]) b.expr)
      let h ← mkCongrArg e.appFn! (← mkFunExt (← mkLambdaFVars #[x] h))
      r.mkEqTrans { expr := .app e.appFn! (← mkLambdaFVars #[x] b.expr), proof? := h }
  else if e.isAppOfArity ``ite 5 && (e.getArg! 0).isAppOf ``SolanaM then
    let a := e.getAppArgs
    let x ← env.inOrder a[3]!
    let y ← env.inOrder a[4]!
    let proof ← app ``ite_arms #[none, a[1]!, a[2]!, a[3]!, x.expr, a[4]!, y.expr, ← x.getProof, ← y.getProof]
    r.mkEqTrans { expr := ← app ``ite #[a[0]!, a[1]!, a[2]!, x.expr, y.expr], proof? := proof }
  else return r

def normal (e : Expr) : SameM Simp.Result := do (← read).normal e

/-- The name of the equation for a value that a variable stands for. -/
def valueName : Name := `value

/-- The words that are constants by an implication `a → x = 5` whose `a` is known, each with the proof. -/
def constantWords (known? : Option (Array Fact) := none) : MetaM (Array (Expr × Expr × Expr)) := do
  if !(← getLCtx).any (·.userName.eraseMacroScopes == impliedName) then return #[]
  return (← known?.getDM conditions).filterMap fun f => do
    let (_, x, v) ← f.cond.eq?
    guard (f.holds && x.isFVar && v.isAppOf ``OfNat.ofNat)
    return (x, v, mkApp2 (mkConst ``of_eq_true) f.cond f.proof)

/-- The first `if x = k then x else y` in `e`, and the lemma that writes `k` in it. -/
def namedInIf? (e : Expr) : Option (Expr × Expr) := do
  let i ← e.find? fun i => i.isAppOfArity ``ite 5 && !i.hasLooseBVars &&
    ((i.getArg! 1).eq?.any fun (t, x, k) => (t.isConstOf ``UInt64 || t.isConstOf ``UInt8) && x != k &&
      i.getArg! 3 == x)
  let (t, x, k) ← (i.getArg! 1).eq?
  let lemmaName := if t.isConstOf ``UInt64 then ``written64 else ``written8
  return (i, mkApp3 (mkConst lemmaName) x (i.getArg! 4) k)

/-- `c` with `k` written in every `if x = k then x else y`, and the proof of the equation with `c`. -/
partial def writeNamed (c : Expr) (proof : Expr) (fuel := 64) : MetaM (Expr × Expr) := do
  let some (i, eq) := namedInIf? c | return (c, proof)
  let some (_, _, to) := (← inferType eq).eq? | return (c, proof)
  -- Only this very term is replaced. To find the terms that are equal by definition, Lean compares it with every
  -- other `if` of `c`, and can unfold the numbers of their conditions until it has no more depth.
  let hole : Expr := .fvar ⟨`writeNamed⟩
  let body := (c.replace fun t => if t == i then some hole else none).abstract #[hole]
  if fuel == 0 || !body.hasLooseBVars then return (c, proof)
  let step ← mkCongrArg (.lam `x (← inferType i) body .default) eq
  writeNamed (body.instantiate1 to) (← mkEqTrans proof step) (fuel - 1)

/-- What the hypotheses about named values allow to replace, by what, and the proof that both are the same. -/
def valueEquations : MetaM (Array (Expr × Expr × Expr)) := do
  let mut out := #[]
  let mut known? := none
  for d in ← getLCtx do
    if d.userName.eraseMacroScopes == valueName then
      let some (_, v, x) := (← instantiateMVars d.type).eq? | continue
      if v.isFVar || v.isAppOf ``OfNat.ofNat then
        out := out.push (x, v, ← mkEqSymm d.toExpr)
        continue
      -- Two values of one name are left as an equation of terms once one of them stands for it.
      if !x.isFVar && (x.find? (· == v)).isSome then continue
      out := out.push (v, x, d.toExpr)
      if (v.find? (·.isAppOf ``ite)).isSome then
        let known ← known?.getDM conditions
        known? := some known
        let r ← takeBranches known v
        if r.expr != v then
          let h ← mkEqTrans (← mkEqSymm (← r.getProof)) d.toExpr
          -- A value that is a variable or a number itself stands for `x`, and not the other way round.
          if r.expr.isFVar || r.expr.isAppOf ``OfNat.ofNat then out := out.push (x, r.expr, ← mkEqSymm h)
          -- What is shorter under what is known can be a part of `x`, and replacing it would never end.
          else if (x.find? (· == r.expr)).isNone then out := out.push (r.expr, x, h)
        -- A source that has computed a value again writes the number where the definition has the word.
        let (w, eq) ← writeNamed v (← mkEqRefl v)
        if w != v && !w.isFVar && !w.isAppOf ``OfNat.ofNat && (x.find? (· == w)).isNone then
          out := out.push (w, x, ← mkEqTrans (← mkEqSymm eq) d.toExpr)
  return out ++ (← constantWords known?)

/-- `e` with every field of a structure that is written out in its place. -/
partial def plainFields (env : Environment) (e : Expr) : Expr :=
  let rec field? (t : Expr) : Option Expr := do
    let (i, s) ← if let .proj _ i s := t then some (i, s) else do
      let info ← env.getProjectionFnInfo? (← t.getAppFn.constName?)
      guard (!info.fromClass && t.getAppNumArgs == info.numParams + 1)
      some (info.i, t.appArg!)
    let s := (field? s).getD s
    let .ctorInfo c ← env.find? (← s.getAppFn.constName?) | none
    s.getAppArgs[c.numParams + i]?
  e.replace fun t => (field? t).map (plainFields env)

/-- `mkCongrArg f h` for `f` from `α` to `β`, without inferring the type of `f h`: for that Lean writes `f` out twice
more, and the terms are large. Where `mkCongrArg` does more than to apply `congrArg`, it is left to it. -/
def congrKnown (α β f h : Expr) : MetaM Expr := do
  if h.isAppOfArity ``Eq.refl 2 || h.isAppOfArity ``congrArg 6 || h.isAppOfArity ``congrFun 6 then
    return ← mkCongrArg f h
  let some (_, a, b) := (← whnfD (← inferType h)).eq? | mkCongrArg f h
  return mkApp6 (mkConst ``congrArg [← getLevel α, ← getLevel β]) α β a b f h

/-- `first.mkEqTrans next`, where the proof of `first` is one of `start = first.expr` in `β`: the same proof, without
inferring the two types. -/
def transKnown (β start : Expr) (first next : Simp.Result) : MetaM Simp.Result := do
  let some p := first.proof? | return next
  let some q := next.proof? | return { next with proof? := p }
  if p.isAppOf ``Eq.refl then return next
  if q.isAppOf ``Eq.refl then return { next with proof? := p }
  return { next with proof? := mkApp6 (mkConst ``Eq.trans [← getLevel β]) β start first.expr next.expr p q }

/-- Replaces in `e` by these equations, one after the other. -/
def replaceBy (equations : Array (Expr × Expr × Expr)) (e : Expr) : MetaM Simp.Result := do
  let mut out : Simp.Result := { expr := e }
  let mut first := true
  let β ← inferType e
  for (v, x, h) in equations do
    if (out.expr.find? (· == v)).isNone then continue
    if first then
      first := false
      -- The instance beside a condition can still have the pair where the condition has its field. With the name in
      -- only one of them it would be about another condition.
      let plain := plainFields (← getEnv) e
      if plain != e then out := { expr := plain, proof? := ← mkExpectedTypeHint (← mkEqRefl plain) (← mkEq e plain) }
    let α ← inferType x
    let f ← withLocalDeclD `x α fun y => do
      mkLambdaFVars #[y] (out.expr.replace fun t => if t == v then some y else none)
    out ← transKnown β e out { expr := f.beta #[x], proof? := ← congrKnown α β f h }
  return out

/-- For each named value that is defined as another one is, that one, and the proof that both are the same. The names in
the definitions count by what they stand for in turn. -/
def sameNamed : MetaM (Array (Expr × Expr × Expr)) := do
  let values ← (← getLCtx).foldlM (init := #[]) fun out d => do
    unless d.userName.eraseMacroScopes == valueName do return out
    let some (_, v, x) := (← instantiateMVars d.type).eq? | return out
    return if x.isFVar then out.push (v, x, d.toExpr) else out
  let mut same := #[]
  for _ in values do
    let mut seen : Std.HashMap Expr (Expr × Expr) := {}
    let mut found := #[]
    for (v, x, h) in values do
      if (same ++ found).any (·.1 == x) then continue
      let v' ← replaceBy same v
      let h' ← mkEqTrans (← mkEqSymm (← v'.getProof)) h
      match seen[v'.expr]? with
      | some (y, k) => if x != y then found := found.push (x, y, ← mkEqTrans (← mkEqSymm h') k)
      | none => seen := seen.insert v'.expr (x, h')
    if found.isEmpty then break
    same := same ++ found
  return same

/-- `e` with a variable put for a value that is computed again. The value may be an `if` of which the branch is known
by now, and then it is the value in that branch. -/
def foldValues (e : Expr) : MetaM Simp.Result := do replaceBy (← valueEquations) e

/-- `valueEquations`, computed once under the same hypotheses: a join settles word after word under each of its jumps,
and every attempt does it again. -/
def Env.values (env : Env) : MetaM (Array (Expr × Expr × Expr)) := do
  let some kept := env.named | valueEquations
  let key := (← getLCtx).getFVarIds
  if let some out := (← kept.get)[key]? then return out
  let out ← valueEquations
  unless out.any (fun (v, x, h) => v.hasMVar || x.hasMVar || h.hasMVar) do kept.modify (·.insert key out)
  return out

/-- `r` in its form where `known` holds. What a known branch leaves can uncover another `if` that is known.

`equations` are those of `valueEquations`, which only depend on the hypotheses. A caller that settles several things
under the same hypotheses computes them once. -/
def Env.settle (env : Env) (known : Array Fact) (r : Expr)
    (equations : Option (Array (Expr × Expr × Expr)) := none) : MetaM Simp.Result := do
  let equations ← equations.getDM env.values
  let mut out ← takeBranches known r
  repeat
    let e := out.expr
    out ← out.mkEqTrans (← env.normal e)
    out ← out.mkEqTrans (← replaceBy equations out.expr)
    out ← out.mkEqTrans (← takeBranches known out.expr)
    if out.expr == e then break
  return out

def settle (known : Array Fact) (r : Expr) (equations : Option (Array (Expr × Expr × Expr)) := none) :
    SameM Simp.Result := do
  (← read).settle known r equations

/-- All of `r` in its form where `known` holds. -/
def settleAll (known : Array Fact) (r : Expr) : SameM Simp.Result := do
  let r ← settle known r
  let r ← r.mkEqTrans (← ((← read).inOrder r.expr).run 0).1
  r.mkEqTrans (← settle known r.expr)

/-- `l` with the block `d` unfolded that it is, or that stands before its first bind. -/
def unfoldCalled (d : ConstantInfo) (l : Expr) : SameM Simp.Result := do
  let code (e : Expr) : Expr := (d.instantiateValueLevelParams! e.getAppFn.constLevels!).beta e.getAppArgs
  let called := match bindParts? l with
    | some (m, _) => mkAppN l.getAppFn (l.getAppArgs.set! (l.getAppNumArgs - 2) (code m))
    | none => code l
  let r ← usualEverywhere called
  let some h := r.proof? | normal called
  let start : Simp.Result := { expr := r.expr, proof? := some (← mkExpectedTypeHint h (← mkEq l r.expr)) }
  start.mkEqTrans (← normal r.expr)

def sides (g : MVarId) : MetaM (Expr × Expr) := do
  let some (_, l, r) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwTacticEx `svm_same g "no equation"
  return (l, r)

/-- Goes on with `l = r` where these are the results of rewriting the sides of `g`. -/
def change (g : MVarId) (l r : Simp.Result) : MetaM MVarId := g.withContext do
  let g' ← mkFreshExprSyntheticOpaqueMVar (← mkEq l.expr r.expr) (← g.getTag)
  let mut proof := g'
  if let some h := l.proof? then proof ← mkEqTrans h proof
  if let some h := r.proof? then proof ← mkEqTrans proof (← mkEqSymm h)
  g.assign proof
  return g'.mvarId!

/-- The terms that stand in `e`, itself among them, each once. -/
def termsIn (e : Expr) (found : Std.HashSet Expr := {}) : Std.HashSet Expr :=
  if found.contains e then found else
  let found := found.insert e
  match e with
  | .app f a => termsIn a (termsIn f found)
  | .lam _ d b _ | .forallE _ d b _ => termsIn b (termsIn d found)
  | .letE _ t v b _ => termsIn b (termsIn v (termsIn t found))
  | .mdata _ b | .proj _ _ b => termsIn b found
  | _ => found

/-- Whether what `f` says can change the form of a term: one of the things it compares stands among its `parts`. -/
def concerns (f : Fact) (parts : Std.HashSet Expr) : Bool :=
  let c := f.cond.not?.getD f.cond
  let compared := match c.getAppFnArgs with
    | (``Eq, #[_, a, b]) => #[a, b]
    | (``LE.le, #[_, _, a, b]) => #[a, b]
    | (``LT.lt, #[_, _, a, b]) => #[a, b]
    | _ => #[c]
  -- A constant such as `true` or `0` stands everywhere.
  let compared := compared.filter (·.hasFVar)
  compared.isEmpty || compared.any parts.contains

/-- The proof `h` that was made where the facts `used` had their proofs, with those that they have in `known`. `none`:
one of them is not known, or `h` has a variable that is not here. -/
def provedHere? (known : Std.HashMap (Expr × Bool) Expr) (used : Array (Expr × Bool × Expr)) (h : Option Expr) :
    MetaM (Option (Option Expr)) := do
  let mut other : Std.HashMap Expr Expr := {}
  for (c, holds, old) in used do
    let some new := known[(c, holds)]? | return none
    if new == old then continue
    other := other.insert old new
    -- The proof of the condition itself, where it is what the equation is made of.
    if old.isAppOfArity ``eq_true 2 || old.isAppOfArity ``eq_false 2 then
      let own ← if new.isAppOfArity old.getAppFn.constName! 2 then pure new.appArg!
        else if holds then mkOfEqTrue new else mkOfEqFalse new
      other := other.insert old.appArg! own
  let some h := h | return some none
  let h := if other.isEmpty then h else h.replace (other[·]?)
  let lctx ← getLCtx
  unless (collectFVars {} h).fvarIds.all lctx.contains do return none
  return some (some h)

/-- What is known, where a condition that has an `if` itself is in its form under the others.

One split adds few facts, so a form found before is taken again where the facts that it rests on are known, with their
proofs from here, and no other one `concerns` it. It rests on those that speak of the condition, before or after, and on
those that its proof has: a sibling case has these, and not all that was known where the form was found. Where another
one concerns it, the settling goes on from the form found before. A fact that bears on the condition only through
arithmetic over others is not seen: the form taken then is true, but perhaps less settled. A leaf that stays open in the
whole walk and is closed in a replay of it alone can come from this. -/
def settledConditions : SameM (Array Fact) := do
  let (nested, plain) := (← conditions).partition fun f => (f.cond.find? (·.isAppOf ``ite)).isSome
  let known : Std.HashMap (Expr × Bool) Expr :=
    plain.foldl (init := {}) fun m f => m.insert (f.cond, f.holds) f.proof
  let mut equations := none
  let mut out := plain
  for f in nested do
    let entries := (← get).nested.getD (f.cond, f.holds) []
    -- The fact with the condition `cond`, where `h` says that it is the same as its own.
    let withForm (cond : Expr) (h : Option Expr) : MetaM Fact := do
      let proof ← match h with
        | some h => mkEqTrans (← mkEqSymm h) f.proof
        | none => pure f.proof
      return { f with cond, proof }
    let mut start : Option (Form × Option Expr) := none
    let mut still : Option (Form × Option Expr) := none
    for old in entries do
      -- An entry of a sibling case can rest on facts that are not known here.
      let some h ← provedHere? known old.used old.rewrite | continue
      if start.isNone then start := some (old, h)
      let had : Std.HashSet (Expr × Bool) := old.used.foldl (init := {}) fun s (c, holds, _) => s.insert (c, holds)
      unless plain.any fun g => !had.contains (g.cond, g.holds) && concerns g old.parts do
        still := some (old, h)
        break
    if let some (old, h) := still then
      out := out.push (← withForm old.cond h)
      continue
    let (cond, before) := match start with
      | some (old, h) => (old.cond, h)
      | none => (f.cond, none)
    let values ← equations.getDM valueEquations
    equations := some values
    let counter := (← read).stopped
    let stops : BaseIO Nat := match counter with
      | some count => count.get
      | none => pure 0
    let stoppedBefore ← stops
    let c ← settle plain cond values
    let rewrite ← match before, c.proof? with
      | some a, some b => pure (some (← mkEqTrans a b))
      | some a, none => pure (some a)
      | none, b => pure b
    let new ← withForm c.expr rewrite
    out := out.push new
    -- Where a search was stopped, more room can settle it further.
    unless (← stops) == stoppedBefore do continue
    let was := termsIn cond
    let after := termsIn c.expr
    let inProof := termsIn new.proof
    let used := plain.filterMap fun g =>
      if concerns g was || concerns g after || inProof.contains g.proof then some (g.cond, g.holds, g.proof) else none
    modify fun s => { s with nested := s.nested.insert (f.cond, f.holds) (⟨used, c.expr, rewrite, after⟩ :: entries) }
  return out

/-- The number of a constant is that constant. -/
def constantNumber? (e : Expr) : Option Expr := do
  guard (e.isAppOfArity ``UInt64.toNat 1 || e.isAppOfArity ``UInt8.toNat 1)
  guard (e.appArg!.isAppOfArity ``OfNat.ofNat 3)
  return mkNatLit (← (e.appArg!.getArg! 1).rawNatLit?)

/-- What a fact about two words or bytes says about numbers. -/
def orderFact? (f : Fact) : MetaM (Option Expr) := do
  let rules? := match f.cond.getAppFnArgs with
    | (``LE.le, #[t, _, _, _]) => some (t, ``UInt64.le_iff_toNat_le, ``UInt8.le_iff_toNat_le)
    | (``LT.lt, #[t, _, _, _]) => some (t, ``UInt64.lt_iff_toNat_lt, ``UInt8.lt_iff_toNat_lt)
    | (``Eq, #[t, _, _]) => some (t, ``UInt64.toNat_inj, ``UInt8.toNat_inj)
    | _ => none
  let some (t, wide, narrow) := rules? | return none
  let some rule := if t.isConstOf ``UInt64 then some wide else if t.isConstOf ``UInt8 then some narrow else none
    | return none
  let h ← if f.holds then mkOfEqTrue f.proof else mkOfEqFalse f.proof
  let rule ← mkConstWithFreshMVarLevels rule
  let (xs, _, type) ← forallMetaTelescope (← inferType rule)
  let some (a, b) := type.iff? | return none
  -- For the equation the numbers are on the left.
  let (c, up) := if rule.isConstOf ``UInt64.toNat_inj || rule.isConstOf ``UInt8.toNat_inj then (b, true) else (a, false)
  unless ← isDefEq c f.cond do return none
  let iff ← instantiateMVars (mkAppN rule xs)
  let iff ← if up then mkAppM ``Iff.symm #[iff] else pure iff
  let h ← if f.holds then mkAppM ``Iff.mp #[iff, h] else mkAppM ``Iff.mp #[← mkAppM ``not_congr #[iff], h]
  return some (← mkExpectedTypeHint h ((← instantiateMVars (← inferType h)).replace constantNumber?))

/-- A condition of an `if` in `e` that has no `if` itself. -/
def innerCondition? (e : Expr) : Option (Expr × Expr) := do
  let i ← e.find? fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars &&
    ((e.getArg! 1).find? (·.isAppOf ``ite)).isNone
  return (i.getArg! 1, i.getArg! 2)

/-- A function of the program that returns a word, a byte or a truth value. -/
def scalarFunction (env : Environment) (n : Name) : Bool :=
  let library := (env.getModuleIdxFor? n).any fun i =>
    let root := env.header.moduleNames[i.toNat]!.getRoot
    root == `Init || root == `Std || root == `Lean
  let rec scalar : Expr → Bool
    | .forallE _ _ b _ => scalar b
    | t => t.isConstOf ``UInt64 || t.isConstOf ``UInt8 || t.isConstOf ``Bool
  !library && match env.find? n with
    | some (.defnInfo d) => d.type.isForall && scalar d.type
    | _ => false

/-- `c` with the program's functions unfolded and what the conditions name written, and that the two are the same. -/
def writtenOut (c : Expr) : MetaM (Expr × Expr) := do
  -- Unfolding has no proof of its own.
  let unfolded ← deltaExpand c (scalarFunction (← getEnv))
  writeNamed unfolded (← mkEqRefl unfolded)

/-- `f` with the program's functions unfolded and what the conditions name written. One fact can name a call where
another has what the function does, and a word where another has what the condition says that it is. -/
def inFull (f : Fact) : MetaM Fact := do
  let (c, eq) ← writtenOut f.cond
  if c == f.cond then return f
  let value := mkConst (if f.holds then ``True else ``False)
  let some (_, unfolded, _) := (← inferType eq).eq? | return f
  let start ← mkExpectedTypeHint f.proof (← mkEq unfolded value)
  return { f with cond := c, proof := ← mkEqTrans (← mkEqSymm eq) start }

/-- What the kept implications say at this leaf, where the premise is met only once it is unfolded and settled: it was
written where the join was, and the facts here are in the form that the leaf uses. -/
def impliedHere (known : Array Fact) (values : Array (Expr × Expr × Expr)) : SameM (Array Fact) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.userName.eraseMacroScopes != impliedName then continue
    let .forallE _ a b _ ← instantiateMVars d.type | continue
    if (← implied? known d.toExpr a b).isSome then continue
    let (named, eq) ← writtenOut a
    let premise ← settle known named values
    if premise.expr == a then continue
    let holds ← withLocalDeclD `p premise.expr fun p => do
      let written ← mkEqMPR eq (← mkEqMPR (← premise.getProof) p)
      mkLambdaFVars #[p] (mkApp d.toExpr (← mkExpectedTypeHint written a))
    let some f ← implied? known holds premise.expr b | continue
    let f ← inFull f
    let c ← settle known f.cond values
    out := out.push { f with cond := c.expr, proof := ← mkEqTrans (← mkEqSymm (← c.getProof)) f.proof }
  return out

/-- The proof that `f` is wrong beside the facts `known`, if it is by itself or the opposite of one of them. -/
def wrong? (known : Array Fact) (f : Fact) : MetaM (Option Expr) := do
  if f.cond.isFalse && f.holds then return some (← mkOfEqTrue f.proof)
  if f.cond.isTrue && !f.holds then return some (mkApp (← mkOfEqFalse f.proof) (mkConst ``True.intro))
  let some f' := known.find? fun f' => f'.cond == f.cond && f'.holds != f.holds | return none
  let (yes, no) := if f.holds then (f, f') else (f', f)
  return some (mkApp (← mkOfEqFalse no.proof) (← mkOfEqTrue yes.proof))

/-- `words` and the words whose numbers are in `e`. A shared part is looked at once. -/
def numberWords (e : Expr) (words : Array Expr) : MetaM (Array Expr) := do
  let collect : StateT (Array Expr) MetaM Unit := e.forEach' fun t => do
    unless t.isAppOfArity ``UInt64.toNat 1 && !t.appArg!.hasLooseBVars do return true
    modify fun ws => if ws.contains t.appArg! then ws else ws.push t.appArg!
    return false
  return (← collect.run words).2

/-- The numbers with every sum and difference of words written as what it wraps to, and the bound of each word in
them. `none` where there is none. -/
def wrapped? (numbers : Array Expr) : MetaM (Option (Array Expr)) := do
  let rules ← [``UInt64.toNat_add, ``UInt64.toNat_sub].foldlM (fun (t : SimpTheorems) n => t.addConst n) {}
  let ctx ← Simp.mkContext (simpTheorems := #[rules]) (congrTheorems := ← getSimpCongrTheorems)
  let mut out := #[]
  let mut words : Array Expr := #[]
  let mut changed := false
  for h in numbers do
    let (r, _) ← Meta.simp (← inferType h) ctx
    let h ← match r.proof? with
      | some eq => changed := true; mkExpectedTypeHint (← mkEqMP eq h) (r.expr.replace constantNumber?)
      | none => pure h
    out := out.push h
    words ← numberWords r.expr words
  unless changed do return none
  return some (out ++ (← words.mapM fun w => mkAppM ``UInt64.toNat_lt #[w]))

/-- `omega` counts nothing while it takes a variable out, and that can square the number of inequalities: with a hundred
facts it can take all memory. A step that would add more than this is not done. -/
def mostInequalities : Nat := 200

/-- The elimination of `omega`, up to `mostInequalities` at a step. -/
partial def eliminate (p : Omega.Problem) : Omega.OmegaM Omega.Problem := do
  if !p.possible || p.isEmpty then return p
  if (← Omega.Problem.fourierMotzkinSelect p.fourierMotzkinData).size > mostInequalities then
    throwError "too many inequalities"
  Core.checkMaxHeartbeats "svm_same"
  let p ← p.fourierMotzkin
  if p.possible then eliminate (← p.solveEqualities) else return p

mutual

/-- What `omega` does with `eliminate`: the proof of `False` from the facts of `m`. -/
partial def contradiction (m : Omega.MetaProblem) : Omega.OmegaM Expr := do
  let (m, _) ← m.processFacts
  let p ← if m.problem.possible then eliminate (← m.problem.solveEqualities) else pure m.problem
  if let some proof := p.proveFalse? then instantiateMVars (← proof) else contradictionInCases m

/-- The same in both cases of the first disjunction that says something new. -/
partial def contradictionInCases (m : Omega.MetaProblem) : Omega.OmegaM Expr := do
  let h :: rest := m.disjunctions | throwError "no contradiction"
  let_expr Or a b := ← whnfD (← inferType h) | throwError "no disjunction"
  let inFirst? : Option Expr ← Omega.withoutModifyingState <| withLocalDeclD `h a fun h => do
    let (m, new) ← Omega.MetaProblem.processFacts { m with facts := [h], disjunctions := rest }
    if new == 0 then return none else return some (← mkLambdaFVars #[h] (← contradiction m))
  let some inFirst := inFirst? | contradictionInCases { m with disjunctions := rest }
  let inSecond ← withLocalDeclD `h b fun h => do
    mkLambdaFVars #[h] (← contradiction { m with facts := [h], disjunctions := rest })
  return mkApp6 (mkConst ``Or.elim) a b (mkConst ``False) h inFirst inSecond

end

/-- `k` on facts that have a variable for the number of every word that is not a variable. The arithmetic cannot look
into such a word, but `omega` walks all of it, as a tree, each time that it meets it: the canonicalizer of Lean keeps
nothing of what it computes for an application. -/
def overNumbers (facts : Array Expr) (k : Array Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  let types ← facts.mapM fun h => do instantiateMVars (← inferType h)
  let hidden (e : Expr) : Bool :=
    (e.isAppOfArity ``UInt64.toNat 1 || e.isAppOfArity ``UInt8.toNat 1) && !e.appArg!.isFVar && !e.hasLooseBVars
  let found : IO.Ref (Array Expr) ← IO.mkRef #[]
  for t in types do
    discard <| Meta.transform t (pre := fun e => do
      unless hidden e do return .continue
      found.modify fun words => if words.contains e then words else words.push e
      return .done e)
  let words ← found.get
  withLocalDeclsD (words.map fun _ => (`n, fun _ => pure (mkConst ``Nat))) fun xs => do
    let names : Std.HashMap Expr Expr := (words.zip xs).foldl (init := ∅) fun m (w, x) => m.insert w x
    let types := types.map (·.replace (names[·]?))
    withLocalDeclsD (types.map fun t => (`h, fun _ => pure t)) fun hs => do
      let some no ← k hs | return none
      -- Applied, not substituted: the kernel then checks the arithmetic on the variables.
      return some (mkAppN (← mkLambdaFVars (xs ++ hs) no) (words ++ facts))

def noteStop (stopped : Option (IO.Ref Nat)) : BaseIO Unit := do
  if let some count := stopped then count.modify (· + 1)

/-- The proof that the facts contradict each other as numbers. With `wraps`, a sum or a difference that wraps is not
left as a number that says nothing; that makes the arithmetic dear. -/
def wrongNumbers? (facts : Array Fact) (wraps := false) (stopped : Option (IO.Ref Nat) := none) :
    MetaM (Option Expr) := do
  let numbers ← facts.filterMapM orderFact?
  let closed? (numbers : Array Expr) : MetaM (Option Expr) := do
    overNumbers numbers fun numbers =>
      tryCatchRuntimeEx (some <$> Omega.OmegaM.run (contradiction { facts := numbers.toList }) {}) fun e => do
        if e.isRuntime then noteStop stopped
        return none
  if let some h ← closed? numbers then return some h
  unless wraps do return none
  let some numbers ← wrapped? numbers | return none
  closed? numbers

/-- The proof that `f` is wrong beside the facts `known`, in both branches of each `if` in it. With `full`, the facts
of `known` that test what a case decides are settled in that case too: the opposite of `f` can be one of them. -/
partial def wrongByCases? (full : Bool) (known : Array Fact) (f : Fact) (cases : Array Fact) (splits : Nat) :
    SameM (Option Expr) := do
  let c ← settle (known ++ cases) f.cond
  let f := { f with cond := c.expr, proof := ← mkEqTrans (← mkEqSymm (← c.getProof)) f.proof }
  if let some h ← wrong? (known ++ cases) f then return some h
  if full then
    for g in known do
      if g.holds == f.holds || !cases.any (fun k => (g.cond.find? (· == k.cond)).isSome) then continue
      let d ← settle cases g.cond
      let g := { g with cond := d.expr, proof := ← mkEqTrans (← mkEqSymm (← d.getProof)) g.proof }
      if let some h ← wrong? #[f] g then return some h
  let some (c, inst) := innerCondition? f.cond | wrongNumbers? (cases.push f) (stopped := (← read).stopped)
  let splits + 1 := splits | return none
  let branch (positive : Bool) : SameM (Option Expr) := do
    withLocalDeclD `hc (if positive then c else mkNot c) fun h => do
      let own ← factOf c h positive
      let some h' ← (do
        if let some h' ← wrong? known own then return some h'
        if let some h' ← wrongNumbers? (cases.push own) (stopped := (← read).stopped) then return some h'
        wrongByCases? full known f (cases.push own) splits) | return none
      return some (← mkLambdaFVars #[h] h')
  let some yes ← branch true | return none
  let some no ← branch false | return none
  return some (← mkAppOptM ``Decidable.byCases #[c, mkConst ``False, inst, yes, no])

/-- The first places where `a` and `b` are not the same. -/
partial def differAt (a b : Expr) : Expr × Expr := Id.run do
  if a.isApp && b.isApp && a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
    for x in a.getAppArgs, y in b.getAppArgs do
      if x != y then return differAt x y
  return (a, b)

/-- `e` without `+ 0`: a branch that adds nothing can be written with it or without. -/
partial def withoutZero (e : Expr) : Expr := e.replace fun t => do
  guard (t.isAppOfArity ``HAdd.hAdd 6)
  let zero (x : Expr) : Bool := x.isAppOfArity ``OfNat.ofNat 3 && (x.getArg! 1).rawNatLit? == some 0
  if zero (t.getArg! 5) then some (withoutZero (t.getArg! 4))
  else if zero (t.getArg! 4) then some (withoutZero (t.getArg! 5)) else none

mutual

/-- The proof of `a = b` by splitting on the conditions at the places where they differ. -/
partial def byTests? (a b : Expr) (splits : Nat) : SameM (Option Expr) := do
  if (← get).untested.contains (a, b, splits) then return none
  let found ← splitTests? a b splits
  if found.isNone then modify fun s => { s with untested := s.untested.insert (a, b, splits) }
  return found

/-- `byTests?` for a question that has not been refused before. -/
partial def splitTests? (a b : Expr) (splits : Nat) : SameM (Option Expr) := do
  if a == b then return some (← mkEqRefl a)
  let (x, y) := differAt a b
  -- Where they differ in a condition, that place says nothing.
  let some (c, inst) := innerCondition? x <|> innerCondition? y <|> innerCondition? a <|> innerCondition? b | do
    unless withoutZero a == withoutZero b do return none
    let a' ← normal a
    let b' ← normal b
    if a'.expr == b'.expr then return some (← mkEqTrans (← a'.getProof) (← mkEqSymm (← b'.getProof))) else return none
  let splits + 1 := splits | return none
  let branch (positive : Bool) : SameM (Option Expr) := withLocalDeclD `hc (if positive then c else mkNot c) fun h => do
    let facts := #[← factOf c h positive]
    let a' ← takeBranches facts a
    let b' ← takeBranches facts b
    let some p ← byTests? a'.expr b'.expr splits | return none
    return some (← mkLambdaFVars #[h] (← mkEqTrans (← a'.getProof) (← mkEqTrans p (← mkEqSymm (← b'.getProof)))))
  let some yes ← branch true | return none
  let some no ← branch false | return none
  return some (← app ``walk_cases #[none, c, inst, none, none, yes, no])

end

/-- Whether `e` is a word or a byte. -/
def isWord (e : Expr) : MetaM Bool := do
  let t ← whnfR (← inferType e)
  return t.isConstOf ``UInt64 || t.isConstOf ``UInt32 || t.isConstOf ``UInt16 || t.isConstOf ``UInt8

/-- The words with an `if` that a condition compares. -/
def compared (c : Expr) : MetaM (Array Expr) :=
  c.getAppArgs.filterM fun e => do
    if e.hasLooseBVars || (e.find? (·.isAppOf ``ite)).isNone then return false else isWord e

/-- The variables of `e`, in a fixed order. -/
def variables (e : Expr) : Array Name := (collectFVars {} e).fvarIds.map (·.name) |>.qsort Name.lt

/-- `f` with the tests in it written as `known` writes them: the same word can have its `if`s at other places there, and
then the test does not look decided. -/
def writtenAsKnown (known : Array Fact) (f : Fact) : SameM Fact := do
  let words := (← known.mapM fun f' => if f'.cond == f.cond then pure #[] else compared f'.cond).flatten
  if words.isEmpty then return f
  let mut tests : Array Expr := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut todo := #[f.cond]
  repeat
    let some e := todo.back? | break
    todo := todo.pop
    if seen.contains e || !e.isApp then continue
    seen := seen.insert e
    if e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars then tests := tests ++ (← compared (e.getArg! 1))
    todo := todo ++ e.getAppArgs
  let mut out : Simp.Result := { expr := f.cond }
  for e in tests.toList.eraseDups do
    if words.contains e || (out.expr.find? (· == e)).isNone then continue
    for w in words do
      -- Only words over the same variables are compared: comparing all pairs takes most of a block's limit.
      unless variables e == variables w do continue
      if let some h ← byTests? e w 8 then
        out ← out.mkEqTrans (← replaceBy #[(e, w, h)] out.expr)
        break
  if out.expr == f.cond then return f
  let c ← out.mkEqTrans (← settle known out.expr)
  return { f with cond := c.expr, proof := ← mkEqTrans (← mkEqSymm (← c.getProof)) f.proof }

/-- The proof that two words are the same number by what is known. -/
partial def sameNumber? (known : Array Fact) (a b : Expr) (splits := 4) : SameM (Option Expr) := do
  if a == b then return some (← mkEqRefl a)
  if let some (c, inst) := innerCondition? a <|> innerCondition? b then
    let splits + 1 := splits | return none
    let given (positive : Bool) := if positive then c else mkNot c
    let branch (positive : Bool) : SameM (Option Expr) := withLocalDeclD `hc (given positive) fun h => do
      let f ← factOf c h positive
      if let some wrong ← wrongNumbers? (known.push f) (stopped := (← read).stopped) then
        return some (← mkLambdaFVars #[h] (← mkFalseElim (← mkEq a b) wrong))
      let a' ← takeBranches #[f] a
      let b' ← takeBranches #[f] b
      let some p ← sameNumber? (known.push f) a'.expr b'.expr splits | return none
      return some (← mkLambdaFVars #[h] (← mkEqTrans (← a'.getProof) (← mkEqTrans p (← mkEqSymm (← b'.getProof)))))
    let some yes ← branch true | return none
    let some no ← branch false | return none
    return some (← app ``walk_cases #[none, c, inst, none, none, yes, no])
  -- The type of a variable can still be a metavariable that is assigned.
  let e ← instantiateMVars (← mkEq a b)
  withLocalDeclD `hc (mkNot e) fun h => do
    let some wrong ← wrongNumbers? (known.push (← factOf e h false)) (stopped := (← read).stopped)
      | return none
    return some (← mkAppOptM ``Classical.byContradiction #[e, ← mkLambdaFVars #[h] wrong])

/-- The last equation that says what a variable stands for. -/
def lastValue? : MetaM (Option FVarId) := do
  (← getLCtx).foldlM (init := none) fun last d => do
    unless d.userName.eraseMacroScopes == valueName do return last
    return if (← instantiateMVars d.type).eq?.any (·.2.2.isFVar) then some d.fvarId else last

/-- What follows from the implications of a join whose premise holds by `known` in other words. A premise can
say that a condition does not hold, and the condition can have an `if`: it is then looked up in `others`, each
brought into the same words. -/
def furtherConditions (known others : Array Fact) : SameM (Array Fact) := do
  let mut out := #[]
  let mut inWords? : Option (Array Fact) := none
  for d in ← getLCtx do
    unless d.userName.eraseMacroScopes == impliedName do continue
    let mut (h, t) := (d.toExpr, ← instantiateMVars d.type)
    let mut open? := true
    while open? do
      let .forallE _ a b _ := t | break
      let c ← settle known a
      let holds := c.expr.not?.isNone
      let cond := c.expr.not?.getD c.expr
      -- The proof of `cond = True` or `cond = False`, as `holds` says.
      let mut found : Option Expr := none
      if c.expr.isTrue then found := some (← mkEqRefl c.expr)
      else if let some f := known.find? fun f => f.holds == holds && f.cond == cond then found := some f.proof
      else
        let inWords ← inWords?.getDM <| others.mapM fun f => do
          let w ← settle known f.cond
          return { f with cond := w.expr, proof := ← mkEqTrans (← mkEqSymm (← w.getProof)) f.proof }
        inWords? := some inWords
        found := (inWords.find? fun f => f.holds == holds && f.cond == cond).map (·.proof)
      match found with
      | some p =>
        let p ← if c.expr.isTrue then pure (mkConst ``True.intro) else if holds then mkOfEqTrue p else mkOfEqFalse p
        (h, t) := (.app h (← mkEqMPR (← c.getProof) p), b)
      | none => open? := false
    if open? && !(known.any (·.cond == t)) then out := out.push (← factBy t h)
  return out

/-- The words that the facts bound by each other, `a ≤ b` and `b ≤ a`: what to write for what, and the proof that both
are the same. -/
def boundedByEachOther (known : Array Fact) : MetaM (Array (Expr × Expr × Expr)) := do
  let mut bounds : Array (Expr × Expr × Expr) := #[]
  for f in known do
    if f.holds then
      let some (t, _, a, b) := f.cond.app4? ``LE.le | continue
      if t.isConstOf ``UInt64 then bounds := bounds.push (a, b, ← mkOfEqTrue f.proof)
    else
      let some (t, _, a, b) := f.cond.app4? ``LT.lt | continue
      if t.isConstOf ``UInt64 then
        let h ← mkAppM ``Iff.mp #[mkApp2 (mkConst ``UInt64.not_lt) a b, ← mkOfEqFalse f.proof]
        bounds := bounds.push (b, a, h)
  let mut out := #[]
  for (a, b, h) in bounds, i in [0:bounds.size] do
    let some (_, _, h') := (bounds.extract 0 i).find? fun (a', b', _) => a' == b && b' == a | continue
    let same ← mkAppM ``UInt64.le_antisymm #[h, h']
    -- A word that is written with the other one is replaced by it.
    if (a.find? (· == b)).isSome then out := out.push (a, b, same) else out := out.push (b, a, ← mkEqSymm same)
  return out

/-- Closes a goal that cannot be reached, as what is known there contradicts itself. The conditions of an `if` that a
join point left behind can do that, by one of their branches. Otherwise the two sides differ. -/
partial def closeOrFailAs (full : Bool) (g : MVarId) (splits : Nat) : SameM Unit := g.withContext do
  if let some h ← lastValue? then return ← closeOrFailAs full (← subst g h) splits
  -- With the values in, a proof uses only what it is about. Outside, the substitution makes it use every statement
  -- on a value that was put in, so that what is learned there holds in one place only.
  let close (wrong : Expr) : SameM Unit := do
    learn wrong
    g.assign (← mkFalseElim (← g.getType) wrong)
  if ← closeAsLearned g then return
  -- A word that is a constant by what the join has kept can make a condition false.
  let constants := (← constantWords).map (·.1)
  let facts ← conditions
  let facts ← if full then facts.mapM (inFull ·) else pure facts
  -- `a ∨ b` where `a` is known not to hold says that `b` does. That `b` does not can be known too.
  let facts ← facts.foldlM (init := facts) fun all f => do
    unless f.holds do return all
    let some (a, b) := f.cond.app2? ``Or | return all
    let denied (c : Expr) := all.find? fun f => !f.holds && f.cond == c
    let h ← mkOfEqTrue f.proof
    if let some no := denied a then
      return all.push (← factOf b (← mkAppM ``Or.resolve_left #[h, ← mkOfEqFalse no.proof]) true)
    if let some no := denied b then
      return all.push (← factOf a (← mkAppM ``Or.resolve_right #[h, ← mkOfEqFalse no.proof]) true)
    return all
  let values ← valueEquations
  let withConstants (f : Fact) : SameM Fact := do
    if (f.cond.find? (constants.contains ·)).isNone then return f
    if f.cond.isEq && constants.contains f.cond.appFn!.appArg! then return f
    let c ← settle #[] f.cond values
    return { f with cond := c.expr, proof := ← mkEqTrans (← mkEqSymm (← c.getProof)) f.proof }
  let given ← facts.mapM withConstants
  let hasIf (f : Fact) : Bool := (f.cond.find? (·.isAppOf ``ite)).isSome
  -- One can test in an `if` what another one says.
  let settled ← (given.filter hasIf).mapM fun f => do
    let c ← settle (given.filter (·.proof != f.proof)) f.cond values
    return { f with cond := c.expr, proof := ← mkEqTrans (← mkEqSymm (← c.getProof)) f.proof }
  let known := given.filter (!hasIf ·) ++ settled
  for f in known do
    if let some h ← wrong? (known ++ given) f then return ← close h
  -- What a kept implication says is only compared with what is known. Split on it as well, a goal that is refused takes
  -- three times as long.
  if full then
    let more ← impliedHere known values
    for f in more do
      if let some h ← wrong? (known ++ given) f then return ← close h
    unless more.isEmpty do
      if let some h ← wrongNumbers? (known ++ more) full (← read).stopped then return ← close h
  -- The difference of two words that are the same is 0, which the arithmetic does not see inside a product.
  let equal ← boundedByEachOther known
  for f in known do
    unless equal.any fun (x, _, _) => (f.cond.find? (· == x)).isSome do continue
    let c ← settle (known.filter (·.proof != f.proof)) f.cond (values ++ equal)
    let f := { f with cond := c.expr, proof := ← mkEqTrans (← mkEqSymm (← c.getProof)) f.proof }
    if let some h ← wrong? (known ++ given) f then return ← close h
  -- Only where the goal would be left open otherwise, and nothing is split on what is found.
  if full then
    let plain := given.filter (!hasIf ·)
    for f in ← furtherConditions plain (given.filter hasIf) do
      let f ← withConstants f
      let c ← settle plain f.cond values
      let f := { f with cond := c.expr, proof := ← mkEqTrans (← mkEqSymm (← c.getProof)) f.proof }
      if let some h ← wrong? (known ++ given) f then return ← close h
  for f in settled do
    if !hasIf f then continue
    let f ← writtenAsKnown (known.filter (·.proof != f.proof)) f
    if let some h ← wrong? (known ++ given) f then return ← close h
  if splits > 0 then
    for f in settled do
      if !hasIf f then continue
      let others := (known ++ given).filter fun f' => f'.cond != f.cond
      if let some h ← tryCatchRuntimeEx (wrongByCases? full others f #[] splits) (fun e => do
          if e.isRuntime then noteStop (← read).stopped
          return none) then
        return ← close h
  if let some h ← wrongNumbers? known full (← read).stopped then return ← close h
  if splits > 0 then
    if let some (c, inst) := known.findSome? fun f => innerCondition? f.cond then
      let branch (c : Expr) : SameM Expr := withLocalDeclD `hc c fun h => do
        let m ← mkFreshExprSyntheticOpaqueMVar (← g.getType)
        closeOrFailAs full m.mvarId! (splits - 1)
        mkLambdaFVars #[h] m
      let yes ← branch c
      let no ← branch (mkNot c)
      return ← g.assign (← mkAppOptM ``Decidable.byCases #[c, none, inst, yes, no])
  -- A comparison above that ran out of its budget counts as one that found nothing: then say that, not this.
  Core.checkMaxHeartbeats "svm_same"
  throwTacticEx `svm_same g "values differ"

/-- A word that is 0 by what is known, with the proof. Either a fact says so, or it is one of two differences the two
ways round: a fact `0 < k ≤ e` with a product in `e` says that a word of `e` is not 0 when `e` is 0 without it. If that
word is `p - q` where `q ≤ p` and else 0, then `q < p`, and `q - p` where `p ≤ q` and else 0 is 0.

The result is the word, the proof that it is 0 and, where another product test shows that same word not to be 0, the
proof of `False`. With `stated` the facts that say `u = 0` themselves count too. -/
def zeroWord? (stated := true) : SameM (Option (Expr × Expr × Option Expr)) := do
  let zero ← mkNumeral (mkConst ``UInt64) 0
  let word (e : Expr) : MetaM Bool := return e.isFVar && (← inferType e).isConstOf ``UInt64
  let facts ← conditions
  if stated then
    for f in facts do
      unless f.holds do continue
      let some (_, a, b) := f.cond.eq? | continue
      if b.nat? == some 0 then
        if ← word a then return some (a, ← mkOfEqTrue f.proof, none)
  -- The words that are not 0.
  let mut nonzero : Std.HashMap Expr Expr := {}
  for f in facts do
    unless f.holds do continue
    let some (t, _, k, e) := f.cond.app4? ``LE.le | continue
    unless t.isConstOf ``UInt64 && k.nat?.getD 0 != 0 && (e.find? (·.isAppOf ``HMul.hMul)).isSome do continue
    for id in (collectFVars {} e).fvarIds do
      let v := mkFVar id
      unless ← word v do continue
      let without ← kabstract e v
      let r ← normal (without.instantiate1 zero)
      unless r.expr.nat? == some 0 do continue
      let not ← mkDecideProof (mkNot (← mkAppM ``LE.le #[k, r.expr]))
      let proof ← withLocalDeclD `h (← mkEq v zero) fun h => do
        let same ← mkCongrArg (.lam `z (mkConst ``UInt64) without .default) h
        let same ← mkExpectedTypeHint (← mkEqTrans same (← r.getProof)) (← mkEq e r.expr)
        mkLambdaFVars #[h] (mkApp not (← mkAppM ``le_of_le_of_eq #[← mkOfEqTrue f.proof, same]))
      nonzero := nonzero.insert v proof
  if nonzero.isEmpty then return none
  -- The values that are 0 on one side of a test: the test, whether it holds where they are not, and what they are then.
  let mut sides : Array (Expr × Expr × Bool × Expr × Expr) := #[]
  for d in ← getLCtx do
    unless d.userName.eraseMacroScopes == valueName do continue
    let some (_, i, x) := (← instantiateMVars d.type).eq? | continue
    unless i.isAppOfArity ``ite 5 && (← word x) do continue
    let a := i.getAppArgs
    let is0 (e : Expr) := e.nat? == some 0
    if is0 a[4]! then sides := sides.push (x, a[1]!, true, a[3]!, d.toExpr)
    else if is0 a[3]! then sides := sides.push (x, a[1]!, false, a[4]!, d.toExpr)
  -- `i = live` where the test goes that way, and `i = 0` where it does not.
  let branch (equation h : Expr) (holds : Bool) : MetaM Expr := do
    let some (_, i, _) := (← instantiateMVars (← inferType equation)).eq? | throwError "svm_same: no value"
    let a := i.getAppArgs
    mkAppOptM (if holds then ``if_pos else ``if_neg) #[a[1]!, a[2]!, h, a[0]!, a[3]!, a[4]!]
  -- A 0 of which another product test shows that it is not 0 is a contradiction by itself.
  let mut first := none
  for (v, c, holds, live, equation) in sides do
    let some vne := nonzero[v]? | continue
    let said := if holds then c else mkNot c
    let other := if holds then mkNot c else c
    let test ← withLocalDeclD `h other fun h => do
      let same ← mkEqTrans (← mkEqSymm equation) (← branch equation h (!holds))
      mkLambdaFVars #[h] (mkApp vne same)
    let test ← if holds then mkAppM ``Classical.byContradiction #[test] else pure test
    let test ← mkExpectedTypeHint test said
    let liveZero ← mkEq live zero
    let liveNot ← withLocalDeclD `h liveZero fun h => do
      let same ← mkEqTrans (← mkEqSymm equation) (← mkEqTrans (← branch equation test holds) h)
      mkLambdaFVars #[h] (mkApp vne same)
    let base := #[← factOf c test holds, ← factOf liveZero liveNot false]
    for (u, c', holds', _, equation') in sides do
      if u == v then continue
      -- That the test of `u` goes the way where `u` is not 0 cannot be.
      let assumed := if holds' then c' else mkNot c'
      let found ← withLocalDeclD `h assumed fun h => do
        let some wrong ← wrongNumbers? (base.push (← factOf c' h holds')) true (← read).stopped | return none
        return some (← mkLambdaFVars #[h] wrong)
      let some no := found | continue
      let no ← if holds' then pure no else mkAppM ``Classical.byContradiction #[no]
      let same ← branch equation' no (!holds')
      let zeroed ← mkEqTrans (← mkEqSymm equation') same
      if let some une := nonzero[u]? then return some (u, zeroed, some (mkApp une zeroed))
      first := first <|> some (u, zeroed, none)
  return first

/-- The places where `a` and `b` differ, at most three of them: a variable or an `if` on one side, under the same
functions otherwise. -/
partial def differences? (a b : Expr) (found : Array (Expr × Expr)) : Option (Array (Expr × Expr)) :=
  if a == b then some found
  else if a.isApp && b.isApp && !a.isAppOf ``ite && !b.isAppOf ``ite && a.getAppNumArgs == b.getAppNumArgs
      && a.getAppFn == b.getAppFn then
    a.getAppArgs.zip b.getAppArgs |>.foldl (fun found (x, y) => found.bind (differences? x y)) (some found)
  else if found.contains (a, b) then some found
  else if found.size < 3 && (a.isFVar || a.isAppOf ``ite || b.isFVar || b.isAppOf ``ite) then some (found.push (a, b))
  else none

/-- `a = b`, from the proofs for the places where they differ. -/
partial def alongDifferences (a b : Expr) (at' : Std.HashMap (Expr × Expr) Expr) : MetaM Expr := do
  if a == b then return ← mkEqRefl a
  if let some h := at'[(a, b)]? then return h
  mkCongr (← alongDifferences a.appFn! b.appFn! at') (← alongDifferences a.appArg! b.appArg! at')

/-- `e` for `grind`'s ring solver, with `atoms` for what is not a sum, a difference, a product or a number. -/
partial def ringWord (atoms : IO.Ref (Array Expr)) (e : Expr) : MetaM Grind.CommRing.Expr := do
  let atom : MetaM Grind.CommRing.Expr := do
    let found ← atoms.get
    if let some i := found.findIdx? (· == e) then return .var i
    atoms.set (found.push e)
    return .var found.size
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, x, y]) => return .add (← ringWord atoms x) (← ringWord atoms y)
  | (``HSub.hSub, #[_, _, _, _, x, y]) => return .sub (← ringWord atoms x) (← ringWord atoms y)
  | (``HMul.hMul, #[_, _, _, _, x, y]) => return .mul (← ringWord atoms x) (← ringWord atoms y)
  | (``OfNat.ofNat, #[_, n, _]) => match n.rawNatLit? with
    | some n => return .num n
    | none => atom
  | _ => atom

/-- `a = b` where the two words are the same sum of products modulo 2^64: the normal form of `grind`'s ring solver. -/
def sameRing? (a b : Expr) : MetaM (Option Expr) := do
  let atoms : IO.Ref (Array Expr) ← IO.mkRef #[]
  let x ← ringWord atoms a
  let y ← ringWord atoms b
  let size := 18446744073709551616
  unless x.toPolyC size == y.toPolyC size do return none
  let rec quoted : Grind.CommRing.Expr → Expr
    | .num k => mkApp (mkConst ``Grind.CommRing.Expr.num) (toExpr k)
    | .natCast k => mkApp (mkConst ``Grind.CommRing.Expr.natCast) (toExpr k)
    | .intCast k => mkApp (mkConst ``Grind.CommRing.Expr.intCast) (toExpr k)
    | .var i => mkApp (mkConst ``Grind.CommRing.Expr.var) (toExpr i)
    | .neg x => mkApp (mkConst ``Grind.CommRing.Expr.neg) (quoted x)
    | .add x y => mkApp2 (mkConst ``Grind.CommRing.Expr.add) (quoted x) (quoted y)
    | .sub x y => mkApp2 (mkConst ``Grind.CommRing.Expr.sub) (quoted x) (quoted y)
    | .mul x y => mkApp2 (mkConst ``Grind.CommRing.Expr.mul) (quoted x) (quoted y)
    | .pow x k => mkApp2 (mkConst ``Grind.CommRing.Expr.pow) (quoted x) (toExpr k)
  let word := mkConst ``UInt64
  let values ← atoms.get
  let values := if values.isEmpty then #[toExpr (0 : UInt64)] else values
  let some context := (if h : 0 < values.size then some (RArray.ofArray values h) else none) | return none
  let context ← context.toExpr word id
  let ring ← synthInstance (← mkAppM ``Grind.CommRing #[word])
  let charP ← synthInstance (← mkAppM ``Grind.IsCharP #[word, toExpr size])
  let proof ← mkAppOptM ``Grind.CommRing.Expr.eq_of_toPolyC_eq
    #[word, toExpr size, ring, charP, context, quoted x, quoted y, ← mkEqRefl (mkConst ``true)]
  return some (← mkExpectedTypeHint proof (← mkEq a b))

/-- `a = b` for two words, with the named words written out, at most `names` of them, and with both sides of at most
`tests` conditions of an `if` each on its own. `values` are the words that are named, each with the equation
`value = name`. What is left is compared as sums, which two sides of a branch that are the same number in wrapping
arithmetic pass: `x - (y + z) + z` and `x - y`. -/
partial def sameWritten? (values : Std.HashMap Expr (Expr × Expr)) (a b : Expr) (names tests : Nat) :
    MetaM (Option Expr) := do
  checkSystem "svm_same"
  if let some h ← sameRing? a b then return some h
  -- `a = b` with `z` for `t` on both sides.
  let atPlace (t : Expr) : MetaM Expr := do
    withLocalDeclD `z (mkConst ``UInt64) fun z => do
      let put (e : Expr) := e.replace fun s => if s == t then some z else none
      mkLambdaFVars #[z] (← mkEq (put a) (put b))
  let put (t by' e : Expr) := e.replace fun s => if s == t then some by' else none
  -- The words that `e` is made of, through the values of the named ones.
  let under (e : Expr) : FVarIdHashSet := Id.run do
    let mut out : FVarIdHashSet := {}
    let mut todo := (collectFVars {} e).fvarIds
    while !todo.isEmpty do
      let v := todo.back!
      todo := todo.pop
      if out.contains v then continue
      out := out.insert v
      if let some (value, _) := values[mkFVar v]? then todo := todo ++ (collectFVars {} value).fvarIds
    return out
  -- A name that the other side is made of as well stays as it is: written out on both sides it says nothing more.
  let named (e other : Expr) : Option Expr :=
    let other := under other
    e.find? fun t => t.isFVar && values.contains t && !other.contains t.fvarId!
  if let some x := named a b <|> named b a then
    let names + 1 := names | return none
    let some (v, h) := values[x]? | return none
    let some p ← sameWritten? (values.erase x) (put x v a) (put x v b) names tests | return none
    return some (← mkAppOptM ``Eq.subst #[none, some (← atPlace x), some v, some x, some h, some p])
  -- The same for an `if`: one that both sides have is a word like any other.
  let test (e other : Expr) := e.find? fun t =>
    t.isAppOfArity ``ite 5 && (t.getArg! 0).isConstOf ``UInt64 && !t.hasLooseBVars && (other.find? (· == t)).isNone
  let some t := test a b <|> test b a | return none
  let tests + 1 := tests | return none
  let #[_, c, inst, _, _] := t.getAppArgs | return none
  let arm (positive : Bool) : MetaM (Option Expr) :=
    withLocalDeclD `hc (if positive then c else mkNot c) fun h => do
      -- A word that the condition says is a number is that number there.
      let mut values := values
      if positive then
        if let some (_, x, k) := c.eq? then
          if x.isFVar && k.isAppOf ``OfNat.ofNat && !values.contains x then
            values := values.insert x (k, ← mkEqSymm h)
      -- Every `if` on this condition, not only `t`: one test decides them all.
      let sameTest (s : Expr) :=
        s.isAppOfArity ``ite 5 && (s.getArg! 0).isConstOf ``UInt64 && s.getArg! 1 == c && !s.hasLooseBVars
      let rec decided (k : Nat) (a b : Expr) : MetaM (Option Expr) := do
        let some t := a.find? sameTest <|> b.find? sameTest | sameWritten? values a b names tests
        -- An `if` that a side has under the same one: not many of them.
        let k + 1 := k | return none
        let #[_, _, inst, yes, no] := t.getAppArgs | return none
        let side := if positive then yes else no
        let some p ← decided k (put t side a) (put t side b) | return none
        let is ← mkAppOptM (if positive then ``if_pos else ``if_neg) #[c, inst, h, mkConst ``UInt64, yes, no]
        let motive ← withLocalDeclD `z (mkConst ``UInt64) fun z => do
          mkLambdaFVars #[z] (← mkEq (put t z a) (put t z b))
        return some (← mkAppOptM ``Eq.subst #[none, some motive, some side, some t, some (← mkEqSymm is), some p])
      let some p ← decided 4 a b | return none
      return some (← mkLambdaFVars #[h] p)
  let some p ← arm true | return none
  let some q ← arm false | return none
  return some (← mkAppOptM ``Decidable.byCases #[c, ← mkEq a b, inst, p, q])

/-- A check for overflow that holds against the same check that does not, in other words. -/
theorem deniedSum {x y u w : UInt64} (hx : x = u) (hy : y = w) (yes : u ≤ w) (no : ¬x ≤ y) : False :=
  no (hx ▸ hy ▸ yes)

/-- The two words of a check for overflow that `f` states, whether the check holds, and the proof that it does or that
it does not: `a ≤ a + b`, or `a + b < a` which is its denial. -/
def overflowCheck? (f : Fact) : MetaM (Option (Bool × Expr × Expr × Expr)) := do
  let isSumOf (s a : Expr) := s.isAppOfArity ``HAdd.hAdd 6 && (s.getArg! 4 == a || s.getArg! 5 == a)
  match f.cond.getAppFnArgs with
  | (``LE.le, #[.const ``UInt64 _, _, a, s]) =>
    unless isSumOf s a do return none
    return some (f.holds, a, s, ← if f.holds then mkOfEqTrue f.proof else mkOfEqFalse f.proof)
  | (``LT.lt, #[.const ``UInt64 _, _, s, a]) =>
    unless isSumOf s a do return none
    let proof ← if f.holds
      then mkAppM ``Iff.mpr #[← mkAppOptM ``UInt64.not_le #[a, s], ← mkOfEqTrue f.proof]
      else mkAppM ``Iff.mp #[← mkAppOptM ``UInt64.not_lt #[s, a], ← mkOfEqFalse f.proof]
    return some (!f.holds, a, s, proof)
  | _ => return none

/-- The condition of the `if` `i`, or of one that is written in that condition, with its instance. -/
partial def conditionWritten (i : Expr) : Expr × Expr :=
  match (i.getArg! 1).find? (·.isAppOfArity ``ite 5) with
  | some inner => conditionWritten inner
  | none => (i.getArg! 1, i.getArg! 2)

/-- The condition of an `if` in `e` or in the values of its names. Where `if`s are written in the condition, it is the
one of those; what the names in a condition stand for is not looked at, since the condition is decided as it is. -/
partial def conditionUnder? (values : Std.HashMap Expr (Expr × Expr)) (e : Expr) : Option (Expr × Expr) :=
  (go e).run' {}
where
  go (e : Expr) : StateM (Std.HashSet Expr) (Option (Expr × Expr)) := do
    if (← get).contains e then return none
    modify (·.insert e)
    if e.isAppOfArity ``ite 5 && !e.hasLooseBVars then
      return some (conditionWritten e)
    match e with
    | .fvar _ => match values[e]? with
      | some (v, _) => go v
      | none => return none
    | .app f a => return (← go f) <|> (← go a)
    | _ => return none

/-- A proof of `False` from a fact that holds and one that does not, where the two say the same in other words: a value
can stand as a variable in one and be written out in the other, with its `if`s at other places. Only the places where
they differ are proved equal, from the value of the variable. This uses three hypotheses, and what is learned from it
holds wherever they are. With `about`, only pairs in which one of the two facts is about one of those conditions are
compared. -/
def opposite? (about : Option (Std.HashSet Expr) := none) : SameM (Option Expr) := do
  let facts ← conditions
  let mut values : Std.HashMap Expr (Expr × Expr) := {}
  for d in ← getLCtx do
    unless d.userName.eraseMacroScopes == valueName do continue
    let some (_, v, x) := (← instantiateMVars d.type).eq? | continue
    if x.isFVar then values := values.insert x (v, d.toExpr)
  -- `u = w`, where a variable stands for its value.
  let equal? (u w : Expr) : SameM (Option Expr) := do
    let (u', before) := match values[u]? with | some (v, h) => (v, some h) | none => (u, none)
    let (w', after) := match values[w]? with | some (v, h) => (v, some h) | none => (w, none)
    let found ← match (← get).sameAt[(u', w')]? with
      | some found => pure found
      | none =>
        -- With the variables of the two words as all that is in scope: what is found then holds at every place, and
        -- not finding it says the same at every place.
        let mut todo := (collectFVars {} (mkApp u' w')).fvarIds
        let mut own : FVarIdHashSet := {}
        while !todo.isEmpty do
          let v := todo.back!
          todo := todo.pop
          if own.contains v then continue
          own := own.insert v
          let d ← v.getDecl
          todo := todo ++ (collectFVars {} (← instantiateMVars d.type)).fvarIds
          if let some value := d.value? then todo := todo ++ (collectFVars {} (← instantiateMVars value)).fvarIds
        let lctx := (← getLCtx).foldl (init := ← getLCtx) fun lctx d =>
          if own.contains d.fvarId then lctx else lctx.erase d.fvarId
        let found ← withLCtx lctx #[] do
          if ← isWord u' then tryCatchRuntimeEx (byTests? u' w' 3) (fun e => do
            if e.isRuntime then noteStop (← read).stopped
            return none)
          else pure none
        modify fun s => { s with sameAt := s.sameAt.insert (u', w') found }
        pure found
    let some proof := found
      | unless (← inferType u).isConstOf ``UInt64 do return none
        -- Not kept: it uses the equations of the names, which are not all in the two words.
        trace[svm.same.ring] "asked"
        let proof ← sameWritten? values u w 12 2
        if proof.isSome then trace[svm.same.ring] "found"
        return proof
    let mut h := proof
    if let some before := before then h ← mkEqTrans (← mkEqSymm before) h
    if let some after := after then h ← mkEqTrans h after
    return some h
  for no in facts do
    if no.holds then continue
    for yes in facts do
      unless yes.holds && yes.cond.getAppFn == no.cond.getAppFn do continue
      if about.any fun new => !new.contains no.cond && !new.contains yes.cond then continue
      let some places := differences? no.cond yes.cond #[] | continue
      let mut proofs : Std.HashMap (Expr × Expr) Expr := {}
      for (u, w) in places do
        let some h ← equal? u w | break
        proofs := proofs.insert (u, w) h
      unless proofs.size == places.size do continue
      let same ← alongDifferences no.cond yes.cond proofs
      return some (mkApp (← mkOfEqFalse no.proof) (← mkAppM ``Eq.mpr #[same, ← mkOfEqTrue yes.proof]))
  return none

/-- The words that names stand for, each with the equation `value = name`. -/
def valuesOfNames : MetaM (Std.HashMap Expr (Expr × Expr)) := do
  let mut named : Std.HashMap Expr (Expr × Expr) := {}
  for d in ← getLCtx do
    unless d.userName.eraseMacroScopes == valueName do continue
    let some (_, v, x) := (← instantiateMVars d.type).eq? | continue
    if x.isFVar then named := named.insert x (v, d.toExpr)
  return named

/-- What is needed to compare words under `facts` with their names written out, for the names under `words`: a word with
its `if`s on known conditions taken and `0 + x` as `x`, with the proof that it is the word; the value of each name,
folded the same way; and the proof that two words are the same, if they are. -/
def writtenUnder (facts : Array Fact) (words : Array Expr) :
    MetaM ((Expr → MetaM (Expr × Expr)) × Std.HashMap Expr (Expr × Expr) × (Expr → Expr → MetaM (Option Expr))) := do
  -- The names that stand for a number, and for the others the value.
  let mut numbers : Std.HashMap Expr (Expr × Expr) := {}
  for f in facts do
    let some (_, x, k) := f.cond.eq? | continue
    if f.holds && x.isFVar && k.isAppOf ``OfNat.ofNat then
      numbers := numbers.insert x (k, ← mkEqSymm (← mkOfEqTrue f.proof))
  let named ← valuesOfNames
  -- A condition is compared as it is written, so what is a number is put into it first, then `0 + x` is `x`, and an
  -- `if` on a known condition is the side that is taken.
  let mut rules ← [``UInt64.zero_add, ``UInt64.add_zero].foldlM (·.addConst ·) ({} : SimpTheorems)
  for (x, _, h) in numbers.toList do
    rules ← rules.add (.other x.fvarId!.name) #[] (← mkEqSymm h)
  let context ← Simp.mkContext {} (simpTheorems := #[rules]) (congrTheorems := ← getSimpCongrTheorems)
  -- `e'` and the proof of `e' = e`.
  let folded (e : Expr) : MetaM (Expr × Expr) := do
    if (e.find? (·.isAppOf ``ite)).isNone then return (e, ← mkEqRefl e)
    let (first, _) ← Meta.simp e context
    let taken ← takeBranches facts first.expr
    let (last, _) ← Meta.simp taken.expr context
    let proof ← mkEqTrans (← first.getProof) (← mkEqTrans (← taken.getProof) (← last.getProof))
    return (last.expr, ← mkEqSymm proof)
  -- Only the values under the words that are compared.
  let mut values : Std.HashMap Expr (Expr × Expr) := {}
  let mut todo : Array FVarId := words.flatMap fun e => (collectFVars {} e).fvarIds
  let mut seen : FVarIdHashSet := {}
  while !todo.isEmpty do
    let v := todo.back!
    todo := todo.pop
    if seen.contains v then continue
    seen := seen.insert v
    let x := mkFVar v
    if let some k := numbers[x]? then
      values := values.insert x k
    else if let some (value, h) := named[x]? then
      let (value', h') ← folded value
      let h ← if value' == value then pure h else mkEqTrans h' h
      values := values.insert x (value', h)
      todo := todo ++ (collectFVars {} value').fvarIds
  -- `a = b`, both folded and then compared with the names written out.
  let same (a b : Expr) : MetaM (Option Expr) := do
    let (a', ha) ← folded a
    let (b', hb) ← folded b
    let some p ← sameWritten? values a' b' 12 2 | return none
    return some (← mkEqTrans (← mkEqSymm ha) (← mkEqTrans p hb))
  return (folded, values, same)

/-- The conclusions of the kept implications whose premise is `h` in other words, with their proofs: the comparison
that a side of a decided condition has just made true need not be written as the premise is. -/
def concludedBy (h : Expr) : MetaM (Array (Expr × Expr)) := do
  let facts ← conditions
  let now ← factBy (← inferType h) h
  let some (_, _, _) := now.cond.app4? ``LE.le <|> (now.cond.app4? ``LT.lt) |>.map (fun (_, _, a, b) => ((), a, b))
    | return #[]
  let mut out := #[]
  for d in ← getLCtx do
    unless d.userName.eraseMacroScopes == impliedName do continue
    let .forallE _ a b _ := ← instantiateMVars d.type | continue
    if b.isForall || b.hasLooseBVars then continue
    let premise := a.not?.getD a
    unless a.not?.isNone == now.holds && premise.getAppFn == now.cond.getAppFn && premise.getAppNumArgs == 4 do continue
    if facts.any (·.cond == b.not?.getD b) then continue
    let words := #[premise.appFn!.appArg!, premise.appArg!, now.cond.appFn!.appArg!, now.cond.appArg!]
    let (_, _, same) ← writtenUnder facts words
    let some left ← same words[0]! words[2]! | continue
    let some right ← same words[1]! words[3]! | continue
    let equal ← mkCongr (← mkCongrArg premise.appFn!.appFn! left) right
    let said ← if now.holds
      then mkEqMPR equal (← mkOfEqTrue now.proof)
      else mkEqMPR (← mkCongrArg (mkConst ``Not) equal) (← mkOfEqFalse now.proof)
    out := out.push (b, mkApp d.toExpr said)
  return out

/-- A proof of `False` from a check for overflow that does not hold and one that holds, where the two are the same once
the names are written out. A comparison of the two as they stand finds this only after all values were searched.
Where they are not the same, one condition of an `if` under them is decided both ways, at most `splits` times in
turn. A check is only compared with those that have a side in common with it. On a side of such a decision, what is
known only there can also be against another fact about the same words in other terms. -/
partial def deniedSum? (splits : Nat := 2) : SameM (Option Expr) := do
  let facts ← conditions
  let mut denied := #[]
  let mut held := #[]
  for f in facts do
    let some (holds, a, s, h) ← overflowCheck? f | continue
    if holds then held := held.push (a, s, h) else denied := denied.push (a, s, h)
  -- Nothing else is done where no check is denied.
  if denied.isEmpty then return none
  let named ← valuesOfNames
  -- The word without the other summand.
  let last (s a : Expr) : Expr := if s.getArg! 5 == a then s.getArg! 4 else s.getArg! 5
  let joined (a b : Expr) : Bool :=
    a == b || named[a]?.any (fun (v, _) => (v.find? (· == b)).isSome) ||
      named[b]?.any (fun (v, _) => (v.find? (· == a)).isSome)
  -- A number that both add says nothing about the two. The checks with the same first word come first.
  let related := denied.map fun (x, y, _) =>
    let checks := held.filter fun (u, w, _) =>
      joined x u || !(last y x).isAppOf ``OfNat.ofNat && joined (last y x) (last w u)
    checks.filter (·.1 == x) ++ checks.filter (·.1 != x)
  let mut compared := #[]
  for (x, y, _) in denied, checks in related do
    compared := compared ++ #[x, y] ++ checks.flatMap (fun (u, w, _) => #[u, w])
  let (folded, values, same) ← writtenUnder facts compared
  let zero := toExpr (0 : UInt64)
  for (x, y, no) in denied, checks in related do
    -- Two checks that hold whatever the words are: `0 ≤ y`, and `x ≤ x` where the other word is 0.
    let always := #[(zero, y, ← mkAppOptM ``UInt64.zero_le #[some y]), (x, x, ← mkAppM ``UInt64.le_refl #[x])]
    for (u, w, yes) in always ++ checks do
      let some hx ← same x u | continue
      let some hy ← same y w | continue
      return some (← mkAppM ``deniedSum #[hx, hy, yes, no])
  let splits' + 1 := splits | return none
  let before : Std.HashSet Expr := Std.HashSet.ofArray (facts.map (·.cond))
  let mut tried : Std.HashSet Expr := {}
  for (x, y, _) in denied, checks in related do
    -- One condition for each of the first checks that give one: where the two checks are not the same is where an
    -- `if` matters. A word that both have says nothing, however many `if`s are under its name.
    let mut found : Array (Expr × Expr) := #[]
    let other (s a : Expr) : Expr := if s.getArg! 5 == a then s.getArg! 4 else s.getArg! 5
    for (u, w, _) in checks do
      if found.size == 3 then break
      let mut words := #[]
      for (known, asked, knownOther, askedOther) in #[(u, x, u, x), (w, y, other w u, other y x)] do
        let known := (← folded known).1
        let asked := (← folded asked).1
        match differences? known asked #[] with
        | some places => words := words ++ places.flatMap fun (k, a) => #[k, a]
        | none => words := words ++ #[(← folded knownOther).1, (← folded askedOther).1]
      let some (c, inst) := words.findSome? (conditionUnder? values) | continue
      unless found.any (·.1 == c) do found := found.push (c, inst)
    if checks.isEmpty then
      if let some first := #[(← folded x).1, (← folded y).1].findSome? (conditionUnder? values) then
        found := #[first]
    for (c, inst) in found do
      if tried.contains c then continue
      tried := tried.insert c
      let arm (positive : Bool) : SameM (Option Expr) :=
        withLocalDeclD `hc (if positive then c else mkNot c) fun h => do
          let concluded ← concludedBy h
          let rec under (k : Nat) : SameM (Option Expr) := do
            let some (b, proof) := concluded[k]?
              | if let some wrong ← deniedSum? splits' then return some wrong
                let new := (← conditions).filterMap fun f => if before.contains f.cond then none else some f.cond
                opposite? (some (Std.HashSet.ofArray new))
            withLocalDeclD `hc b fun hb => do
              let some wrong ← under (k + 1) | return none
              return some (mkApp (← mkLambdaFVars #[hb] wrong) proof)
          let some wrong ← under 0 | return none
          return some (← mkLambdaFVars #[h] wrong)
      let some yes ← arm true | continue
      let some no ← arm false | continue
      return some (← mkAppOptM ``Decidable.byCases #[c, mkConst ``False, inst, yes, no])
  return none

/-- That `x ≤ 0` says `x = 0`, as rules. `addConst` adds a lemma to the environment for such a rule the first time.
The main tactic asks for them before anything else: a thread that adds it proves its statement a second time. -/
def zeroRules : MetaM SimpTheorems :=
  [``UInt64.le_zero_iff, ``atMostZeroOrNone64].foldlM (fun (t : SimpTheorems) n => t.addConst n) {}

/-- A fact says that an `if` is a word `v`, or is not, on a condition that is not known to hold or not, and another says
the opposite of some word and `v`: that condition, with what decides it. By one of the two branches the facts can then
be opposite. -/
def chosenValue? : MetaM (Option (Expr × Expr)) := do
  let facts ← conditions
  for f in facts do
    let some (_, a, v) := f.cond.eq? | continue
    unless a.isAppOfArity ``ite 5 do continue
    unless facts.any fun other => other.holds != f.holds && other.cond.eq?.any (·.2.2 == v) do continue
    let c := a.getArg! 1
    if facts.any fun f => f.cond == c || f.cond.not? == some c || c.not? == some f.cond then continue
    return some (c, a.getArg! 2)
  return none

def asked (g : MVarId) (splits : Nat) : MetaM Asked := g.withContext do
  let mut vars := #[]
  let mut hyps := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let name := d.userName.eraseMacroScopes
    let name := if name == valueName || name == impliedName then name else .anonymous
    let value ← (d.value? (allowNondep := true)).mapM fun v => return (← instantiateMVars v).abstract vars
    hyps := hyps.push (name, (← instantiateMVars d.type).abstract vars, value)
    vars := vars.push d.toExpr
  return ⟨hyps, splits⟩

mutual

/-- `closeOrFail` with 0 put in for the word `u`, which `h` shows to be 0. -/
partial def withZero (g : MVarId) (u h : Expr) (splits := 4) : SameM Unit := g.withContext do
  let (h, g') ← (← g.assert `h (← mkEq u (← mkNumeral (mkConst ``UInt64) 0)) h).intro1
  closeOrFail (← subst g' h) splits

/-- Closes `g` by one split on the condition that chose a value, see `chosenValue?`. -/
partial def closeByChosenValue (g : MVarId) : SameM Bool := g.withContext do
  let some (c, inst) ← chosenValue? | return false
  let s ← Tactic.saveState
  try
    let branch (c : Expr) : SameM Expr := withLocalDeclD `hc c fun h => do
      let m ← mkFreshExprSyntheticOpaqueMVar (← g.getType)
      closeOrFail m.mvarId! 0
      mkLambdaFVars #[h] m
    let yes ← branch c
    let no ← branch (mkNot c)
    g.assign (← mkAppOptM ``Decidable.byCases #[c, none, inst, yes, no])
    return true
  catch _ =>
    s.restore
    return false

/-- Closes `g` by what is known being contradictory. The facts are first taken as they are written, so that the splits
are spent on the same conditions, and only then in full. -/
partial def closeOrFail (g : MVarId) (splits := 4) : SameM Unit := g.withContext do
  if ← closeAsLearned g then return
  if let some wrong ← deniedSum? then
    learn wrong
    return ← g.assign (← mkFalseElim (← g.getType) wrong)
  if let some wrong ← opposite? then
    learn wrong
    return ← g.assign (← mkFalseElim (← g.getType) wrong)
  -- A product test can show that one of two differences is 0. That is looked for before the splits, which can take
  -- all there is where a large test of the other one has to be decided by them.
  if let some (u, h, wrong) ← zeroWord? (stated := false) then
    let some wrong := wrong | return ← withZero g u h splits
    learn wrong
    return ← g.assign (← mkFalseElim (← g.getType) wrong)
  let question ← asked g splits
  let stops : SameM Nat := do
    let some count := (← read).stopped | return 0
    count.get
  let stopsBefore ← stops
  if (← get).refused.contains question then
    trace[svm.same.refused] "refused before"
    throwTacticEx `svm_same g "values differ"
  -- A value that an `if` chose can be against a fact only with the condition put in everywhere. That is tried before
  -- the splits, which are on the first conditions that they meet and fail slowly where it is the case.
  if splits > 0 then
    if ← closeByChosenValue g then return
    -- Before the search: where a path cannot happen only with an `if` taken apart, that spends all there is.
    if ← closeByArms g then return
    if ← LeanSVM.Meaning.closeBySubst g then return
  let m := (← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)).mvarId!
  let s ← Tactic.saveState
  try closeOrFailAs false m splits
  catch _ =>
    s.restore
    -- That `x ≤ 0` says `x = 0` is used only here: among the rules of both sides it changes what a join compares.
    let zero ← zeroRules
    let rules (env : Env) := env.rules.setSimpTheorems (env.rules.simpTheorems.push zero)
    -- What is printed is what was to be proved, not `False`.
    try withTheReader Env (fun env => { env with rules := rules env }) (closeOrFailAs true m splits)
    catch _ =>
      s.restore
      -- Only now: a word that is 0 is put in everywhere, and all is done once more.
      try
        let some (u, h, wrong) ← zeroWord? | throwError "svm_same: no word is 0"
        if let some wrong := wrong then m.assign wrong else withZero m u h splits
      catch _ =>
        -- A search that was stopped says nothing about the question.
        Core.checkInterrupted
        Core.checkMaxHeartbeats "svm_same"
        trace[svm.same.refused] "searched"
        if (← stops) == stopsBefore then
          modify fun s => { s with refused := s.refused.insert question }
        throwTacticEx `svm_same g "values differ"
  let wrong ← instantiateMVars (mkMVar m)
  learn wrong
  g.assign (← mkFalseElim (← g.getType) wrong)

end

/-- The pairs of parts at which `a` and `b` differ: the outermost ones that are not one function on as many
arguments. -/
partial def differences (a b : Expr) : Array (Expr × Expr) :=
  (go a b ({}, #[])).2
where
  go (a b : Expr) (s : Std.HashSet (Expr × Expr) × Array (Expr × Expr)) :
      Std.HashSet (Expr × Expr) × Array (Expr × Expr) :=
    if a == b || s.1.contains (a, b) then s
    else
      let s := (s.1.insert (a, b), s.2)
      if a.isApp && b.isApp && a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
        (a.getAppArgs.zip b.getAppArgs).foldl (fun s (a, b) => go a b s) s
      else (s.1, s.2.push (a, b))

/-- The places where `a` and `b` differ, with an `if` as one place unless both ask about the same words: two tests
of different kinds have nothing to do with each other. -/
partial def placesApart (a b : Expr) : Array (Expr × Expr) :=
  (go a b ({}, #[])).2
where
  go (a b : Expr) (s : Std.HashSet (Expr × Expr) × Array (Expr × Expr)) :
      Std.HashSet (Expr × Expr) × Array (Expr × Expr) :=
    if a == b || s.1.contains (a, b) then s
    else
      let s := (s.1.insert (a, b), s.2)
      let alike := !a.isAppOfArity ``ite 5 || !b.isAppOfArity ``ite 5 ||
        let c := a.getArg! 1; let d := b.getArg! 1
        c.getAppFn == d.getAppFn && c.getAppArgs.any fun x => x.hasFVar && d.getAppArgs.contains x
      if alike && a.isApp && b.isApp && a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
        (a.getAppArgs.zip b.getAppArgs).foldl (fun s (a, b) => go a b s) s
      else (s.1, s.2.push (a, b))

/-- The side that `e` is, where `e` applies a definition that is an `if` and a number among the arguments decides it.
The other side can be anything, so the two are not to be compared part by part. -/
def chosenByNumber? (e : Expr) : MetaM (Option Expr) := do
  unless e.getAppFn.isConst && e.getAppArgs.any (·.nat?.isSome) do return none
  let some e' ← unfoldDefinition? e | return none
  let e' := e'.headBeta
  unless e'.isAppOfArity ``ite 5 do return none
  let decided ← withDefault <| whnf (mkApp2 (mkConst ``Decidable.decide) (e'.getArg! 1) (e'.getArg! 2))
  if decided.isConstOf ``Bool.true then return some (e'.getArg! 3)
  if decided.isConstOf ``Bool.false then return some (e'.getArg! 4)
  return none

/-- The operation that `e` starts with, where it is one with a name that stays: not an `if`, a `pure`, a refusal or a
definition that the walk unfolds. -/
partial def operation? (e : Expr) : SameM (Option Name) := do
  if let some (m, _) := bindParts? e then return ← operation? m
  let some n := e.getAppFn.constName? | return none
  if n == ``ite || n == ``dite || n == ``Pure.pure || n == ``SolanaM.fail || n == ``SolanaM.require ||
      (← read).defs.contains n then return none
  let some c := (← getEnv).find? n | return none
  unless c.type.getForallBody.isAppOf ``SolanaM do return none
  return some n

/-- A fact can give a word of `a` or `b` only through a condition: `(if c then x else 0) = 0`, where `c` is known.
The equations that such facts say when the conditions are read as known, each as the word, its number and the proof.
Only the facts that name a variable of `a` or `b` are read. -/
def chosenNumbers (a b : Expr) : SameM (Array (Expr × Expr × Expr)) := do
  let vars : FVarIdSet := (collectFVars (collectFVars {} a) b).fvarIds.foldl (init := {}) fun s x => s.insert x
  let (nested, plain) := (← conditions).partition fun f => (f.cond.find? (·.isAppOf ``ite)).isSome
  let mut out := #[]
  for f in nested do
    unless f.holds do continue
    let some (_, i, v) := f.cond.eq? | continue
    unless i.isAppOfArity ``ite 5 && v.nat?.isSome && mentions vars.contains i do continue
    let c ← settle plain f.cond
    let some (_, w, n) := c.expr.eq? | continue
    unless w.isFVar && vars.contains w.fvarId! && n.nat?.isSome do continue
    let h ← mkOfEqTrue (← mkEqTrans (← mkEqSymm (← c.getProof)) f.proof)
    out := out.push (w, n, h)
  return out

/-- Two values that are the same up to how they are written. With `asWritten` only what can be seen at once counts: the
operands of a value with an `if` are compared so, since a split on it can concern all of them. -/
partial def same (g : MVarId) (asWritten := false) : SameM Unit := g.withContext do
  let (l, r) ← sides g
  if ← withReducible <| isDefEq l r then g.assign (← mkEqRefl l); return
  let chosen ← chosenByNumber? l
  let chosen' ← chosenByNumber? r
  if chosen.isSome || chosen'.isSome then
    return ← same (← g.replaceTargetDefEq (← mkEq (chosen.getD l) (chosen'.getD r))) asWritten
  let inner? (e : Expr) : Bool := (innerCondition? e).isSome
  -- Splits on the condition of the `if` `i`.
  let splitOn (i : Expr) : SameM Unit := do
    let c := i.getArg! 1
    let branch (positive : Bool) : SameM Expr := withLocalDeclD `hc (if positive then c else mkNot c) fun h => do
      let known ← settledConditions
      let l' ← settle known l
      let r' ← settle known r
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq l r)
      -- Every split has to take an `if` away.
      unless (← closeByNumbers m.mvarId! h.fvarId!) || (← closeByOrder m.mvarId! h.fvarId!) do
        if l'.expr == l && r'.expr == r then closeOrFail m.mvarId! else same (← change m.mvarId! l' r')
      mkLambdaFVars #[h] m
    let h1 ← branch true
    let h0 ← branch false
    g.assign (← app ``walk_cases #[none, c, i.getArg! 2, none, none, h1, h0])
  let fallback : SameM Unit := do
    -- A constant truth value against a test is small. Refusing it would leave the split to the whole goal around it.
    let truth (e : Expr) : Bool := e.isConstOf ``Bool.true || e.isConstOf ``Bool.false
    if asWritten && !(truth l || truth r) then throwTacticEx `svm_same g "values differ"
    -- One side has failed already: that is right only if this cannot happen.
    if l.isAppOf ``SolanaM.fail && (bindParts? r).isSome || r.isAppOf ``SolanaM.fail && (bindParts? l).isSome then
      return ← closeOrFail g
    -- No split makes one operation the other: the sides are the same only where this cannot happen. The splits on
    -- what stands in their arguments would not end.
    if let (some x, some y) := (← operation? l, ← operation? r) then
      if x != y then return ← closeOrFail g
    if ← withTransparency .instances <| isDefEq l r then g.assign (← mkEqRefl l); return
    let named ← sameNamed
    let l' ← replaceBy named l
    let r' ← replaceBy named r
    if l'.expr == r'.expr then
      g.assign (← mkEqTrans (← l'.getProof) (← mkEqSymm (← r'.getProof)))
      return
    -- The source may have computed again what a variable stands for.
    if let some h ← lastValue? then
      let g ← subst g h
      -- What is known can be about that value as the source writes it.
      return ← g.withContext do
        let (l, r) ← sides g
        let known ← settledConditions
        same (← change g (← takeBranches known l) (← settle known r))
    if ← isWord l then
      let numbers ← chosenNumbers l r
      unless numbers.isEmpty do
        let l' ← replaceBy numbers l
        let r' ← replaceBy numbers r
        -- A sum with 0 is left over, which the steps below do not all see where much is known.
        if let some h ← byTests? l'.expr r'.expr 0 then
          g.assign (← mkEqTrans (← l'.getProof) (← mkEqTrans h (← mkEqSymm (← r'.getProof))))
          return
        return ← same (← change g l' r')
    -- The body of a loop. For a word or a store this could compute without end.
    if l.isLambda || r.isLambda then
      if ← isDefEq l r then g.assign (← mkEqRefl l); return
    -- Two words that only have their `if`s at other places.
    if (inner? l || inner? r) && (← isWord l) then
      if let some h ← byTests? l r 8 then g.assign h; return
    -- Where one side has an `if` that the other does not have, and a join has kept something about its condition, the
    -- split is on that condition. Splits on the `if`s inside the condition would take each of them apart.
    let premises := (← getLCtx).decls.toList.filterMap id |>.filterMap fun d =>
      if d.userName.eraseMacroScopes == impliedName && d.type.isForall then some d.type.bindingDomain! else none
    let decides (a b : Expr) : Bool :=
      let i := if a.isAppOfArity ``ite 5 then a else b
      a.isAppOfArity ``ite 5 != b.isAppOfArity ``ite 5 && premises.contains (i.getArg! 1)
    if decides l r then return ← splitOn (if l.isAppOfArity ``ite 5 then l else r)
    -- Such places can be far inside a value, in conditions, where `congr` does not go. Where the sides differ only in
    -- such places, those are proved by themselves and put in.
    let places := differences l r
    if !places.isEmpty && places.all (fun (a, b) => !a.hasLooseBVars && !b.hasLooseBVars && decides a b) then
      let mut equations := #[]
      for (a, b) in places do
        let h ← mkFreshExprSyntheticOpaqueMVar (← mkEq a b)
        same h.mvarId!
        let other ← mkEqSymm h
        equations := equations.push (if a.isAppOfArity ``ite 5 then (a, b, h) else (b, a, other))
      return ← same (← change g (← replaceBy equations l) (← replaceBy equations r))
    -- In a large context this can take all there is, while the split below is quick: it gets a small part, and in a
    -- very large one, where it fails slowly at each leaf, a smaller one.
    let saved ← show TacticM _ from saveState
    let messages := (← getThe Core.State).messages
    let part := if (← getLCtx).decls.size > 200 then 2 else 10
    let todo ← tryCatchRuntimeEx (withLimit part (Tactic.run g do evalTactic (← `(tactic| first
      | (split <;> simp_all; done)
      | (simp_all; done)
      | (rw [Bool.eq_iff_iff]; simp_all; done)))))
      fun _ => do show TacticM _ from saved.restore; return [g]
    -- Where a step fails under `first`, Lean can report it and close the goal with `sorry` all the same.
    if todo.isEmpty then
      unless (← instantiateMVars (.mvar g)).hasSorry do return
      show TacticM _ from saved.restore
      modifyThe Core.State ({ · with messages })
    -- A condition can stand inside a value on one side and around it on the other, or in what is known.
    let inner (e : Expr) := e.find? fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars &&
      ((e.getArg! 1).find? (·.isAppOf ``ite)).isNone
    -- What stands in both sides alike needs no split. So the condition is first looked for where the sides differ,
    -- on the compiled side before the source, and only then anywhere: splits on the rest would come again in each of
    -- its branches.
    let apart := (placesApart l r).filter fun (a, b) => !a.hasLooseBVars && !b.hasLooseBVars
    let some i := apart.findSome? (inner ·.1) <|> apart.findSome? (inner ·.2) <|> inner (← mkEq l r) | do
      if ← isWord l then
        if let some h ← sameNumber? (← settledConditions) l r then g.assign h; return
      closeOrFail g
    splitOn i
  if l.isApp && r.isApp && l.getAppFn == r.getAppFn && l.getAppNumArgs == r.getAppNumArgs then
    let saved ← show TacticM _ from saveState
    try
      let mut goals := #[]
      let proof ← if l.isAppOfArity ``ite 5 && l.getArg! 1 == r.getArg! 1 then
        -- Two `if`s that ask the same: an arm is compared where it is taken. Without the condition it can be false.
        let c := l.getArg! 1
        let arm (holds : Expr) (k : Nat) : SameM (Expr × MVarId) := do
          let h ← mkFreshExprSyntheticOpaqueMVar (.forallE `hc holds (← mkEq (l.getArg! k) (r.getArg! k)) .default)
          return (h, (← h.mvarId!.intro1).2)
        let (yes, yesGoal) ← arm c 3
        let (no, noGoal) ← arm (mkNot c) 4
        goals := #[yesGoal, noGoal]
        mkAppOptM ``ite_same #[l.getArg! 0, c, c, l.getArg! 2, r.getArg! 2, l.getArg! 3, l.getArg! 4, r.getArg! 3,
          r.getArg! 4, ← mkAppM ``Iff.refl #[c], yes, no]
      else
        -- `congr` would try to compute both sides.
        let mut proof? : Option Expr := none
        let mut f := l.getAppFn
        for a in l.getAppArgs, b in r.getAppArgs do
          if a == b then proof? ← proof?.mapM (mkCongrFun · a)
          else
            let h ← mkFreshExprSyntheticOpaqueMVar (← mkEq a b)
            goals := goals.push h.mvarId!
            proof? := some (← mkCongr (← proof?.getDM (mkEqRefl f)) h)
          f := .app f a
        let some proof := proof? | throwError "the same arguments"
        pure proof
      let branches (e : Expr) : Bool := (e.find? (·.isAppOf ``ite)).isSome
      let asWritten := asWritten || (!l.isAppOf ``ite && (branches l || branches r))
      for g in goals do same g asWritten
      g.assign proof
    catch _ =>
      show TacticM _ from saved.restore
      fallback
  else fallback

/-- The source `r` has an `if` on a condition that a named value tests too, and what is known about the value rules one
of the branches out: `if a < b then 0 else a - b` is more than `m` only in the second. This has to be used at the jump,
as afterwards the value may no longer be known. Returns the goal with the condition decided. -/
def withoutImpossible? (g : MVarId) (r : Expr) : SameM (Option MVarId) := g.withContext do
  unless r.isAppOfArity ``ite 5 do return none
  let c := r.getArg! 1
  unless (← getLCtx).any fun d => d.userName.eraseMacroScopes == valueName && (d.type.find? (· == c)).isSome do
    return none
  for positive in [true, false] do
    let wrong? ← withLocalDeclD `hc (if positive then c else mkNot c) fun h => do
      let m ← mkFreshExprSyntheticOpaqueMVar (← g.getType)
      let closed ← tryCatchRuntimeEx (do closeOrFail m.mvarId! 0; return true) fun _ => return false
      if closed then return some (← mkLambdaFVars #[h] (← instantiateMVars m)) else return none
    let some wrong := wrong? | continue
    let (other, m) ← withLocalDeclD `hc (if positive then mkNot c else c) fun h => do
      let m ← mkFreshExprSyntheticOpaqueMVar (← g.getType)
      return (← mkLambdaFVars #[h] m, m.mvarId!)
    let (yes, no) := if positive then (wrong, other) else (other, wrong)
    g.assign (← mkAppOptM ``Decidable.byCases #[c, none, r.getArg! 2, yes, no])
    return some m
  return none

/-- `g` with variables for the values that the block is called with and that the source has as well, in what is
known too. Such a value can be large, and it is only passed on. -/
def withVariables (g : MVarId) : MetaM MVarId := g.withContext do
  let (l, r) ← sides g
  let values ← ((bindParts? l).elim l (·.1)).getAppArgs.filterM fun e => do
    if !e.isApp || !e.hasFVar || (!e.isAppOf ``ite && (r.find? (· == e)).isNone) then return false
    return (← whnfR (← inferType e)).isAppOfArity ``UInt64 0
  let values := values.toList.eraseDups.toArray.qsort fun a b => b.approxDepth < a.approxDepth
  let mut g := g
  for e in values do
    g ← g.withContext do
      let (l, r) ← sides g
      if (l.find? (· == e)).isNone || (!e.isAppOf ``ite && (r.find? (· == e)).isNone) then return g
      let mut about := #[]
      for d in ← getLCtx do
        if !d.isImplementationDetail && (← isProp d.type) then
          if ((← instantiateMVars d.type).find? (· == e)).isSome then about := about.push d.fvarId
      -- `generalize` would compare every part with `e` by computing.
      let (moved, g) ← g.revert about
      g.withContext do
        let t ← instantiateMVars (← g.getType)
        let α ← inferType e
        let statement ← withLocalDeclD `x α fun x => do
          withLocalDeclD valueName (← mkEq e x) fun h => do
            mkForallFVars #[x, h] (t.replace fun s => if s == e then some x else none)
        let m ← mkFreshExprSyntheticOpaqueMVar statement (← g.getTag)
        g.assign (mkApp2 m e (← mkEqRefl e))
        return (← (← m.mvarId!.introNP 2).2.introNP moved.size).2
  return g

/-- `whole = (if c then a else b)`, and the proof, for a `whole` that is `a` where `c` holds and `b` where not. -/
def asWhole? (e whole : Expr) (ra rb : Simp.Result) : SameM (Option Simp.Result) := do
  let c := e.getArg! 1
  let branch (positive : Bool) (arm : Simp.Result) : SameM (Option Expr) :=
    withLocalDeclD `hc (if positive then c else mkNot c) fun h => do
      let f ← factOf c h positive
      let rule := if positive then ``ite_known_true else ``ite_known_false
      let taken ← app rule (e.getAppArgs.map some |>.push f.proof)
      let x ← takeBranches #[f] arm.expr
      let y ← takeBranches #[f] whole
      unless x.expr == y.expr do return none
      let p ← mkEqTrans taken (← mkEqTrans (← arm.getProof) (← mkEqTrans (← x.getProof) (← mkEqSymm (← y.getProof))))
      return some (← mkLambdaFVars #[h] p)
  let some yes ← branch true ra | return none
  let some no ← branch false rb | return none
  return some { expr := whole, proof? := ← app ``walk_cases #[none, c, e.getArg! 2, none, none, yes, no] }

/-- `e`, an `if` of which every branch ends in the same join point, as one jump with the `if` in the values. Also the
conditions, and for each value that differs what it is in the two branches. -/
partial def pull? (e : Expr) (fuel : Nat) : SameM (Option (Simp.Result × Array Expr × Array (Expr × Expr × Expr))) := do
  let fuel + 1 := fuel | return none
  if e.isAppOfArity ``ite 5 then
    let some (ra, ca, _) ← pull? (e.getArg! 3) fuel | return none
    let some (rb, cb, _) ← pull? (e.getArg! 4) fuel | return none
    let (ja, jb) := ((bindParts? ra.expr).elim ra.expr (·.1), (bindParts? rb.expr).elim rb.expr (·.1))
    unless ja.getAppFn == jb.getAppFn && ja.getAppNumArgs == jb.getAppNumArgs do return none
    unless (bindParts? ra.expr).map (·.2) == (bindParts? rb.expr).map (·.2) do return none
    let mut args := #[]
    let mut pairs := #[]
    for a in ja.getAppArgs, b in jb.getAppArgs do
      if a == b then args := args.push a
      else if ← isWord a then
        let v ← app ``ite #[← inferType a, e.getArg! 1, e.getArg! 2, a, b]
        args := args.push v
        pairs := pairs.push (a, b, v)
      else return none
    let j := mkAppN ja.getAppFn args
    let whole := if (bindParts? ra.expr).isSome then
      mkAppN ra.expr.getAppFn (ra.expr.getAppArgs.set! (ra.expr.getAppNumArgs - 2) j) else j
    let some out ← asWhole? e whole ra rb | return none
    return some (out, #[e.getArg! 1] ++ ca ++ cb, pairs)
  let .const n _ := ((bindParts? e).elim e (·.1)).getAppFn | return none
  let env ← read
  if env.joins.contains n then return some ({ expr := e }, #[], #[])
  unless env.blocks.contains n do return none
  let some d := (← getEnv).find? n | return none
  let e' ← unfoldCalled d e
  let some (out, cs, ps) ← pull? e'.expr fuel | return none
  return some (← e'.mkEqTrans out, cs, ps)

/-- One term for `a` where `c` holds and `b` where not, with an `if` at the words that differ. -/
partial def combine? (c inst : Expr) (pairs : Array (Expr × Expr × Expr)) (known : Bool) (a b : Expr) :
    MetaM (Option Expr) := do
  if a == b then return some a
  if let some (_, _, v) := pairs.find? fun (x, y, _) => x == a && y == b then return some v
  let inside : MetaM (Option Expr) := do
    match a, b with
    | .app f x, .app g y =>
      let some f' ← combine? c inst pairs true f g | return none
      let some x' ← combine? c inst pairs true x y | return none
      return some (.app f' x')
    | _, _ => return none
  if known || (!a.isLambda && (← isWord a)) then
    if let some e ← inside then return some e
  if !a.isLambda && (← isWord a) then return some (← app ``ite #[← inferType a, c, inst, a, b])
  match a, b with
  | .app f x, .app g y =>
    let some f' ← combine? c inst pairs known f g | return none
    let some x' ← combine? c inst pairs known x y | return none
    return some (.app f' x')
  | .lam n t u i, .lam _ t' u' _ =>
    unless t == t' do return none
    withLocalDecl n i t fun x => do
      let some e ← combine? c inst pairs known (u.instantiate1 x) (u'.instantiate1 x) | return none
      return some (← mkLambdaFVars #[x] e)
  | .mdata _ a, b => combine? c inst pairs known a b
  | a, .mdata _ b => combine? c inst pairs known a b
  | _, _ => return none

/-- The source `r` with its own `if`s on the conditions `tests` in the values. `none`: its branches differ in more. -/
partial def pullSource? (tests : Array Expr) (pairs : Array (Expr × Expr × Expr)) (r : Expr) :
    SameM (Option Simp.Result) := do
  unless r.isAppOfArity ``ite 5 && tests.contains (r.getArg! 1) do return some { expr := r }
  let some ra ← pullSource? tests pairs (r.getArg! 3) | return none
  let some rb ← pullSource? tests pairs (r.getArg! 4) | return none
  let some whole ← combine? (r.getArg! 1) (r.getArg! 2) pairs false ra.expr rb.expr | return none
  asWhole? r whole ra rb

/-- The words of `r` that are `v` in every case, written as `v`. -/
def writtenAs (tests : Array Expr) (v r : Expr) : SameM Simp.Result := do
  let mut found : Array Expr := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut todo := #[r]
  repeat
    let some e := todo.back? | break
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    if e == v then continue
    match e with
    | .app .. =>
      if e.hasLooseBVars || !(e.isAppOfArity ``ite 5 || e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 ||
          e.isAppOfArity ``HMul.hMul 6) then todo := todo ++ e.getAppArgs
      else
        if (tests.any fun c => (e.find? (· == c)).isSome) && (← isWord e) then found := found.push e
        todo := todo ++ e.getAppArgs
    | .lam _ t b _ => todo := todo ++ #[t, b]
    | .mdata _ b => todo := todo.push b
    | _ => pure ()
  let mut out : Simp.Result := { expr := r }
  for e in found.toList.take 60 do
    if (out.expr.find? (· == e)).isNone then continue
    if let some h ← byTests? e v 8 then
      out ← out.mkEqTrans (← replaceBy #[(e, v, h)] out.expr)
  return out

/-- Where both branches end in the same join point there is one jump, and the source keeps up with it. -/
def oneJump? (g : MVarId) : SameM (Option MVarId) := g.withContext do
  let (l, r) ← sides g
  let some (l', tests, _) ← pull? l 12 | return none
  let jump := (bindParts? l'.expr).elim l'.expr (·.1)
  let values := jump.getAppArgs.filter (·.isAppOfArity ``ite 5)
  let pairs := values.map fun v => (v.getArg! 3, v.getArg! 4, v)
  let some r' ← pullSource? tests pairs r | return none
  let mut r' := r'
  for v in values do r' ← r'.mkEqTrans (← writtenAs tests v r'.expr)
  return some (← change g l' r')

/-- A split on a condition that is a hypothesis already gives the same goal again: without this it can go on without
end. -/
def notSplitYet (g : MVarId) (c : Expr) : MetaM Unit := do
  if (← getLCtx).any fun d => d.type == c || d.type == mkNot c then
    throwTacticEx `svm_same g m!"a split on a condition that has been split on:{indentExpr c}"

/-- The fact about `c` that needs no other fact: a condition on numbers alone, or an `or` that such a side
decides. None of these is ever among the facts, and a split on one has a side that cannot be taken: every block below
would be proved once more for it. -/
partial def byItself? (c : Expr) : MetaM (Option Fact) := do
  if !c.hasFVar && !c.hasLooseBVars && !c.hasExprMVar then
    -- Where it cannot be computed it is not known.
    if (← synthInstance? (mkApp (mkConst ``Decidable) c)).isNone then return none
    let v ← tryCatchRuntimeEx (do withDefault <| whnf (← mkDecide c)) fun _ => pure c
    if v.isConstOf ``true then return some (← factOf c (← mkDecideProof c) true)
    if v.isConstOf ``false then return some (← factOf c (← mkDecideProof (mkNot c)) false)
    return none
  let holds (f : Fact) : MetaM Expr := mkOfEqTrue f.proof
  let fails (f : Fact) : MetaM Expr := mkOfEqFalse f.proof
  match c with
  | .app (.app (.const ``Or _) a) b =>
    let left ← byItself? a
    if let some f := left then
      if f.holds then return some (← factOf c (← mkAppOptM ``Or.inl #[a, b, ← holds f]) true)
    let right ← byItself? b
    if let some g := right then
      if g.holds then return some (← factOf c (← mkAppOptM ``Or.inr #[a, b, ← holds g]) true)
    let (some f, some g) := (left, right) | return none
    let no ← mkAppM ``not_or_intro #[← fails f, ← fails g]
    return some (← factOf c no false)
  | _ => return none

/-- Whether the block `n` itself looks at its parameter `k`: it does anything with it but pass it on to a block. -/
def usesItself (env : Environment) (blocks : NameSet) (n : Name) (k : Nat) : Bool := Id.run do
  let some value := (env.find? n).bind (·.value?) | return true
  let arity := value.getNumHeadLambdas
  if arity ≤ k then return true
  let rec go (e : Expr) (d : Nat) : Bool :=
    let i := d + arity - 1 - k
    e.hasLooseBVar i && match e with
    | .lam _ t b _ => go t d || go b (d + 1)
    | .letE _ _ v b _ => go v d || go b (d + 1)
    | .mdata _ b => go b d
    | .app f a => (!(e.getAppFn.constName?.any blocks.contains && a == .bvar i) && go a d) || go f d
    | _ => true
  let rec body (v : Expr) : Nat → Expr
    | 0 => v
    | j + 1 => body v.bindingBody! j
  return go (body value arity) 0

mutual

/-- Goes on with `c` and with `¬c`, or with the one of them that there is. -/
partial def decideBy (c inst : Expr) (g : MVarId) : SameM Unit := g.withContext do
  let (l, r) ← sides g
  if let some f ← byItself? c then
    let l' ← takeBranches #[f] l
    let r' ← takeFirst #[f] r
    -- Where neither side has an `if` on it, the split below says what the matter is.
    unless l'.expr == l && r'.expr == r do return ← walk (← change g l' r')
  notSplitYet g c
  let branch (positive : Bool) : SameM Expr := do
    withLocalDeclD `hc (if positive then c else mkNot c) fun h => do
      let facts := #[← factOf c h positive]
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq l r)
      unless (← closeByNumbers m.mvarId! h.fvarId!) || (← closeByOrder m.mvarId! h.fvarId!) do
        walk (← change m.mvarId! (← takeBranches facts l) (← takeFirst facts r))
      mkLambdaFVars #[h] m
  let h1 ← branch true
  let h0 ← branch false
  g.assign (← app ``walk_cases #[none, c, inst, none, none, h1, h0])

partial def walk (g : MVarId) : SameM Unit := do
  checkSystem "svm_same"
  if ← closeAsLearned g then return
  let env ← read
  let (g, l) ← g.withContext do
    let (l, r) ← sides g
    let env ← read
    let l ← head env.normal l
    pure (← change g l (← head env.normal r), l.expr)
  g.withContext do
  -- Where the result is dropped, the function is compared together with what follows it.
  if let .const n _ := ((bindParts? l).elim l (·.1)).getAppFn then
    if env.joins.contains n then
      let l' ← normal l
      let g ← change g l' { expr := (← sides g).2 }
      let l := l'.expr
      let known ← settledConditions
      let (jump, onto) := match bindParts? l with
        | some (m, _) => (m, fun m => mkAppN l.getAppFn (l.getAppArgs.set! (l.getAppNumArgs - 2) m))
        | none => (l, id)
      -- What was a computed `Bool` is decided first, so that every jump has constants there.
      let mut flags := #[]
      for a in jump.getAppArgs, k in [0:jump.getAppNumArgs] do
        if a.isConstOf ``true || a.isConstOf ``True then flags := flags.push true
        else if a.isConstOf ``false || a.isConstOf ``False then flags := flags.push false
        else if (← whnfR (← inferType a)).isConstOf ``Bool then
          if a.isAppOfArity ``ite 5 then return ← decideBy (a.getArg! 1) (a.getArg! 2) g
          let c ← mkEq a (mkConst ``true)
          return ← decideBy c (← synthInstance (mkApp (mkConst ``Decidable) c)) g
        else if (← inferType a).isProp then
          let inst := jump.getArg! (k + 1)
          -- What is known is about the condition in its form.
          let r ← normal a
          let same ← mkExpectedTypeHint (← r.getProof) (← mkEq a r.expr)
          let c := r.expr
          let mut decided? : Option Fact := none
          -- It can hold by itself, such as `0 ≤ x`: the compiled code may test that too.
          if c.isTrue || c.isFalse then decided? := some ⟨a, c.isTrue, same⟩
          else if let some f ← known.findM? fun f => withReducible <| isDefEq f.cond c then
            let h ← mkExpectedTypeHint f.proof (← mkEq c (mkConst (if f.holds then ``True else ``False)))
            decided? := some ⟨a, f.holds, ← mkEqTrans same h⟩
          -- Settling rewrites a fact with an `if` in it, and then it is not found under its own form: the walk would
          -- split on the same condition again and again.
          else if let some f ← (← conditions).findM? fun f => withReducible <| isDefEq f.cond c then
            let h ← mkExpectedTypeHint f.proof (← mkEq c (mkConst (if f.holds then ``True else ``False)))
            decided? := some ⟨a, f.holds, ← mkEqTrans same h⟩
          -- A family passes `¬d` where the block passed `False` for `d`: what is known is about `d`.
          if let (none, some d) := (decided?, c.not?) then
            if let some f ← (known ++ (← conditions)).findM? fun f => withReducible <| isDefEq f.cond d then
              let h ← if f.holds then
                  app ``eq_false #[c, ← app ``not_not_intro #[d, ← mkOfEqTrue f.proof]]
                else app ``eq_true #[c, ← mkOfEqFalse f.proof]
              decided? := some ⟨a, !f.holds, ← mkEqTrans same h⟩
          let some f := decided? | do
            -- A block that only passes the condition on does not need it decided: the split would only make jumps.
            -- An equation is left open at first. This can lose a proof, since words that later blocks or the source
            -- choose by it are then not related: a function that fails is done once more with `splitPassed`. A
            -- comparison is never left open.
            unless env.splitPassed || c.eq?.isNone || usesItself (← getEnv) env.blocks n k do continue
            let i ← if c == a then pure inst else synthInstance (mkApp (mkConst ``Decidable) c)
            return ← decideBy c i g
          let args := jump.getAppArgs
          let F ← withLocalDeclD `p (mkSort 0) fun p => withLocalDecl `i .instImplicit (mkApp (mkConst ``Decidable) p)
            fun i => mkLambdaFVars #[p, i] (onto (mkAppN jump.getAppFn (args.set! k p |>.set! (k + 1) i)))
          let c := mkConst (if f.holds then ``True else ``False)
          let i := mkConst (if f.holds then ``instDecidableTrue else ``instDecidableFalse)
          let proof ← mkAppOptM (if f.holds then ``flag_known_true else ``flag_known_false)
            #[none, F, a, inst, ← mkExpectedTypeHint f.proof (← mkEq a c)]
          let l' := onto (mkAppN jump.getAppFn (args.set! k c |>.set! (k + 1) i))
          let proof ← mkExpectedTypeHint proof (← mkEq l l')
          return ← walk (← change g { expr := l', proof? := proof } { expr := (← sides g).2 })
      let r := (← sides g).2
      let r' ← settle known r
      if let some g ← withoutImpossible? g r'.expr then return ← walk g
      let jump : Jump := ⟨g, known, ← r'.mkEqTrans (← foldValues r'.expr), (← get).family⟩
      modify fun s => { s with jumps := match s.jumps.findIdx? fun (n', flags', _) => n' == n && flags' == flags with
        | some i => s.jumps.modify i fun (n, flags, js) => (n, flags, js.push jump)
        | none => s.jumps.push (n, flags, #[jump]) }
      return
    if env.blocks.contains n then
      let g ← asLemma g
      modify fun s => { s with opened := s.opened.push (n, g, s.family) }
      return
  let l' ← normal l
  let l' ← l'.mkEqTrans (← foldValues l'.expr)
  let r' ← normal (← sides g).2
  let r' ← r'.mkEqTrans (← foldValues r'.expr)
  let g ← change g l' (← r'.mkEqTrans (← head env.normal r'.expr))
  unless l'.expr == l do return ← walk g
  let r := (← sides g).2
  let onCondition (c : Expr) (rule : Expr → Expr → MetaM Expr) (l1 l0 : Expr) : SameM Unit := do
    notSplitYet g c
    let branch (positive : Bool) (l : Expr) : SameM Expr := do
      let c' := if positive then c else mkNot c
      withLocalDeclD `hc c' fun h => do
        let facts := #[← factOf c h positive]
        let r' ← takeFirst facts r
        let l' ← takeBranches facts l
        let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq l r)
        walk (← change m.mvarId! l' r')
        -- The rest is found later, so the abstraction is delayed.
        mkLambdaFVars #[h] m
    let h1 ← branch true l1
    let h0 ← branch false l0
    g.assign (← rule h1 h0)
  if l.isAppOfArity ``ite 5 then
    let l' ← takeBranches (← conditions) l
    unless l'.expr == l do return ← walk (← change g l' { expr := r })
    if let some g ← oneJump? g then return ← walk g
    let a := l.getAppArgs
    -- Put together directly: `mkAppOptM` compares the types of the two branches with the arguments, which can take
    -- most of the block's limit.
    return ← onCondition a[1]! (fun h1 h0 => pure
      (mkAppN (mkConst ``walk_ite) #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, r, h1, h0]))
      a[3]! a[4]!
  if r.isAppOfArity ``ite 5 then
    -- The condition may be known, or the compiler merged the branches.
    let r' ← takeFirst (← conditions) r
    -- What stands in the known branch is not in its form yet.
    unless r'.expr == r do return ← walk (← change g { expr := l } r')
    decideBy (r.getArg! 1) (r.getArg! 2) g
    return
  if let (some (a, f), some (b, k)) := (bindParts? l, bindParts? r) then
    let α := (← whnf (← inferType f)).bindingDomain!
    -- Values of two types cannot be compared one by one. That is right only on a path that cannot be taken.
    unless ← isDefEq α (← whnf (← inferType k)).bindingDomain! do return ← closeOrFail g
    let h ← mkFreshExprSyntheticOpaqueMVar (← mkEq a b)
    if a == b then h.mvarId!.assign (← mkEqRefl a) else
      let known ← conditions
      same (← change h.mvarId! (← takeBranches known a) (← settle known b))
    let hf ← withLocalDeclD `x α fun x => do
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq (f.beta #[x]) (k.beta #[x]))
      walk m.mvarId!
      mkLambdaFVars #[x] m
    g.assign (← app ``walk_bind #[none, none, none, none, f, k, h, hf])
    return
  let known ← conditions
  same (← change g (← takeBranches known l) (← settle known r))

end

/-! ### What the jumps to a join point have in common -/

/-- What stands at the places where the terms differ, and the variable for it. -/
structure Gen where
  vars : Array (Array Expr × Expr) := #[]
  /-- What was found for terms that occur several times. -/
  seen : Std.HashMap (Array Expr) Expr := {}

abbrev GenM := StateRefT Gen MetaM

/-- One term of which all `es` are instances. The free variables `common` stay. An instance is about the condition that
stands beside it in the new term, which can be a variable: `expected` is its type there. -/
partial def generalize (common : FVarId → Bool) (es : Array Expr) (expected : Option (MetaM Expr) := none) :
    GenM Expr := do
  let e := es[0]!.consumeMData
  let es := es.map (·.consumeMData)
  let here := !mentions (!common ·) e
  if here && es.all (· == e) then return e
  if let some x := (← get).seen[es]? then return x
  let fresh : GenM Expr := do
    if let some (_, x) := (← get).vars.find? (·.1 == es) then return x
    if es.any (·.hasLooseBVars) then failure
    let own ← inferType e
    let x ← mkFreshExprMVar (← if own.isAppOf ``Decidable then expected.getD (pure own) else pure own)
    modify fun s => { s with vars := s.vars.push (es, x) }
    return x
  let out ← match e with
  | .app .. =>
    let n := e.getAppNumArgs
    if e.isAppOf ``OfNat.ofNat && !es.all (· == e) then fresh
    else if es.all fun x => x.isApp && x.getAppFn == e.getAppFn && x.getAppNumArgs == n then
      (List.range n).foldlM (init := e.getAppFn) fun f i => do
        let domain : MetaM Expr := do return (← whnf (← inferType f)).bindingDomain!
        -- What decides a comparison compares the words of the condition beside it, and has no variables of its own.
        if es.all (comparesWords <| ·.getAppArgs[i]!) then
          let own := e.getAppArgs[i]!.getAppFn
          let c := (← domain).appArg!
          if es.all (·.getAppArgs[i]!.getAppFn == own) && [``LE.le, ``LT.lt, ``Eq].any (c.isAppOf ·) then
            return .app f (mkAppN own (comparedWords c))
        return .app f (← generalize common (es.map (·.getAppArgs[i]!)) domain)
    else if (e.getAppFn.isLambda || e.getAppFn.isBVar) && es.all (·.isApp) then
      pure (.app (← generalize common (es.map (·.appFn!))) (← generalize common (es.map (·.appArg!))))
    else fresh
  | .lam n _ _ i =>
    if es.all (·.isLambda) then
      pure <| .lam n (← generalize common (es.map (·.bindingDomain!))) (← generalize common (es.map (·.bindingBody!))) i
    else fresh
  | .letE n _ _ _ d =>
    if es.all (·.isLet) then
      pure <| .letE n (← generalize common (es.map (·.letType!))) (← generalize common (es.map (·.letValue!)))
        (← generalize common (es.map (·.letBody!))) d
    else fresh
  | .proj s i _ =>
    if es.all fun x => x.isProj && x.projIdx! == i then
      pure <| .proj s i (← generalize common (es.map (·.projExpr!)))
    else fresh
  | _ => fresh
  modify fun s => { s with seen := s.seen.insert es out }
  return out

/-- Constants that the source has computed from those that the jumps pass: `48` and `16` where these pass `32`
and `0`, for `s + 16`. They are written with the variable of the latter. -/
def computed (body : Expr) (vars : Array (Array Expr × Expr)) : MetaM (Expr × Array (Array Expr × Expr)) := do
  let some (_, l, r) := body.eq? | return (body, vars)
  let literals (es : Array Expr) : MetaM (Option (Array UInt64)) := es.mapM (m := OptionT MetaM) (getUInt64Value? ·)
  let passed ← vars.filterMapM fun (es, x) => do
    if (l.find? (· == x)).isNone then return none
    return (← literals es).map (·, x)
  let mut body := body
  let mut kept := #[]
  for (es, x) in vars do
    let found ← if (l.find? (· == x)).isSome || (r.find? (· == x)).isNone then pure none else do
      let some ns ← literals es | pure none
      passed.findSomeM? fun (ms, y) => do
        let same (f : UInt64 → UInt64 → UInt64) : Option UInt64 :=
          let cs := ns.zipWith f ms
          if cs.all (· == cs[0]!) then some cs[0]! else none
        if let some c := same (· - ·) then return some (← mkAppM ``HAdd.hAdd #[y, toExpr c])
        if let some c := same (· + ·) then return some (← mkAppM ``HSub.hSub #[toExpr c, y])
        return none
    match found with
    | some e => body := body.replace fun t => if t == x then some e else none
    | none => kept := kept.push (es, x)
  return (body, kept)

/-- Whether an argument is the constant for true or for false. -/
def constant? (e : Expr) : Option Bool :=
  if e.isConstOf ``true || e.isConstOf ``True then some true
  else if e.isConstOf ``false || e.isConstOf ``False then some false else none

/-- The parameters of the block `n` that a condition depends on, in it or in a block that it goes on to.
`flags` are the constants among its arguments, and only what these let it reach counts. -/
partial def testsOf (env : Environment) (blocks : NameSet) (n : Name) (flags : Array (Option Bool)) :
    StateM (Std.HashMap (Name × Array (Option Bool)) (Array Nat)) (Array Nat) := do
  if let some ps := (← get)[(n, flags)]? then return ps
  let some value := (env.find? n).bind (·.value?) | return #[]
  let arity := value.getNumHeadLambdas
  let rec body (v : Expr) : Nat → Expr
    | 0 => v
    | k + 1 => body v.bindingBody! k
  -- Under `d` binders of the body, parameter `i` is the loose variable `d + arity - 1 - i`.
  let known (e : Expr) (d : Nat) : Option Bool := match e with
    | .bvar k => if k < d then none else (flags[d + arity - 1 - k]?).join
    | _ => constant? e
  let rec go (e : Expr) (d : Nat) (out : Array Nat) :
      StateM (Std.HashMap (Name × Array (Option Bool)) (Array Nat)) (Array Nat) := do
    let reads (c : Expr) (out : Array Nat) : Array Nat := (List.range arity).foldl (init := out) fun out i =>
      if c.hasLooseBVar (d + arity - 1 - i) && !out.contains i then out.push i else out
    match e with
    | .lam _ _ b _ => go b (d + 1) out
    | .letE _ _ v b _ => go b (d + 1) (← go v d out)
    | .mdata _ b => go b d out
    | .app .. =>
      let args := e.getAppArgs
      let mut out := out
      if e.isAppOfArity ``ite 5 then
        let c := args[1]!
        let holds := match c.eq? with
          | some (_, b, t) => if t.isConstOf ``true then known b d else none
          | none => known c d
        if let some holds := holds then return ← go args[if holds then 3 else 4]! d out
        out := reads c out
      if let .const c _ := e.getAppFn then
        if blocks.contains c then
          for i in ← testsOf env blocks c (args.map (known · d)) do out := reads (args[i]?.getD e) out
      for a in args do out ← go a d out
      return out
    | _ => return out
  let ps ← go (body value arity) 0 #[]
  modify (·.insert (n, flags) ps)
  return ps

/-- The conditions that tell jumps apart, down to jumps that nothing tells apart. For each jump that a condition
is about, whether it holds there, and the proof. -/
inductive Paths where
  | same (jumps : Array Nat)
  | cond (c inst : Expr) (sides : Array (Nat × Bool × Expr)) (yes no : Paths)

partial def Paths.of (common : FVarId → Bool) (known : Array (Array (Expr × Expr × Name))) (jumps : Array Nat) :
    MetaM Paths := do
  if jumps.size < 2 then return .same jumps
  for (t, _, _) in known[jumps[0]!]! do
    let c := t.not?.getD t
    if c.hasExprMVar || mentions (!common ·) c then continue
    let sides := jumps.filterMap fun i => known[i]!.findSome? fun (p, h, _) =>
      if p == c then some (i, true, h) else if p.not? == some c then some (i, false, h) else none
    unless sides.size == jumps.size && sides.any (·.2.1) && sides.any (!·.2.1) do continue
    let some inst ← synthInstance? (mkApp (mkConst ``Decidable) c) | continue
    let on (side : Bool) := (sides.filter (·.2.1 == side)).map (·.1)
    return .cond c inst sides (← Paths.of common known (on true)) (← Paths.of common known (on false))
  return .same jumps

/-- The conditions of the paths: for each jump below whether the condition holds there, with the proof. Before them
those that lead to it, each with the side on which it is and for each jump there whether it holds. -/
partial def Paths.conditions (before : Array (Expr × Bool × Array (Nat × Bool × Expr)) := #[]) :
    Paths → Array (Array (Expr × Bool × Array (Nat × Bool × Expr)) × Expr × Array (Nat × Bool × Expr))
  | .same _ => #[]
  | .cond c _ sides yes no =>
    let below (side : Bool) (p : Paths) := p.conditions (before.push (c, side, sides))
    #[(before, c, sides)] ++ below true yes ++ below false no

/-- The values `es` of the jumps as one value, with the proof that it is `es[i]` for each jump `i` below. Where one
passes `y` and knows that `x = y`, and the other passes `x`, that value is `x`. -/
partial def Paths.value (goals : Array MVarId) (common : FVarId → Bool) (es : Array Expr) :
    Paths → OptionT MetaM (Expr × Array (Nat × Expr))
  | .same jumps => do
    let e := es[jumps[0]!]!
    guard (jumps.all (es[·]! == e) && !e.hasExprMVar && !mentions (!common ·) e)
    return (e, ← jumps.mapM fun i => return (i, ← goals[i]!.withContext (mkEqRefl e)))
  | .cond c inst sides yes no => do
    let (a, as) ← yes.value goals common es
    let (b, bs) ← no.value goals common es
    if a == b then return (a, as ++ bs)
    if let some (_, x, y) := c.eq? then
      if a == y && b == x then
        let as ← as.mapM fun (i, below) => goals[i]!.withContext do
          let some (_, _, h) := sides.find? (·.1 == i) | throwError "a jump without a value"
          return (i, ← mkEqTrans h below)
        return (b, as ++ bs)
    let α ← inferType a
    guard ((← inferType b) == α)
    let e ← mkAppOptM ``ite #[α, c, inst, a, b]
    let proofs ← sides.mapM fun (i, side, h) => goals[i]!.withContext do
      let some (_, below) := (if side then as else bs).find? (·.1 == i) | throwError "a jump without a value"
      let here ← mkAppOptM (if side then ``ite_eq_left else ``ite_eq_right) #[c, inst, h, α, a, b]
      return (i, ← mkEqTrans here below)
    return (e, proofs)

/-- `e` with their values for the named variables that are not `common`, down to what is. -/
def byCommon (common : FVarId → Bool) (e : Expr) (kept : Option (IO.Ref Stood) := none) : MetaM Simp.Result := do
  let equations ← (← getLCtx).foldlM (init := #[]) fun out d => do
    unless d.userName.eraseMacroScopes == valueName do return out
    let some (_, v, x) := (← instantiateMVars d.type).eq? | return out
    if x.isFVar && !common x.fvarId! then return out.push (x, v, d.toExpr) else return out
  -- By the hypotheses themselves: turning each around costs more than all that is done where the term was seen.
  let key := (equations.map (·.2.2), e)
  if let some kept := kept then
    if let some out := (← kept.get)[key]? then return out
  let equations ← equations.mapM fun (x, v, h) => return (x, v, ← mkEqSymm h)
  let mut out : Simp.Result := { expr := e }
  let β ← inferType e
  for _ in equations do
    -- The variables are collected once, not once for each equation: the terms are large.
    let here := (collectFVars {} out.expr).fvarSet
    let some equation := equations.find? fun (x, _, _) => here.contains x.fvarId! | break
    out ← transKnown β e out (← replaceBy #[equation] out.expr)
  if let some kept := kept then
    unless e.hasMVar || out.expr.hasMVar || out.proof?.any (·.hasMVar) do kept.modify (·.insert key out)
  return out

/-- `Paths.value` where some of the jumps can have a name for their value: `a + b` where one has that and the other has
`x` and knows that `a + b = x`. For each jump the proof, and whether all of them have the same. -/
def Paths.named? (paths : Paths) (goals : Array MVarId) (common : FVarId → Bool) (es : Array Expr)
    (kept : Option (IO.Ref Stood)) :
    MetaM (Option (Expr × Array Expr × Bool)) := do
  let stood ← (goals.zip es).mapM fun (g, e) => g.withContext do byCommon common e kept
  let some (e, proofs) ← (paths.value goals common (stood.map (·.expr))).run | return none
  let proofs ← (goals.zip stood).mapIdxM fun i (g, r) => g.withContext do
    mkEqTrans (((proofs.find? (·.1 == i)).map (·.2)).getD e) (← mkEqSymm (← r.getProof))
  return some (e, proofs, stood.all (·.expr == e))

/-- One of the values `es` that is that of every jump by what is known there: `if c then a else b` where another jump
has `b` and knows that `c` is false, or a variable that stands for that. For each jump the proof. -/
def valueOfOne? (env : Env) (goals : Array MVarId) (common : FVarId → Bool) (es : Array Expr) :
    MetaM (Option (Expr × Array Expr)) := do
  for e in es do
    unless (e.isAppOf ``ite || e.isFVar) && !mentions (!common ·) e do continue
    let mut proofs := #[]
    -- One jump where it is not is enough: the others are not looked at.
    for g in goals, e' in es do
      let some h ← g.withContext do
        if e == e' then return some (← mkEqRefl e)
        let r ← env.settle (← conditions) e
        if r.expr == e' then return some (← mkExpectedTypeHint (← r.getProof) (← mkEq e e')) else return none
        | break
      proofs := proofs.push h
    if proofs.size == goals.size then return some (e, proofs)
  return none

/-- The term of which the terms `ts` of the jumps are instances: at a place where they differ, or where one of them has
a term that is not known to all, the variable whose value at each jump is what stands there. -/
partial def generalised? (common : FVarId → Bool) (vars : Array (Array Expr × Expr)) (ts : Array Expr) :
    Option Expr := do
  let some t := ts[0]? | none
  if ts.all (· == t) && !mentions (!common ·) t then return t
  if let some (_, x) := vars.find? fun (es, _) => es == ts then return x
  let .app .. := t | none
  let n := t.getAppNumArgs
  unless ts.all fun u => u.isApp && u.getAppNumArgs == n && u.getAppFn == t.getAppFn do none
  let args ← (Array.range n).mapM fun k => generalised? common vars (ts.map (·.getAppArgs[k]!))
  return mkAppN t.getAppFn args

/-- The variable that is the value of every jump: some pass it, and the others the number that they know it to be. For
each jump the proof. `known` has what each jump knows. -/
def variableOfAll? (common : FVarId → Bool) (es : Array Expr) (known : Array (Array (Expr × Expr × Name))) :
    MetaM (Option (Expr × Array Expr)) := do
  let some e := es.find? fun e => e.isFVar && common e.fvarId! | return none
  let proofs ← (es.zip known).mapM fun (e', facts) => do
    if e == e' then return some (← mkEqRefl e)
    unless e'.isAppOf ``OfNat.ofNat do return none
    return (facts.find? fun (t, _, _) => t.eq?.any fun (_, a, b) => a == e && b == e').map (·.2.1)
  if proofs.all (·.isSome) then return some (e, proofs.filterMap id) else return none

/-- The values `es` of the jumps as one term in the value `y` that the jumps pass as `ms`: `a`, `a` and `a + b` where
they pass `0`, `0` and `b` are `a + y`. The names that only one jump has are the other values that it passes, from
`passed`: `0` and `min (a - b) c`, where they pass `a`, `b` and `d`, `c`, are `min (a - y) z`, and no `if` that asks
which jump it was. For each jump the proof that the term is its value by what is known there. -/
def writtenWith? (env : Env) (goals : Array MVarId) (common : FVarId → Bool) (passed : Array (Array Expr × Expr))
    (es ms : Array Expr) (y : Expr) : MetaM (Option (Expr × Array Expr)) := do
  for e in es, m in ms, i in [0:es.size] do
    -- A constant such as `false` stands in `e` for other reasons, too.
    if !m.hasFVar || (e.find? (· == m)).isNone then continue
    let name (t : Expr) : Option (Array Expr × Expr) :=
      if t == m then some (ms, y)
      else if t.isFVar && !common t.fvarId! then passed.find? (·.1[i]! == t) else none
    let written := e.replace fun t => (name t).map (·.2)
    if mentions (!common ·) written then continue
    let proofs ← (goals.zip es).mapIdxM fun j (g, e') => g.withContext do
      let there := e.replace fun t => (name t).map (·.1[j]!)
      -- With all joins only the plain form counts: what each jump knows can make one statement that is too strong.
      let r ← if env.allJoins then env.normal there else env.settle (← conditions) there
      if r.expr == e' then return some (← mkExpectedTypeHint (← r.getProof) (← mkEq there e')) else return none
    if proofs.all (·.isSome) then return some (written, proofs.filterMap id)
  return none

/-- The proof that `a = b` by the names that the jump has for values, by the words that it has found to be equal, or by
what else it knows. -/
def sameWord? (env : Env) (a b : Expr) : MetaM (Option Expr) := do
  if a == b then return some (← mkEqRefl a)
  let known ← conditions
  let tested := known.filterMap fun f => do
    let (_, x, y) ← f.cond.eq?
    guard (f.holds && x.isFVar && y.isFVar)
    return (x, y, mkApp2 (mkConst ``of_eq_true) f.cond f.proof)
  let values ← env.values
  let equations := tested ++ values
  let written? (write : Expr → MetaM Simp.Result) : MetaM (Option Expr) := do
    let (ra, rb) := (← write a, ← write b)
    unless ra.expr == rb.expr do return none
    return some (← mkExpectedTypeHint (← mkEqTrans (← ra.getProof) (← mkEqSymm (← rb.getProof))) (← mkEq a b))
  if let some h ← written? (replaceBy equations) then return some h
  written? (env.settle known · values)

/-- The words in `e` that are computed with an `if`, the long ones first. -/
def openWords (e : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut todo := #[e]
  while true do
    let some e := todo.back? | break
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    if e.isAppOfArity ``ite 5 && !e.hasLooseBVars then if ← isWord e then out := out.push e
    todo := todo ++ match e with
      | .app .. => e.getAppArgs
      | .lam _ _ b _ | .mdata _ b | .proj _ _ b => #[b]
      | .letE _ _ v b _ => #[v, b]
      | _ => #[]
  let sized ← out.mapM fun c => return (c, ← c.numObjs)
  return (sized.qsort (·.2 > ·.2)).map (·.1)

/-- The words that the sources of the jumps ask for, over variables that all of them have. What a jump has named counts
too. -/
def wordsOfJumps (goals : Array MVarId) (common : FVarId → Bool) (sources : Array Expr) (kept : Option (IO.Ref Stood)) :
    MetaM (Array Expr) := do
  let mut words := #[]
  for g in goals, e in sources do
    words := words ++ (← g.withContext do
      let named ← (← getLCtx).foldlM (init := #[]) fun out d => do
        unless d.userName.eraseMacroScopes == valueName do return out
        let some (_, v, _) := (← instantiateMVars d.type).eq? | return out
        return if v.isAppOfArity ``ite 5 then out.push v else out
      (named ++ (← openWords e)).mapM fun w => return (← byCommon common w kept).expr)
  return words.toList.eraseDups.toArray.filter fun w => !mentions (!common ·) w

/-- The proof that `w` is `e` by what is known, in both cases of a condition that is open: `a` can be open where
`¬a → b` is known, and `e` the value in either case. -/
partial def wordIs? (env : Env) (w e : Expr) (splits := 2) (extra : Array Fact := #[]) : MetaM (Option Expr) := do
  let r ← env.settle ((← conditions) ++ extra) w
  if r.expr == e then return some (← r.getProof)
  let splits + 1 := splits | return none
  let some (c, inst) := innerCondition? r.expr | return none
  let branch (c : Expr) : MetaM (Option Expr) := withLocalDeclD `hc c fun h => do
    (← wordIs? env r.expr e splits extra).mapM (mkLambdaFVars #[h] ·)
  let some yes ← branch c | return none
  let some no ← branch (mkNot c) | return none
  return some (← mkEqTrans (← r.getProof) (← app ``walk_cases #[none, c, inst, none, none, yes, no]))

/-- Whether the jumps have one statement at all with the sources `es`: they differ only in what a variable can stand
for. That is quickly seen, and the proofs that a source can be written so are not. -/
def alike (jumps : Array Jump) (es : Array Expr) : MetaM Bool := do
  let some j := jumps[0]? | return false
  let ctxs ← jumps.mapM fun j => return (← j.goal.getDecl).lctx
  let types ← (jumps.zip es).mapM fun (j, e) => j.goal.withContext do
    instantiateMVars (← mkEq (← sides j.goal).1 e)
  j.goal.withContext do
    return (← observing? ((generalize (fun x => ctxs.all (·.contains x)) types).run {})).isSome

/-- `testsOf`, with what was found before. -/
def testedBy (env : Env) (n : Name) (flags : Array (Option Bool)) : MetaM (Array Nat) := do
  let (ps, found) := (testsOf (← getEnv) env.blocks n flags).run (← env.tests.get)
  env.tests.set found
  return ps

/-- The named truth values that `known` decides, which each is, and the proof that it is that. -/
def namedTruths (known : Array Fact) : MetaM (Array (Expr × Expr × Expr)) := do
  (← getLCtx).foldlM (init := #[]) fun out d => do
    unless d.userName.eraseMacroScopes == valueName do return out
    let some (α, v, x) := (← instantiateMVars d.type).eq? | return out
    unless α.isConstOf ``Bool && x.isFVar do return out
    let r ← takeBranches known v
    unless (constant? r.expr).isSome do return out
    return out.push (x, r.expr, ← mkEqTrans (← mkEqSymm d.toExpr) (← r.getProof))

/-- `a ≤ a + b`, what a checked addition leaves. -/
def addChecked (p : Expr) : Bool :=
  p.isAppOfArity ``LE.le 4 && p.appArg!.isAppOfArity ``HAdd.hAdd 6 && p.appArg!.appFn!.appArg! == p.appFn!.appArg!

/-- A value named by an `if` on conditions of which the jump knows whether they hold, as the equation with the arm that
is taken. With the `if` the statement about several jumps would need a value for the other arm, which they need not have
in common, and the name would be left without an equation. `proved` is what the jump knows. -/
def decidedArm (proved : Std.HashMap Expr Expr) (t h : Expr) : MetaM (Expr × Expr) := do
  let some (_, value, x) := t.eq? | return (t, h)
  let mut value := value
  let mut h := h
  let mut taken := false
  while value.isAppOfArity ``ite 5 do
    let #[_, c, inst, a, b] := value.getAppArgs | break
    let (arm, eq) ← match proved[c]?, proved[mkNot c]? with
      | some hc, _ => pure (a, ← mkAppOptM ``if_pos #[some c, some inst, some hc, none, some a, some b])
      | none, some hc => pure (b, ← mkAppOptM ``if_neg #[some c, some inst, some hc, none, some a, some b])
      | none, none => break
    h ← mkEqTrans (← mkEqSymm eq) h
    value := arm
    taken := true
  if taken then return (← mkEq value x, h) else return (t, h)

/-- The two words that the condition `c` compares. -/
def compared? (c : Expr) : Option (Expr × Expr) :=
  if c.isAppOfArity ``LE.le 4 || c.isAppOfArity ``LT.lt 4 || c.isAppOfArity ``Eq 3 then
    some (c.appFn!.appArg!, c.appArg!)
  else none

/-- The conditions of the `if`s in `e` that are about words of all jumps only. -/
def askedIn (common : FVarId → Bool) (e : Expr) : Array Expr := Id.run do
  let mut out := #[]
  let mut todo := #[e]
  let mut seen : Std.HashSet Expr := {}
  while true do
    let some e := todo.back? | break
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    if e.isAppOfArity ``ite 5 then
      let c := e.getArg! 1
      if (compared? c).isSome && !c.hasExprMVar && !c.hasLooseBVars && !mentions (!common ·) c && !out.contains c then
        out := out.push c
    todo := todo ++ match e with
      | .app .. => e.getAppArgs
      | .lam _ _ b _ | .mdata _ b | .proj _ _ b => #[b]
      | .letE _ _ v b _ => #[v, b]
      | _ => #[]
  return out

/-- What the jump knows of the conditions `asked` in other words: a fact of the same relation with one side as it is
asked, and the other side the same word once the names are written out, as `a + b` under one name. Each with the proof.
`answers` keeps what was found for two words, and what was not, by the two and the equations of all names that they
are made of: jumps can name one variable differently. Nothing is caught in the comparison, so a stopped one is not
kept. -/
def restated (asked : Array Expr) (answers : IO.Ref (Std.HashMap (Expr × Expr × Array Expr) (Option Expr)))
    (facts : Array (Expr × Expr × Name)) : MetaM (Array (Expr × Expr × Name)) := do
  let mut values : Std.HashMap Expr (Expr × Expr) := {}
  for d in ← getLCtx do
    unless d.userName.eraseMacroScopes == valueName do continue
    let some (_, v, x) := (← instantiateMVars d.type).eq? | continue
    if x.isFVar then values := values.insert x (v, d.toExpr)
  let mut out := #[]
  for c in asked do
    let some (u, w) := compared? c | continue
    -- Only orders: an equality in the conditions of a source is mostly a test of a truth value, and one said in other
    -- words made a join (Core, source21) take five times as long.
    if c.isAppOfArity ``Eq 3 then continue
    if facts.any fun (t, _, _) => t == c || t.not? == some c then continue
    for (t, h, n) in facts do
      if n == valueName || n == impliedName then continue
      let (t', denied) := match t.not? with | some t' => (t', true) | none => (t, false)
      let some (u', w') := compared? t' | continue
      unless t'.getAppFn == c.getAppFn && ((u == u') != (w == w')) do continue
      -- `a` is asked, `b` known.
      let (a, b) := if u == u' then (w, w') else (u, u')
      unless (← inferType a).isConstOf ``UInt64 do continue
      let equations := Id.run do
        let mut out := #[]
        let mut seen : FVarIdHashSet := {}
        let mut todo := (collectFVars (collectFVars {} a) b).fvarIds
        while !todo.isEmpty do
          let x := todo.back!
          todo := todo.pop
          if seen.contains x then continue
          seen := seen.insert x
          if let some (value, is) := values[mkFVar x]? then
            out := out.push is
            todo := todo ++ (collectFVars {} value).fvarIds
        return out
      let answer ← match (← answers.get)[(a, b, equations)]? with
        | some answer => pure answer
        | none => sameWritten? values a b 12 2
      answers.modify (·.insert (a, b, equations) answer)
      let some eq := answer | continue
      let motive ← withLocalDeclD `z (mkConst ``UInt64) fun z => do
        let now := mkApp2 t'.appFn!.appFn! (if u == u' then u else z) (if u == u' then z else w)
        mkLambdaFVars #[z] (if denied then mkNot now else now)
      let h' ← mkAppOptM ``Eq.subst #[none, some motive, some b, some a, some (← mkEqSymm eq), some h]
      out := out.push (if denied then mkNot c else c, h', n)
      break
  return out

/-- The premises of `a → b → c` and what follows from them. -/
def premisesOf (t : Expr) : Array Expr × Expr := Id.run do
  let mut t := t
  let mut out := #[]
  while true do
    let .forallE _ a b _ := t | break
    if b.hasLooseBVars then break
    out := out.push a
    t := b
  return (out, t)

/-- What the jump says to `p`, where it knows `facts`: a proof if with the premises of `p` it has what follows from them,
or has the opposite of one of them, or has an implication for the same whose premises it all knows. -/
def answers? (facts : Array (Expr × Expr × Name)) (p : Expr) : MetaM (Option Expr) := do
  let (as, _) := premisesOf p
  forallBoundedTelescope p (some as.size) fun hs concl => do
    let have? (t : Expr) : Option Expr := match as.idxOf? t with
      | some k => hs[k]?
      | none => (facts.find? (·.1 == t)).map (·.2.1)
    if let some h := have? concl then return some (← mkLambdaFVars hs h)
    for a in as, h in hs do
      let wrong := match a.not? with
        | some c => (have? c).map (mkApp h ·)
        | none => (have? (mkNot a)).map (mkApp · h)
      if let some wrong := wrong then return some (← mkLambdaFVars hs (← mkFalseElim concl wrong))
    for (t, h, n) in facts do
      unless n == impliedName do continue
      let (bs, c) := premisesOf t
      unless c == concl do continue
      let proofs := bs.filterMap have?
      if proofs.size == bs.size then return some (← mkLambdaFVars hs (mkAppN h proofs))
    return none

/-- States what the jumps `goals` have in common and proves them with it. What all of them know is assumed:
the source may still have an `if` on it. Returns the statement, or nothing if it can hardly hold because a
value that differs is only in the source, or the source has used what is known about it. `sources` are the sources as
they were written at the jumps. -/
def merge? (env : Env) (goals : Array MVarId) (sources : Array Expr)
    (untied : Option (IO.Ref (Option (Array Expr))) := none) : MetaM (Option MVarId) := do
  let ctxs ← goals.mapM fun g => return (← g.getDecl).lctx
  -- Looked up once for each variable of the first jump: it is asked for every variable in every fact.
  let shared : FVarIdHashSet := ((ctxs[0]?.map (·.getFVarIds)).getD #[]).foldl (init := {}) fun s x =>
    if ctxs.all (·.contains x) then s.insert x else s
  let common (x : FVarId) : Bool := shared.contains x
  let types ← goals.mapM fun g => do instantiateMVars (← g.getType)
  goals[0]!.withContext do
    -- Where they differ under a binder there is no such statement.
    let some (body, vars) ← observing? ((generalize common types).run {}) | return none
    let (body, vars) ← computed body vars.vars
    let mut body := body
    let mut vars := vars
    -- The jumps' sources, where the values are written out; `body` still has a variable for what differs.
    let asked := sources.foldl (init := #[]) fun out source =>
      (askedIn common source).foldl (fun out c => if out.contains c then out else out.push c) out
    let answers ← IO.mkRef {}
    let known ← goals.zip ctxs |>.zip types |>.mapM fun ((g, ctx), type) => g.withContext do
      let mut out := #[]
      -- What is known about a variable that ends here is known about the value that it stands for.
      let mut ended : Array (Expr × Expr × Expr) := #[]
      let mut proved : Std.HashMap Expr Expr := {}
      for d in ctx do
        if !d.isImplementationDetail && (← isProp d.type) then
          proved := proved.insert (← instantiateMVars d.type) d.toExpr
      for d in ctx do
        if common d.fvarId || d.isImplementationDetail || !(← isProp d.type) then continue
        let mut t ← instantiateMVars d.type
        let mut h := d.toExpr
        if d.userName.eraseMacroScopes == valueName then
          if let some (_, v, x) := t.eq? then
            if x.isFVar && !common x.fvarId! && !mentions (· == x.fvarId!) type then
              ended := ended.push (x, v, h)
              continue
        for (x, v, e) in ended.reverse do
          unless mentions (· == x.fvarId!) t do continue
          let f ← withLocalDeclD `x (← inferType x) fun y => mkLambdaFVars #[y] (t.replaceFVar x y)
          t := f.beta #[v]
          h ← mkExpectedTypeHint (← mkEqMP (← mkCongrArg f (← mkEqSymm e)) h) t
        out := out.push (t, h, d.userName.eraseMacroScopes)
      -- Also said with the arm that is taken, where this jump knows which: the jumps need not decide the `if` in the
      -- same way, and what they all have is the form with the `if`, or where they do, the form with the arm.
      let arms ← out.filterMapM fun (t, h, n) => do
        unless n == valueName do return none
        let (t', h') ← decidedArm proved t h
        return if t' == t then none else some (t', h', n)
      return out ++ arms
    -- An instance goes with its proposition.
    let isValue (α : Expr) : MetaM Bool := return !α.isSort && !(← isProp α) && !α.isAppOf ``Decidable
    -- What is known can be about a value that every jump has a name of its own for.
    let known ← (goals.zip known).mapM fun (g, facts) => g.withContext do
      let more ← facts.filterMapM fun (t, h, n) => do
        if !mentions (!common ·) t || n == valueName && t.eq?.all (mentions (!common ·) ·.2.2) then return none
        let r ← byCommon common t env.stood
        if mentions (!common ·) r.expr then return none
        return some (r.expr, ← mkExpectedTypeHint (← mkEqMP (← r.getProof) h) r.expr, n)
      -- A truth value that is known stands in one jump by its name and in another as the constant.
      let truths ← namedTruths (← conditions)
      let plain ← facts.filterMapM fun (t, h, n) => do
        let r ← replaceBy (truths.filter fun (x, _, _) => !(n == valueName && t.eq?.any (·.2.2 == x))) t
        if r.expr == t then return none
        return some (r.expr, ← mkExpectedTypeHint (← mkEqMP (← r.getProof) h) r.expr, n)
      let all := facts ++ more ++ plain
      return all ++ (← restated asked answers all)
    let paths ← Paths.of common known (List.range goals.size).toArray
    -- What only the source has, as an `if` on the condition that the compiled code will test once more.
    let mut chosen : Array (Array Expr × Expr × Expr × Array Expr) := #[]
    let written := body
    -- Two words that are the same one in every jump are one variable. A jump that passes one word twice shows where to
    -- look: another can pass a word that it has a name for, and beside it that word made once more.
    if let some (_, l, _) := body.eq? then
      let mut kept := #[]
      for (es, x) in vars do
        let mut found := none
        if (l.find? (· == x)).isSome && (← isWord x) then
          for (ms, y) in kept do
            unless (es.zip ms).any (fun (e, m) => e == m) && (l.find? (· == y)).isSome && (← isWord y) do continue
            let proofs ← (goals.zip (ms.zip es)).mapM fun (g, m, e) => g.withContext (sameWord? env m e)
            if proofs.all (·.isSome) then
              found := some (y, proofs.filterMap id)
              break
        match found with
        | some (y, proofs) =>
          body := body.replace fun t => if t == x then some y else none
          chosen := chosen.push (es, x, y, proofs)
        | none => kept := kept.push (es, x)
      vars := kept
    if let some (_, l, r) := body.eq? then
      let passed := vars.filter fun (_, y) => (l.find? (· == y)).isSome
      let mut kept := #[]
      for (es, x) in vars do
        let α ← inferType x
        let byAll? ← if ← isValue α then (paths.value goals common es).run else pure none
        if let some (e, proofs) := byAll?.filter (·.1.isFVar) then
          body := body.replace fun t => if t == x then some e else none
          chosen := chosen.push (es, x, e, (List.range goals.size).toArray.map fun i =>
            ((proofs.find? (·.1 == i)).map (·.2)).getD e)
        else if let some (e, proofs) ← if env.allJoins then variableOfAll? common es known else pure none then
          body := body.replace fun t => if t == x then some e else none
          chosen := chosen.push (es, x, e, proofs)
        else if (l.find? (· == x)).isSome || (r.find? (· == x)).isNone || !(← isValue α) then
          kept := kept.push (es, x)
        else if let some (e, proofs) ← valueOfOne? env goals common es then
          body := body.replace fun t => if t == x then some e else none
          chosen := chosen.push (es, x, e, proofs)
        else if let some (e, proofs) ← passed.findSomeM? fun (ms, y) => do
            unless ← isDefEq (← inferType y) α do return none
            writtenWith? env goals common passed es ms y then
          body := body.replace fun t => if t == x then some e else none
          chosen := chosen.push (es, x, e, proofs)
        else if let some (e, proofs) := byAll? then
          body := body.replace fun t => if t == x then some e else none
          chosen := chosen.push (es, x, e, (List.range goals.size).toArray.map fun i =>
            ((proofs.find? (·.1 == i)).map (·.2)).getD e)
        -- An `if` of different values would hide that it is the word a jump passes by the name that its source has.
        else if let some (e, proofs, _) := (← paths.named? goals common es env.stood).filter fun (_, _, same) =>
            same || !vars.any fun (ms, y) => (l.find? (· == y)).isSome && (ms.zip es).any fun (m, e) =>
              m == e && e.isFVar && !mentions common e then
          body := body.replace fun t => if t == x then some e else none
          chosen := chosen.push (es, x, e, proofs)
        else kept := kept.push (es, x)
        -- A value that stays and that only the source has ends the statement, see below: nothing more is looked for.
        if kept.back?.any (·.2 == x) && (l.find? (· == x)).isNone && (r.find? (· == x)).isSome then
          for g in goals, e in es do g.withContext do
            trace[svm.same] "{((bindParts? l).elim l (·.1)).getAppFn}: only on one side: {e}"
          return none
      vars := kept
      -- One can be written with another that was chosen before it.
      body := body.replace fun t => if t.isMVar then (chosen.find? (·.2.1 == t)).map (·.2.2.1) else none
    -- What the jumps pass by an `if` is that `if`: the source can still have it, or name what it has computed with it.
    let mut linked := #[]
    for (es, x) in vars do
      unless ← isValue (← inferType x) do continue
      -- Or only some of them have a name for it.
      if let some (e, proofs, _) := (← paths.named? goals common es env.stood).filter fun (e, _, same) =>
          e.isAppOfArity ``ite 5 || same then
        linked := linked.push (x, ← mkEq e x, proofs)
      else if ← isWord x then
        -- They can pass different terms that are the same number by what each of them knows.
        let settled ← (goals.zip es).mapM fun (g, e) => g.withContext do env.settle (← conditions) e
        let e := (settled[0]?.map (·.expr)).getD x
        if e.isAppOf ``OfNat.ofNat && settled.all (·.expr == e) then
          let proofs ← (goals.zip settled).mapM fun (g, r) => g.withContext do mkEqSymm (← r.getProof)
          linked := linked.push (x, ← mkEq e x, proofs)
    -- What the first jump knows, about the variables of the statement, if all of them know it. With `own`, a term that
    -- all jumps have stays where the first one passes it.
    let knownOfAll? (t h : Expr) (own : Bool) : Option (Expr × Array Expr) := do
      let p := t.replace fun e => do
        if own && !mentions (!common ·) e then none else (vars.find? (·.1[0]! == e)).map (·.2)
      if mentions (!common ·) p then failure
      let others ← (known.extract 1).mapIdxM fun i facts => do
        let t := p.replace fun e => (vars.find? (·.2 == e)).map (·.1[i + 1]!)
        return (← facts.find? (·.1 == t)).2.1
      return (p, #[h] ++ others)
    if let some (_, l, r) := body.eq? then
      for (es, x) in vars do
        if (l.find? (· == x)).isSome && ((r.find? (· == x)).isSome || linked.any (·.1 == x)) then continue
        -- Or each jump has computed it alike with the other values that it passes, and the statement will say so.
        if (l.find? (· == x)).isSome && known[0]!.any (fun (t, h, n) => n == valueName && t.eq?.any (·.2.2 == es[0]!) &&
            (knownOfAll? t h false).any (·.1.eq?.any (·.2.2 == x))) then continue
        -- The source may not need a value any more. But then the block must not test what is decided about it.
        let decided := (es.zip known).any fun (e, facts) => !e.hasFVar || facts.any fun f => (f.1.find? (· == e)).isSome
        let jump := (bindParts? l).elim l (·.1)
        let args := jump.getAppArgs
        let tested ← testedBy env jump.getAppFn.constName! (args.map constant?)
        let decided := decided && tested.any fun i => ((args[i]?.getD l).find? (· == x)).isSome
        if (r.find? (· == x)).isSome || decided then
          for g in goals, e in es do g.withContext do
            trace[svm.same] "{((bindParts? l).elim l (·.1)).getAppFn}: only on one side: {e}"
          return none
    -- No condition may tell the jumps apart. But a value can be a word of the source at each of them.
    let open? ← vars.filterM fun (_, x) => do
      if linked.any (·.1 == x) then return false else isWord x
    unless !env.allJoins || open?.isEmpty do
      let words ← wordsOfJumps goals common sources env.stood
      for (es, x) in open? do
        for w in words do
          let mut proofs := #[]
          for g in goals, e in es do
            let some h ← g.withContext (wordIs? env w e) | break
            proofs := proofs.push h
          if proofs.size == goals.size then
            linked := linked.push (x, ← mkEq w x, proofs)
            break
    let xs := vars.map (·.2)
    let env' ← getEnv
    let mut assumed := #[]
    for (t, h, n) in known[0]! do
      -- What the first jump passes stands for the variable there. But it can be the term itself that all know it of.
      for own in [false, true] do
        let some (p, proofs) := knownOfAll? t h own | continue
        unless assumed.any (·.1 == p) do assumed := assumed.push (p, proofs, n)
      -- A constant that one jump passes can stand in the fact for something else, too: `true` for a flag of this jump
      -- and for one that is the same at all of them. Then the places are read one by one, side by side.
      unless vars.any (fun v => (t.find? (· == v.1[0]!)).isSome) do continue
      let mut own := #[]
      let mut proofs := #[h]
      for facts in known.extract 1, i in [1:known.size] do
        let pair := vars.map fun (es, x) => (#[es[0]!, es[i]!], x)
        let some (t', h', _) := facts.find? (fun f => (generalised? common pair #[t, f.1]).isSome) | break
        own := own.push t'
        proofs := proofs.push h'
      if proofs.size == known.size then
        if let some p := generalised? common vars (#[t] ++ own) then
          unless assumed.any (·.1 == p) do assumed := assumed.push (p, proofs, n)
    for (_, p, proofs) in linked do
      unless assumed.any (·.1 == p) do assumed := assumed.push (p, proofs, valueName)
    -- All jumps took the same arm: the equation with the arm says it, and the one with the `if` is left out.
    assumed := assumed.filter fun (p, _, n) => !(n == valueName && p.eq?.any fun (_, value, x) =>
      value.isAppOfArity ``ite 5 && assumed.any fun (q, _, _) => q.eq?.any fun (_, arm, y) =>
        y == x && (arm == value.getArg! 3 || arm == value.getArg! 4))
    -- A condition that decides the source may be known by its consequences later: `a ≠ 0` where the jumps with `a = 0`
    -- know `b`, and `b` turns out to be false.
    -- What the block will test, of what is passed to it.
    let testedArgs ← do
      let some (_, l, _) := body.eq? | pure #[]
      let args := ((bindParts? l).elim l (·.1)).getAppArgs
      let some n := ((bindParts? l).elim l (·.1)).getAppFn.constName? | pure #[]
      let tested ← testedBy env n (args.map constant?)
      pure (tested.filterMap (args[·]?))
    let testedWords := testedArgs.filter fun x => x.isFVar || x.isMVar
    let passedOn := match body.eq? with
      | some (_, l, _) => ((bindParts? l).elim l (·.1)).getAppArgs
      | none => #[]
    -- Whether the statement can still need `v`: its source has it, or the block gets all the words to compute it with.
    let needed (v : Expr) : Bool :=
      (body.find? (· == v)).isSome || (v.find? fun e => e.isMVar && !passedOn.contains e).isNone
    -- Whether the source of the jump `i` has no test left for `t`, which is about a word that it passes where the
    -- block tests one. Without `t` the statement about all of the jumps can then be false.
    let lost (i : Nat) (t : Expr) : MetaM Bool := goals[i]!.withContext do
      let c := if t.isAppOfArity ``Not 1 then t.appArg! else t
      -- Only a test of such a word against a number: a fact such as `a ≤ a + b` is one that the source never asked.
      let some (_, w, v) := c.eq? | return false
      unless v.isAppOf ``OfNat.ofNat && vars.any (fun (es, x) => testedArgs.contains x && es[i]! == w &&
          mentions (!common ·) w) do return false
      return ((← sides goals[i]!).2.find? fun e => e.isAppOfArity ``ite 5 && e.getArg! 1 == c).isNone
    -- What only the jumps at the end of a path know holds where all conditions of the path do.
    let testedInSource := Id.run do
      let some (_, _, r) := body.eq? | return #[]
      let mut out := #[]
      let mut todo := #[r]
      let mut seen : Std.HashSet Expr := {}
      while true do
        let some e := todo.back? | break
        todo := todo.pop
        if seen.contains e then continue
        seen := seen.insert e
        if e.isAppOfArity ``ite 5 then out := (collectFVars {} (e.getArg! 1)).fvarIds ++ out
        todo := todo ++ match e with
          | .app .. => e.getAppArgs
          | .lam _ _ b _ | .mdata _ b | .proj _ _ b => #[b]
          | .letE _ _ v b _ => #[v, b]
          | _ => #[]
      return out
    for (before, c, sides) in paths.conditions do
      if before.isEmpty then continue
      for side in [true, false] do
        let there := (sides.filter (·.2.1 == side)).map (·.1)
        let path := before.push (c, side, sides)
        let premises := path.map fun (c, side, _) => if side then c else mkNot c
        for (p, _, n) in known[there[0]!]! do
          if n == valueName || n == impliedName || premises.contains p || p.hasExprMVar then continue
          if mentions (!common ·) p || assumed.any (·.1 == p) then continue
          let about := (collectFVars {} p).fvarIds
          if about.isEmpty || !about.all testedInSource.contains then continue
          let statement ← premises.foldrM (init := p) fun a b => mkArrow a b
          if assumed.any (·.1 == statement) then continue
          let proofs ← goals.mapIdxM fun i g => g.withContext do
            let rec under (k : Nat) (hs : Array Expr) : MetaM (Option Expr) := do
              if h : k < path.size then
                let (_, side, sides) := path[k]
                withLocalDeclD `h premises[k]! fun h => do
                  match sides.find? (·.1 == i) with
                  | some (_, here, h') =>
                    if here == side then return ← (← under (k + 1) (hs.push h)).mapM (mkLambdaFVars #[h] ·)
                    let rest ← (premises.extract (k + 1)).foldrM (init := p) fun a b => mkArrow a b
                    return some (← mkLambdaFVars #[h] (← mkFalseElim rest (if side then mkApp h' h else mkApp h h')))
                  | none => return none
              else return (known[i]!.find? (·.1 == p)).map (·.2.1)
            under 0 #[]
          if proofs.all (·.isSome) then assumed := assumed.push (statement, proofs.filterMap id, impliedName)
    -- A condition that every jump decides can stand under another one in the paths, by the order of the facts.
    let decided := Id.run do
      let mut found : Array (Expr × Array (Nat × Bool × Expr)) := #[]
      for (_, c, sides) in paths.conditions do
        match found.findIdx? (·.1 == c) with
        | some k => found := found.modify k fun (c, own) => (c, own ++ sides)
        | none => found := found.push (c, sides)
      return found.filter (·.2.size == goals.size)
    for (c, sides) in decided do
      let inSource := (body.find? fun e => e.isAppOfArity ``ite 5 && e.getArg! 1 == c).isSome
      -- Or the condition chose a value that the statement names. The walk can split on it there, and needs on each side
      -- what only that side knows of a checked addition: the code has made it, the source asks it later.
      let choseValue := linked.any fun (_, e, _) => (e.find? fun e => e.isAppOfArity ``ite 5 && e.getArg! 1 == c).isSome
      for side in [true, false] do
        let there := (sides.filter (·.2.1 == side)).map (·.1)
        let a := if side then c else mkNot c
        for (t, _, n) in known[there[0]!]! do
          if n == impliedName || t.hasExprMVar then continue
          -- Of the values, one that the jump computes and then passes: the block can compute it again, so the statement
          -- says that its variable there is that.
          let value := n == valueName
          if value && !t.eq?.any (fun (_, v, x) => v.isApp && mentions (!common ·) x) then continue
          -- A word that the jump passes is the statement's variable there.
          let p := t.replace fun e => if !mentions (!common ·) e then none else
            (vars.find? (·.1[there[0]!]! == e)).map (·.2)
          if p == a then continue
          if value && !p.eq?.any (fun (_, v, x) => !v.isMVar && x.isMVar && needed v) then continue
          -- A variable that all of the jumps say something of has its premise already.
          if value && p.eq?.any (fun (_, _, x) => linked.any (·.1 == x)) then continue
          if mentions (!common ·) p then
            if value then continue
            if ← lost there[0]! t then return none
            continue
          if assumed.any (·.1 == p) then continue
          -- Or the source asks `p` itself: where it asks the condition of the path in another form, it needs `p` there.
          let sourceAsks := (body.find? fun e => e.isAppOfArity ``ite 5 && e.getArg! 1 == p.not?.getD p).isSome
          unless inSource || sourceAsks || (choseValue && addChecked p) ||
              (testedWords.any fun x => (p.find? (· == x)).isSome) do
            continue
          -- `p` about what the jump `i` passes.
          let at' (i : Nat) := p.replace fun e =>
            if e.isMVar then (vars.find? (·.2 == e)).map (·.1[i]!) else none
          let proofs ← sides.mapM fun (i, here, h) => goals[i]!.withContext do
            if here == side then
              let some (_, h, _) := known[i]!.find? (·.1 == at' i) | return none
              return some (i, .lam `h a h .default)
            withLocalDeclD `h a fun h' => do
              let wrong := if side then mkApp h h' else mkApp h' h
              return some (i, ← mkLambdaFVars #[h'] (← mkFalseElim (at' i) wrong))
          unless proofs.all (·.isSome) do
            if !value && (← lost there[0]! t) then return none
            continue
          let proofs := proofs.filterMap id
          let ordered := (List.range goals.size).toArray.filterMap fun i => (proofs.find? (·.1 == i)).map (·.2)
          assumed := assumed.push (← mkArrow a p, ordered, impliedName)
        -- A word that is the same constant in all of them, where the others pass something else. A jump passes the
        -- constant as written, or a word that it knows to be the constant.
        for (es, x) in vars do
          unless inSource do continue
          let literal (i : Nat) : MetaM (Option (Expr × Expr)) := goals[i]!.withContext do
            let v := es[i]!
            if v.isAppOf ``OfNat.ofNat then return some (v, ← mkEqRefl v)
            for d in ← getLCtx do
              let some (_, l, r) := d.type.eq? | continue
              if r == v && l.isAppOf ``OfNat.ofNat then return some (l, ← mkEqSymm d.toExpr)
              if l == v && r.isAppOf ``OfNat.ofNat then return some (r, d.toExpr)
            return none
          let some (e, _) ← literal there[0]! | continue
          unless (← isWord x) && (← there.allM fun i => return (← literal i).any (·.1 == e)) do continue
          let proofs ← sides.mapM fun (i, here, h) => goals[i]!.withContext do
            if here == side then
              let some (_, eq) ← literal i | throwError "svm_same: {e}"
              return (i, .lam `h a eq .default)
            withLocalDeclD `h a fun h' => do
              let wrong := if side then mkApp h h' else mkApp h' h
              return (i, ← mkLambdaFVars #[h'] (← mkFalseElim (← mkEq es[i]! e) wrong))
          let ordered := (List.range goals.size).toArray.filterMap fun i => (proofs.find? (·.1 == i)).map (·.2)
          assumed := assumed.push (← mkArrow a (← mkEq x e), ordered, impliedName)
    -- An implication that one jump has is one that the statement can keep where every jump answers to it: a jump can
    -- know what follows without the premise, or know that a premise does not hold.
    let mut asked : Std.HashSet Expr := {}
    for facts in known, i in [0:known.size] do
      for (t, _, n) in facts do
        unless n == impliedName && !t.hasExprMVar do continue
        let p := t.replace fun e => if !mentions (!common ·) e then none else (vars.find? (·.1[i]! == e)).map (·.2)
        if mentions (!common ·) p || asked.contains p then continue
        asked := asked.insert p
        if assumed.any fun (q, _, _) => q == p || q == (premisesOf p).2 then continue
        let mut proofs := #[]
        for g in goals, facts in known, j in [0:goals.size] do
          let there := p.replace fun e => if e.isMVar then (vars.find? (·.2 == e)).map (·.1[j]!) else none
          let some proof ← g.withContext (answers? facts there) | break
          proofs := proofs.push proof
        if proofs.size == goals.size then assumed := assumed.push (p, proofs, impliedName)
    -- The block can store a word that the jumps pass as different constants, where the source stores a word of its own
    -- without naming it: without a premise about the variable the statement is false. It is a word of the source then.
    if let some (_, l, r) := body.eq? then
      let jump := (bindParts? l).elim l (·.1)
      let args := jump.getAppArgs
      let mut words? : Option (Array Expr) := none
      for (es, x) in vars do
        unless (r.find? (· == x)).isNone && !assumed.any (fun (p, _, _) => (p.find? (· == x)).isSome) do continue
        unless es.all (·.isAppOf ``OfNat.ofNat) && es.any (· != es[0]!) do continue
        let some k := args.idxOf? x | continue
        let some n := jump.getAppFn.constName? | continue
        if let some value := ((← getEnv).find? n).bind (·.value?) then
          unless ← lambdaTelescope value fun ps b => return (ps[k]?.map fun p => b.containsFVar p.fvarId!).getD true do
            continue
        let words ← match words? with
          | some words => pure words
          | none => wordsOfJumps goals common sources env.stood
        words? := some words
        let mut found := false
        for w in words do
          let mut proofs := #[]
          for g in goals, e in es, facts in known do
            let some h ← g.withContext do
              let extra ← facts.filterMapM fun (t, h, n) => do
                if n == impliedName || n == valueName then return none
                return some (← factBy t h)
              wordIs? env w e (extra := extra)
              | break
            proofs := proofs.push h
          if proofs.size == goals.size then
            assumed := assumed.push (← mkEq w x, proofs, valueName)
            found := true
            break
        unless found do
          if let some untied := untied then untied.set (some es)
          return none
    let whole := assumed.foldr (fun (p, _, n) b => .forallE n p b .default) body
    let statement ← instantiateMVars (← mkForallFVars xs whole)
    -- A condition can stand beside the instance of another one. The kernel would refuse that only at the end.
    if ← xs.anyM fun x => return (← inferType x).isProp then
      try check statement catch e =>
        throwError "the common statement of the jumps is not well typed:\n{e.toMessageData}"
    let mut lctx := ctxs[0]!
    for d in ctxs[0]! do
      unless common d.fvarId do lctx := lctx.erase d.fvarId
    let insts := (← getLocalInstances).filter fun i => common i.fvar.fvarId!
    let m ← mkFreshExprMVarAt lctx insts statement .syntheticOpaque
    for g in goals, i in [0:goals.size] do
      g.withContext do
        let mut proof := mkAppN m (vars.map (·.1[i]!) ++ assumed.map (·.2.1[i]!))
        -- The statement has an `if` where this jump has one of its sides.
        -- What it is written with can be a value that was chosen itself.
        let mut now := chosen.map fun (_, _, e, _) => e.replace fun t =>
          if !t.isMVar then none else match vars.find? (·.2 == t) with
            | some (es, _) => some es[i]!
            | none => (chosen.find? (·.2.1 == t)).map (·.1[i]!)
        for (es, _, _, proofs) in chosen, k in [0:chosen.size] do
          let f ← withLocalDeclD `y (← inferType es[i]!) fun y => do
            let values := now.set! k y
            mkLambdaFVars #[y] <| written.replace fun t =>
              if !t.isMVar then none
              else if let some k := chosen.findIdx? (·.2.1 == t) then values[k]?
              else (vars.find? (·.2 == t)).map (·.1[i]!)
          proof ← mkEqMP (← mkCongrArg f proofs[i]!) proof
          now := now.set! k es[i]!
        g.assign (← mkExpectedTypeHint proof (← g.getType))
    return some m.mvarId!

/-- Whether a condition among the arguments `as` is another one among `as'`. Where it is put in, its instance may stay
behind. -/
def changesCondition (as as' : Array Expr) : MetaM Bool :=
  (as.zip as').anyM fun (a, a') => do return a != a' && (← inferType a).isProp

/-- Whether the source of the jump `j` can be written for the jump `j'` by its arguments: no variable that both know is
passed as another value. The source can have that one for its own sake. -/
def passesOwn (j j' : Jump) (as as' : Array Expr) : MetaM Bool := do
  let both := (← j'.goal.getDecl).lctx
  let own := (← j.goal.getDecl).lctx
  return (as.zip as').all fun (a, a') => a == a' || !(a.isFVar && own.contains a.fvarId! && both.contains a.fvarId!)

/-- `x` with a budget of its own. If that is not enough, or `x` fails, it has not worked, and nothing of it is left but
the reason. -/
def attempt? {α : Type} (x : SameM (Option α)) : SameM (Option α) := do
  let saved ← show TacticM _ from saveState
  tryCatchRuntimeEx (withRoom x) fun e => do
    show TacticM _ from saved.restore
    if e.isRuntime then noteStop (← read).stopped
    else modify fun s => { s with failed := s.failed.push e.toMessageData }
    return none

/-- `e` with `a'` for `a` in the pairs `differ`, read side by side with `f`: where `f` has the same term it stays, also
if it is one of the `a`. A jump can pass a term that its source has for another reason, too. -/
partial def writtenBeside (differ : Array (Expr × Expr)) (e f : Expr) : StateM (Std.HashMap (Expr × Expr) Expr) Expr := do
  if e == f then return e
  if differ.any fun (a, a') => a == e && a' == f then return f
  if let some out := (← get)[(e, f)]? then return out
  let plain := e.replace fun t => (differ.find? (·.1 == t)).map (·.2)
  let out ← match e, f with
    | .app .., .app .. =>
      if e.getAppFn == f.getAppFn && e.getAppNumArgs == f.getAppNumArgs then
        let args ← (e.getAppArgs.zip f.getAppArgs).mapM fun (a, b) => writtenBeside differ a b
        pure (mkAppN e.getAppFn args)
      else pure plain
    | .lam n t b i, .lam _ u c _ => pure (.lam n (← writtenBeside differ t u) (← writtenBeside differ b c) i)
    | .letE n t v b d, .letE _ u w c _ =>
      pure (.letE n (← writtenBeside differ t u) (← writtenBeside differ v w) (← writtenBeside differ b c) d)
    | .mdata d b, .mdata _ c => pure (.mdata d (← writtenBeside differ b c))
    | _, _ => pure plain
  modify (·.insert (e, f) out)
  return out

/-- The source of the jump `j` as that of `general` with the arguments of `j`. The jump `j` can know more about them,
such as a constant, and then its own source has lost what is decided by it. Also whether it is the source of `general`
itself, where nothing is to be compared. -/
def writtenAsInstance? (general j : Jump) : SameM (Option (Expr × Bool)) := do
  let (l₀, r₀) ← sides general.goal
  let (l, r) ← sides j.goal
  let args (l : Expr) : Array Expr := ((bindParts? l).elim l (·.1)).getAppArgs
  let (as₀, as) := (args l₀, args l)
  unless as₀.size == as.size && (← passesOwn general j as₀ as) do return none
  let differ := (as₀.zip as).filter fun (a₀, a) => a₀ != a && a₀.hasFVar && !a₀.isAppOf ``Decidable
  let r' := r₀.replace fun e => (differ.find? (·.1 == e)).map (·.2)
  let changes ← general.goal.withContext <| changesCondition as₀ as
  j.goal.withContext do
    let ctx ← getLCtx
    if mentions (!ctx.contains ·) r' then return none
    if r' == r then return some (r', true)
    if changes then unless ← isTypeCorrect r' do return none
    return some (r', false)

def Jump.key (j : Jump) : MetaM JumpKey := j.goal.withContext do
  let (l, r) ← sides j.goal
  return (#[l, r] ++ j.known.map (·.cond), j.known.map (·.holds))

/-- The source of `j` where all that it knows holds. None if that is more than twice as long as it is written, and
long: settling that makes a source longer multiplies its cases, and what comes out is too much to compare. -/
def settledSource (j : Jump) : SameM (Option Simp.Result) := do
  let key ← j.key
  if let some found := (← get).settled[key]? then return found
  -- In an attempt of its own, so that nothing of it is taken back if the comparison fails.
  let found ← attempt? <| j.goal.withContext do
    let mine ← j.source.mkEqTrans (← settleAll j.known j.source.expr)
    let size ← mine.expr.numObjs
    if size > grownFrom then
      if size > 2 * (← (← sides j.goal).2.numObjs) then return none
    return some mine
  modify fun s => { s with settled := s.settled.insert key found }
  return found

/-- Whether `x` has a constant where `y` has another one, such as `pure ()` against an `if`. With `known?`, an `if`
that it decides, or on `0 ≤ x`, counts as its branch. Equal parts are passed over, and each pair of parts is looked at
once. -/
partial def otherShape (known? : Option (Array Fact)) (x y : Expr) : StateM (Std.HashSet (Expr × Expr)) Bool := do
  let rec branch (known : Array Fact) (e : Expr) : Expr := Id.run do
    unless e.isAppOfArity ``ite 5 do return e
    let c := e.getArg! 1
    if c.isAppOfArity ``LE.le 4 && c.getArg! 2 == toExpr (0 : UInt64) then return branch known (e.getArg! 3)
    let some f := known.find? (·.cond == c) | return e
    return branch known (e.getArg! (if f.holds then 3 else 4))
  let (x, y) := (known?.elim x (branch · x), known?.elim y (branch · y))
  if x == y || (← get).contains (x, y) then return false
  modify (·.insert (x, y))
  if let (.const n _, .const m _) := (x.getAppFn, y.getAppFn) then
    if n != m || x.getAppNumArgs != y.getAppNumArgs then return true
    for a in x.getAppArgs, b in y.getAppArgs do
      if ← otherShape known? a b then return true
    return false
  match x, y with
  | .lam _ t b _, .lam _ u c _ => return (← otherShape known? t u) || (← otherShape known? b c)
  | _, _ => return false

/-- Whether the jump `a` knows the opposite of what `b` knows: they are in different cases. -/
def opposed (a b : Jump) : Bool :=
  a.known.any fun f => b.known.any fun g => f.cond == g.cond && f.holds != g.holds

/-- The source of `j` as that of `general`, if it can be written so. Where the two are in different cases and their
sources have another shape, it is not tried: settling both is most of the time of a join in a long function.
That is a guess, and it can be wrong where settling would have made them equal. Then the two only stay separate
statements: nothing false can come from not joining. -/
def asInstance? (general j : Jump) : SameM (Option Simp.Result) := do
  let pair := (← general.key, ← j.key)
  if (← get).apart.contains pair then return none
  let found : Option Simp.Result ← do
    let some (r', same) ← attempt? (writtenAsInstance? general j) | pure none
    if same then pure (some { expr := r' }) else
      let known? := if (← read).allJoins then some j.known else none
      if opposed general j && (otherShape known? (← sides j.goal).2 r').run' {} then pure none else
      let some mine ← settledSource j | pure none
      attempt? <| j.goal.withContext do
        let other ← settleAll j.known r'
        unless mine.expr == other.expr do return none
        return some { expr := r', proof? := ← mkEqTrans (← mine.getProof) (← mkEqSymm (← other.getProof)) }
  if found.isNone then modify fun s => { s with apart := s.apart.insert pair }
  return found

/-- For each jump its source as that of `general`, if all can be written so. It ends at the first that cannot. -/
def asInstances? (general : Jump) (jumps : Array Jump) : SameM (Option (Array Simp.Result)) := do
  let mut all := #[]
  for j in jumps do
    let some r ← asInstance? general j | return none
    all := all.push r
  return some all

/-- The arguments of the block that a jump goes to. -/
def Jump.args (j : Jump) : MetaM (Array Expr) := do
  let l := (← sides j.goal).1
  return ((bindParts? l).elim l (·.1)).getAppArgs

/-- `e`, written with the arguments `as` of a jump, with the arguments `as'` of another. -/
def withArgs (as as' : Array Expr) (e : Expr) : Expr :=
  let differ := (as.zip as').filter fun (a, a') => a != a' && a.hasFVar && !a.isAppOf ``Decidable
  e.replace fun t => (differ.find? (·.1 == t)).map (·.2)

/-- The conditions of the `if`s in `e`, the short ones first, as a long one can have a short one in it. -/
def openConditions (e : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut todo := #[e]
  while true do
    let some e := todo.back? | break
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    if e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars && !out.contains (e.getArg! 1) then
      out := out.push (e.getArg! 1)
    todo := todo ++ match e with
      | .app .. => e.getAppArgs
      | .lam _ _ b _ | .mdata _ b | .proj _ _ b => #[b]
      | .letE _ _ v b _ => #[v, b]
      | _ => #[]
  let sized ← out.mapM fun c => return (c, ← c.numObjs)
  return (sized.qsort (·.2 < ·.2)).map (·.1)

/-- The facts about a variable of `es`, and about a variable of such a fact: two steps, which is less than all that
are connected, and arithmetic over more facts costs far more. -/
def factsAbout (facts : Array Fact) (es : Array Expr) : Array Fact := Id.run do
  let variables (e : Expr) : Array FVarId := (collectFVars {} e).fvarIds
  let about := facts.map fun f => variables f.cond
  let mut reached : Std.HashSet FVarId := .ofArray (es.flatMap variables)
  let mut taken := Array.replicate facts.size false
  for _ in [0:2] do
    let before := reached
    for k in [0:facts.size] do
      if about[k]!.any before.contains then
        taken := taken.set! k true
        reached := reached.insertMany about[k]!
  return (Array.range facts.size).filterMap fun k => if taken[k]! then facts[k]? else none

/-- Whether a variable stands in only one of `a` and `b` and in none of the facts: then nothing says that they are the
same number. -/
def loneVariable (facts : Array Fact) (a b : Expr) : Bool :=
  let variables (e : Expr) : Std.HashSet FVarId := .ofArray (collectFVars {} e).fvarIds
  let (x, y) := (variables a, variables b)
  let said : Std.HashSet FVarId := facts.foldl (init := {}) fun s f => s.insertMany (collectFVars {} f.cond).fvarIds
  x.toList.any (fun v => !y.contains v && !said.contains v) ||
    y.toList.any (fun v => !x.contains v && !said.contains v)

/-- Whether it is worth asking if `a` and `b` are the same number: they share a variable, or one of them has none, or
equations among the facts lead from a variable of one to a variable of the other. `x ≤ y` counts as an equation where
`y ≤ x` is a fact too. Else the facts put nothing between the two sides that would make them equal. This misses words
that inequalities alone force to the same constant (`x < 1` and `y < 1`), or make equal by a longer way round
(`x ≤ z`, `z ≤ y`, `y ≤ x`). A skipped question is answered "not decided": that can cost a proof, never make one. -/
def mayBeSame (facts : Array Fact) (a b : Expr) : Bool := Id.run do
  let variables (e : Expr) : Std.HashSet FVarId := .ofArray (collectFVars {} e).fvarIds
  let (x, y) := (variables a, variables b)
  if x.isEmpty || y.isEmpty || x.toList.any y.contains then return true
  let atMost : Std.HashSet (Expr × Expr) := facts.foldl (init := {}) fun s f =>
    if f.holds && f.cond.isAppOfArity ``LE.le 4 then s.insert (f.cond.appFn!.appArg!, f.cond.appArg!)
    else if !f.holds && f.cond.isAppOfArity ``LT.lt 4 then s.insert (f.cond.appArg!, f.cond.appFn!.appArg!)
    else s
  let equations := atMost.toList.filterMap (fun (l, r) => if atMost.contains (r, l) then some #[l, r] else none) ++
    facts.toList.filterMap fun f =>
      if f.holds && f.cond.isAppOfArity ``Eq 3 then some #[f.cond.appFn!.appArg!, f.cond.appArg!] else none
  let linked := equations.map fun sides => sides.foldl (fun s e => s.insertMany (collectFVars {} e).fvarIds)
    ({} : Std.HashSet FVarId)
  let mut reached := x
  for _ in [0:linked.length] do
    let before := reached.size
    for vs in linked do
      if vs.toList.any reached.contains then reached := reached.insertMany vs
    if reached.size == before then break
  return y.toList.any reached.contains

/-- The limit of one question of `byWords?`, as `withLimit` takes it. A "no" costs all there is, so this is small. A
wrong "no" only loses a shortcut. -/
def byWordsLimit : Nat := 20

/-- Whether `c` holds, if a known condition says the same of the same numbers: `a ≤ x` is known, and `a ≤ 18` is asked
where `x` is 18. Named values count by what they stand for. -/
def byWords? (known : Array Fact) (c : Expr) : SameM (Option Fact) := do
  let n := c.getAppNumArgs
  unless n ≥ 2 && (c.isAppOf ``LE.le || c.isAppOf ``LT.lt || c.isAppOf ``Eq) do return none
  let (f, x, y) := (c.appFn!.appFn!, c.appFn!.appArg!, c.appArg!)
  unless ← isWord x do return none
  let stood := (← read).stood
  let plain (e : Expr) : MetaM Simp.Result := do
    let r ← byCommon (fun _ => false) e stood
    r.mkEqTrans (← takeBranches known r.expr)
  let same? (a b : Expr) : SameM (Option Expr) := attempt? do
    -- A "no" under less than the whole limit can come from what was done before, and is not kept.
    let short := (← heartbeatsLeft).any (· < byWordsLimit * 1000 * 1000)
    let begun ← IO.getNumHeartbeats
    withLimit byWordsLimit do
    let (ra, rb) := (← plain a, ← plain b)
    if loneVariable known ra.expr rb.expr || !mayBeSame known ra.expr rb.expr then return none
    let about := factsAbout known #[ra.expr, rb.expr]
    let key := (ra.expr, rb.expr, about.map (·.proof))
    let p? ← match (← get).equalWords[key]? with
      | some found => pure found
      | none =>
        -- Running out of the limit is a "no" too, and is kept like one: else each later question pays it again.
        let stopped := (← read).stopped
        let found ← tryCatchRuntimeEx (sameNumber? about ra.expr rb.expr) fun e => do
          unless e.isRuntime do throw e
          noteStop stopped
          return none
        -- A "yes" near the limit is said: the next one of its kind may be a "no".
        let used := ((← IO.getNumHeartbeats) - begun) / (1000 * 1000)
        if found.isSome && used ≥ byWordsLimit / 2 then
          IO.eprintln s!"svm_same: byWords? said yes after {used}M heartbeats, of {byWordsLimit}M"
        unless short && found.isNone do
          modify fun s => { s with equalWords := s.equalWords.insert key found }
        pure found
    let some p := p? | return none
    return some (← mkEqTrans (← ra.getProof) (← mkEqTrans p (← mkEqSymm (← rb.getProof))))
  for k in known do
    unless k.cond.getAppNumArgs == n && k.cond.appFn!.appFn! == f do continue
    let (x', y') := (k.cond.appFn!.appArg!, k.cond.appArg!)
    let h? ← if x == x' then (← same? y y').mapM fun h => mkCongrArg c.appFn! h
      else if y == y' then (← same? x x').mapM fun h => do mkCongrFun (← mkCongrArg f h) y
      else pure none
    if let some h := h? then return some { cond := c, holds := k.holds, proof := ← mkEqTrans h k.proof }
  return none

/-- The jump `g` with all that is known there. -/
def jumpOf (g : MVarId) : SameM Jump := g.withContext do
  let known ← conditions
  return ⟨g, known, ← settle known (← sides g).2, 0⟩

/-- The named values that are computed with an `if`, by all that is known: what each one is, and its name, with the
proof that both are the same. Before that, what to put for a name when no `if` is left in its value, or for a variable
that has a second name. `shared` are the names that the other jumps have too. -/
def namedValues (shared : FVarId → Bool) (known : Array Fact) :
    SameM (Array (Expr × Expr × Expr) × Array (Expr × Expr × Expr)) := do
  let hasIf (e : Expr) : Bool := (e.find? (·.isAppOf ``ite)).isSome
  let mut plain := #[]
  let mut values := #[]
  for d in ← getLCtx do
    unless d.userName.eraseMacroScopes == valueName do continue
    let some (_, v, x) := (← instantiateMVars d.type).eq? | continue
    unless x.isFVar && (v.isFVar || hasIf v) do continue
    let r ← replaceBy plain v
    let r ← r.mkEqTrans (← takeBranches known r.expr)
    let r ← r.mkEqTrans (← normal r.expr)
    let h ← mkEqTrans (← mkEqSymm (← r.getProof)) d.toExpr
    if r.expr.isFVar then plain := plain.push (r.expr, x, h)
      else if hasIf r.expr then values := values.push (r.expr, x, h)
      -- A name that all of the jumps have is what their sources share, whatever each of them knows it to be.
      else if shared x.fvarId! && r.expr.hasFVar then values := values.push (r.expr, x, h)
      else plain := plain.push (x, r.expr, ← mkEqSymm h)
  return (plain, values)

/-- Whether `c` holds, if a fact about named values would be wrong otherwise: `x ≤ y` is known not to hold, and both are
`0` where `c` holds. -/
def byValues? (known : Array Fact) (c : Expr) : SameM (Option Fact) := do
  let asks (e : Expr) : Bool := (e.find? fun e => e.isAppOfArity ``ite 5 && e.getArg! 1 == c).isSome
  -- The names whose value has an `if` on `c`. Only what is about one of them is written out.
  let named ← (← getLCtx).foldlM (init := ({} : FVarIdSet)) fun out d => do
    unless d.userName.eraseMacroScopes == valueName do return out
    let some (_, v, .fvar x) := (← instantiateMVars d.type).eq? | return out
    return if asks v || mentions out.contains v then out.insert x else out
  let about ← known.filterMapM fun f => do
    unless asks f.cond || mentions named.contains f.cond do return none
    let r ← byCommon (fun x => mentions (· == x) c) f.cond (← read).stood
    unless asks r.expr do return none
    return some { f with cond := r.expr, proof := ← mkEqTrans (← mkEqSymm (← r.getProof)) f.proof }
  for f in about do
    for holds in [true, false] do
      let h? ← attempt? <| withLimit 200 <| withLocalDeclD `hc (if holds then c else mkNot c) fun h => do
        let own ← factOf c h holds
        let r ← takeBranches #[own] f.cond
        let f := { f with cond := r.expr, proof := ← mkEqTrans (← mkEqSymm (← r.getProof)) f.proof }
        let some wrong ← wrongNumbers? #[own, f] (stopped := (← read).stopped) | return none
        return some (← mkLambdaFVars #[h] wrong)
      let some h := h? | continue
      if holds then return some (← factOf c h false)
      return some (← factOf c (← mkAppOptM ``Classical.byContradiction #[c, h]) true)
  return none

/-- `settle` for a word, once for the same facts. -/
def settledWord (known : Array Fact) (w : Expr) : SameM Simp.Result := do
  let key := (w, known.map (·.proof))
  if let some r := (← get).words[key]? then return r
  let r ← settle known w
  modify fun s => { s with words := s.words.insert key r }
  return r

/-- `byValues?`, once for the same facts. -/
def decidedByValues? (known : Array Fact) (c : Expr) : SameM (Option Fact) := do
  let key := (c, known.map (·.proof))
  if let some f := (← get).decided[key]? then return f
  let f ← byValues? known c
  modify fun s => { s with decided := s.decided.insert key f }
  return f

/-- Whether `e` compares `true` with `false`. -/
def comparesConstants (e : Expr) : Bool :=
  e.isAppOfArity ``Eq 3 &&
    (e.appFn!.appArg!.isConstOf ``true && e.appArg!.isConstOf ``false ||
      e.appFn!.appArg!.isConstOf ``false && e.appArg!.isConstOf ``true)

/-- `e` with `false` for a `!=` of two words that are both `0 + 0` or the like, and with the branch taken of an `if`
on `true = false`. Once numbers and constants stand in place of words no fact mentions such a test any more, and a
condition around it is not found among the facts.

Without the congruence theorems: with those of `ite` each branch is visited under a new hypothesis, where nothing is
kept of what was visited before, and `e` is a whole source. The congruence by arguments reaches the condition of an
`ite` too. -/
def computedTests (e : Expr) : MetaM Simp.Result := do
  unless (e.find? fun t => t.isAppOfArity ``bne 4 || comparesConstants t).isSome do return { expr := e }
  let rules ← [``UInt64.add_zero, ``UInt64.zero_add, ``bne_self_eq_false, ``Bool.true_eq_false,
    ``Bool.false_eq_true, ``ite_true, ``ite_false].foldlM (·.addConst ·) ({} : SimpTheorems)
  let ctx ← Simp.mkContext {} (simpTheorems := #[rules])
  return (← simp e ctx).1

/-- `e`, a source of `j`, with every word that is computed with an `if` as what it is by all that is known, a named
value by its name. What `e` does stays as it is written: a test on what is known can come again where the next jumps
know another answer. With `onlyNames` a word that has no name stays too. -/
def withWords (common : FVarId → Bool) (j : Jump) (e : Expr) (onlyNames := false) : SameM Simp.Result := do
  let l := (← sides j.goal).1
  let known := j.known
  -- One jump alone shares nothing: there a name counts if the jump passes it.
  let shared (x : FVarId) : Bool := common x && (!onlyNames || (l.find? (· == .fvar x)).isSome)
  let (plain, values) ← namedValues shared known
  -- The jump passes the number where it knows a word to be one.
  let numbers := (← constantWords) ++ known.filterMap fun f => do
    let (_, x, v) ← f.cond.eq?
    guard (f.holds && x.isFVar && v.isAppOf ``OfNat.ofNat && (l.find? (· == x)).isNone)
    return (x, v, mkApp2 (mkConst ``of_eq_true) f.cond f.proof)
  -- One that ends here without being passed is written by its definition, which the other jumps can share.
  let kept (x : FVarId) : Bool := common x || (l.find? (· == .fvar x)).isSome
  let defined ← (← getLCtx).foldlM (init := #[]) fun out d => do
    unless d.userName.eraseMacroScopes == valueName do return out
    return match (← instantiateMVars d.type).eq? with
      | some (_, _, .fvar x) => if kept x then out else out.push (Expr.fvar x)
      | _ => out
  let numbers := numbers.filter fun (x, _, _) => !defined.contains x
  let plain := plain ++ numbers
  -- A test on nothing but such words is decided: with the numbers in place no later join could still see it.
  let mut out ← takeBranches (known.filter fun f =>
    let about := (collectFVars {} f.cond).fvarIds
    !about.isEmpty && about.all fun x => numbers.any (·.1 == .fvar x)) e
  out ← out.mkEqTrans (← replaceBy plain out.expr)
  let words ← openWords out.expr
  let asked := (← words.mapM fun w => openConditions w).flatten.toList.eraseDups.toArray
  let more ← if !(← read).allJoins then pure #[] else asked.filterMapM fun c => do
    if known.any (·.cond == c) then return none else decidedByValues? known c
  let further ← if more.isEmpty then pure #[] else (·.2) <$> namedValues shared (known ++ more)
  for w in words do
    -- It can have been a part of one that is done.
    if (out.expr.find? (· == w)).isNone then continue
    let r ← settledWord known w
    let r ← r.mkEqTrans (← replaceBy plain r.expr)
    let r ← match values.find? (·.1 == r.expr) with
      | some (_, x, h) => r.mkEqTrans { expr := x, proof? := h }
      | none => do
        if more.isEmpty then pure r else
        -- What follows from the facts about other values is used only for a value that this jump alone has: the other
        -- jumps still have the test.
        let r' ← r.mkEqTrans (← settledWord (known ++ more) r.expr)
        match further.find? (·.1 == r'.expr) with
        | some (_, x, h) => r'.mkEqTrans { expr := x, proof? := h }
        | none => pure (if r'.expr.isFVar && !common r'.expr.fvarId! then r' else r)
    if onlyNames && !r.expr.isFVar then continue
    if r.expr != w then out ← out.mkEqTrans (← replaceBy #[(w, r.expr, ← r.getProof)] out.expr)
  out ← out.mkEqTrans (← byCommon kept out.expr (← read).stood)
  out.mkEqTrans (← computedTests out.expr)

/-- `e` with `x` for `x + 0` and for `x ||| 0`. -/
def withoutZeros (e : Expr) : MetaM Simp.Result := do
  let rules ← [``UInt64.add_zero, ``UInt64.zero_add, ``UInt64.or_zero, ``UInt64.zero_or].foldlM (·.addConst ·)
    ({} : SimpTheorems)
  let ctx ← Simp.mkContext {} (simpTheorems := #[rules]) (congrTheorems := ← getSimpCongrTheorems)
  return (← simp e ctx).1

/-- The terms `es` of the jumps, read side by side, with `x + 0` for `x` where another one has a sum of it: the `0` can
be what a jump passes where that other one passes a word. The same for `|||`. For each argument of the block, `passed`
has what the jumps pass. Each tuple of parts is looked at once: a source has the same rest in many places. -/
partial def withZeros (passed : Array (Array Expr)) (es : Array Expr) :
    StateM (Std.HashMap (Array Expr) (Array Expr)) (Array Expr) := do
  let some e := es[0]? | return es
  -- What the jumps pass as it stands is the statement's variable already.
  if es.all (· == e) || passed.contains es then return es
  if let some done := (← get)[es]? then return done
  let sum? (e : Expr) : Bool :=
    (e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HOr.hOr 6) && (e.getArg! 0).isConstOf ``UInt64
  let written ← do
    if let some s := (es.find? sum?).filter fun _ => es.any (!sum? ·) then
      -- The operand that the others have alone, and the place of the other one.
      for (here, other) in [(4, 5), (5, 4)] do
        let alone := es.map fun e => if sum? e then e.getArg! here else e
        unless alone.all (· == alone[0]!) || passed.contains alone do continue
        return ← withZeros passed <| es.map fun e => if sum? e then e else
          mkAppN s.getAppFn ((s.getAppArgs.set! here e).set! other (toExpr (0 : UInt64)))
      return es
    match e with
    | .app .. =>
      let n := e.getAppNumArgs
      unless es.all fun x => x.isApp && x.getAppFn == e.getAppFn && x.getAppNumArgs == n do return es
      let args ← (Array.range n).mapM fun k => withZeros passed (es.map (·.getAppArgs[k]!))
      pure (es.mapIdx fun i _ => mkAppN e.getAppFn (args.map (·[i]!)))
    | .lam n a _ b =>
      unless es.all (·.isLambda) do return es
      let bodies ← withZeros passed (es.map (·.bindingBody!))
      pure ((es.zip bodies).map fun (e, body) => .lam n (if e.isLambda then e.bindingDomain! else a) body b)
    | _ => return es
  modify (·.insert es written)
  return written

/-- `known` with what it decides of the conditions that `e` asks in other words. -/
def knownFor (known : Array Fact) (e : Expr) : SameM (Array Fact) := do
  let mut out := known
  for c in ← openConditions e do
    if out.any (·.cond == c) then continue
    if let some f ← byWords? out c then out := out.push f
  return out

/-- The jump `j` with the conditions decided that its source still asks in other words than they are known. -/
def withDecided (j : Jump) : SameM Jump := j.goal.withContext do
  let key := ((← getLCtx).getFVarIds, j.source.expr, j.known.map (·.proof))
  let (known, settled) ← match (← get).jumpDecided[key]? with
    | some found => pure found
    | none =>
      let known ← knownFor j.known j.source.expr
      let settled ← if known.size == j.known.size then pure none else some <$> settle known j.source.expr
      -- Under less than the whole limit of `byWords?` a "no" is not to be kept. The room only gets smaller, so what is
      -- left now says it for all that was asked.
      unless (← heartbeatsLeft).any (· < byWordsLimit * 1000 * 1000) do
        modify fun s => { s with jumpDecided := s.jumpDecided.insert key (known, settled) }
      pure (known, settled)
  let some r := settled | return j
  return { j with known, source := ← j.source.mkEqTrans r }

/-- A condition on the arguments that is known at every jump, and is true at some and false at others. For each jump
the condition with its arguments, and what is known about it. -/
def tellsApart? (jumps : Array Jump) : SameM (Option (Array Fact)) := do
  let args ← jumps.mapM fun j => j.goal.withContext j.args
  for base in jumps, as in args do
    for fact in base.known do
      unless as.any fun a => a.hasFVar && (fact.cond.find? (· == a)).isSome do continue
      let facts ← (jumps.zip args).mapM fun (j, as') => j.goal.withContext do
        let c := withArgs as as' fact.cond
        let ctx ← getLCtx
        if mentions (!ctx.contains ·) c then return none
        if let some f := j.known.find? (·.cond == c) then return some f
        unless ← isTypeCorrect c do return none
        let r ← normal c
        if r.expr.isTrue then return some ⟨c, true, ← r.getProof⟩
        if r.expr.isFalse then return some ⟨c, false, ← r.getProof⟩
        return none
      if facts.all (·.isSome) then
        let facts := facts.filterMap id
        if facts.any (·.holds) && facts.any (!·.holds) then return some facts
  return none

/-- The sources of two jumps, of which `yes` knows a condition and `no` the opposite, as one `if` on it. -/
def asBranches? (yes no : Jump) (c c' : Fact) (beside : Bool) : SameM (Option (Simp.Result × Simp.Result)) := do
  let as ← yes.goal.withContext yes.args
  let as' ← no.goal.withContext no.args
  unless (← passesOwn yes no as as') && (← passesOwn no yes as' as) do return none
  let (r, r') := (yes.source.expr, no.source.expr)
  let changes ← yes.goal.withContext <| changesCondition as as'
  let one (j : Jump) (f : Fact) (x y : Expr) : SameM (Option Simp.Result) := j.goal.withContext do
    let ctx ← getLCtx
    if mentions (!ctx.contains ·) x || mentions (!ctx.contains ·) y then return none
    if changes then unless (← isTypeCorrect x) && (← isTypeCorrect y) do return none
    let some inst ← synthInstance? (mkApp (mkConst ``Decidable) f.cond) | return none
    let α ← inferType x
    let rule := if f.holds then ``ite_known_true else ``ite_known_false
    let h ← app rule #[α, f.cond, inst, x, y, f.proof]
    return some (← j.source.mkEqTrans { expr := ← app ``ite #[α, f.cond, inst, x, y], proof? := ← mkEqSymm h })
  -- The side that a jump does not take is written with its arguments. Where its own source has the same term, that can
  -- stay: the side that it takes can have the term for another reason, too.
  let written (as as' : Array Expr) (e own : Expr) : Expr :=
    if beside then (writtenBeside ((as.zip as').filter fun (a, a') =>
      a != a' && a.hasFVar && !a.isAppOf ``Decidable) e own).run' {}
    else withArgs as as' e
  let some a ← one yes c r (written as' as r' r) | return none
  let some b ← one no c' (written as as' r r') r' | return none
  return some (a, b)

/-- The parts of `e` outside of binders that have an `if` on one of the conditions, the larger ones first. -/
partial def partsWith (conds : Array Expr) (e : Expr) : StateM (Std.HashSet Expr × Array Expr) Unit := do
  if (← get).1.contains e then return
  modify fun (seen, out) => (seen.insert e, out)
  let onCond (t : Expr) : Bool := t.isAppOfArity ``ite 5 && conds.contains (t.getArg! 1)
  if (e.find? onCond).isNone then return
  if e.isApp && !e.hasLooseBVars then modify fun (seen, out) => (seen, out.push e)
  match e with
  | .app .. => for a in e.getAppArgs do partsWith conds a
  | .lam _ _ b _ => partsWith conds b
  | .letE _ _ v b _ => do partsWith conds v; partsWith conds b
  | .mdata _ b | .proj _ _ b => partsWith conds b
  | _ => return

/-- The jumps have the same source, which still computes what they pass: `if c then a else b` where one passes `a` and
the other `b`. For each jump the source with the argument in place of that part. What the source does with it stays as
it is written, also where one of the arguments is a constant that would decide it. -/
def withPassed? (jumps : Array Jump) : SameM (Option (Array (MVarId × Simp.Result))) := do
  let sources ← jumps.mapM fun j => return (← sides j.goal).2
  let (some r, some first) := (sources[0]?, jumps[0]?) | return none
  unless jumps.size ≥ 2 && sources.all (· == r) do return none
  let conds := (jumps.flatMap (·.known)).filter fun f => jumps.any (·.known.any fun f' =>
    f'.cond == f.cond && f'.holds != f.holds)
  if conds.isEmpty then return none
  let parts := ((partsWith (conds.map (·.cond)) r).run ({}, #[])).2.2
  let args ← jumps.mapM fun j => j.args
  let n := (args[0]?.getD #[]).size
  let mut equations : Array (Array (Expr × Expr × Expr)) := jumps.map fun _ => #[]
  for k in [0:n] do
    let passed := args.map (·[k]?.getD r)
    if passed.all (· == passed[0]!) then continue
    let α ← first.goal.withContext <| inferType passed[0]!
    if α.isSort || α.isAppOf ``Decidable then continue
    for part in parts do
      unless (← first.goal.withContext <| inferType part) == α do continue
      let proofs ← (jumps.zip passed).foldlM (init := some #[]) fun out? (j, a) => do
        let some out := out? | return none
        j.goal.withContext do
          let v ← settle j.known part
          if v.expr != a then return none
          return some (out.push (part, a, ← v.getProof))
      if let some proofs := proofs then
        equations := (equations.zip proofs).map fun (all, e) => all.push e
        break
  if (equations[0]?.getD #[]).isEmpty then return none
  return some (← (jumps.zip equations).mapM fun (j, own) => j.goal.withContext do
    return (j.goal, ← replaceBy own r))

/-- A named value that is the same variable or number at every jump. The source has it already, and the jumps pass it
instead of the name: afterwards it may no longer be known. -/
def withPlainValues (jumps : Array Jump) : MetaM (Array Jump) := do
  let plain ← jumps.mapM fun j => j.goal.withContext do return (← valueEquations).filter (·.1.isFVar)
  let all := ((plain[0]?).getD #[]).filter fun (x, v, _) => plain.all (·.any fun (x', v', _) => x == x' && v == v')
  if all.isEmpty then return jumps
  (jumps.zip plain).mapM fun (j, own) => j.goal.withContext do
    let (l, r) ← sides j.goal
    let l' ← replaceBy (own.filter fun (x, _, _) => all.any (·.1 == x)) l
    return { j with goal := ← change j.goal l' { expr := r } }


/-- The truth values that `e` computes, such as the argument of a call that is `true` or `false` by an `if`,
`decide (a ≤ b)` or `a == b`. Not the ones that are part of another of these. -/
partial def truthsIn (e : Expr) : Array Expr :=
  let truth (e : Expr) : Bool := !e.hasLooseBVars && (e.isAppOfArity ``ite 5 && (e.getArg! 0).isConstOf ``Bool ||
    e.isAppOfArity ``Decidable.decide 2 || e.isAppOfArity ``BEq.beq 4 || e.isAppOfArity ``bne 4 ||
    e.isAppOfArity ``Bool.not 1 || e.isAppOfArity ``Bool.and 2 || e.isAppOfArity ``Bool.or 2)
  let rec go (e : Expr) : StateM (Std.HashSet Expr × Array Expr) Unit := do
    if (← get).1.contains e then return
    modify fun (seen, out) => (seen.insert e, out)
    if truth e then modify fun (seen, out) => (seen, out.push e) else
    match e with
    | .app f a => go f; go a
    | .lam _ t b _ => go t; go b
    | .letE _ _ v b _ => go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => return
  ((go e).run ({}, #[])).2.2

/-- The sources `rs` of the jumps with a truth value written as `true` or `false` where every one of them has it and
every jump decides it, from its own facts, as that same constant. A jump has the value with its own arguments where the
first one has its. None if there is no such value. The jumps pass the constant, and after a join nothing else says
why. -/
def withTruths? (jumps : Array Jump) (rs : Array Simp.Result) : SameM (Option (Array Simp.Result)) := do
  let some first := rs[0]? | return none
  let args ← jumps.mapM fun j => j.goal.withContext j.args
  let mut equations : Array (Array (Expr × Expr × Expr)) := jumps.map fun _ => #[]
  for b0 in truthsIn first.expr do
    let here? := (args.map fun own => withArgs (args[0]!) own b0)
    unless (rs.zip here?).all fun (r, b) => (r.expr.find? (· == b)).isSome do continue
    let mut here : Array (Expr × Expr × Expr) := #[]
    for j in jumps, b in here? do
      let some (c, h) ← j.goal.withContext do
          let decided (r : Simp.Result) : Bool := r.expr.isConstOf ``Bool.true || r.expr.isConstOf ``Bool.false
          let mut r ← settle j.known b
          unless decided r do r ← settle (← knownFor j.known b) b
          unless decided r do return none
          return some (r.expr, ← r.getProof)
        | break
      if here.any (·.2.1 != c) then break
      here := here.push (b, c, h)
    if here.size == jumps.size then
      equations := (equations.zip here).map fun (all, e) => all.push e
  if (equations[0]?.getD #[]).isEmpty then return none
  return some (← (jumps.zip (rs.zip equations)).mapM fun (j, r, own) => j.goal.withContext do
    r.mkEqTrans (← replaceBy own r.expr))

/-- `rs`, the sources of the jumps, with the word that all of them pass where the source has a name for it that only
what each of them knows makes the same: `x` for `y` where `(if a = 0 then x else if a ≤ b then z else x) = y` and no
jump takes the middle. The statement about all of them would not say that `y` is `x`. -/
def asPassed (jumps : Array Jump) (args : Array (Array Expr)) (rs : Array Simp.Result) :
    SameM (Array Simp.Result) := do
  let ctxs ← jumps.mapM fun j => return (← j.goal.getDecl).lctx
  let common (x : FVarId) : Bool := ctxs.all (·.contains x)
  let isPassed (x : Expr) : Bool := args.any (·.contains x)
  let words := (args[0]?.getD #[]).filter fun x => x.isFVar && common x.fvarId! && args.all (·.contains x)
  let named ← (jumps.zip rs).mapM fun (j, r) => j.goal.withContext do
    let hasName ← (← getLCtx).anyM fun d => do
      unless d.userName.eraseMacroScopes == valueName do return false
      let some (_, _, x) := (← instantiateMVars d.type).eq? | return false
      return x.isFVar && !isPassed x && mentions (· == x.fvarId!) r.expr
    unless hasName do return #[]
    let (plain, _) ← namedValues common j.known
    words.filterMapM fun x => do
      let y ← replaceBy plain x
      if y.expr == x || isPassed y.expr then return none
      return some (y.expr, x, ← mkEqSymm (← y.getProof))
  let agreed := (named[0]?.getD #[]).filter fun (y, x, _) => named.all (·.any fun (y', x', _) => y' == y && x' == x)
  (rs.zip (jumps.zip named)).mapM fun (r, j, own) => j.goal.withContext do
    r.mkEqTrans (← replaceBy (own.filter fun (y, x, _) => agreed.any fun (y', x', _) => y' == y && x' == x) r.expr)

/-- What the attempt with all joins may use for a whole function, in heartbeats, so that it is the same everywhere.
About three times the 582 million that Core's `askF` takes, the long function that needs all joins (lean-svm#173). -/
def firstBudget : Nat := 1750000000

/-- Whether the kernel has taken every theorem of this module that the proof of `g` uses. It checks them beside the
elaboration, and in place of one that it refuses it has an axiom. -/
def kernelAccepts (g : MVarId) : MetaM Bool := do
  let env ← getEnv
  -- This waits for the checks.
  let checked := env.toKernelEnv
  let mut todo := (← instantiateMVars (.mvar g)).getUsedConstants
  let mut seen : NameSet := {}
  repeat
    let some c := todo.back? | break
    todo := todo.pop
    if seen.contains c || (env.getModuleIdxFor? c).isSome then continue
    seen := seen.insert c
    match checked.find? c with
    | some (.thmInfo t) => todo := todo ++ t.value.getUsedConstants
    | some (.axiomInfo _) | none => return false
    | some _ => pure ()
  return true

/-- Ends the attempt with all joins when it has used up its budget. A long function can take hours with them and then
fail at its end. -/
def checkBudget : SameM Unit := do
  let env ← read
  if env.allJoins && env.deadline < (← IO.getNumHeartbeats) then
    throwError "svm_same: the attempt with all joins has used up its budget"

/-- `e` with the same constant for every variable. -/
def withoutVariables (e : Expr) : Expr :=
  e.replace fun t => if t.isFVar then some (mkConst ``Unit.unit) else none

/-- From this many jumps on, those at the same place in the source are joined first. A statement about them can lose
what only some of them know, so fewer are tried all together, which costs little. The largest join of the programs that
are proved has 20 jumps. Core's two longest functions have some of 27 to 36, where that attempt takes minutes and is
refused, and they came out as almost as many statements (lean-svm#173). -/
def manyJumps : Nat := 24

/-- The jumps in groups with the same `key`. -/
def groupedBy (key : Jump → SameM (Array Expr)) (jumps : Array Jump) : SameM (Array (Array Jump)) := do
  let mut groups : Array (Array Expr × Array Jump) := #[]
  for j in jumps do
    let k ← key j
    match groups.findIdx? (·.1 == k) with
    | some i => groups := groups.modify i fun (k, js) => (k, js.push j)
    | none => groups := groups.push (k, #[j])
  return groups.map (·.2)

/-- A proof of `False` from two of the facts that are opposite once every name of a name is taken for the word that it
names: `a + b ≤ c` and `¬a' + b ≤ c` where `a'` is a name for `a`. `a < b` counts as `¬b ≤ a`. One pass over the
equations and one over the facts: nothing is searched, and the proof is made only for the two. -/
def opposed? (facts : Array Fact) : MetaM (Option Expr) := do
  -- For a name of a name, the equation `word = name`.
  let mut names : Std.HashMap FVarId (Expr × Expr) := {}
  for d in ← getLCtx do
    unless d.userName.eraseMacroScopes == valueName do continue
    let some (_, v, x) := (← instantiateMVars d.type).eq? | continue
    if v.isFVar && x.isFVar && v != x && !names.contains x.fvarId! then names := names.insert x.fvarId! (v, d.toExpr)
  -- `a < b` as `b ≤ a` that does not hold.
  let asAtMost (f : Fact) : Option (Expr × Expr) := match f.cond.getAppFnArgs with
    | (``LT.lt, #[α, _, a, b]) => if α.isConstOf ``UInt64 then some (a, b) else none
    | _ => none
  -- The condition of `f` with the names taken for their words, whether it holds, and the names in the order in which
  -- they were taken. Each equation is used once, so a circle of names ends.
  let resolved (f : Fact) : MetaM (Expr × Bool × Array (Expr × Expr × Expr)) := do
    let (cond, holds) ← match asAtMost f with
      | some (a, b) => pure (← mkAppM ``LE.le #[b, a], !f.holds)
      | none => pure (f.cond, f.holds)
    let mut cond := cond
    let mut taken := #[]
    let mut left := names
    while true do
      let some x := cond.find? fun t => t.isFVar && left.contains t.fvarId! | break
      let some (v, is) := left[x.fvarId!]? | break
      left := left.erase x.fvarId!
      taken := taken.push (x, v, is)
      cond := cond.replaceFVar x v
    return (cond, holds, taken)
  -- The proof of what `resolved` says.
  let proved (f : Fact) : MetaM Expr := do
    let mut h ← if f.holds then mkOfEqTrue f.proof else mkOfEqFalse f.proof
    let mut cond := f.cond
    let mut holds := f.holds
    if let some (a, b) := asAtMost f then
      h ← if holds then mkAppM ``Iff.mpr #[← mkAppOptM ``UInt64.not_le #[some b, some a], h]
        else mkAppM ``Iff.mp #[← mkAppOptM ``UInt64.not_lt #[some a, some b], h]
      cond ← mkAppM ``LE.le #[b, a]
      holds := !holds
    for (x, v, is) in (← resolved f).2.2 do
      let motive ← withLocalDeclD `z (← inferType x) fun z => do
        let at' := cond.replaceFVar x z
        mkLambdaFVars #[z] (if holds then at' else mkNot at')
      h ← mkAppOptM ``Eq.subst #[none, some motive, some x, some v, some (← mkEqSymm is), some h]
      cond := cond.replaceFVar x v
    return h
  let mut seen : Std.HashMap Expr (Bool × Fact) := {}
  for f in facts do
    let (cond, holds, _) ← resolved f
    match seen[cond]? with
    | some (other, g) =>
      if other != holds then
        let h ← proved f
        let h' ← proved g
        return some (if holds then mkApp h' h else mkApp h h')
    | none => seen := seen.insert cond (holds, f)
  return none

/-- How many pieces of work start from the same state. One knows what was learned in the batches before. -/
def batchSize : Nat := 64

/-- What one piece of work has left. -/
structure Done (α : Type) where
  result : α
  state : State
  mctx : MetavarContext
  /-- The heartbeats that it used. -/
  used : Nat
  /-- The constants that the thread added to its environment. The others do not have them. -/
  added : List Name

private def localConstants (env : Environment) : Array Name := env.constants.map₂.foldl (fun a n _ => a.push n) #[]

/-- A worker of `onSpare`: it holds one of the free threads, and takes pieces until none is left. Where another
thread is free and pieces are left, it starts one more worker. -/
partial def spareWorker (spare : IO.Ref Int) (next : IO.Ref Nat) (tasks : IO.Ref (Array (Task Unit))) (pieces : Nat)
    (act : Nat → BaseIO Unit) : BaseIO Unit := do
  let i ← next.modifyGet fun i => (i, i + 1)
  if i < pieces then
    if i + 1 < pieces then
      if ← spare.modifyGet fun free => if 0 < free then (true, free - 1) else (false, free) then
        let task ← BaseIO.asTask (spareWorker spare next tasks pieces act) Task.Priority.dedicated
        tasks.modify (·.push task)
    act i
    spareWorker spare next tasks pieces act
  else
    spare.modify (· + 1)

/-- Runs `act` for each piece, on as many threads as are free at the time. The caller waits, so the first worker has
its thread. -/
def onSpare (spare : IO.Ref Int) (pieces : Nat) (act : Nat → BaseIO Unit) : BaseIO Unit := do
  let next ← IO.mkRef 0
  let tasks ← IO.mkRef (#[] : Array (Task Unit))
  let first ← BaseIO.asTask (spareWorker spare next tasks pieces act) Task.Priority.dedicated
  IO.wait first
  -- A worker starts another one before it ends, so all are in the list once those before them have ended.
  for k in [0:pieces] do
    let some task := (← tasks.get)[k]? | break
    IO.wait task
  spare.modify (· - 1)

/-- Runs each action of one batch, at most `threads` of them at a time, or with `Env.spare` as many as are free. With
each goes what it works on: the goals that it assigns. One that fails on a thread, or that adds a constant there, which
the others would not have, runs again on the main thread, where it has all that was learned before it: so an error is
the one that the actions give one after the other.

Lean counts heartbeats by the thread. Each action has `withRoom` of its own, which starts its count where it starts:
what its thread did before does not matter. So the limit on one action is the same as on one thread. What is left of
`Env.deadline`, which is for all of the function, is left to each action of the batch, and what they used is then
counted on the main thread, where `checkBudget` sees it. -/
def apart {α : Type} [Inhabited α] (threads : Nat) (work : Array (Array MVarId × SameM α)) : SameM (Array α) := do
  let before ← get
  let env ← read
  let tests ← env.tests.get
  let stood ← env.stood.mapM (·.get)
  let named ← env.named.mapM (·.get)
  let left := env.deadline - (← IO.getNumHeartbeats)
  -- The state that every statement starts from.
  let start : State :=
    { before with
      opened := #[], jumps := #[], lemmas := #[], failed := #[], gaveUp := 0, refused := {}, untested := {} }
  let tacticContext ← readThe Tactic.Context
  let tacticState ← getThe Tactic.State
  let termContext ← readThe Term.Context
  let termState ← getThe Term.State
  let metaContext ← readThe Meta.Context
  let metaState ← getThe Meta.State
  let main ← getMCtx
  let cancel := (← readThe Core.Context).cancelTk?
  -- The actions are made here, in order: each gets names of its own.
  let actions ← work.mapM fun (goals, piece) => do
    let decls := goals.foldl (init := ({} : PersistentHashMap MVarId MetavarDecl)) fun all g =>
      all.insert g (main.getDecl g)
    let own : MetavarContext := { mvarCounter := main.mvarCounter, decls }
    let act : Unit → CoreM (Done α) := fun _ => do
      let envBefore := localConstants (← getEnv)
      let started ← IO.getNumHeartbeats
      let own' : Env := { env with
        deadline := started + left
        tests := ← IO.mkRef tests
        stood := ← stood.mapM fun v => IO.mkRef v
        named := ← named.mapM fun v => IO.mkRef v
        stopped := some (← IO.mkRef 0) }
      let run : SameM (α × State × MetavarContext) := do
        let result ← piece
        return (result, ← get, ← getMCtx)
      let term : TermElabM (α × State × MetavarContext) :=
        (((run.run own').run' start).run tacticContext).run' tacticState
      let meta' : MetaM (α × State × MetavarContext) := term.run' termContext termState
      let (result, state, mctx) ← meta'.run' metaContext { metaState with mctx := own, cache := {} }
      let after := localConstants (← getEnv)
      let added := if after.size == envBefore.size then [] else
        let had : NameSet := envBefore.foldl NameSet.insert {}
        (after.filter fun n => !had.contains n).toList
      return { result, state, mctx, added, used := (← IO.getNumHeartbeats) - started }
    Core.wrapAsync act cancel
  let results ← IO.mkRef (Array.replicate work.size (none : Option (Except Unit (Done α))))
  let one (i : Nat) : BaseIO Unit := do
    let some act := actions[i]? | return
    let r ← (act ()).toBaseIO
    results.modify (·.set! i (some (r.mapError fun _ => ())))
  match env.spare with
  | some spare => onSpare spare work.size one
  | none =>
    let next ← IO.mkRef 0
    let worker : BaseIO Unit := do
      for _ in [0:work.size] do
        let i ← next.modifyGet fun i => (i, i + 1)
        if work.size ≤ i then break
        one i
    let tasks ← (Array.range (min threads work.size)).mapM fun _ => BaseIO.asTask worker Task.Priority.dedicated
    for task in tasks do
      IO.wait task
  let mut out := #[]
  for r in ← results.get, (goals, piece) in work do
    let done? := match r with
      | some (.ok done) => if done.added.isEmpty then some done else none
      | _ => none
    match done? with
    | none =>
      trace[svm.same] "a piece of work runs again on the main thread"
      out := out.push (← piece)
      checkBudget
    | some done =>
      out := out.push done.result
      IO.addHeartbeats done.used
      checkBudget
      -- What the piece of work made goes into the one metavariable context.
      modifyThe Meta.State fun s =>
        let m := s.mctx
        let base := done.mctx.decls.foldl (init := 0) fun k id d => if goals.contains id then k else max k (d.index + 1)
        let decls := done.mctx.decls.foldl (init := m.decls) fun all id d =>
          if goals.contains id then all else all.insert id { d with index := m.mvarCounter + d.index }
        { s with mctx := { m with
          mvarCounter := m.mvarCounter + base
          decls
          eAssignment := done.mctx.eAssignment.foldl (init := m.eAssignment) fun all k v => all.insert k v
          lAssignment := done.mctx.lAssignment.foldl (init := m.lAssignment) fun all k v => all.insert k v
          dAssignment := done.mctx.dAssignment.foldl (init := m.dAssignment) fun all k v => all.insert k v } }
      modify fun s => { s with
        opened := s.opened ++ done.state.opened
        lemmas := s.lemmas ++ done.state.lemmas
        failed := s.failed ++ done.state.failed
        gaveUp := s.gaveUp + done.state.gaveUp
        jumps := done.state.jumps.foldl (init := s.jumps) fun all (n, flags, js) =>
          match all.findIdx? fun (n', flags', _) => n' == n && flags' == flags with
          | some i => all.modify i fun (n, flags, have') => (n, flags, have' ++ js)
          | none => all.push (n, flags, js)
        learned := done.state.learned.fold (init := s.learned) fun all key found =>
          let more := found.extract (before.learned.getD key #[]).size found.size
          if more.isEmpty then all else all.insert key (all.getD key #[] ++ more) }
  return out

/-- `apart` for all of the pieces, batch by batch. A batch of one runs where it stands. -/
def apartAll {α : Type} [Inhabited α] (threads : Nat) (work : Array (Array MVarId × SameM α)) : SameM (Array α) := do
  let mut out := #[]
  for k in [0:(work.size + batchSize - 1) / batchSize] do
    let batch := work.extract (k * batchSize) ((k + 1) * batchSize)
    if h : batch.size = 1 then out := out.push (← (batch[0]'(by omega)).2)
    else out := out ++ (← apart (max 1 threads) batch)
  return out

mutual

/-- The jumps to a join point as few statements that they follow from, one if possible. Each attempt counts for itself:
what the ones before it cost is not taken from it. With `many`, those at the same place in the source are joined first,
and so are the statements that come out of them: there are few of these, but they are still about all of the jumps.

The join has room of its own as a whole, too, which refused attempts use up. Where that runs out, nothing of this join
is left and each jump is a statement of its own: a merge that is missed costs time, not truth. What joins of fewer
jumps made before stays, since these are what such a join is then asked about. -/
partial def join (jumps : Array Jump) (many : Bool := manyJumps ≤ jumps.size) : SameM (Array MVarId) := do
  checkBudget
  let started ← IO.monoMsNow
  let saved ← show TacticM _ from saveState
  tryCatchRuntimeEx (withRoom (joinAttempts jumps many)) fun e => do
    unless e.isMaxHeartbeat do throw e
    show TacticM _ from saved.restore
    modify fun s => { s with gaveUp := s.gaveUp + 1 }
    trace[svm.same] "out of room after {(← IO.monoMsNow) - started} ms: {jumps.size} jumps are left apart"
    return jumps.map (·.goal)

/-- What `join` tries, within its room. -/
partial def joinAttempts (jumps : Array Jump) (many : Bool) : SameM (Array MVarId) := do
  -- One that cannot be is not joined: it would only make the statement about the others weaker.
  let jumps ← if jumps.size < 2 then pure jumps else jumps.filterM fun j => j.goal.withContext do
    if let some wrong ← opposed? j.known then
      trace[svm.same] "a jump has opposite facts"
      j.goal.assign (← mkFalseElim (← j.goal.getType) wrong)
      return false
    unless (← read).allJoins do return true
    let some wrong ← attempt? (withLimit 200 (do wrongNumbers? j.known (stopped := (← read).stopped))) | return true
    j.goal.assign (← mkFalseElim (← j.goal.getType) wrong)
    return false
  -- All of them can be closed like that.
  if jumps.isEmpty then return #[]
  let jumps ← withPlainValues jumps
  -- A jump stays as it is until it is clear with which source it is joined.
  let withSource (js : Array Jump) (rewrite : Jump → SameM Simp.Result) : SameM (Array (MVarId × Simp.Result)) :=
    js.mapM fun j => j.goal.withContext do
      let r ← rewrite j
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq (← sides j.goal).1 r.expr) (← j.goal.getTag)
      return (m.mvarId!, r)
  -- The constants that the jumps pass where `merge?` could not say what a variable of the block stands for.
  let untied ← IO.mkRef (none : Option (Array Expr))
  let joinedRaw? (js : Array Jump) (rewrite : Jump → SameM Simp.Result) : SameM (Option (Array MVarId)) :=
      attempt? do
    let goals ← withSource js rewrite
    let sources ← js.mapM fun j => return (← sides j.goal).2
    let here ← IO.mkRef (none : Option (Array Expr))
    let some g ← merge? (← read) (goals.map (·.1)) sources (untied := some here)
      | do
        if js.size == jumps.size then
          if let some es ← here.get then untied.set (some es)
        return none
    for j in js, (m, r) in goals do j.goal.withContext do
      j.goal.assign (← match r.proof? with
        | some h => do mkEqTrans (.mvar m) (← mkEqSymm h)
        | none => pure (.mvar m))
    return some #[g]
  -- Where all jumps decide a truth value of the source alike, the statement is tried with that constant first.
  -- The sources are rewritten once for both attempts.
  let joined? (js : Array Jump) (rewrite : Jump → SameM Simp.Result) : SameM (Option (Array MVarId)) := do
    if 1 < js.size then
      if let some rs ← attempt? (some <$> js.mapM fun j => j.goal.withContext (rewrite j)) then
        let these (rs : Array Simp.Result) (j : Jump) : SameM Simp.Result :=
          return rs[(js.findIdx? (·.goal == j.goal)).getD 0]!
        if let some told ← attempt? (withTruths? js rs) then
          if let some gs ← joinedRaw? js (these told) then return some gs
        return ← joinedRaw? js (these rs)
    joinedRaw? js rewrite
  let joinedAs? (rewrite : Jump → SameM Simp.Result) : SameM (Option (Array MVarId)) := do
    let some rs ← attempt? (some <$> jumps.mapM fun j => j.goal.withContext (rewrite j)) | return none
    let args ← jumps.mapM fun j => j.goal.withContext j.args
    let some rs ← attempt? (some <$> asPassed jumps args rs) | return none
    let passed := (Array.range (args[0]?.getD #[]).size).map fun k => args.map (·[k]!)
    let all := (withZeros passed (rs.map (·.expr))).run' {}
    unless ← alike jumps all do return none
    let some rs ← attempt? (some <$> (jumps.zip (rs.zip all)).mapM fun (j, r, e) => j.goal.withContext do
      if e == r.expr then return r
      let (a, b) := (← withoutZeros r.expr, ← withoutZeros e)
      unless a.expr == b.expr do throwError "svm_same: {e}"
      r.mkEqTrans { expr := e, proof? := ← mkEqTrans (← a.getProof) (← mkEqSymm (← b.getProof)) }) | return none
    joined? jumps fun j => return rs[(jumps.findIdx? (·.goal == j.goal)).getD 0]!
  if let some written ← attempt? (withPassed? jumps) then
    if let some gs ← joined? jumps fun j => return ((written.find? (·.1 == j.goal)).map (·.2)).getD j.source then
      return gs
  let ctxs ← jumps.mapM fun j => return (← j.goal.getDecl).lctx
  let common (x : FVarId) : Bool := ctxs.all (·.contains x)
  -- A single jump states its source with computed words under the names that it passes, and with the tests of truth
  -- values that it knows taken: the block is passed `true` or `false` and does not make them again. The other tests stay:
  -- one that comes again later is not decided here, and the next join can still see it.
  if jumps.size < 2 then
    return (← joined? jumps fun j => do
      let flags := j.known.filter fun f => match f.cond.eq? with
        | some (α, x, _) => α.isConstOf ``Bool && x.isFVar
        | none => false
      let r ← takeBranches flags (← sides j.goal).2
      r.mkEqTrans (← withWords common j r.expr (onlyNames := true))).getD (jumps.map (·.goal))
  -- The jumps in groups, and what comes out of each with the others, if there are fewer then. `inMany` says how the
  -- jumps of one group are joined. With `fewDone`, fewer than `manyJumps` of them are not tried with each other again.
  let joinedIn? (groups : Array (Array Jump)) (inMany : Bool := many) (fewDone := false) :
      SameM (Option (Array MVarId)) := do
    unless 1 < groups.size && groups.size < jumps.size do return none
    let before ← getMCtx
    let gaveUp := (← get).gaveUp
    -- The groups have goals of their own, so they are joined apart from each other.
    let pieces := groups.filter (1 < ·.size)
    let done ← apartAll (svm_same.threads.get (← getOptions)) (pieces.map fun js => (js.map (·.goal), do
      (← join js inMany).mapM fun g => withRoom do return (← g.intros).2))
    let mut gs := #[]
    let mut k := 0
    for js in groups do
      if js.size < 2 then gs := gs ++ js.map (·.goal)
      else
        gs := gs ++ done[k]!
        k := k + 1
    if gs.size < jumps.size then
      if fewDone && gs.size < manyJumps then return some gs
      return some (← join (← gs.mapM fun g => withRoom (jumpOf g)) many)
    -- They are as many as before, and may only be written another way: the jumps are taken as they were.
    setMCtx before
    -- A group that ran out of room would do so again in every attempt with all of the jumps.
    if (← get).gaveUp != gaveUp then return some (jumps.map (·.goal))
    return none
  -- Some can have the same source once each has used what it knows, and pass the same. Then they differ only in facts.
  -- A value that only some of them pass would lose what it has to do with the source.
  let stood := (← read).stood
  let bySource (jumps : Array Jump) := groupedBy (fun j => j.goal.withContext do
    let plain (e : Expr) : MetaM Expr := do
      return (← byCommon common (← instantiateMVars e) stood).expr
    return #[← plain (← sides j.goal).1, ← plain j.source.expr]) jumps
  -- Some can be at the same place in the source and the others at another one: then only their sources are the same up
  -- to the variables. Where these groups make nothing fewer, the attempts with all of the jumps would take minutes to be
  -- refused: the jumps are left apart. With one group they are tried.
  if many then
    -- The jumps of one statement differ in what its own splits have decided, and can have sources of several shapes
    -- that one statement is about all the same. They are few, so they are tried as in a small join. A statement often
    -- hands on several, and without this each of them would stay a statement of its own, and so on at each join below.
    let byFamily ← groupedBy (fun j => return #[mkNatLit j.family]) jumps
    -- Where that leaves few, they are done: what is left is about different statements, which are large by now, and
    -- attempts to join them were measured to take 390 s and to give nothing.
    if let some gs ← joinedIn? byFamily false (fewDone := true) then return gs
    let byShape ← groupedBy (fun j => return #[withoutVariables (← sides j.goal).2]) jumps
    if let some gs ← joinedIn? byShape then return gs
    if 1 < byShape.size then
      if let some gs ← joinedIn? (← bySource jumps) then return gs
      return jumps.map (·.goal)
  -- What all of the jumps know stays in the statement. The source is settled only with what the join leaves out, so
  -- that a test on the rest is still there where the jumps of a later join know different answers.
  let dropped (j : Jump) := j.known.filter fun f => !jumps.all fun j' =>
    j'.known.any fun f' => f'.cond == f.cond && f'.holds == f.holds
  if let some gs ← joinedAs? fun j => do
    let r ← takeBranches (dropped j) (← sides j.goal).2
    let r ← r.mkEqTrans (← withWords common j r.expr)
    let r ← r.mkEqTrans (← takeBranches (dropped j) r.expr)
    r.mkEqTrans (← normal r.expr) then return gs
  if let some gs ← joined? jumps fun j => return j.source then return gs
  -- What a jump knows can decide what its source asks in other words.
  let before := jumps.map (·.known.size)
  let jumps ← jumps.mapM withDecided
  if jumps.map (·.known.size) != before then
    if let some gs ← joined? jumps fun j => return j.source then return gs
  -- One of the sources may be further along.
  if let some gs ← joined? jumps fun j => do j.source.mkEqTrans (← normal j.source.expr) then return gs
  -- What only some of the jumps know can have made the sources different.
  let shared := ((jumps[0]?.map (·.known)).getD #[]).filter fun f => jumps.all fun j =>
    j.known.any fun f' => f'.cond == f.cond && f'.holds == f.holds
  if shared.size < jumps.foldl (fun n j => max n j.known.size) 0 then
    if (← read).allJoins then
      if let some gs ← joinedAs? fun j => do withWords common j (← sides j.goal).2 then return gs
    if let some gs ← joined? jumps fun j => do
      settle (j.known.filter fun f => shared.any (·.cond == f.cond)) (← sides j.goal).2 then return gs
  -- One of them can be a special case of another.
  let sizes ← jumps.mapM fun j => j.goal.withContext do return (← (← sides j.goal).2.numObjs)
  for (general, _) in (jumps.zip sizes).qsort (·.2 > ·.2) |>.toList.take 3 do
    if let some rewritten ← asInstances? general jumps then
      if let some gs ← joined? jumps fun j => do
        let i := (jumps.findIdx? (·.goal == j.goal)).getD 0
        return rewritten[i]?.getD j.source then return gs
  if let some gs ← joinedIn? (← bySource jumps) then return gs
  -- Some can be in one branch of the source, and some in the other.
  if let some facts ← attempt? (tellsApart? jumps) then
    let side (holds : Bool) : SameM (Array MVarId) := do
      let gs ← join ((jumps.zip facts).filterMap fun (j, f) => if f.holds == holds then some j else none) many
      gs.mapM fun g => withRoom do return (← g.intros).2
    let gs := (← side true) ++ (← side false)
    if h : gs.size = 2 then
      let yes ← withRoom (jumpOf gs[0])
      let no ← withRoom (jumpOf gs[1])
      if let some facts ← attempt? (tellsApart? #[yes, no]) then
        if h : facts.size = 2 then
          if facts[0].holds then
            for beside in [true, false] do
              if let some (a, b) ← attempt? (asBranches? yes no facts[0] facts[1] beside) then
                if let some gs ← joined? #[yes, no] fun j => return if j.goal == yes.goal then a else b then return gs
    return gs
  -- A variable of the block that no word of the source stands for: the jumps that pass one constant there go together.
  if let some es ← untied.get then
    let byConstant ← groupedBy (fun j => return #[es[(jumps.findIdx? (·.goal == j.goal)).getD 0]!]) jumps
    if let some gs ← joinedIn? byConstant then return gs
  return jumps.map (·.goal)

end

/-- A statement with all that it assumes in front: what stands for that, and the statement. -/
structure Closed where
  goal : MVarId
  binders : Array Expr
  type : Expr

/-- `none` where the statement has a local definition. -/
def closed? (goal : MVarId) : MetaM (Option Closed) := goal.withContext do
  let decls := (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail)
  if decls.any (·.hasValue) then return none
  let binders := (decls.map (·.toExpr)).toArray
  return some ⟨goal, binders, ← mkForallFVars binders (← instantiateMVars (← goal.getType))⟩

/-- One statement for the statements `g1` and `g2` about a block, where they differ in nothing but a truth value that
the block passes on and what repeats it: `g1` knows `c` and passes `True`, `g2` knows `¬c` and passes `False`, and
where `g1` has another word `a` among the arguments, `g2` has `b`. The one statement passes `c` and
`if c then a else b`, so it says what both say, and both are proved by it. The jump can stand inside the left side,
with the same around it in both. The block may compute with `a` and `b` only where both are numbers: with other words
the walk of the one statement has been seen to fail. -/
def oneForBoth? (g1 g2 : Closed) : SameM (Option MVarId) := do
  let ⟨goal1, ys1, t1⟩ := g1
  let ⟨goal2, ys2, t2⟩ := g2
  unless ys1.size == ys2.size do return none
  -- The binders are the same but for one hypothesis, which says `c` in one and `¬c` in the other.
  let mut a := t1
  let mut b := t2
  let mut at? : Option Nat := none
  for d in [0:ys1.size] do
    let (.forallE _ x a' _, .forallE _ y b' _) := (a, b) | return none
    unless x == y do
      unless at?.isNone && y == mkNot x do return none
      at? := some d
    a := a'
    b := b'
  let some d := at? | return none
  forallBoundedTelescope t1 ys1.size fun xs body1 => do
    let body2 ← instantiateForall t2 xs
    let hyp := xs[d]!
    let c ← inferType hyp
    let some (_, l1, r1) := body1.eq? | return none
    let some (_, l2, r2) := body2.eq? | return none
    let env ← read
    -- The two jumps. Around them the sides are the same.
    let isCall (e : Expr) := e.isApp && e.getAppFn.isConst && env.blocks.contains e.getAppFn.constName!
    let some call1 := l1.find? isCall | return none
    let some call2 := l2.find? isCall | return none
    let around (side call hole : Expr) := side.replace fun e => if e == call then some hole else none
    let .const n _ := call1.getAppFn | return none
    unless call2.getAppFn == call1.getAppFn && call1.getAppNumArgs == call2.getAppNumArgs do return none
    let mark := mkConst `LeanSVM.Same.theJump
    unless around l1 call1 mark == around l2 call2 mark do return none
    withLocalDeclD `p (mkSort 0) fun p => withLocalDecl `i .instImplicit (mkApp (mkConst ``Decidable) p) fun i => do
      let mut args := call1.getAppArgs
      let mut words : Array (Expr × Expr × Expr) := #[]
      let mut truths := 0
      for x in call1.getAppArgs, y in call2.getAppArgs, k in [0:args.size] do
        if x == y then continue
        if x.isConstOf ``True && y.isConstOf ``False then
          if usesItself (← getEnv) env.blocks n k then return none
          args := args.set! k p
          truths := truths + 1
        else if x.isConstOf ``instDecidableTrue && y.isConstOf ``instDecidableFalse then
          args := args.set! k i
        else
          let type ← inferType x
          unless type.isConstOf ``UInt64 && (← isDefEq type (← inferType y)) do return none
          -- A block that computes with the word goes on differently: only for two numbers is that known to work.
          unless x.nat?.isSome && y.nat?.isSome do
            if usesItself (← getEnv) env.blocks n k then return none
          let w ← mkAppOptM ``ite #[type, p, i, x, y]
          words := words.push (x, y, w)
          args := args.set! k w
      if truths == 0 then return none
      -- In the source only what the arguments already differ in.
      let rec same (e f : Expr) : Option Expr :=
        if e == f then some e
        else if let some (_, _, w) := words.find? fun (x, y, _) => x == e && y == f then some w
        else match e, f with
          | .app g x, .app h y => return .app (← same g h) (← same x y)
          | .lam m t u bi, .lam _ t' u' _ => return .lam m (← same t t') (← same u u') bi
          | .letE m t v u nd, .letE _ t' v' u' _ => return .letE m (← same t t') (← same v v') (← same u u') nd
          | _, _ => none
      let some r := same r1 r2 | return none
      let template ← mkEq (around l1 call1 (mkAppN call1.getAppFn args)) r
      let rest := xs.eraseIdx! d
      let some inst ← synthInstance? (mkApp (mkConst ``Decidable) c) | return none
      let stated := (template.replaceFVars #[p, i] #[c, inst])
      let type ← mkForallFVars rest stated
      -- Nothing may hang on the hypothesis that goes.
      if type.hasFVar && type.hasAnyFVar (· == hyp.fvarId!) then return none
      let F ← mkLambdaFVars xs (← mkLambdaFVars #[p, i] template)
      let cond ← mkLambdaFVars xs c
      let both ← mkFreshExprMVarAt {} {} type .syntheticOpaque
      for g in [goal1, goal2], ys in [ys1, ys2], holds in [true, false] do
        g.withContext do
          let c := cond.beta ys
          let h ← if holds then mkAppM ``eq_true #[ys[d]!] else mkAppM ``eq_false #[ys[d]!]
          let inst ← synthInstance (mkApp (mkConst ``Decidable) c)
          let rule ← mkAppOptM (if holds then ``flag_known_true else ``flag_known_false)
            #[none, F.beta ys, c, inst, h]
          let proof ← mkAppM ``Eq.mp #[rule, mkAppN both (ys.eraseIdx! d)]
          g.assign (← mkExpectedTypeHint proof (← g.getType))
      return some both.mvarId!

/-- For each hypothesis of `g` what another statement must agree on to be one with it: the condition without its
`¬`, the place, and all that is assumed elsewhere. With whether the condition holds. -/
def Closed.keys (g : Closed) : Array ((Expr × Nat × UInt64) × Bool) := Id.run do
  let mut domains := #[]
  let mut e := g.type
  for _ in [0:g.binders.size] do
    let .forallE _ d b _ := e | break
    domains := domains.push d
    e := b
  let at' (k : Nat) := mixHash (hash k) (hash domains[k]!)
  let all := (List.range domains.size).foldl (init := (0 : UInt64)) fun s k => s + at' k
  let mut out := #[]
  for d in domains, k in [0:domains.size] do
    let (c, holds) := match d.not? with
      | some c => (c, false)
      | none => (d, true)
    if c.isAppOf ``Eq || c.isAppOf ``LE.le || c.isAppOf ``LT.lt then out := out.push ((c, k, all - at' k), holds)
  return out

/-- What one side of a split has after it: a variable, such as what a call returns, or a proposition. -/
structure After where
  old : Expr
  type : Expr
  fact : Bool

/-- Two jumps of one statement to the same block that one split on `c` has made, as one statement about the one jump
for both: an argument that is the same in both stays, one that is `True` in one and `False` in the other is `c` or
`¬c`, any other word is `if c then a else b`, and so is the source. The variables that a side has after the split are
variables of the statement, and what it assumes there stands as `c → f` or `¬c → f`, so that nothing is dropped. Each
of the two jumps follows from the statement by `c` alone, with any values for the variables of the other side: it is
true when the two are. `none`: they are not two such jumps. -/
def putTogether? (one two : Jump) : SameM (Option Jump) := do
  if ← one.goal.isAssigned <||> two.goal.isAssigned then return none
  let d₁ ← one.goal.getDecl
  let d₂ ← two.goal.getDecl
  let ds₁ := d₁.lctx.foldl (init := #[]) Array.push
  let ds₂ := d₂.lctx.foldl (init := #[]) Array.push
  let mut i := 0
  while i < ds₁.size && i < ds₂.size && ds₁[i]!.fvarId == ds₂[i]!.fvarId do i := i + 1
  if i == ds₁.size || i == ds₂.size then return none
  -- The side where the condition holds comes first.
  let t₁ ← instantiateMVars ds₁[i]!.type
  let t₂ ← instantiateMVars ds₂[i]!.type
  let swapped := t₁ == mkNot t₂
  unless swapped || t₂ == mkNot t₁ do return none
  let (yes, no, dy, dn) := if swapped then (two, one, ds₂, ds₁) else (one, two, ds₁, ds₂)
  let c := if swapped then t₂ else t₁
  let hy := dy[i]!.toExpr
  let hn := dn[i]!.toExpr
  let own (ds : Array LocalDecl) : Array FVarId := (ds.extract i ds.size).map (·.fvarId)
  let after := own dy ++ own dn
  -- Each part of a term is looked at once: the terms here share most of their parts.
  let mentions (e : Expr) (wanted : FVarId → Bool) : Bool := (collectFVars {} e).fvarIds.any wanted
  let early (e : Expr) : Bool := !mentions e after.contains
  unless early c do return none
  let collect (ds : Array LocalDecl) : MetaM (Option (Array After)) := do
    let mut out : Array After := #[]
    for d in ds.extract (i + 1) ds.size do
      if d.isAuxDecl then continue
      if d.isLet then return none
      let type ← instantiateMVars d.type
      let vars := out.filterMap fun a => if a.fact then none else some a.old.fvarId!
      if mentions type fun f => after.contains f && !vars.contains f then return none
      out := out.push ⟨d.toExpr, type, ← isProp type⟩
    return some out
  let some ay ← yes.goal.withContext (collect dy) | return none
  let some an ← no.goal.withContext (collect dn) | return none
  -- A variable of one side can stand behind a metavariable.
  let both (j : Jump) : SameM (Expr × Expr) := j.goal.withContext do
    let (l, r) ← sides j.goal
    return (← instantiateMVars l, ← instantiateMVars r)
  let (ly, ry) ← both yes
  let (ln, rn) ← both no
  let parts (e : Expr) : Expr × Option Expr := match bindParts? e with
    | some (j, k) => (j, some k)
    | none => (e, none)
  let (jy, ky) := parts ly
  let (jn, kn) := parts ln
  unless ky == kn && ky.all early && jy.getAppFn == jn.getAppFn && jy.getAppNumArgs == jn.getAppNumArgs do return none
  let onto (j : Expr) : Expr := match ky with
    | some _ => mkAppN ly.getAppFn (ly.getAppArgs.set! (ly.getAppNumArgs - 2) j)
    | none => j
  let base := if swapped then d₂ else d₁
  let lctx := (own dy).foldl (init := base.lctx) fun l f => l.erase f
  let insts := base.localInstances.filter fun x => early x.fvar
  -- The variables of each side anew, and the implications, in order.
  let rec declare (cond : Expr) (todo : List After) (olds news binders : Array Expr)
      (k : Array Expr → Array Expr → Array Expr → SameM (Option Jump)) : SameM (Option Jump) := do
    match todo with
    | [] => k olds news binders
    | a :: rest =>
      let type := a.type.replaceFVars olds news
      if a.fact then
        withLocalDeclD impliedName (← mkArrow cond type) fun h =>
          declare cond rest olds news (binders.push h) k
      else
        withLocalDeclD `v type fun v =>
          declare cond rest (olds.push a.old) (news.push v) (binders.push v) k
  withLCtx lctx insts do
    let inst ← synthInstance (mkApp (mkConst ``Decidable) c)
    declare c ay.toList #[] #[] #[] fun oldy newy by_ => do
    declare (mkNot c) an.toList #[] #[] #[] fun oldn newn bn => do
      let inY (e : Expr) : Expr := e.replaceFVars oldy newy
      let inN (e : Expr) : Expr := e.replaceFVars oldn newn
      let argsY := jy.getAppArgs.map inY
      let argsN := jn.getAppArgs.map inN
      let (ry, rn) := (inY ry, inN rn)
      let mut args := argsY
      let mut flags : Array (Nat × Bool) := #[]
      let mut words : Array Nat := #[]
      let mut k := 0
      while k < argsY.size do
        let a := argsY[k]!
        let b := argsN[k]!
        if a != b then
          if let (some x, some y) := (constant? a, constant? b) then
            unless x != y && (a.isConstOf ``True || a.isConstOf ``False) do return none
            let p := if x then c else mkNot c
            let d ← if x then pure inst else synthInstance (mkApp (mkConst ``Decidable) p)
            args := (args.set! k p).set! (k + 1) d
            flags := flags.push (k, x)
            k := k + 1
          else
            unless ← isWord a do return none
            args := args.set! k (← app ``ite #[← inferType a, c, inst, a, b])
            words := words.push k
        k := k + 1
      -- Only where the block has split and passes on which way it went: two jumps that differ in words alone can come
      -- from a split of the source, and their one statement would be another one.
      if flags.isEmpty then return none
      let l := onto (mkAppN jy.getAppFn args)
      let β ← inferType ry
      let r ← if ry == rn then pure ry else app ``ite #[β, c, inst, ry, rn]
      let body ← mkEq l r
      unless ← isTypeCorrect body do return none
      let binders := by_ ++ bn
      let statement ← instantiateMVars (← mkForallFVars binders body (usedOnly := false) (usedLetOnly := false))
      -- Nothing of one side alone is left in it, such as the hypothesis of the split in a source.
      if statement.hasExprMVar || mentions statement (!lctx.contains ·) then
        trace[svm.same] "not put together: a variable of one side is left in{indentExpr statement}"
        return none
      let whole ← mkFreshExprSyntheticOpaqueMVar statement (← one.goal.getTag)
      let (_, inner) ← whole.mvarId!.intros
      -- Each of the two from the statement.
      let prove (side : Jump) (positive : Bool) : MetaM Unit := side.goal.withContext do
        let h := if positive then hy else hn
        let mine := if positive then ay else an
        let cond := if positive then c else mkNot c
        -- The values that the binders take, in the order of the binders.
        let mut applied : Expr := whole
        let mut values : Array Expr := #[]
        for first in by_.map (fun _ => true) ++ bn.map (fun _ => false) do
          let domain := (← whnf (← inferType applied)).bindingDomain!
          let ours := first == positive
          let value ← if ours then
              let n := if first then values.size else values.size - by_.size
              let some a := mine[n]? | failure
              if a.fact then withLocalDeclD `a cond fun x => mkLambdaFVars #[x] a.old
              else pure a.old
            else if ← isProp domain then
              let .forallE _ other body _ := domain | failure
              withLocalDeclD `a other fun x => do
                let no ← if positive then pure (mkApp x h) else pure (mkApp h x)
                mkLambdaFVars #[x] (← mkFalseElim (body.instantiate1 x) no)
            else mkDefault domain
          values := values.push value
          applied := mkApp applied value
        let at' (e : Expr) : Expr := e.replaceFVars binders values
        -- The sides of the statement, step by step to the sides of the jump.
        let mut current := args.map at'
        let mut left ← mkEqRefl (at' l)
        let reached (current : Array Expr) : Expr := onto (mkAppN jy.getAppFn current)
        for (k, inYes) in flags do
          -- The argument is `c` where the first side passes `True`, and `¬c` where it passes `False`.
          let p := current[k]!
          let own := current[k + 1]!
          let truth := inYes == positive
          let F ← withLocalDeclD `p (mkSort 0) fun q => withLocalDecl `i .instImplicit
            (mkApp (mkConst ``Decidable) q) fun d =>
              mkLambdaFVars #[q, d] (onto (mkAppN jy.getAppFn ((current.set! k q).set! (k + 1) d)))
          let proofOfP ← if !inYes && positive then mkAppM ``not_not_intro #[h] else pure h
          let value := mkConst (if truth then ``True else ``False)
          let dec := mkConst (if truth then ``instDecidableTrue else ``instDecidableFalse)
          let eq ← mkExpectedTypeHint (← app (if truth then ``eq_true else ``eq_false) #[p, proofOfP]) (← mkEq p value)
          let step ← app (if truth then ``flag_known_true else ``flag_known_false) #[none, F, p, own, eq]
          let before := reached current
          current := (current.set! k value).set! (k + 1) dec
          left ← mkEqTrans left (← mkExpectedTypeHint step (← mkEq before (reached current)))
        for k in words do
          let a := at' argsY[k]!
          let b := at' argsN[k]!
          let α ← inferType a
          let eq ← app (if positive then ``if_pos else ``if_neg) #[c, inst, h, α, a, b]
          let F ← withLocalDeclD `v α fun v => mkLambdaFVars #[v] (onto (mkAppN jy.getAppFn (current.set! k v)))
          let before := reached current
          current := current.set! k (if positive then a else b)
          left ← mkEqTrans left (← mkExpectedTypeHint (← mkCongrArg F eq) (← mkEq before (reached current)))
        let right ← if ry == rn then mkEqRefl (at' r)
          else app (if positive then ``if_pos else ``if_neg) #[c, inst, h, β, at' ry, at' rn]
        let (wantL, wantR) ← sides side.goal
        let proof ← mkEqTrans (← mkEqSymm left) (← mkEqTrans applied right)
        let want ← mkEq wantL wantR
        -- A wrong proof would be found by the kernel only, at the end of the whole run.
        Meta.check proof
        unless ← isDefEq (← inferType proof) want do throwError "svm_same: the two jumps do not follow{indentExpr want}"
        side.goal.assign (← mkExpectedTypeHint proof want)
      prove yes true
      prove no false
      let known := yes.known.filter fun f => early f.cond && early f.proof
      let known := known.filter fun f => no.known.any fun g => g.cond == f.cond && g.holds == f.holds
      return some { goal := inner, known, source := { expr := (← inner.withContext (sides inner)).2 },
                    family := one.family }

/-- Blocks with fewer jumps keep them as they are, see `families`. -/
def manyFamilyJumps : Nat := 64

/-- The most splits and calls of a block whose jumps are put together: one statement for two walks the whole block with
both sources, which cost no more than it saved up to 8, and at 39 took a statement from 0.02e9 heartbeats to 7e9. -/
def smallBlock : Nat := 12

/-- The number of places in `e` where a block splits or goes on in one of `blocks`. A part that `e` shares is counted
at each of its places and looked at once. -/
partial def splitsAndCalls (isBlock : Name → Bool) (e : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
  if let some n := (← get)[e]? then return n
  let go := splitsAndCalls isBlock
  let n ← match e with
    | .app f a => pure ((← go f) + (← go a))
    | .const c _ => pure (if c == ``ite || c == ``dite || isBlock c then 1 else 0)
    | .lam _ t b _ | .forallE _ t b _ => pure ((← go t) + (← go b))
    | .letE _ t v b _ => pure ((← go t) + (← go v) + (← go b))
    | .mdata _ b | .proj _ _ b => go b
    | _ => pure 0
  modify (·.insert e n)
  return n

/-- The jumps to one block, where those of a statement that one split has made are put together, the last split
first, until none is left to put together. -/
def families (jumps : Array Jump) : SameM (Array Jump) := do
  let mut groups : Std.HashMap Nat (Array Jump) := {}
  let mut order : Array Nat := #[]
  let mut alone : Array Jump := #[]
  for j in jumps do
    if j.family == 0 then alone := alone.push j
    else
      if !groups.contains j.family then order := order.push j.family
      groups := groups.insert j.family ((groups.getD j.family #[]).push j)
  -- One statement for two costs more to walk than either: only where the jumps of the block are many, and on average
  -- two or more of one statement, is it what stops them from doubling at every block.
  if jumps.size < manyFamilyJumps || jumps.size - alone.size < 2 * order.size then return jumps
  let shared (a b : Jump) : MetaM Nat := do
    let x := (← a.goal.getDecl).lctx.foldl (init := #[]) fun s d => s.push d.fvarId
    let y := (← b.goal.getDecl).lctx.foldl (init := #[]) fun s d => s.push d.fvarId
    let mut i := 0
    while i < x.size && i < y.size && x[i]! == y[i]! do i := i + 1
    return i
  let mut out := alone
  for family in order do
    checkBudget
    let mut js := groups.getD family #[]
    repeat
      let mut pairs : Array (Nat × Nat × Nat) := #[]
      for i in [0:js.size] do
        for k in [i+1:js.size] do
          let (some a, some b) := (js[i]?, js[k]?) | continue
          pairs := pairs.push (← shared a b, i, k)
      let mut made : Option (Nat × Nat × Jump) := none
      for (_, i, k) in pairs.qsort fun a b => a.1 > b.1 do
        let (some a, some b) := (js[i]?, js[k]?) | continue
        if let some j ← attempt? (putTogether? a b) then
          made := some (i, k, j)
          break
      let some (i, k, j) := made | break
      js := (js.eraseIdx! k).eraseIdx! i |>.push j
    out := out ++ js
  return out

/-- The jumps by the constants `true` and `false` among their arguments, which a join keeps. -/
def byFlags (jumps : Array Jump) : SameM (Array (Array Jump)) := do
  let mut grouped : Array (Array Bool × Array Jump) := #[]
  for j in jumps do
    let key ← j.goal.withContext do
      let l := (← sides j.goal).1
      return ((bindParts? l).elim l (·.1)).getAppArgs.filterMap constant?
    grouped := match grouped.findIdx? (·.1 == key) with
      | some i => grouped.modify i fun (k, js) => (k, js.push j)
      | none => grouped.push (key, #[j])
  return grouped.map (·.2)

/-- The statements about one block, where two that differ only in a truth value are made one. -/
def pairTruths (goals : Array MVarId) : SameM (Array MVarId) := do
  -- What a statement assumes is then among its hypotheses.
  let mut todo := (← goals.mapM fun g => return (← g.intros).2).reverse
  let mut table : Std.HashMap ((Expr × Nat × UInt64) × Bool) (Array Nat) := {}
  -- A statement that has found no other yet, at its place among them.
  let mut waiting : Array (Option Closed) := #[]
  let mut out := #[]
  while let some g := todo.back? do
    todo := todo.pop
    checkBudget
    let some this ← closed? g | do out := out.push g
    let keys := this.keys
    let mut found := none
    for (key, holds) in keys do
      for i in table.getD (key, !holds) #[] do
        let some other := waiting[i]! | continue
        let pair := if holds then (this, other) else (other, this)
        if let some one ← oneForBoth? pair.1 pair.2 then
          found := some (i, one)
          break
      if found.isSome then break
    match found with
    -- Another truth value can differ between the one and a third.
    | some (i, one) =>
      waiting := waiting.set! i none
      todo := todo.push (← one.intros).2
    | none =>
      for key in keys do table := table.insert key ((table.getD key #[]).push waiting.size)
      waiting := waiting.push this
  return out ++ waiting.filterMap (·.map (·.goal))

/-! ### Several pieces of work side by side

Proving a statement and joining a group of jumps read the state and add to it: jumps, statements of blocks that are
still to be opened, statements that become theorems, and what was learned. Such pieces of work are taken in batches.
Each piece of a batch starts from the state as it was before the batch, with a metavariable context that holds only
its own goals and its own copy of every cache, and what it adds is put together in the order of the pieces. So the
proof does not depend on how many of them run at the same time. -/

/-- A statement of the block that is still to be proved, with the `family` it is of. -/
abbrev Work := Name × MVarId × Nat

/-- Proves the one statement, and with `drain` also all that it opens, the latest first. -/
private def proveOne (prove : Name → MVarId → SameM Unit) (drain : Bool) (w : Work) : SameM Unit := do
  let (n, g, family) := w
  -- Each statement on its own, so that what it finds does not depend on what was proved on the same thread before.
  modify fun s => { s with family, refused := {}, untested := {} }
  prove n g
  if drain then
    repeat
      let some (n, g, family) := (← get).opened.back? | break
      modify fun s => { s with opened := s.opened.pop, family }
      prove n g

/-- `proveOne` for each of the statements, side by side. -/
def proveAll (prove : Name → MVarId → SameM Unit) (threads : Nat) (drain : Bool) (work : Array Work) : SameM Unit := do
  discard <| apartAll threads (work.map fun w => (#[w.2.1], proveOne prove drain w))

/-- Makes a theorem of each of `lemmas`, pairs of the goal that gets the theorem and its proof, as `mkAuxTheorem` does.
A proof uses only theorems of lemmas that stand before it here. A lemma is a level above the highest of those that it
uses. The levels are done in turn: the closures of one level are made on `threads` threads, and then its theorems are
added one by one in the order of the list. So the theorems are the same for every number of threads. -/
def closeLemmas (threads : Nat) (premise : Option (FVarId × Expr)) (lemmas : Array (MVarId × MVarId)) : MetaM Unit := do
  let mut place : Std.HashMap MVarId Nat := {}
  let mut levels : Array (Array (MVarId × MVarId)) := #[]
  for (used, proved) in lemmas do
    let uses ← used.withContext <| getMVars (mkMVar proved)
    let level := uses.foldl (init := 0) fun k m => max k ((place[m]?.map (· + 1)).getD 0)
    place := place.insert used level
    if level == levels.size then levels := levels.push #[]
    levels := levels.modify level (·.push (used, proved))
  let cancel := (← readThe Core.Context).cancelTk?
  for level in levels do
    for k in [0:(level.size + batchSize - 1) / batchSize] do
      let batch := level.extract (k * batchSize) ((k + 1) * batchSize)
      let metaContext ← readThe Meta.Context
      let metaState ← getThe Meta.State
      let actions ← batch.mapM fun (used, proved) => do
        let close : MetaM Closure.MkValueTypeClosureResult := used.withContext do
          let mut lctx ← getLCtx
          if let some (h, type) := premise then lctx := lctx.mkLocalDecl h `h type
          withLCtx lctx (← getLocalInstances) do
            let proof ← instantiateMVars (mkMVar proved)
            Closure.mkValueTypeClosure (← used.getType) proof false
        Core.wrapAsync (fun (_ : Unit) => withCurrHeartbeats <| close.run' metaContext metaState) cancel
      let next ← IO.mkRef 0
      let results ← IO.mkRef (Array.replicate batch.size (none : Option (Except Exception _)))
      let worker : BaseIO Unit := do
        for _ in [0:batch.size] do
          let i ← next.modifyGet fun i => (i, i + 1)
          let some act := actions[i]? | break
          let r ← (act ()).toBaseIO
          results.modify (·.set! i (some r))
      let tasks ← (Array.range (min (max 1 threads) batch.size)).mapM fun _ =>
        BaseIO.asTask worker Task.Priority.dedicated
      for task in tasks do
        IO.wait task
      for (used, _) in batch, result in ← results.get do
        let r ← match result with
          | some (.ok r) => pure r
          | some (.error e) => throw e
          | none => throwError "svm_same: no closure was made for a lemma"
        if r.exprArgs.any fun a => a.isMVar && place.contains a.mvarId! then
          throwError "svm_same: a lemma is closed before the theorem of one that it uses is made"
        let name ← withCurrHeartbeats <| used.withContext <| mkAuxLemma r.levelParams.toList r.type r.value
        used.assign (mkAppN (mkConst name r.levelArgs.toList) r.exprArgs)

/-- Without those jumps that what has been learned by now refutes: a statement of a batch does not know what its
neighbours have found. -/
def reachable (jumps : Array Jump) : SameM (Array Jump) :=
  jumps.filterM fun j => return !(← closeAsLearned j.goal)

/-- What a proof in segments does differently (`MeaningSegment`): it starts from the jumps that an earlier segment
left, and it stops before a join or between two batches of statements, leaving the pending jumps and statements to
the next one. -/
structure Segment where
  /-- Puts the jumps of the segment before into the state. False in the first segment, which starts at the function. -/
  resume : SameM Bool
  /-- Whether to stop before the next join or batch of statements. -/
  due : SameM Bool
  /-- Closes the pending jumps and statements by the statement that the next segment proves. -/
  stop : SameM Unit
  /-- The variable, with its type, by which `stop` has closed them. It is in the context of no goal, so the theorems
  take it into theirs. -/
  premise : SameM (Option (FVarId × Expr))
  /-- Takes the proofs of the jumps of the segment before, once all statements of this one are theorems. -/
  close : SameM Unit

initialize segment : IO.Ref (Option Segment) ← IO.mkRef none

end Same

/-- What the comparison of `e` with the generated code unfolds: the definitions that it is written with,
up to `kept`, the functions that the generated code calls, and to what that code is written with. -/
partial def sourceDefs (env : Environment) (kept : NameSet) (e : Expr) : Array Name :=
  let stays (n : Name) : Bool :=
    kept.contains n || (`LeanSVM.SolanaM).isPrefixOf n && n != ``SolanaM.require ||
      (`LeanSVM.SvmState).isPrefixOf n || (`LeanSVM.SvmStep).isPrefixOf n ||
      match n with
      | .str `LeanSVM s => s.startsWith "raw" || s.startsWith "sys"
      | _ => false
  let fromLean (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => [`Init, `Std, `Lean].contains (env.header.moduleNames[i.toNat]!).getRoot
    | none => false
  let wanted (n : Name) : Bool :=
    !stays n && !env.isProjectionFn n && !fromLean n && (getMatcherInfoCore? env n).isNone &&
      !isInstanceCore env n && !Meta.recExt.isTagged env n && match env.find? n with
      | some (.defnInfo d) => !d.type.getForallBody.isSort
      | _ => false
  let isMonad (n : Name) : Bool := !fromLean n && isInstanceCore env n && n != ``SolanaM.instMonad &&
    ((env.find? n).any (·.type.getForallBody.isAppOf ``Monad))
  -- The operations of a monad stand in its instance.
  let reached (e : Expr) : List Name := e.getUsedConstants.toList.flatMap fun n =>
    if isMonad n then (((env.find? n).bind (·.value?)).map (·.getUsedConstants.toList.filter wanted)).getD []
    else if wanted n then [n] else []
  let rec go (todo : List Name) (found : Array Name) : Array Name :=
    match todo with
    | [] => found
    | n :: rest =>
      if found.contains n then go rest found
      else go ((((env.find? n).bind (·.value?)).map reached).getD [] ++ rest) (found.push n)
  go (reached e) #[]

/-- `svm_same [blocks] [sources] [copies]`: the blocks of the generated function, the function itself first,
the theorems that compare the functions it calls with their sources, and definitions of the generated text
that are unfolded on both sides.

Both sides are followed in step. A jump to a block that is reached in several ways is not unfolded there:
once all jumps to it are known, what they have in common is stated as one theorem, and that is proved
once. So the work grows with the code and not with the number of paths through it. -/
syntax "svm_same " "[" ident,* "]" " [" ident,* "]" " [" ident,* "]" : tactic

elab_rules : tactic
  | `(tactic| svm_same [$bs,*] [$ss,*] [$cs,*]) => withMainContext do
    let env ← getEnv
    let blocks ← bs.getElems.mapM fun b => realizeGlobalConstNoOverload b
    let values := blocks.map fun b => ((env.find? b).bind (·.value?)).getD (mkConst b)
    let uses (e : Expr) (b : Name) : Nat := Id.run do
      -- Every jump counts, also those that are written the same way.
      let rec count : Expr → Nat
        | .const n _ => if n == b then 1 else 0
        | .app f a => count f + count a
        | .lam _ _ e _ => count e
        | .letE _ _ v e _ => count v + count e
        | .mdata _ e | .proj _ _ e => count e
        | _ => 0
      count e
    -- A block that does not branch and does not go on to another one is simply unfolded.
    let small (v : Expr) : Bool := !v.getUsedConstants.any fun c => c == ``ite || blocks.contains c
    let joins := (blocks.zip values).filterMap fun (b, v) =>
      if values.foldl (fun n v => n + uses v b) 0 > 1 && !small v then some b else none
    let sources ← ss.getElems.mapM fun x => realizeGlobalConstNoOverload x
    let copies ← cs.getElems.mapM fun x => realizeGlobalConstNoOverload x
    let g ← getMainGoal
    -- The types of a statement's binders can still be ones that were found later. Terms are compared as they stand.
    instantiateMVarDeclMVars g
    let mut kept : NameSet := {}
    for e in values ++ (sources.filterMap env.find?).map (·.type) do
      kept := e.getUsedConstants.foldl (·.insert ·) kept
    let own := (sourceDefs env kept (← Same.sides g).2).filter fun n => !kept.contains n && !copies.contains n
    let defs := own ++ copies
    let stx ← `(tactic| simp (config := { failIfUnchanged := false, implicitDefEqProofs := false }) only [
      UInt64.add_zero, UInt64.zero_add, UInt64.mul_zero, UInt64.zero_mul, le_u64Max,
      src_bind_assoc, src_pure_bind, src_pure_bind', src_fail_bind, dite_eq_ite,
      ite_band, ite_bor, ite_beq, ite_bxor, ite_bnot, ite_andP, ite_not, ite_iteBool,
      ite_iteProp, bool_and, bool_or, bool_not, bool_beq, eq_self, ne_eq, bne, ge_iff_le,
      gt_iff_lt, decide_eq_true_eq, beq64, beq32, beq16, beq8, reduceIte, ite_true, ite_false, Bool.false_eq_true,
      decide_true, decide_false, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
      UInt64.reduceOfNat, UInt32.reduceOfNat, UInt16.reduceOfNat, UInt8.reduceOfNat,
      UInt64.reduceAdd, UInt64.reduceSub, UInt64.reduceMul, UInt64.reduceDiv, UInt64.reduceMod,
      UInt64.reduceAnd, UInt64.reduceOr, UInt64.reduceXor, UInt64.reduceShiftLeft, UInt64.reduceShiftRight,
      UInt32.reduceAdd, UInt32.reduceSub, UInt32.reduceMul, UInt32.reduceDiv, UInt32.reduceMod,
      UInt32.reduceAnd, UInt32.reduceOr, UInt32.reduceXor, UInt32.reduceShiftLeft, UInt32.reduceShiftRight,
      UInt16.reduceAdd, UInt16.reduceSub, UInt16.reduceMul, UInt16.reduceDiv, UInt16.reduceMod,
      UInt16.reduceAnd, UInt16.reduceOr, UInt16.reduceXor, UInt16.reduceShiftLeft, UInt16.reduceShiftRight,
      UInt8.reduceAdd, UInt8.reduceSub, UInt8.reduceMul, UInt8.reduceDiv, UInt8.reduceMod,
      UInt8.reduceAnd, UInt8.reduceOr, UInt8.reduceXor, UInt8.reduceShiftLeft, UInt8.reduceShiftRight,
      derivedBeq, literalEq, literalLt, literalLe, minNat, Nat.reduceAdd, widen8, widen16, widen32,
      UInt64.sub_self, zeroSubEqZero64, subAddAddCancel64, subAddAddCancelLeft64,
      UInt64.or_zero, UInt64.zero_or, UInt32.or_zero, UInt32.zero_or, UInt16.or_zero, UInt16.zero_or,
      UInt8.or_zero, UInt8.zero_or, UInt64.shiftLeft_zero, UInt64.shiftRight_zero, zeroLe64, ltZero64,
      UInt64.xor_eq_zero_iff, UInt32.xor_eq_zero_iff, UInt8.xor_eq_zero_iff,
      default64, default32, default16, default8, max64, min64,
      ABI.nonDupMarker, mulPower, powerMul, divPower, modPower])
    let { ctx, simprocs, .. } ← mkSimpContext stx (eraseLocal := false)
    let mut thms := ctx.simpTheorems
    let some first := thms[0]? | throwError "svm_same: no rules"
    -- A definition is unfolded with its equation as the proof. Left to find out that both are the same, the kernel
    -- can unfold what the definition is applied to.
    let withDefs ← defs.foldlM (init := first) fun (t : SimpTheorems) d => do
      -- Lean cannot make the equation of every definition. Such a one stays as it is: so far these only occur in what
      -- a proof is about.
      tryCatchRuntimeEx (do
        let t' ← t.addDeclToUnfold d
        unless t'.isDeclToUnfold d && !(t'.toUnfoldThms.contains d) && !(← isReducible d) do return t'
        let some equation ← getUnfoldEqnFor? d (nonRec := true) | return t'
        t.addConst equation) fun _ => return t
    thms := thms.set! 0 (← sources.foldlM (fun (t : SimpTheorems) d => t.addConst d) withDefs)
    let ctx := ctx.setSimpTheorems thms
    let segment ← Same.segment.get
    let limit := svm_same.segment.get (← getOptions)
    let passed ← IO.mkRef false
    let attempts ← IO.mkRef 0
    let run : Same.SameM Unit := do
      -- An error says in which block it is.
      let prove (n : Name) (g : MVarId) : Same.SameM Unit := tryCatchRuntimeEx (Same.withRoom do
          let some d := env.find? n | throwError "svm_same: {n}"
          -- Lean's caches are about the terms of the statements before this one, and by far most of what a long
          -- function holds: without this the memory grows with each statement.
          modifyThe Meta.State fun s => { s with cache := {} }
          let g ← Same.heldOnce (← Same.withVariables g)
          g.withContext do
            if (← Same.closeByNumbers g) || (← Same.closeByOrder g) then return
            let (l, r) ← Same.sides g
            Same.walk (← Same.change g (← Same.unfoldCalled d l) { expr := r }))
        fun e => throwError "svm_same: in the proof of {n}: {e.toMessageData}"
      let threads := svm_same.threads.get (← getOptions)
      discard <| Same.zeroRules
      -- A statement about a block unfolds it, and `simp` then adds to the environment the congruence theorems of the
      -- blocks that it calls. One that a thread adds is not there for the others, and the statement is proved a second
      -- time, so these are asked for first. The count of heartbeats is set back: for a long function they cost more
      -- than the limit of the command, which what follows is held to.
      let askFor (work : Array Same.Work) : TacticM Unit := do
        let env ← getEnv
        let started ← IO.getNumHeartbeats
        for (n, _) in work do
          for b in ((env.find? n).bind (·.value?)).elim #[] (·.getUsedConstants) do
            if blocks.contains b then
              withCurrHeartbeats do
                discard <| Meta.mkCongrSimpForConst? b ((← getConstInfo b).levelParams.map .param)
        IO.setNumHeartbeats started
      -- With a limit the statements are proved batch by batch. In a segment what is not reached stays for the next
      -- one; without segments the proof ends there.
      let over : Same.SameM Unit := do
        passed.set true
        throwError "svm_same: over the limit of svm_same.segment in {(← Term.getDeclName?).getD .anonymous}, \
          attempt {← attempts.get}"
      let due : Same.SameM Bool := do
        match segment with
        | some part => part.due
        | none => return 0 < limit && limit ≤ (← get).proved
      let proveWork (drain : Bool) (work : Array Same.Work) : Same.SameM Unit := do
        if segment.isNone && limit == 0 then return (← Same.proveAll prove threads drain work)
        let mut done := 0
        while done < work.size do
          if ← due then
            if segment.isNone then over
            modify fun s => { s with opened := (work.extract done work.size).reverse ++ s.opened }
            return
          let batch := work.extract done (done + Same.batchSize)
          Same.proveAll prove threads drain batch
          modify fun s => { s with proved := s.proved + batch.size }
          done := done + Same.batchSize
      let resumed ← match segment with
        | some part => part.resume
        | none => pure false
      unless resumed do
        -- What is known at a jump has to meet a source in which the conditions can be seen. Later, where the jumps
        -- are joined, it is gone. In a long function that can be too deep for Lean, or too much: then it goes without.
        let g ← g.withContext do
          let (l, r) ← Same.sides g
          let env ← read
          let r' ← show MetaM Simp.Result from
            tryCatchRuntimeEx (return (← (env.inOrder r).run 0).1) fun _ => return { expr := r }
          Same.change g { expr := l } r'
        Same.withRoom <| Same.walk g
      repeat
        Same.checkBudget
        if !((← get).jumps.isEmpty && (← get).opened.isEmpty) then
          if ← due then
            let some part := segment | over
            part.stop
            break
        unless (← get).opened.isEmpty do
          let work := (← get).opened.reverse
          modify fun s => { s with opened := #[] }
          askFor work
          proveWork true work
          continue
        if (← get).jumps.isEmpty then break
        let pending := (← get).jumps
        -- A block that no other pending one can still reach.
        let below (b : Name) : NameSet := Id.run do
          let mut seen : NameSet := {}
          let mut todo := [b]
          for _ in [0:blocks.size * blocks.size + 1] do
            match todo with
            | [] => break
            | n :: rest =>
              todo := rest
              for c in (((env.find? n).bind (·.value?)).map (·.getUsedConstants)).getD #[] do
                if blocks.contains c && !seen.contains c then
                  seen := seen.insert c
                  todo := c :: todo
          return seen
        let some i := pending.findIdx? fun (n, _, _) => pending.all fun (n', _, _) => n' == n || !(below n').contains n
          | throwError "svm_same: the blocks call each other"
        let (n, _, jumps) := pending[i]!
        let beside := (pending.eraseIdx! i).filter (·.1 == n)
        -- A large join is not made after other work in one segment: it is where memory and time are used up, and
        -- what stands before it is then not lost with it. Counted before `reachable`, which closes goals.
        if let some part := segment then
          let many := svm_same.segmentJoin.get (← getOptions)
          if 0 < many && 0 < (← get).proved && many ≤ jumps.size + (beside.map (·.2.2.size)).sum then
            part.stop
            break
        let found ← (#[jumps] ++ beside.map (·.2.2)).mapM Same.reachable
        modify fun s => { s with jumps := s.jumps.filter (·.1 != n) }
        let before := found.flatten.size
        -- The block is looked at only where `families` would put jumps together.
        let together ← if before < Same.manyFamilyJumps then pure found.flatten else do
          let value := (env.find? n).bind (·.value?)
          let size : Nat := (value.map fun v => (Same.splitsAndCalls blocks.contains v).run' {}).getD 0
          let together ← if size ≤ Same.smallBlock then Same.families found.flatten else pure found.flatten
          trace[svm.same] "{n}: {size} splits and calls, {before} jumps of families, {together.size} after they are \
            put together"
          pure together
        let groups ← Same.byFlags together
        let some jumps := groups[0]? | continue
        trace[svm.same] "{n}: {jumps.size} jumps"
        -- The jumps themselves, or the one statement that they have in common.
        -- The block's jumps with other constants among their arguments are joined now, too: their statements can
        -- differ in such a constant only.
        let others := groups.extract 1 groups.size
        let all := groups.flatten
        -- Each group starts from the same state, as the statements of a block do: what one of them learns is not there
        -- for the next, so that they can be joined at the same time and the proof is the same for every number.
        let made ← Same.apartAll threads (groups.map fun js => (js.map (·.goal), Same.withRoom (Same.join js)))
        let mut goals := made.flatten
        unless others.isEmpty do
          goals ← Same.withRoom (Same.pairTruths goals)
        -- A goal that is left of one jump stays in that jump's family, unless others of it are left too: from here on
        -- each of them is a statement of its own.
        -- The goals of a jump are what its proof still leaves open: a join can have written the jump another way.
        let reached ← all.mapM fun j => return (j.family, ← Meta.getMVars (.mvar j.goal))
        let owners := goals.map fun g =>
          let from' := reached.filter (·.2.contains g)
          from'[0]?.bind fun (f, _) => if from'.all (·.1 == f) then some f else none
        -- Of use within one join and its levels only, and it keeps sources and proofs.
        modify fun s => { s with jumpDecided := {} }
        goals ← goals.mapM fun g => withCurrHeartbeats do return (← (← Same.asLemma g).intros).2
        let mut work : Array Same.Work := #[]
        for g in goals, owner in owners do
          let kept := owner.filter fun f => (owners.filter (· == some f)).size == 1
          let family := kept.getD ((← get).families + 1)
          modify fun s => { s with family, families := max s.families family }
          work := work.push (n, g, family)
        askFor work
        proveWork false work
      -- The last one only uses its own code.
      let premise ← match segment with
        | some part => part.premise
        | none => pure none
      Same.closeLemmas threads premise (← get).lemmas.reverse
      if let some part := segment then part.close
    replaceMainGoal []
    let tests ← IO.mkRef {}
    let stood ← IO.mkRef {}
    let named ← IO.mkRef {}
    let stopped ← IO.mkRef 0
    let spare ← IO.mkRef (Int.ofNat (svm_same.threads.get (← getOptions)) - 1)
    let known (allJoins : Bool) (deadline : Nat) : Same.Env := {
      spare := some spare
      allJoins
      deadline
      tests
      stood := some stood
      named := some named
      stopped := some stopped
      blocks := blocks.foldl NameSet.insert {}
      joins := joins.foldl NameSet.insert {}
      rules := ctx
      defs := defs.foldl NameSet.insert {}
      simprocs := simprocs }
    let named : Same.SameM Unit := tryCatchRuntimeEx run fun e => do
      let some why := (← get).failed.back? | throw e
      throwError "{e.toMessageData}\n\nThe last attempt at a join that failed before this:\n{why}"
    let attempt (allJoins : Bool) (splitPassed := false) : TacticM Unit := withCurrHeartbeats do
      attempts.set (if allJoins then 2 else if splitPassed then 1 else 0)
      tests.set {}
      let deadline := (← IO.getNumHeartbeats) + Same.firstBudget
      discard <| (named.run { known allJoins deadline with splitPassed }).run {}
    -- An equation that the blocks only pass on is left open at first; where that fails, all of the function is done
    -- once more with every passed condition decided at its jump. Some ways to one statement at a join make some long
    -- functions possible, but a statement that they find can be too strong to prove, or cost the kernel more than
    -- several plain ones, which only shows later: so they are tried last. What is taken back includes what the kernel
    -- has said. A proof that has reached the limit of `svm_same.segment` is not tried another way: it goes on in
    -- segments with the attempt that reached it.
    if segment.isSome then
      -- A segment cannot take back what the segments before it have proved, so it has the one attempt.
      let chosen := svm_same.attempt.get (← getOptions)
      attempt (chosen == 2) (chosen == 1)
    else if svm_same.skipPlain.get (← getOptions) then attempt true else
    let before ← Tactic.saveState
    let checked (splitPassed : Bool) : TacticM Unit := do
      attempt false splitPassed
      unless ← Same.kernelAccepts g do throwError "svm_same: the kernel refuses a theorem of this proof"
    let next (e : Exception) (other : TacticM Unit) : TacticM Unit := do
      if ← passed.get then throw e
      before.restore
      other
    tryCatchRuntimeEx (checked false) fun plain => next plain do
      trace[svm.same] "once more with every passed condition split, after: {plain.toMessageData}"
      tryCatchRuntimeEx (checked true) fun split => next split do
        trace[svm.same] "once more with all joins, after: {split.toMessageData}"
        -- The message of the plain attempt is often the easier one to read.
        tryCatchRuntimeEx (attempt true) fun all => do
          if ← passed.get then throw all
          throwError "{all.toMessageData}\n\nThe first attempt, with the plain joins, failed with:\n{plain.toMessageData}"


/-! ### A property of every block

`NeverErr0` and `Total` of the generated function hold because they hold of its blocks. Each block is looked
at once, for each choice of constants among its arguments: one of them can be the code of an error. -/

namespace Blocks

/-- The statements that are proved, each with its proof. -/
abbrev BlocksM := StateRefT (Array (Expr × Expr)) TacticM

/-- The `x` of `x ≠ 0`. -/
def nonzero? (e : Expr) : Option Expr := do
  guard (e.isAppOfArity ``Ne 3 && (e.getArg! 0).isConstOf ``UInt64 && (e.getArg! 2).nat? == some 0)
  return e.getArg! 1

/-- Which arguments of a function, by their places, the proof that it never fails with code `0` needs to know about:
those that are a code and so must not be `0`, and those that stay as they are where they are numbers, because the code
is found out in the function. -/
structure Needs where
  nonzero : Std.HashSet Nat := {}
  value : Std.HashSet Nat := {}
  deriving Inhabited

/-- What the statement `type` about a function takes as not `0`: a theorem that is proved already, or the hypothesis
of an induction. -/
def statedNeeds (type : Expr) : MetaM (Option (Name × Needs)) :=
  forallTelescope type fun xs body => do
    let call := body.appArg!
    let .const f _ := call.getAppFn | return none
    let args := call.getAppArgs
    let mut needs : Needs := {}
    for x in xs do
      let some v := nonzero? (← inferType x) | continue
      if let some i := args.findIdx? (· == v) then needs := { needs with nonzero := needs.nonzero.insert i }
    return some (f, needs)

/-- What the code of the block `n` needs of its arguments, given what the functions that it calls need. -/
def blockNeeds (known : NameMap Needs) (n : Name) : MetaM Needs := do
  let some value := (← getConstInfo n).value? (allowOpaque := true) | return {}
  lambdaTelescope value fun xs body => do
    let found ← IO.mkRef ((known.find? n).getD {})
    let kept (e : Expr) : MetaM Unit := do
      for x in xs, i in [0:xs.size] do
        if (e.find? (· == x)).isSome then found.modify fun f => { f with value := f.value.insert i }
    let code (e : Expr) : MetaM Unit := do
      match xs.findIdx? (· == e) with
      | some i => found.modify fun f => { f with nonzero := f.nonzero.insert i }
      | none =>
        -- A code that is computed here or read, not passed in: that it is not `0` can only come from the branches
        -- around it, and these can compare with a number that the block is given.
        if e.hasFVar || e.hasLooseBVars then
          found.modify fun f => (Array.range xs.size).foldl (fun f i => { f with value := f.value.insert i }) f
    -- Each shared part once: the text of a long function written out is far too long for more.
    let mut seen : Std.HashSet Expr := {}
    let mut todo := #[body]
    repeat
      let some t := todo.back? | break
      todo := todo.pop
      if seen.contains t then continue
      seen := seen.insert t
      match t with
      | .app .. =>
        let args := t.getAppArgs
        if let .const c _ := t.getAppFn then
          if c == ``SolanaM.fail then
            if h : 1 < args.size then code args[1]
          else if let some needs := known.find? c then
            for a in args, i in [0:args.size] do
              if needs.nonzero.contains i then code a
              if needs.value.contains i then kept a
        else todo := todo.push t.getAppFn
        todo := todo ++ args
      | .lam _ d b _ => todo := todo ++ #[d, b]
      | .forallE _ d b _ => todo := todo ++ #[d, b]
      | .letE _ d v b _ => todo := todo ++ #[d, v, b]
      | .mdata _ b => todo := todo.push b
      | .proj _ _ b => todo := todo.push b
      | _ => pure ()
    found.get

/-- What all of `blocks` need of their arguments. -/
def allNeeds (blocks : Array Name) : MetaM (NameMap Needs) := do
  let mut known : NameMap Needs := {}
  -- The functions that are called have their theorems, and a recursive one has its hypothesis.
  let mut called : NameSet := {}
  for n in blocks do
    if let some value := (← getConstInfo n).value? (allowOpaque := true) then
      called := value.getUsedConstants.foldl NameSet.insert called
  for c in called do
    if let some proved := (← getEnv).find? (c.appendAfter "_codes") then
      if let some (_, needs) ← statedNeeds proved.type then known := known.insert c needs
  if let some ih := (← getLCtx).findFromUserName? `ih then
    if let some (f, needs) ← statedNeeds ih.type then
      known := known.insert f needs
      if let some first := blocks[0]? then known := known.insert first needs
  -- A code that is passed on is one for the block that passes it, so this goes until nothing is new.
  repeat
    let mut new := false
    for n in blocks.reverse do
      let needs ← blockNeeds known n
      let old := (known.find? n).getD {}
      if needs.nonzero.size != old.nonzero.size || needs.value.size != old.value.size then
        new := true
        known := known.insert n needs
    unless new do break
  return known

/-- A proof of `a ≠ 0`, for a number or for a variable of which the context says so. -/
def nonzeroProof? (a : Expr) : MetaM (Option Expr) := do
  if !a.hasFVar && !a.hasMVar then
    let p ← mkAppM ``Ne #[a, ← mkNumeral (mkConst ``UInt64) 0]
    unless (← withDefault <| whnf (← mkDecide p)).isConstOf ``true do return none
    return some (← mkDecideProof p)
  (← getLCtx).findDeclRevM? fun d => do
    return if nonzero? (← instantiateMVars d.type) == some a then some d.toExpr else none

structure Setting where
  blocks : NameSet
  /-- What to do with a goal that is not about a block. -/
  step : TSyntax ``Parser.Tactic.tacticSeq
  /-- The variables of the whole theorem. -/
  outer : LocalContext
  /-- Whether the function calls itself. Then a block keeps what it is given of the function's arguments,
  and what is known about them: the hypothesis of the induction is about these. -/
  recursive : Bool
  /-- What the blocks and the functions that they call need of their arguments. -/
  needs : NameMap Needs

/-- The arguments of `f` with variables for those that are not `kept`, given to `k` with the variables. -/
partial def generalized (kept : Nat → Expr → Bool) (f : Expr) (args : Array Expr)
    (k : Expr → Array Expr → Array Expr → MetaM (Expr × Array Expr)) : MetaM (Expr × Array Expr) :=
  go f 0 #[] #[]
where
  go (e : Expr) (i : Nat) (vars from' : Array Expr) : MetaM (Expr × Array Expr) := do
    let some a := args[i]? | k e vars from'
    let t := (← whnf (← inferType e)).bindingDomain!
    -- An instance is about the variable that its proposition became.
    if kept i a && !Same.mentions (fun x => vars.any (·.fvarId! == x)) t then go (.app e a) (i + 1) vars from'
    else withLocalDeclD `x t fun x => go (.app e x) (i + 1) (vars.push x) (from'.push a)

-- Each goal counts for itself. A count that began above would hold all the blocks below too.
partial def prove (s : Setting) (g : MVarId) : BlocksM Unit := withCurrHeartbeats <| g.withContext do
  checkSystem "svm_blocks"
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let block? := t.isApp && match t.appArg!.getAppFn with
    | .const n _ => s.blocks.contains n
    | _ => false
  if !block? then
    let goals ← Tactic.run g do evalTactic s.step
    if goals.contains g then throwTacticEx `svm_blocks g "no step applies"
    for g' in goals do prove s g'
    return
  let e := t.appArg!
  let ofOuter (x : Expr) : Bool := !Same.mentions (!s.outer.contains ·) x
  -- What the code is does not depend on the values, so every argument becomes a variable and each block is proved
  -- once. Only what a code is computed from stays as it is, and of a code it is stated that it is not `0`.
  let args := e.getAppArgs
  let needs := match e.getAppFn with
    | .const n _ => (s.needs.find? n).getD {}
    | _ => {}
  let mut codes : Array (Nat × Expr) := #[]
  let mut stays : Std.HashSet Nat := needs.value
  for a in args, i in [0:args.size] do
    unless needs.nonzero.contains i do continue
    match ← nonzeroProof? a with
    | some h => codes := codes.push (i, h)
    -- Nothing says that it is not `0`, so the branches of the block must, with every number that it is given.
    | none => stays := Std.HashSet.ofList (List.range args.size)
  let kept (i : Nat) (x : Expr) : Bool :=
    -- A recursive function keeps the variables of the whole theorem: the hypothesis of the induction is about these.
    stays.contains i && !x.hasFVar || s.recursive && x.hasFVar && ofOuter x
  let mut known : Array (Expr × Expr) := #[]
  if s.recursive then
    for d in ← getLCtx do
      if s.outer.contains d.fvarId || d.isImplementationDetail then continue
      let c ← instantiateMVars d.type
      if c.hasFVar && ofOuter c && (← isProp c) then known := known.push (c, d.toExpr)
  let (statement, given) ← generalized kept e.getAppFn args fun e' vars from' => do
    let mut body := Expr.app t.appFn! e'
    let mut proofs := #[]
    for (i, h) in codes.reverse do
      let v := e'.getAppArgs[i]!
      -- An argument that stays has its proof already.
      unless vars.contains v do continue
      body := .forallE `h (← mkAppM ``Ne #[v, ← mkNumeral (mkConst ``UInt64) 0]) body .default
      proofs := #[h] ++ proofs
    body := known.foldr (fun (c, _) b => .forallE `h c b .default) body
    return (← mkForallFVars vars body, from' ++ known.map (·.2) ++ proofs)
  let proof ← match (← get).find? (·.1 == statement) with
    | some (_, proof) => pure proof
    | none =>
      let insts := (← getLocalInstances).filter fun i => s.outer.contains i.fvar.fvarId!
      let m ← mkFreshExprMVarAt s.outer insts statement .syntheticOpaque
      let (_, g') ← m.mvarId!.intros
      withCurrHeartbeats <| g'.withContext do
        let t ← g'.getType
        let some code ← delta? t.appArg! | throwError "svm_blocks: {t}"
        prove s (← g'.replaceTargetDefEq (.app t.appFn! code.headBeta))
      let proof ← withLCtx s.outer insts do mkAuxTheorem statement (← instantiateMVars m)
      modify (·.push (statement, proof))
      pure proof
  g.assign (mkAppN proof given)

end Blocks

/-- `svm_blocks [blocks] step`: a property of the generated function, the first of `blocks`, from the same
property of all its blocks. `step` takes a goal that is not about a block to smaller ones. -/
syntax "svm_blocks " "[" ident,* "]" " => " tacticSeq : tactic

elab_rules : tactic
  | `(tactic| svm_blocks [$bs,*] => $step) => do
    let blocks ← bs.getElems.mapM fun b => realizeGlobalConstNoOverload b
    let g ← getMainGoal
    let outer ← g.withContext getLCtx
    let recursive := (outer.findFromUserName? `ih).isSome
    replaceMainGoal []
    let needs ← g.withContext <| Blocks.allNeeds blocks
    let setting := { blocks := blocks.foldl NameSet.insert {}, step, outer, recursive, needs }
    discard <| (Blocks.prove setting g).run #[]

end Compare

/-! ## The generated function never fails with code `0` -/

open LeanSVM.Compiler.FrontendDischarge

theorem neverErr0_total {α : Type} {m : SolanaM α} (h : ∀ s, ∃ a s', m s = .ok a s') : NeverErr0 m := by
  intro s e s' hm
  obtain ⟨a, t, ha⟩ := h s
  rw [ha] at hm
  cases hm

private theorem total_load {α : Type} (p : Ptr) (f : UInt64 → SolanaM α)
    (h : ∀ w s, ∃ a s', f w s = SvmStep.ok a s') (s : SvmState) :
    ∃ a s', SolanaM.bind (rawLoadU64 p) f s = SvmStep.ok a s' :=
  h (s.readU64 p) s

theorem pubkeyEq_total (p q : Ptr) (s : SvmState) : ∃ a s', pubkeyEq p q s = SvmStep.ok a s' := by
  unfold pubkeyEq
  simp only [bind, pure]
  revert s
  repeat' (first
    | refine total_load _ _ (fun _ => ?_)
    | (intro s; split <;> revert s)
    | exact fun _ => ⟨_, _, rfl⟩)

theorem neverErr0_pure {α : Type} (a : α) : NeverErr0 (SolanaM.pure a) := neverErr0_total fun s => ⟨a, s, rfl⟩

theorem neverErr0_sysSetReturnData (p len : UInt64) : NeverErr0 (sysSetReturnData p len) := by
  intro s e s' h
  unfold sysSetReturnData at h
  split at h
  · cases h
    decide
  · cases h

theorem neverErr0_sysInvokeSignedC (ix infos n seeds k : UInt64) : NeverErr0 (sysInvokeSignedC ix infos n seeds k) := by
  intro s e s' h
  unfold sysInvokeSignedC at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; decide)
    | (cases h; exact cpiRefusalCode_ne_zero _ _)
    | (cases h; simp_all [bne_iff_ne])

theorem neverErr0_sysGetClock (p : UInt64) : NeverErr0 (sysGetClock p) := by
  intro s e s' h
  unfold sysGetClock at h
  split at h
  · cases h
  split at h
  · cases h
    decide
  · cases h

theorem neverErr0_sysGetRent (p : UInt64) : NeverErr0 (sysGetRent p) := by
  intro s e s' h
  unfold sysGetRent at h
  split at h
  · cases h
  split at h
  · cases h
    decide
  · cases h

private theorem code_of_err {α : Type} {c e : UInt64} {s s' : SvmState} (h : (SvmStep.err c s : SvmStep α) = .err e s')
    (hc : c ≠ 0) : e ≠ 0 := by
  injection h with he _
  exact he ▸ hc

private theorem not_err_of_ok {α : Type} {a : α} {e : UInt64} {s s' : SvmState} (h : SvmStep.ok a s = .err e s') :
    e ≠ 0 := nomatch h

theorem neverErr0_sysCreateProgramAddress (a b c d : UInt64) : NeverErr0 (sysCreateProgramAddress a b c d) := by
  intro s e s' h
  have bad : Err.invalidInstructionData ≠ 0 := by decide
  unfold sysCreateProgramAddress at h
  by_cases h1 : (c == 0 || decide (b > MAX_PDA_SEEDS) || (b != 0 && a == 0)) = true
  · rw [ite_eq_left h1] at h
    exact code_of_err h bad
  rw [ite_eq_right h1] at h
  by_cases h2 : (b != 0 && a.toNat % 8 != 0) = true
  · rw [ite_eq_left h2] at h
    exact code_of_err h bad
  rw [ite_eq_right h2] at h
  cases hd : decodeSignerSeedGroup s.mem a b.toNat with
  | none =>
    rw [hd] at h
    exact code_of_err h bad
  | some bytes =>
    rw [hd] at h
    dsimp only at h
    generalize Sha256.hash (bytes ++ s.readBytes c 32 ++ pdaMarkerBytes) = digest at h
    by_cases h3 : LeanSVM.Ed25519.isOffCurveBytes digest = true
    · rw [ite_eq_left h3] at h
      by_cases h4 : (d == 0) = true
      · rw [ite_eq_left h4] at h
        exact code_of_err h bad
      · rw [ite_eq_right h4] at h
        exact not_err_of_ok h
    · rw [ite_eq_right h3] at h
      exact not_err_of_ok h

theorem neverErr0_sysTryFindProgramAddress (a b c d f : UInt64) :
    NeverErr0 (sysTryFindProgramAddress a b c d f) := by
  intro s e s' h
  have bad : Err.invalidInstructionData ≠ 0 := by decide
  unfold sysTryFindProgramAddress at h
  by_cases h1 : (c == 0 || decide (b > MAX_PDA_SEEDS) || (b != 0 && (a == 0 || a.toNat % 8 != 0))) = true
  · rw [ite_eq_left h1] at h
    exact code_of_err h bad
  rw [ite_eq_right h1] at h
  cases hd : decodeSignerSeedGroup s.mem a b.toNat with
  | none =>
    rw [hd] at h
    exact code_of_err h bad
  | some bytes =>
    rw [hd] at h
    dsimp only at h
    by_cases h2 : (b == MAX_PDA_SEEDS) = true
    · rw [ite_eq_left h2] at h
      exact not_err_of_ok h
    rw [ite_eq_right h2] at h
    unfold tryFindPdaDecoded at h
    dsimp only at h
    generalize tryFindPda bytes (s.readBytes c 32) = found at h
    cases found with
    | none => exact not_err_of_ok h
    | some r =>
      unfold applyPdaResult at h
      dsimp only at h
      split at h
      · exact code_of_err h bad
      · exact not_err_of_ok h

/-- `ite` with its condition in the context of each arm, where a recursive call needs it. -/
theorem neverErr0_ite {α : Type} {c : Prop} [Decidable c] {m n : SolanaM α}
    (hm : c → NeverErr0 m) (hn : ¬c → NeverErr0 n) : NeverErr0 (if c then m else n) := by
  split
  · exact hm ‹_›
  · exact hn ‹_›

/-- One step into a generated function. -/
syntax "svm_code_step" : tactic
macro_rules
  | `(tactic| svm_code_step) =>
    `(tactic| first
                 | with_reducible refine NeverErr0.bindM ?_ (fun _ => ?_)
                 | with_reducible refine neverErr0_ite (fun _ => ?_) (fun _ => ?_)
                 | with_reducible exact neverErr0_pure _
                 | with_reducible exact NeverErr0.fail (by decide)
                 | with_reducible exact NeverErr0.fail (by assumption)
                 | with_reducible exact neverErr0_sysSetReturnData _ _
                 | with_reducible exact neverErr0_sysSha256 _ _ _
                 | with_reducible exact neverErr0_sysGetClock _
                 | with_reducible exact neverErr0_sysGetRent _
                 | with_reducible exact neverErr0_sysCreateProgramAddress _ _ _ _
                 | with_reducible exact neverErr0_sysTryFindProgramAddress _ _ _ _ _
                 | with_reducible exact neverErr0_sysInvokeSignedC _ _ _ _ _
                 | exact neverErr0_total (next_total _)
                 | exact neverErr0_total (skip_total _ _)
                 | exact neverErr0_total (pubkeyEq_total _ _)
                 | exact neverErr0_total (fun _ => ⟨_, _, rfl⟩))

/-- The argument of a recursive call is below that of the function. -/
syntax "svm_down" : tactic
macro_rules
  | `(tactic| svm_down) =>
    `(tactic| first
                 | exact down_lt (by assumption)
                 | exact up_lt (by assumption)
                 | exact up_lt (UInt64.not_le.mp (by assumption))
                 | exact half_lt (by assumption))

/-! ## The generated function of code that cannot fail -/

def Total {α : Type} (m : SolanaM α) : Prop := ∀ s, ∃ a s', m s = .ok a s'

theorem total_bindM {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : Total m) (hf : ∀ a, Total (f a)) :
    Total (m >>= f) := fun s => by
  obtain ⟨a, t, ha⟩ := hm s
  obtain ⟨b, u, hb⟩ := hf a t
  refine ⟨b, u, ?_⟩
  change SolanaM.bind m f s = _
  unfold SolanaM.bind
  rw [ha]
  exact hb

theorem total_ite {α : Type} {c : Prop} [Decidable c] {m n : SolanaM α} (hm : c → Total m) (hn : ¬c → Total n) :
    Total (if c then m else n) := by
  split
  · exact hm ‹_›
  · exact hn ‹_›

theorem total_pure {α : Type} (a : α) : Total (SolanaM.pure a) := fun s => ⟨a, s, rfl⟩

/-- One step into a generated function. -/
syntax "svm_total_step" : tactic
macro_rules
  | `(tactic| svm_total_step) =>
    `(tactic| first
                 | with_reducible refine total_bindM ?_ (fun _ => ?_)
                 | with_reducible refine total_ite (fun _ => ?_) (fun _ => ?_)
                 | with_reducible exact total_pure _
                 | exact next_total _
                 | exact skip_total _ _
                 | exact pubkeyEq_total _ _
                 | exact fun _ => ⟨_, _, rfl⟩)

end LeanSVM.Compiler.Meaning
