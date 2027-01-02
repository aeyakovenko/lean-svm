import Lean.Meta.Tactic.Simp.Main

/-!
`svm_same` can be left with an equation that holds because a fact says that a word is 0, or the same as another one,
and says so only after its `if`s are taken: `(if c then b else 0) - a = 0` with `¬c` known says `a = 0`. The search
for a contradiction does not put that word into the goal (lean-svm#173).
-/

set_option autoImplicit false

namespace LeanSVM.Meaning

open Lean Meta

theorem eq_of_sub_eq_zero (s t : UInt64) (h : s - t = 0) : s = t := by
  rw [← UInt64.sub_add_cancel s t, h, UInt64.zero_add]

/-- The hypotheses that are conditions: what each states, with its proof; for `¬ p`, `p` and that it does not hold. -/
private def decided : MetaM (Std.HashMap Expr (Expr × Bool)) := do
  let mut known : Std.HashMap Expr (Expr × Bool) := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless ← isProp t do continue
    match t.not? with
    | some p => known := known.insert p (d.toExpr, false)
    | none => known := known.insert t (d.toExpr, true)
  return known

/-- `e` with the `if`s taken whose conditions are known, in the sums and differences of `e`, and the proof of
`e = it`; `none` if there is no such `if`. -/
private partial def taken (known : Std.HashMap Expr (Expr × Bool)) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    let some (h, holds) := known[args[1]!]? | return none
    let branch := if holds then args[3]! else args[4]!
    let step ← mkAppOptM (if holds then ``if_pos else ``if_neg) #[args[1]!, args[2]!, h, args[0]!, args[3]!, args[4]!]
    match ← taken known branch with
    | some (e', p) => return some (e', ← mkEqTrans step p)
    | none => return some (branch, step)
  unless e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``HAdd.hAdd 6 do return none
  let f := e.appFn!.appFn!
  let a := e.appFn!.appArg!
  let b := e.appArg!
  let a' ← taken known a
  let b' ← taken known b
  if a'.isNone && b'.isNone then return none
  let (x, px) ← match a' with | some r => pure r | none => pure (a, ← mkEqRefl a)
  let (y, py) ← match b' with | some r => pure r | none => pure (b, ← mkEqRefl b)
  return some (mkApp2 f x y, ← mkCongr (← mkCongrArg f px) py)

/-- `e` with `v` for the variable `x`, where `h : x = v`, and the proof of `e = it`. -/
private def put (x v h e : Expr) : MetaM (Expr × Expr) := do
  let body := e.abstract #[x]
  unless body.hasLooseBVars do return (e, ← mkEqRefl e)
  let motive := mkLambda `y .default (← inferType x) body
  return (body.instantiate1 v, ← mkCongrArg motive h)

/-- The equations `x = v` for variables `x` that the hypotheses of the form `s - t = 0` give, once their `if`s are
taken. Each is written with the ones before it put in, so `x` is not in a later one. -/
private def zeroEquations : MetaM (Array (Expr × Expr × Expr)) := do
  let known ← decided
  let mut found : Array (Expr × Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some (type, lhs, rhs) := t.eq? | continue
    unless type.isConstOf ``UInt64 && rhs.nat? == some 0 do continue
    unless lhs.isAppOfArity ``HSub.hSub 6 || lhs.isAppOfArity ``ite 5 do continue
    let (lhs, h) ← match ← taken known lhs with
      | some (e, p) => pure (e, ← mkEqTrans (← mkEqSymm p) d.toExpr)
      | none => pure (lhs, d.toExpr)
    unless lhs.isAppOfArity ``HSub.hSub 6 do continue
    let mut s := lhs.appFn!.appArg!
    let mut u := lhs.appArg!
    -- `e : s = u`.
    let mut e ← mkAppM ``eq_of_sub_eq_zero #[s, u, h]
    for (x, v, hx) in found do
      let (s', ps) ← put x v hx s
      let (u', pu) ← put x v hx u
      e ← mkEqTrans (← mkEqSymm ps) (← mkEqTrans e pu)
      s := s'
      u := u'
    if u.isFVar && (s.find? (· == u)).isNone then
      found := found.push (u, s, ← mkEqSymm e)
    else if s.isFVar && (u.find? (· == s)).isNone then
      found := found.push (s, u, e)
  return found

/-- Both sides of `g` with the words that are known put in, and the sums and differences with 0 taken. -/
private def close (g : MVarId) : MetaM Bool := g.withContext do
  let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | return false
  let equations ← zeroEquations
  if equations.isEmpty then return false
  let rules ← [``UInt64.zero_add, ``UInt64.add_zero, ``UInt64.sub_zero, ``UInt64.sub_self].foldlM
    (·.addConst ·) ({} : SimpTheorems)
  let context ← Simp.mkContext {} (simpTheorems := #[rules]) (congrTheorems := ← getSimpCongrTheorems)
  -- `e'` and the proof of `e = e'`.
  let written (e : Expr) : MetaM (Expr × Expr × Bool) := do
    let mut now := e
    let mut proof ← mkEqRefl e
    let mut changed := false
    for (x, v, h) in equations do
      let (next, p) ← put x v h now
      if next == now then continue
      changed := true
      proof ← mkEqTrans proof p
      now := next
    unless changed do return (e, proof, false)
    let (last, _) ← Meta.simp now context
    return (last.expr, ← mkEqTrans proof (← last.getProof), true)
  let (l', pl, cl) ← written l
  let (r', pr, cr) ← written r
  unless (cl || cr) && l' == r' do return false
  let proof ← mkEqTrans pl (← mkEqSymm pr)
  check proof
  g.assign proof
  return true

/-- Closes the equation `g` if its sides are the same once the words are put in that the facts `s - t = 0` give, after
the `if`s of those facts that other hypotheses decide. Has a limit of its own, and what fails leaves `g` open. -/
def closeBySubst (g : MVarId) : MetaM Bool := do
  let own := 20000 * 1000
  let c ← readThe Core.Context
  let used := (← IO.getNumHeartbeats) - c.initHeartbeats
  let limit := if c.maxHeartbeats == 0 then own else max 1 (min own (c.maxHeartbeats - used))
  let s ← Meta.saveState
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := limit }) (withCurrHeartbeats (close g)))
    fun _ => do
      s.restore
      Core.checkInterrupted
      return false

end LeanSVM.Meaning
