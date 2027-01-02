/-
  LeanSVM.Verify.Hygiene
  Generic Lean 4 `MetaM` Statement-Hygiene, Axiom, & Witness-Structure Linkage Checker:
    1. `auditNamespace`: scans every theorem in a target namespace prefix and flags any
       existential binder `∃ x : T, body` where `x` is unused or lacks a binding constraint
       (walking `∧`/`∨`/`↔`/Prop-`=`/Prop-`HEq`/`ite`/`dite`/`¬`, through every equation of a
       structurally recursive predicate, and under bounded quantifiers), any vacuous statement (a `False`
       or closed refutable antecedent, a `True` conclusion, or a conclusion repeating one of its
       own hypotheses, `P → P`), and any proof existential `∃ h : P, Q` whose closed domain and
       body are both trivially true (`False`/`True` are also recognized behind transparent
       definitions, e.g. `def Fal : Prop := False`; also compound trivially false/true shapes
       `¬ True`, `False ∧ _`, `∀ _ : Unit, False`, `True ∨ _`, `p ↔ p`, `IdP p → p`, also behind
       `@[irreducible]` definitions), and verifies strictly standard axioms
       `[propext, Classical.choice, Quot.sound]`.
    2. `checkRecordLinkage` / `auditRecordLinkage` / `auditRecordLinkageMulti`:
       inspects a witness-record structure `S` and one or more validator predicates/theorems,
       verifying that every non-exempt field of `S` is actually projected/referenced
       (directly via `.proj`, via `S.field` constants, via `casesOn`/`rec` destructuring, or
       inside helper predicates mentioning `S`) — catching unlinked witness fields at build time.
    3. `auditWitnessStructures`: scans every theorem in a namespace prefix whose conclusion
       existentially quantifies a witness record `S` (or `List S` / `Option S`) and verifies
       that every non-exempt field of `S` is projected/constrained in the existential body.

  Zero extra axioms (`Lean.MetaM` metaprogramming utility only).
-/
module

public import Lean
import all Lean.Util.CollectAxioms

public section

namespace LeanSVM.Verify.Hygiene

open Lean Meta

/-! ### 1. Existential Binding & Axiom Audit (`auditNamespace`) -/

/-- Check whether free variable `fv` appears inside expression `e`. -/
private def containsFVar (fv : FVarId) (e : Expr) : Bool :=
  (e.find? (fun sub => match sub with | .fvar id => id == fv | _ => false)).isSome

/-- Unfold one transparent predicate at a time. The path-local set prevents recursion
    through the same definition, and the fuel also bounds chains of distinct definitions. -/
private def unfoldProp? (e : Expr) (fuel : Nat) (seen : Std.HashSet Name) :
    MetaM (Option (Expr × Std.HashSet Name)) := do
  let .const name _ := e.getAppFn | return none
  if fuel == 0 || seen.contains name then return none
  let some (.defnInfo _) := (← getEnv).find? name | return none
  if !(← isProp e) then return none
  let some body ← withOptions (smartUnfolding.set · false)
      (withTransparency .default (unfoldDefinition? e)) | return none
  return some (body, seen.insert name)

private def relates (fv : FVarId) (lhs rhs : Expr) : Bool :=
  lhs != rhs && (containsFVar fv lhs || containsFVar fv rhs)

/-- Bounded `omega` fallback for linear-arithmetic goals that `simp` leaves open
    (`x % 2 < 2`, `x / 2 ≤ x`, ...). Only the negated goal is handed to `omega` — never the
    ambient hypotheses, which would turn genuine preconditions into "tautology" verdicts. -/
private def omegaCloses (goalTy : Expr) : MetaM Bool :=
  withoutModifyingState do
    let g ← mkFreshExprMVar goalTy
    let (_, g1) ← g.mvarId!.intros
    let some g2 ← g1.falseOrByContra | return true
    g2.withContext do
      let some decl := (← getLCtx).lastDecl | return false
      Lean.Elab.Tactic.Omega.omega [decl.toExpr] g2
      return true

private structure AutoClosesCache where
  env : Option Environment := none
  entries : Std.HashMap (Nat × Expr) Bool := {}

private unsafe def sameEnvImpl (a b : Environment) : Bool :=
  ptrAddrUnsafe (Meta.simpExtension.getState a) == ptrAddrUnsafe (Meta.simpExtension.getState b) &&
  ptrAddrUnsafe (Meta.instanceExtension.getState a) == ptrAddrUnsafe (Meta.instanceExtension.getState b)

@[implemented_by sameEnvImpl]
private def sameEnv (_ _ : Environment) : Bool := false

private unsafe def autoClosesCacheRef : IO.Ref AutoClosesCache :=
  unsafeBaseIO (IO.mkRef {})

private unsafe def getAutoClosesCacheImpl : BaseIO (IO.Ref AutoClosesCache) :=
  pure autoClosesCacheRef

@[implemented_by getAutoClosesCacheImpl]
private def getAutoClosesCache : BaseIO (IO.Ref AutoClosesCache) :=
  IO.mkRef {}

/-- Strip binder names and metadata so alpha-equivalent goals share cache entries. -/
private def stripNames : Expr → Expr
  | .forallE _ d b bi => .forallE .anonymous (stripNames d) (stripNames b) bi
  | .lam _ d b bi => .lam .anonymous (stripNames d) (stripNames b) bi
  | .letE _ t v b nd => .letE .anonymous (stripNames t) (stripNames v) (stripNames b) nd
  | .app f a => .app (stripNames f) (stripNames a)
  | .mdata _ e => stripNames e
  | .proj s i e => .proj s i (stripNames e)
  | e => e

/-- Canonical cache key `(numOuterFVars, closedGoal)` abstracting every `fvar` used in `goalTy`,
    every local typeclass instance in scope, and their transitive dependencies in `LocalContext`.
    Including `numOuterFVars` separates outer local binders from inner universal binders of `goalTy`. -/
private def autoClosesKey? (goalTy : Expr) : MetaM (Option (Nat × Expr)) := do
  let goalTy ← instantiateMVars goalTy
  if goalTy.hasMVar then return none
  let localInsts ← getLocalInstances
  if !goalTy.hasFVar && localInsts.isEmpty then
    return some (0, stripNames goalTy)
  let mut st := Lean.collectFVars {} goalTy
  for inst in localInsts do
    st := Lean.collectFVars st inst.fvar
  let lctx ← getLCtx
  let (_, keptRev) := lctx.foldr (init := (st, (#[] : Array Expr))) fun d (st, keptRev) =>
    if st.fvarSet.contains d.fvarId then
      let st := Lean.collectFVars st d.type
      let st := match d.value? with
        | some v => Lean.collectFVars st v
        | none => st
      (st, keptRev.push d.toExpr)
    else
      (st, keptRev)
  let kept := keptRev.reverse
  let closed ← mkForallFVars kept goalTy (usedOnly := false) (usedLetOnly := false)
  if closed.hasFVar || closed.hasMVar then return none
  return some (kept.size, stripNames closed)

private def autoClosesCore (goalTy : Expr) : MetaM Bool := do
  let hb ← IO.getNumHeartbeats
  withTheReader Core.Context
      (fun c => { c with initHeartbeats := hb, maxHeartbeats := 20000 * 1000 }) do
    let viaSimp ← tryCatchRuntimeEx
      (do
        let g ← mkFreshExprMVar goalTy
        let ctx ← Simp.mkContext { maxSteps := 2000 } (simpTheorems := #[← getSimpTheorems])
        let (r, _) ← simpTarget g.mvarId! ctx
        return r.isNone)
      (fun _ => return false)
    if viaSimp then return true
    tryCatchRuntimeEx (omegaCloses goalTy) (fun _ => return false)

/-- `goalTy` is closed by a tightly bounded `simp` or `omega` (a timeout/failure just means
    "not provably trivial"), memoized per `Environment` on canonical alpha-normalized keys. -/
private def autoCloses (goalTy : Expr) : MetaM Bool := do
  let some key ← autoClosesKey? goalTy | return ← autoClosesCore goalTy
  let env ← getEnv
  let cache ← getAutoClosesCache
  let st ← cache.get
  let same := match st.env with
    | some prev => sameEnv prev env
    | none => false
  if same then
    if let some hit := st.entries[key]? then
      return hit
  let res ← autoClosesCore goalTy
  cache.modify fun cur =>
    let curSame := match cur.env with
      | some prev => sameEnv prev env
      | none => false
    if curSame then
      { cur with entries := cur.entries.insert key res }
    else
      { env := some env, entries := ({} : Std.HashMap (Nat × Expr) Bool).insert key res }
  return res

/-- Head-normalize a proposition for the vacuity checks: `whnf` with all transparency, so plain
    and `@[irreducible]` definitions are seen through (`def FalNot := ¬ True`,
    `@[irreducible] def FalIrr := False`). Heartbeat-bounded; on timeout/failure the input. -/
private def whnfProp (e : Expr) : MetaM Expr := do
  let hb ← IO.getNumHeartbeats
  withTheReader Core.Context
      (fun ctx => { ctx with initHeartbeats := hb, maxHeartbeats := 2000 * 1000 }) do
    tryCatchRuntimeEx
      (return (← withTransparency .all (whnf e)).consumeMData)
      (fun _ => return e.consumeMData)

/-- `e` is (syntactically, or after head-normalizing through every definition, `whnfProp`) the
    constant `c`, so `def Fal : Prop := False` / `def Tru : Prop := True` are seen through. -/
private def isPropConst (e : Expr) (c : Name) : MetaM Bool := do
  if e.consumeMData.isConstOf c then return true
  return (← whnfProp e).isConstOf c

/-- `A` (a type, not a proposition) has a `Nonempty` instance (heartbeat-bounded). -/
private def typeInhabited (a : Expr) : MetaM Bool := do
  let hb ← IO.getNumHeartbeats
  withTheReader Core.Context
      (fun ctx => { ctx with initHeartbeats := hb, maxHeartbeats := 2000 * 1000 }) do
    tryCatchRuntimeEx
      (do
        let .sort u ← whnf (← inferType a) | return false
        return (← synthInstance? (mkApp (.const ``Nonempty [u]) a)).isSome)
      (fun _ => return false)

/-- Trivial truth value of a proposition, its closed parts seen through every definition
    (`whnfProp`): `some false` for `False`, `¬ True`, `False ∧ _`, `_ ∧ False`, `False ∨ False`,
    `∀ x : A, False` with `A` inhabited (or trivially true), and (only with `closedEq`, i.e. for
    antecedents) a closed equation refutable by `simp`/`omega`, e.g. `(1 : Nat) = 0`; `some true`
    for `True`, `True ∨ _`, `True ∧ True`, `p ↔ p`, `_ → True`, `False → _` (and, only with
    `closedEq`, `a = a`); `none` otherwise. The depth is bounded by `fuel`. -/
private partial def propTruth (e : Expr) (closedEq : Bool) (fuel : Nat := 8) : MetaM (Option Bool) := do
  if fuel == 0 then return none
  -- Only CLOSED sub-propositions are seen through definitions: an open one is classified by its
  -- own connectives, since a predicate applied to degenerate arguments (a base-case lemma such as
  -- `Avoids p len (fun _ => False)`) is legitimate, not vacuous.
  let e := e.consumeMData
  let e ← if e.hasFVar || e.hasMVar then pure e else whnfProp e
  if e.isConstOf ``False then return some false
  if e.isConstOf ``True then return some true
  match e with
  | .app (.const ``Not _) p => return (← propTruth p closedEq (fuel - 1)).map (!·)
  | .app (.app (.const ``And _) p) q =>
    let tp ← propTruth p closedEq (fuel - 1)
    if tp == some false then return some false
    let tq ← propTruth q closedEq (fuel - 1)
    if tq == some false then return some false
    return if tp == some true && tq == some true then some true else none
  | .app (.app (.const ``Or _) p) q =>
    let tp ← propTruth p closedEq (fuel - 1)
    if tp == some true then return some true
    let tq ← propTruth q closedEq (fuel - 1)
    if tq == some true then return some true
    return if tp == some false && tq == some false then some false else none
  | .app (.app (.const ``Iff _) p) q =>
    if p.consumeMData == q.consumeMData then return some true
    let lhs ← whnfProp p
    if lhs.isFVar && lhs == (← whnfProp q) then return some true
    match ← propTruth p closedEq (fuel - 1), ← propTruth q closedEq (fuel - 1) with
    | some a, some b => return some (a == b)
    | _, _ => return none
  | .app (.app (.app (.const ``Eq _) _) lhs) rhs =>
    -- Equations only count inside antecedents: compiler-generated theorems (`congr_simp`,
    -- `DecidableEq` proofs) legitimately conclude `a = a`.
    if !closedEq then return none
    if lhs.consumeMData == rhs.consumeMData then return some true
    if !e.hasFVar && !e.hasMVar && (← autoCloses (mkApp (.const ``Not []) e)) then return some false
    return none
  | .forallE n dom body bi =>
    let domIsProp ← isProp dom
    let td ← if domIsProp then propTruth dom closedEq (fuel - 1) else pure none
    if td == some false then return some true
    withLocalDecl n bi dom fun x => do
      let tb ← propTruth (body.instantiate1 x) closedEq (fuel - 1)
      if tb == some true then return some true
      if tb == some false then
        if td == some true then return some false
        if !domIsProp && (← typeInhabited dom) then return some false
      return none
  | _ => return none

/-- `∀ fv, atom` is closed by `simp` or `omega`: the relation is tautological/degenerate in the
    witness (`x = x`, `0 * x = 0`, `x ≤ x`, `x % 2 < 2`, ...) and so never pins `fv` down. -/
private def trivialInWitness (fv : FVarId) (atom : Expr) : MetaM Bool := do
  autoCloses (← mkForallFVars #[.fvar fv] atom)

/-- Boolean disequality/negation (`x != c`, `!b`, `decide (x ≠ c)`) never constrains a witness. -/
private def isNegBool (e : Expr) : Bool :=
  match e.getAppFn with
  | .const c _ =>
    c == ``bne || c == ``not ||
      (c == ``Decidable.decide && e.getAppNumArgs == 2 &&
        (e.getAppArgs[0]!.isAppOf ``Not || e.getAppArgs[0]!.isAppOf ``Ne))
  | _ => false

/-- Another constructor in place of argument `i` of `lhs` makes the predicate `False`, whatever the arguments at the
    `loose` positions are: the pattern at `i` is a real restriction. `P` with `| 0 => True | n + 1 => True` has no such
    constructor. -/
private def otherPatternRefuted (lhs : Expr) (i : Nat) (loose : Array Nat) : MetaM Bool := do
  let args := lhs.getAppArgs
  let ty ← whnf (← inferType args[i]!)
  let .const typeName us := ty.getAppFn | return false
  let some (.inductInfo info) := (← getEnv).find? typeName | return false
  let mut any := args
  for j in loose do
    any := any.set! j (← mkFreshExprMVar (← inferType args[j]!))
  for ctorName in info.ctors do
    let ctor := mkAppN (.const ctorName us) (ty.getAppArgs.extract 0 info.numParams)
    let refuted ← forallTelescopeReducing (← inferType ctor) fun fields _ => do
      let other := mkAppN lhs.getAppFn (any.set! i (mkAppN ctor fields))
      if !(← isTypeCorrect other) then return false
      return (← whnfProp other).isConstOf ``False
    if refuted then return true
  return false

/-- Open `∃` and `∧` in `e`: `k` gets the witnesses (proofs left out) and the parts between the `∧`. -/
private partial def withParts {α : Type} (e : Expr) (k : Array FVarId → Array Expr → MetaM α) : MetaM α := do
  match e.headBeta.consumeMData with
  | .app (.app (.const ``And _) p) q =>
    withParts p fun ws ps => withParts q fun ws' ps' => k (ws ++ ws') (ps ++ ps')
  | .app (.app (.const ``Exists _) dom) pred =>
    withLocalDeclD `witness dom fun x => do
      let proof ← isProp dom
      withParts (pred.beta #[x]) fun ws ps =>
        if proof then k ws (ps.push dom) else k (ws.push x.fvarId!) ps
  | e => k #[] #[e]

/-- `name` is a predicate or function defined by structural recursion. -/
private def isStructural (env : Environment) (name : Name) : Bool :=
  (Lean.Elab.Structural.eqnInfoExt.find? env name).isSome

/-- In `seen`: recursive predicates and bounded-quantifier implications constrain nothing. -/
private def withoutRecursion : Name := .anonymous

/-- In `seen`: the check runs under a bounded universal quantifier (`∀ j < n, …`), so `loose` witnesses matter. -/
private def inBounded : Name := .num .anonymous 0

/-- The check runs inside the equations of a recursive predicate or under a bounded quantifier. -/
private def inRecursion (seen : Std.HashSet Name) : Bool := seen.any (· matches .num ..)

/-- `e` bounds the quantified variable `idx` by inequality or membership, without mentioning `fv` or `loose`. -/
private partial def isBoundOn (idx fv : FVarId) (loose : Array FVarId) (e : Expr) : Bool :=
  if containsFVar fv e || loose.any (containsFVar · e) then false
  else
    let e := e.headBeta.consumeMData
    if e.isAppOfArity ``And 2 then
      let args := e.getAppArgs
      isBoundOn idx fv loose args[0]! && isBoundOn idx fv loose args[1]!
    else if e.isAppOfArity ``LT.lt 4 || e.isAppOfArity ``LE.le 4 ||
        e.isAppOfArity ``GT.gt 4 || e.isAppOfArity ``GE.ge 4 then
      let args := e.getAppArgs
      let lhs := args[2]!
      let rhs := args[3]!
      (containsFVar idx lhs && !containsFVar idx rhs) || (containsFVar idx rhs && !containsFVar idx lhs)
    else if e.isAppOfArity ``Membership.mem 5 then
      let args := e.getAppArgs
      containsFVar idx args[4]! && !containsFVar idx args[3]!
    else false

/-- Peel one or more non-dependent bounding premises `b₁ → … → bₖ → concl` on `idx`. -/
private partial def peelBounds (idx fv : FVarId) (loose : Array FVarId) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let rec go (cur : Expr) (acc : Option Expr) : MetaM (Option (Expr × Expr)) := do
    let cur := cur.headBeta
    match cur with
    | .forallE _ bnd rest _ =>
      if !rest.hasLooseBVar 0 && (← isProp bnd) && isBoundOn idx fv loose bnd then
        let nextAcc := match acc with
          | none => bnd
          | some prev => mkApp2 (.const ``And []) prev bnd
        go rest (some nextAcc)
      else
        return acc.map (·, cur)
    | _ => return acc.map (·, cur)
  go e none

mutual

/-- The `witnesses` of one block of `∃` that `parts` do not fix without the help of `fv` or of `loose`: such a
    witness can follow any `fv`, as `s` does in `∃ s, v = s`. They are fixed one after the other, each by a part that
    mentions nothing that is not fixed yet. -/
private partial def looseWitnesses (fv : FVarId) (witnesses : Array FVarId) (parts : Array Expr) (fuel : Nat)
    (seen : Std.HashSet Name) (loose : Array FVarId) : MetaM (Array FVarId) := do
  let mut left := witnesses
  for _ in witnesses do
    for w in left do
      let others := (left.filter (· != w)).push fv ++ loose
      let usable := parts.filter fun part => !others.any (containsFVar · part)
      if ← usable.anyM (hasBindingConstraint w · fuel seen #[] #[]) then left := left.filter (· != w)
  return left

/-- Argument `i` of the structurally recursive predicate `name` is constrained by every equation of the predicate
    (an equation with right side `False` has no witness and does not count), without the help of the arguments at the
    positions `loose`. In one equation it is constrained if
    - the right side constrains a variable of the pattern at `i`, where the same argument of a recursive call counts
      as constrained: this is an induction, and the equations without a recursive call are its base, or
    - another constructor at `i` makes the predicate `False` (`otherPatternRefuted`).
    So an argument that is only handed on, or that one base case ignores, is not constrained.
    Only structural recursion: for a coinductive predicate the induction would be wrong. What is assumed is kept in
    `seen` as `name` followed by the loose positions and `i`, which is no definition, so `unfoldProp?` never meets
    it. -/
private partial def recursionConstrains (name : Name) (i : Nat) (loosePos : Array Nat) (fuel : Nat)
    (seen : Std.HashSet Name) : MetaM Bool := do
  let key := Name.num (loosePos.foldl Name.num name) i
  if seen.contains key then return true
  if fuel == 0 then return false
  let some eqns ← getEqnsFor? name | return false
  let mut live := false
  for eqn in eqns do
    let verdict ← forallTelescope (← getConstInfo eqn).type fun _ body => do
      let some (_, lhs, rhs) := body.eq? | return some false
      let args := lhs.getAppArgs
      if !lhs.getAppFn.isConstOf name || args.size ≤ i then return some false
      if (← propTruth rhs false) == some false then return none
      let vars := (Lean.collectFVars {} args[i]!).fvarIds
      let loose := loosePos.flatMap fun j => (Lean.collectFVars {} args[j]!).fvarIds
      let others := args.eraseIdx! i
      for v in vars do
        if !others.any (containsFVar v) then
          if ← hasBindingConstraint v rhs (fuel - 1) (seen.insert key) loose #[] then return some true
      return some (← otherPatternRefuted lhs i loosePos)
    match verdict with
    | some false => return false
    | some true => live := true
    | none => pure ()
  return live

/-- A positive relation must constrain the witness on every disjunctive path. A relation with a `loose` witness
    constrains nothing (`looseWitnesses`). Recursive predicates and bounded quantifiers need this: elsewhere
    `trivialInWitness` sees that `∃ s, v = s` holds for every `v`. Every peeled bounded-quantifier variable in
    `idxs` must participate in the constraining atom so a dummy bound (`∀ _ < n, v = 5`) cannot hide an implication. -/
private partial def hasBindingConstraint (fv : FVarId) (e : Expr)
    (fuel : Nat) (seen : Std.HashSet Name) (loose : Array FVarId) (idxs : Array FVarId) : MetaM Bool := do
  let e := e.headBeta
  let free := !(inRecursion seen && loose.any (containsFVar · e))
  let usesIdxs := idxs.all (containsFVar · e)
  match e with
  | .app (.app (.const ``And _) p) q =>
    if ← hasBindingConstraint fv p fuel seen loose idxs then return true
    hasBindingConstraint fv q fuel seen loose idxs
  | .app (.app (.const ``Or _) p) q =>
    if !(← hasBindingConstraint fv p fuel seen loose idxs) then return false
    hasBindingConstraint fv q fuel seen loose idxs
  | .app (.app (.app (.app (.app (.const ``ite _) _) _) _) t) f =>
    if !(← hasBindingConstraint fv t fuel seen loose idxs) then return false
    hasBindingConstraint fv f fuel seen loose idxs
  | .app (.app (.app (.app (.app (.const ``dite _) _) c) _) t) f =>
    let okT ← withLocalDeclD `hc c fun h => hasBindingConstraint fv (t.beta #[h]) fuel seen loose idxs
    if !okT then return false
    withLocalDeclD `hnc (mkApp (.const ``Not []) c) fun h =>
      hasBindingConstraint fv (f.beta #[h]) fuel seen loose idxs
  | .app (.app (.app (.const ``Eq _) _) lhs) rhs =>
    if isNegBool lhs && rhs.isConstOf ``Bool.true then return false
    if isNegBool rhs && lhs.isConstOf ``Bool.true then return false
    return free && usesIdxs && relates fv lhs rhs && !(← trivialInWitness fv e)
  | .app (.app (.app (.app (.const ``HEq _) _) lhs) _) rhs =>
    return free && usesIdxs && relates fv lhs rhs && !(← trivialInWitness fv e)
  | .app (.app (.app (.app (.app (.const ``Membership.mem _) _) _) _) collection) member =>
    return free && usesIdxs && relates fv collection member && !(← trivialInWitness fv e)
  | .app (.app (.const ``Iff _) lhs) rhs =>
    -- A proposition witness can itself be defined by an equivalence.
    return free && usesIdxs && lhs != rhs && (lhs == .fvar fv || rhs == .fvar fv)
  | .app (.app (.app (.app (.const ``LE.le _) _) _) lhs) rhs
  | .app (.app (.app (.app (.const ``LT.lt _) _) _) lhs) rhs
  | .app (.app (.app (.app (.const ``GE.ge _) _) _) lhs) rhs
  | .app (.app (.app (.app (.const ``GT.gt _) _) _) lhs) rhs =>
    return free && usesIdxs && relates fv lhs rhs &&
      (if containsFVar fv lhs then !lhs.isFVar || containsFVar fv rhs else !rhs.isFVar) &&
      !(← trivialInWitness fv e)
  | .app (.const ``Not _) _ | .app (.app (.app (.const ``Ne _) _) _) _ => return false
  | .forallE n dom body bi =>
    -- A bounded universal can constrain a collection by imposing a non-tautological property on its members.
    if dom.isAppOfArity ``Membership.mem 5 then
      let args := dom.getAppArgs
      if containsFVar fv args[3]! && (body.find? (· == args[4]!)).isSome then
        return free && usesIdxs && !(← trivialInWitness fv e)
    -- Implication `P → Q` (non-dependent Prop premise): the witness may be vacuously chosen to
    -- falsify `P`, so occurrences inside either side never count as constraining it.
    if !body.hasLooseBVar 0 && (← isProp dom) then return false
    withLocalDecl n bi dom fun x => do
      let inst := body.instantiate1 x
      if !(← isProp dom) && !seen.contains withoutRecursion then
        if let some (bnd, concl) ← peelBounds x.fvarId! fv loose inst then
          let emptyRange ← autoCloses (← mkForallFVars #[x] (mkApp (.const ``Not []) bnd))
          if !emptyRange then
            return ← hasBindingConstraint fv concl fuel (seen.insert inBounded) loose (idxs.push x.fvarId!)
          return false
      hasBindingConstraint fv inst fuel seen loose idxs
  | .app (.app (.const ``Exists _) dom) p =>
    let plain (seen : Std.HashSet Name) := withLocalDeclD `witness dom fun x =>
      hasBindingConstraint fv (p.beta #[x]) fuel seen loose idxs
    if seen.contains withoutRecursion then return ← plain seen
    -- First without any recursive predicate or bounded quantifier. Only if that finds nothing, `looseWitnesses` matters.
    if !inRecursion seen then
      if ← plain (seen.insert withoutRecursion) then return true
    withParts e fun witnesses parts => do
      let loose := loose ++ (← looseWitnesses fv witnesses parts fuel seen loose)
      parts.anyM (hasBindingConstraint fv · fuel seen loose idxs)
  | .letE _ _ val body _ => hasBindingConstraint fv (body.instantiate1 val) fuel seen loose idxs
  | .mdata _ body => hasBindingConstraint fv body fuel seen loose idxs
  | _ =>
    if let .const name _ := e.getAppFn then
      if isStructural (← getEnv) name && (← isProp e) then
        if seen.contains withoutRecursion || !usesIdxs then return false
        -- The witness itself must be the argument, and nowhere else in the call: `P x x` can hold for every `x`.
        let args := e.getAppArgs
        let some i := args.findIdx? (·.consumeMData == .fvar fv) | return false
        if (args.eraseIdx! i).any (containsFVar fv) then return false
        let loosePos := (Array.range args.size).filter fun j => loose.any (containsFVar · args[j]!)
        return ← recursionConstrains name i loosePos fuel seen
    if let some (body, seen) ← unfoldProp? e fuel seen then
      return ← hasBindingConstraint fv body (fuel - 1) seen loose idxs
    if !e.getAppArgs.any (containsFVar fv) then return false
    if !free || !usesIdxs then return false
    match e.getAppFn with
    | .fvar _ => isProp e
    | .const name _ =>
      let some (.inductInfo _) := (← getEnv).find? name | return false
      if !(← isProp e) then return false
      return !(← trivialInWitness fv e)
    | _ => return false

end

/-- How a finding of the rule that `reviewed` can waive is named. -/
private def unconstrainedRule : String := "UNCONSTRAINED existential binder"

/-- Walk a proposition under binders and collect warnings for suspicious existentials. -/
private partial def scanExpr (thmName : Name) (e : Expr) (fuel : Nat := 8)
    (seen : Std.HashSet Name := {}) : MetaM (Array String) := do
  let e := e.headBeta
  match e with
  | .mdata _ body => scanExpr thmName body fuel seen
  | .letE _ _ val body _ => scanExpr thmName (body.instantiate1 val) fuel seen
  | .forallE n dom body bi =>
    withLocalDecl n bi dom fun fvar =>
      scanExpr thmName (body.instantiate1 fvar) fuel seen
  | .app (.app (.const ``And _) p) q
  | .app (.app (.const ``Or _) p) q
  | .app (.app (.const ``Iff _) p) q =>
    return (← scanExpr thmName p fuel seen) ++ (← scanExpr thmName q fuel seen)
  | .app (.app (.app (.const ``Eq _) ty) lhs) rhs =>
    if ty.isProp then
      return (← scanExpr thmName lhs fuel seen) ++ (← scanExpr thmName rhs fuel seen)
    else return #[]
  | .app (.app (.app (.app (.const ``HEq _) tyL) lhs) tyR) rhs =>
    if tyL.isProp && tyR.isProp then
      return (← scanExpr thmName lhs fuel seen) ++ (← scanExpr thmName rhs fuel seen)
    else return #[]
  | .app (.app (.app (.app (.app (.const ``ite _) _) _) _) t) f =>
    return (← scanExpr thmName t fuel seen) ++ (← scanExpr thmName f fuel seen)
  | .app (.app (.app (.app (.app (.const ``dite _) _) c) _) t) f =>
    let wt ← withLocalDeclD `hc c fun h => scanExpr thmName (t.beta #[h]) fuel seen
    let wf ← withLocalDeclD `hnc (mkApp (.const ``Not []) c) fun h => scanExpr thmName (f.beta #[h]) fuel seen
    return wt ++ wf
  | .app (.const ``Not _) p => scanExpr thmName p fuel seen
  | .app (.app (.const ``Exists _) dom) pred =>
    let (n, bi) := match pred with
      | .lam n _ _ bi => (n, bi)
      | _ => (`witness, BinderInfo.default)
    withLocalDecl n bi dom fun fvar => do
      let instBody := pred.beta #[fvar]
      let fv := fvar.fvarId!
      let mut warns : Array String := #[]
      if ← isProp dom then
        if ← isPropConst dom ``True then
          warns := warns.push s!"{thmName}: UNUSED existential binder `{n}`"
        else if !dom.hasFVar && !dom.hasMVar && (← autoCloses dom) then
          if !containsFVar fv instBody then
            -- Unused proof binder whose closed domain is itself a tautology (`0 = 0`, `1 ≠ 0`).
            warns := warns.push s!"{thmName}: TAUTOLOGICAL proof binder `{n}` (closed domain is trivially true)"
          else if ← autoCloses (← mkForallFVars #[fvar] instBody) then
            -- `∃ h : 0 = 0, h = h`: the closed domain and the body are trivially true.
            warns := warns.push
              s!"{thmName}: TAUTOLOGICAL proof existential `{n}` (closed domain and body are trivially true)"
        return warns ++ (← scanExpr thmName dom fuel seen) ++ (← scanExpr thmName instBody fuel seen)
      if !containsFVar fv instBody then
        warns := warns.push s!"{thmName}: UNUSED existential binder `{n}`"
      else
        -- Two separate checks: a `reviewed` name drops the first, never the second.
        if !(← hasBindingConstraint fv instBody 8 {} #[] #[]) then
          warns := warns.push s!"{thmName}: {unconstrainedRule} `{n}` (no binding relation)"
        if ← trivialInWitness fv instBody then
          warns := warns.push s!"{thmName}: TAUTOLOGICAL existential binder `{n}` (body holds for all values)"
      return warns ++ (← scanExpr thmName instBody fuel seen)
  | _ =>
    if let some (body, seen) ← unfoldProp? e fuel seen then
      scanExpr thmName body (fuel - 1) seen
    else
      return #[]

/-- Statement-level vacuity (v5): walk the leading `∀`/`→` telescope of a theorem statement and
    flag (1) a `False` antecedent, (2) a trivially false antecedent (`propTruth`: `¬ True`,
    `False ∧ _`, `∀ _ : Unit, False`, a closed refutable equation, …) or any closed antecedent
    refutable by `simp`/`omega` (both unless the statement is a negation, i.e. concludes
    `False`), (3) a trivially true conclusion (`True`, `True ∨ _`, `p ↔ p`, …), and (4) a
    conclusion repeating one of its own Prop hypotheses (`P → P`), also up to head-normalizing
    both through definitions when they are a bare proposition variable (`IdP p → p`). Every
    check sees through plain and `@[irreducible]` definitions (`whnfProp`). -/
private partial def vacuityIssues (thmName : Name) (e : Expr) : MetaM (Array String) := do
  let rec go (e : Expr) (hyps : Array Expr) : MetaM (Array String) := do
    match e with
    | .mdata _ b => go b hyps
    | .forallE n dom body bi =>
      withLocalDecl n bi dom fun x => do
        let isPropDom ← isProp dom
        go (body.instantiate1 x) (if isPropDom then hyps.push dom else hyps)
    | concl =>
      let mut warns : Array String := #[]
      let concludesFalse := (← isPropConst concl ``False) || (← propTruth concl false) == some false
      for h in hyps do
        if ← isPropConst h ``False then
          warns := warns.push s!"{thmName}: VACUOUS statement (`False` antecedent)"
        else if concludesFalse then
          pure ()
        else if (← propTruth h true) == some false then
          warns := warns.push s!"{thmName}: VACUOUS statement (antecedent `{← ppExpr h}` is trivially false)"
        else if !h.hasFVar && !h.hasMVar && (← autoCloses (mkApp (.const ``Not []) h)) then
          warns := warns.push s!"{thmName}: VACUOUS statement (closed antecedent `{h}` is refutable)"
      if ← isPropConst concl ``True then
        warns := warns.push s!"{thmName}: TRIVIAL statement (conclusion is `True`)"
      else if (← propTruth concl false) == some true then
        warns := warns.push s!"{thmName}: TRIVIAL statement (conclusion `{← ppExpr concl}` is trivially true)"
      else
        -- Up to definitions, only a bare proposition VARIABLE counts (`IdP p → p`): definitional
        -- intro/elim lemmas (`(h : MemBelowSpOr a b W) : memEqOutside …`) are legitimate API.
        let cw ← whnfProp concl
        let mut taut := false
        for h in hyps do
          if !taut && (h.consumeMData == concl.consumeMData || (cw.isFVar && (← whnfProp h) == cw)) then
            taut := true
        if taut then
          warns := warns.push s!"{thmName}: TAUTOLOGICAL statement (conclusion repeats a hypothesis, `P → P`)"
      return warns
  go e #[]

/-- Full v4 statement scan: statement-level vacuity plus existential hygiene (`scanExpr`). -/
private def scanStatement (thmName : Name) (e : Expr) : MetaM (Array String) := do
  return (← vacuityIssues thmName e) ++ (← scanExpr thmName e)

/-- Walk exactly the declaration dependencies used by `Lean.collectAxioms`.
    Commit visited constants only after the whole reachable graph passes. In particular,
    an inductive/constructor cycle cannot publish a clean entry before a back edge is checked. -/
private def auditAxioms (env : Environment) (root : Name) (clean : Std.HashSet Name) :
    List Name × Std.HashSet Name := Id.run do
  let allowed : Std.HashSet Name := Std.HashSet.ofList [`propext, `Classical.choice, `Quot.sound]
  let mut pending := #[root]
  let mut visited : Std.HashSet Name := {}
  let mut extra : NameSet := {}
  while !pending.isEmpty do
    let c := pending.back!
    pending := pending.pop
    if clean.contains c || visited.contains c then continue
    visited := visited.insert c
    if let some axs := (exportedAxiomsExt.getState (asyncMode := .mainOnly) env).find? env c then
      for ax in axs do
        if !allowed.contains ax then extra := extra.insert ax
      continue
    let mut exprs : Array Expr := #[]
    match env.checked.get.find? c with
    | some (.axiomInfo v) =>
      if !allowed.contains c then extra := extra.insert c
      exprs := #[v.type]
    | some (.defnInfo v) => exprs := #[v.type, v.value]
    | some (.thmInfo v) => exprs := #[v.type, v.value]
    | some (.opaqueInfo v) => exprs := #[v.type, v.value]
    | some (.quotInfo _) => pure ()
    | some (.inductInfo v) =>
      exprs := #[v.type]
      pending := pending ++ v.ctors.toArray
    | some (.ctorInfo v) => exprs := #[v.type]
    | some (.recInfo v) => exprs := #[v.type]
    | none => pure ()
    for e in exprs do
      pending := pending ++ e.getUsedConstants
  let disallowed := (extra.toArray.qsort Name.lt).toList
  let clean := if disallowed.isEmpty then visited.fold (fun acc c => acc.insert c) clean else clean
  return (disallowed, clean)

/-- Audit all prefixes with one constant fold and one shared clean dependency cache: over the current
    module's own constants (`env.constants.map₂`) when `localOnly`, else over the whole environment. -/
private def auditPrefixes (localOnly : Bool) (prefixes : List String) (allowEmpty : Bool)
    (reviewed : List Name := []) : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let prefixes := prefixes.toArray
  let init := Array.replicate prefixes.size (#[] : Array (Name × Name × Expr))
  let step : Array (Array (Name × Name × Expr)) → Name → ConstantInfo → Array (Array (Name × Name × Expr)) :=
    fun buckets n info => Id.run do
      let .thmInfo val := info | return buckets
      let userName := (Lean.privateToUserName? n).getD n
      let userString := userName.toString
      let mut buckets := buckets
      for i in [:prefixes.size] do
        if userString.startsWith prefixes[i]! then
          buckets := buckets.modify i (·.push (n, userName, val.type))
      return buckets
  let buckets := if localOnly then env.constants.map₂.foldl step init else env.constants.fold step init
  let mut clean : Std.HashSet Name := {}
  -- The `reviewed` names that did have a finding to waive.
  let mut waived : NameSet := {}
  for i in [:prefixes.size] do
    let nsPrefix := prefixes[i]!
    let bucket := buckets[i]!
    let checked := bucket.size
    let mut issues : Array String := #[]
    for (n, userName, type) in bucket do
      let (extra, nextClean) := auditAxioms env n clean
      clean := nextClean
      if !extra.isEmpty then
        issues := issues.push s!"{n}: DISALLOWED AXIOMS {extra}"
      -- Fresh heartbeat budget per theorem: the audit is cumulative over thousands of theorems.
      let hb ← IO.getNumHeartbeats
      let w ← withTheReader Core.Context (fun c => { c with initHeartbeats := hb })
        (scanStatement userName type)
      if reviewed.contains userName then
        let (skip, keep) := w.partition fun msg => (msg.splitOn s!": {unconstrainedRule} ").length > 1
        if !skip.isEmpty then waived := waived.insert userName
        issues := issues ++ keep
      else
        issues := issues ++ w
    if checked == 0 && !allowEmpty then
      throwError (s!"Statement hygiene audit: 0 theorems matched prefix `{nsPrefix}` " ++
        "(stale/empty namespace? pass allowEmpty := true to silence).")
    if !issues.isEmpty then
      throwError ("Statement hygiene / axiom audit FAILED:\n" ++ String.intercalate "\n" issues.toList)
    IO.println (s!"[Hygiene & Axiom Audit PASSED] {checked} theorems under `{nsPrefix}`: " ++
      (if reviewed.isEmpty then "0 unconstrained existentials" else
        "no unconstrained existential outside the reviewed names") ++
      ", strictly [propext, Classical.choice, Quot.sound].")
  let stale := reviewed.filter (!waived.contains ·)
  if !stale.isEmpty then
    throwError (s!"Statement hygiene audit: reviewed names {stale} have no unconstrained existential under " ++
      s!"{prefixes.toList} (stale or misspelled): remove them.")
  if !reviewed.isEmpty then
    IO.println s!"[Hygiene] unconstrained-existential rule waived for reviewed names: {reviewed}"

/-- Audit all prefixes with one environment fold and one shared clean dependency cache.
    Prefix order, overlapping prefixes, private user names, and diagnostics follow `auditNamespace`. -/
def auditNamespaces (prefixes : List String) (allowEmpty : Bool := false) (reviewed : List Name := []) :
    MetaM Unit :=
  auditPrefixes false prefixes allowEmpty reviewed

/-- `auditNamespace` restricted to theorems declared in the current module: folds only the module-local
    constants, never the imported environment. Theorems under `nsPrefix` from imported modules are not
    audited, so use `auditNamespace` for prefixes that span modules. -/
def auditCurrentModule (nsPrefix : String) (allowEmpty : Bool := false) : MetaM Unit :=
  auditPrefixes true [nsPrefix] allowEmpty

/-- Audit every `thmInfo` constant (public and private) whose user name starts with `nsPrefix`
    for vacuous/unused existentials and non-standard axioms (outside the three standard axioms).
    Throws an error if any violation is found.

    `reviewed` lists theorems (by user name) that a person has checked: their witnesses are constrained, in a way
    the unconstrained-existential rule cannot see (for example through well-founded recursion or a general
    implication). That one rule is skipped for them; axioms and all other rules still apply. A listed name without
    such a finding is an error, so the list cannot go stale. Say at the call why each witness is constrained. -/
def auditNamespace (nsPrefix : String) (allowEmpty : Bool := false) (reviewed : List Name := []) : MetaM Unit :=
  auditNamespaces [nsPrefix] allowEmpty reviewed

/-! ### 2. Witness-Structure Field-Linkage Audit (`auditRecordLinkage` & `auditWitnessStructures`) -/

/-- Check whether constant `target` appears anywhere in expression `e`. -/
private def mentionsConst (target : Name) (e : Expr) : Bool :=
  (e.find? (fun sub => match sub with
    | .const c _ => c == target
    | .proj s _ _ => s == target
    | _ => false)).isSome

/-- Retrieve all field names of a Lean structure `structName`, throwing if not a structure. -/
private def getStructFields (structName : Name) : MetaM (Array Name) := do
  let env ← getEnv
  if !Lean.isStructure env structName then
    throwError s!"[Witness Audit] `{structName}` is not a structure in the current environment."
  return Lean.getStructureFieldsFlattened env structName (includeSubobjectFields := false)

/-- Strip up to `n` leading lambda binders and return `(numStripped, body)`. -/
private def stripLambdas : Nat → Expr → Nat × Expr
  | 0, e => (0, e)
  | n + 1, .lam _ _ body _ =>
    let (k, b) := stripLambdas n body
    (k + 1, b)
  | _, e => (0, e)

/-- Names of auto-generated structure eliminators/recursors that must not be unfolded
    when collecting referenced fields (since `casesOn` projects every field in its own body). -/
private def isStructEliminator (structName cName : Name) : Bool :=
  cName == structName ++ `casesOn ||
  cName == structName ++ `rec ||
  cName == structName ++ `recOn ||
  cName == structName ++ `below ||
  cName == structName ++ `brecOn ||
  cName == structName ++ `noConfusion ||
  cName == structName ++ `noConfusionType ||
  cName == structName ++ `ctorIdx

/-- Collect all fields of `structName` that are projected or referenced in `e`
    (via `.proj structName idx _`, projection constant `structName ++ field`,
     `casesOn`/`rec`/`recOn` destructuring binders that are actually used in the branch body,
     or transitively inside helper definitions whose type/value mentions `structName`). -/
private partial def collectReferencedFields
    (env : Environment) (structName : Name) (fields : Array Name)
    (e : Expr) (fuel : Nat) (visited : Std.HashSet Name)
    (acc : Std.HashSet Name) : Std.HashSet Name :=
  let rec go (e : Expr) (fuel : Nat) (visited : Std.HashSet Name)
      (acc : Std.HashSet Name) : Std.HashSet Name :=
    match e with
    | .proj sName idx inner =>
      let acc := if sName == structName then
          if h : idx < fields.size then acc.insert (fields[idx]'h) else acc
        else acc
      go inner fuel visited acc
    | .const cName _ => Id.run do
      let mut acc := acc
      let mut isProjConst := false
      for f in fields do
        if cName == structName ++ f then
          acc := acc.insert f
          isProjConst := true
      if !isProjConst && !isStructEliminator structName cName && !Lean.Meta.isMatcherCore env cName &&
          fuel > 0 && !visited.contains cName then
        if let some (.defnInfo dval) := env.find? cName then
          if mentionsConst structName dval.type || mentionsConst structName dval.value then
            acc := go dval.value (fuel - 1) (visited.insert cName) acc
      return acc
    | .app _ _ => Id.run do
      let fn := e.getAppFn
      let args := e.getAppArgs
      let mut acc := acc
      -- Check `structName.casesOn` / `structName.rec` / `structName.recOn` destructuring
      if let .const cName _ := fn then
        if cName == structName ++ `casesOn || cName == structName ++ `rec || cName == structName ++ `recOn then
          for arg in args do
            let (k, body) := stripLambdas fields.size arg
            if k == fields.size then
              for i in [:fields.size] do
                if h : i < fields.size then
                  if body.hasLooseBVar (fields.size - 1 - i) then
                    acc := acc.insert (fields[i]'h)
        -- Check single-structure `match` / `let ⟨...⟩ := r` auxiliary matcher
        else if let some (.defnInfo dval) := env.find? cName then
          if Lean.Meta.isMatcherCore env cName && mentionsConst structName dval.type then
            for arg in args do
              let (k, body) := stripLambdas fields.size arg
              if k == fields.size then
                for i in [:fields.size] do
                  if h : i < fields.size then
                    if body.hasLooseBVar (fields.size - 1 - i) then
                      acc := acc.insert (fields[i]'h)
      acc := go fn fuel visited acc
      for arg in args do
        acc := go arg fuel visited acc
      return acc
    | .lam _ dom body _ =>
      let acc := go dom fuel visited acc
      go body fuel visited acc
    | .forallE _ dom body _ =>
      let acc := go dom fuel visited acc
      go body fuel visited acc
    | .letE _ ty val body _ =>
      let acc := go ty fuel visited acc
      let acc := go val fuel visited acc
      go body fuel visited acc
    | .mdata _ inner => go inner fuel visited acc
    | _ => acc
  go e fuel visited acc

/-- Extract the expression to inspect for a validator constant (`defnInfo` → value, `thmInfo` → type). -/
private def getValidatorExpr (validatorName : Name) : MetaM Expr := do
  let env ← getEnv
  match env.find? validatorName with
  | some (.defnInfo d) => return d.value
  | some (.thmInfo t)  => return t.type
  | some (.opaqueInfo o) => return o.value
  | some _ =>
    throwError s!"[Record Linkage Audit] `{validatorName}` is neither a definition nor a theorem."
  | none =>
    throwError s!"[Record Linkage Audit] Constant `{validatorName}` not found in environment."

/-- Return the list of non-exempt fields of structure `structName` that are never
    projected or referenced in `validatorName`. -/
def checkRecordLinkage (structName : Name) (validatorName : Name)
    (exemptFields : List Name := []) : MetaM (List Name) := do
  let env ← getEnv
  let fields ← getStructFields structName
  let expr ← getValidatorExpr validatorName
  let used := collectReferencedFields env structName fields expr 8
    (Std.HashSet.ofList [validatorName]) {}
  let exempt : Std.HashSet Name := Std.HashSet.ofList exemptFields
  let mut missing : Array Name := #[]
  for f in fields do
    if !exempt.contains f && !used.contains f then
      missing := missing.push f
  return missing.toList

/-- Verifies that every non-exempt field of witness structure `structName` is actually
    projected/referenced in `validatorName` (e.g. `SettleRecord.linkedToChain` or
    `SettleRecord.valid`). Fails the build immediately if any field is forgotten. -/
def auditRecordLinkage (structName : Name) (validatorName : Name)
    (exemptFields : List Name := []) : MetaM Unit := do
  let missing ← checkRecordLinkage structName validatorName exemptFields
  if !missing.isEmpty then
    throwError s!"[Record Linkage Audit FAILED] `{validatorName}` never references field(s) {missing} of `{structName}`!"
  IO.println s!"[Record Linkage Audit PASSED] `{validatorName}` references all non-exempt fields of `{structName}`."

/-- Verifies that across a list of validator predicates/theorems `validatorNames`
    (e.g. `[``SettleRecord.valid, ``SettleRecord.linkedToChain]`), every non-exempt field
    of `structName` is projected/referenced by at least one validator. -/
def auditRecordLinkageMulti (structName : Name) (validatorNames : List Name)
    (exemptFields : List Name := []) : MetaM Unit := do
  let env ← getEnv
  let fields ← getStructFields structName
  let mut used : Std.HashSet Name := {}
  for vName in validatorNames do
    let expr ← getValidatorExpr vName
    used := collectReferencedFields env structName fields expr 8
      (Std.HashSet.ofList [vName]) used
  let exempt : Std.HashSet Name := Std.HashSet.ofList exemptFields
  let mut missing : Array Name := #[]
  for f in fields do
    if !exempt.contains f && !used.contains f then
      missing := missing.push f
  if !missing.isEmpty then
    throwError s!"[Record Linkage Audit FAILED] Validators {validatorNames} never reference field(s) {missing} of `{structName}`!"
  IO.println s!"[Record Linkage Audit PASSED] Validators {validatorNames} cover all non-exempt fields of `{structName}`."

/-- Check whether binder domain type `dom` is `S`, `List S`, or `Option S` for some `S ∈ structNames`. -/
private def matchWitnessDomain (structNames : List Name) (dom : Expr) : Option Name :=
  let fn := dom.getAppFn
  let args := dom.getAppArgs
  match fn with
  | .const c _ =>
    if structNames.contains c then some c
    else if (c == ``List || c == ``Option || c == ``Array) && args.size == 1 then
      match args[0]!.getAppFn with
      | .const inner _ => if structNames.contains inner then some inner else none
      | _ => none
    else none
  | _ => none

/-- Walk theorem type `e` under binders; whenever an existential `∃ x : S` (or `List S` /
    `Option S` / `Array S`) is encountered for `S ∈ structNames`, verify that every non-exempt
    field of `S` is projected/referenced inside the existential body. -/
private partial def scanWitnessExpr (env : Environment) (thmName : Name)
    (structFields : Std.HashMap Name (Array Name))
    (exemptMap : Std.HashMap Name (Std.HashSet Name))
    (structNames : List Name) (e : Expr) : MetaM (Array String) := do
  match e with
  | .forallE n dom body bi =>
    withLocalDecl n bi dom fun fvar =>
      scanWitnessExpr env thmName structFields exemptMap structNames (body.instantiate1 fvar)
  | .app (.app (.const ``And _) p) q =>
    return (← scanWitnessExpr env thmName structFields exemptMap structNames p) ++
           (← scanWitnessExpr env thmName structFields exemptMap structNames q)
  | .app (.app (.const ``Or _) p) q =>
    return (← scanWitnessExpr env thmName structFields exemptMap structNames p) ++
           (← scanWitnessExpr env thmName structFields exemptMap structNames q)
  | .app (.app (.const ``Exists _) dom) pred =>
    let (n, bi) := match pred with
      | .lam n _ _ bi => (n, bi)
      | _ => (`witness, BinderInfo.default)
    withLocalDecl n bi dom fun fvar => do
      let instBody := pred.beta #[fvar]
      let mut issues : Array String := #[]
      if let some sName := matchWitnessDomain structNames dom then
        let fields := structFields.getD sName #[]
        let exempt := exemptMap.getD sName {}
        let used := collectReferencedFields env sName fields instBody 8 {} {}
        let mut missing : Array Name := #[]
        for f in fields do
          if !exempt.contains f && !used.contains f then
            missing := missing.push f
        if !missing.isEmpty then
          issues := issues.push
            s!"{thmName}: existential `{n}` of witness `{sName}` never references field(s) {missing.toList}"
      let sub ← scanWitnessExpr env thmName structFields exemptMap structNames instBody
      return issues ++ sub
  | _ => return #[]

/-- Scans every theorem in `nsPrefix` whose type existentially quantifies a witness structure
    `S ∈ structNames` (or `List S` / `Option S` / `Array S`), and fails the build if any
    non-exempt field of `S` is never projected/referenced in the existential body (transitively
    through any called validator/helper predicates mentioning `S`). -/
def auditWitnessStructures (nsPrefix : String) (structNames : List Name)
    (exemptFields : List (Name × List Name) := []) : MetaM Unit := do
  let env ← getEnv
  let mut structFields : Std.HashMap Name (Array Name) := {}
  for sName in structNames do
    let fs ← getStructFields sName
    structFields := structFields.insert sName fs
  let mut exemptMap : Std.HashMap Name (Std.HashSet Name) := {}
  for (sName, ex) in exemptFields do
    exemptMap := exemptMap.insert sName (Std.HashSet.ofList ex)
  let mut checked : Nat := 0
  let mut issues : Array String := #[]
  for (n, info) in env.constants.fold (init := #[]) (fun acc n info => acc.push (n, info)) do
    let userName := (Lean.privateToUserName? n).getD n
    if userName.toString.startsWith nsPrefix then
      if let .thmInfo val := info then
        checked := checked + 1
        let w ← scanWitnessExpr env userName structFields exemptMap structNames val.type
        issues := issues ++ w
  if !issues.isEmpty then
    throwError ("Witness-structure field-linkage audit FAILED:\n" ++ String.intercalate "\n" issues.toList)
  IO.println s!"[Witness-Structure Audit PASSED] {checked} theorems under `{nsPrefix}` checked against {structNames}: 0 unlinked witness fields."

/-! ### 3. Unit tests for `scanExpr` / `auditNamespace` (run at build time) -/

section Tests
open Lean Elab Command Term

/-- Plain (semireducible, non-`simp`) definitions hiding `False` / `True`. -/
private def HygFal : Prop := False
private def HygTru : Prop := True

private def scanStx (stx : Syntax) : TermElabM (Array String) := do
  let e ← elabTerm stx (some (mkSort Level.zero))
  synthesizeSyntheticMVarsNoPostponing
  scanStatement `hygieneTest (← instantiateMVars e)

private def expectRejected (label : String) (stx : Syntax) : TermElabM Unit := do
  if (← scanStx stx).isEmpty then throwError "Hygiene REGRESSION: `{label}` was accepted but is vacuous"

/-- The alarm must be about the witness that is called `v`. -/
private def expectUnconstrained (label : String) (stx : Syntax) : TermElabM Unit := do
  unless (← scanStx stx).any fun w => (w.splitOn s!"{unconstrainedRule} `v`").length > 1 do
    throwError "Hygiene REGRESSION: `{label}` was accepted but the witness is free"

private def expectAccepted (label : String) (stx : Syntax) : TermElabM Unit := do
  let w ← scanStx stx
  unless w.isEmpty do throwError "Hygiene FALSE POSITIVE on `{label}`: {w}"

#eval show CommandElabM Unit from liftTermElabM do
  -- REJECTS
  expectRejected "impl-guarded UInt64" (← `(∃ x : UInt64, x ≥ 10 → x ≥ 5))
  expectRejected "bne" (← `(∃ x : Nat, x != 0))
  expectRejected "ne" (← `(∃ x : Nat, x ≠ 0))
  expectRejected "0*x=0" (← `(∃ x : Nat, 0 * x = 0))
  expectRejected "x=x" (← `(∃ x : Nat, x = x))
  expectRejected "x≤x" (← `(∃ x : Nat, x ≤ x))
  expectRejected "True" (← `(∃ _x : Nat, True))
  expectRejected "toNat guard" (← `(∃ mkt : UInt64, mkt.toNat ≥ 100 → True))
  expectRejected "SpanValid guard"
    (← `(∀ (SpanValid : Nat → Nat → Prop) (dataPtr : Nat → Nat) (sz : Nat),
          ∃ mkt : Nat, SpanValid (dataPtr mkt) sz → sz = dataPtr mkt))
  expectRejected "impl then eq" (← `(∀ p : Prop, ∃ x : Nat, p → x = 5))
  -- H1: arithmetic tautologies that `simp` cannot close but `omega` can
  expectRejected "x%2<2" (← `(∃ x : Nat, x % 2 < 2))
  expectRejected "x/2≤x" (← `(∃ x : Nat, x / 2 ≤ x))
  expectRejected "x=0 ∨ x%2<2" (← `(∃ x : Nat, x = 0 ∨ x % 2 < 2))
  -- H2: unused proof binder over a closed tautology
  expectRejected "proof 0=0" (← `(∃ _h : (0 : Nat) = 0, True))
  expectRejected "proof 1≠0" (← `(∃ _h : (1 : Nat) ≠ 0, True))
  expectRejected "proof 0=0 body" (← `(∃ _h : (0 : Nat) = 0, (0 : Nat) = 0))
  -- vacuous statements, trivial proof existentials, `HEq`
  expectRejected "False antecedent" (← `(False → (1 : Nat) = 2))
  expectRejected "closed refutable antecedent" (← `((1 : Nat) = 0 → (5 : Nat) = 6))
  expectRejected "True conclusion" (← `(∀ _h : True, True))
  expectRejected "P → P" (← `(∀ P : Prop, P → P))
  expectRejected "dependent P → P" (← `(∀ (f : Nat → Nat) (n : Nat), f n = 3 → f n = 3))
  expectRejected "proof ∃ h : 0=0, h=h" (← `(∃ h : (0 : Nat) = 0, h = h))
  expectRejected "HEq x x" (← `(∃ x : Nat, HEq x x))
  expectRejected "∃ inside Prop HEq" (← `(HEq (∃ _x : Nat, True) True))
  -- `False` / `True` hidden behind a plain `def`
  expectRejected "def False antecedent" (← `(HygFal → (1 : Nat) = 2))
  expectRejected "def True proof domain" (← `(∃ _h : HygTru, (1 : Nat) = 1))
  expectRejected "def True conclusion" (← `(∀ n : Nat, n = 0 → HygTru))
  -- ACCEPTS
  expectAccepted "open antecedent" (← `(∀ n : Nat, n = 0 → n + 1 = 1))
  expectAccepted "negation" (← `(¬ ((1 : Nat) = 0)))
  expectAccepted "negation as implication" (← `((1 : Nat) = 0 → False))
  expectAccepted "negation through a def" (← `((1 : Nat) = 0 → HygFal))
  expectAccepted "conjunction intro" (← `(∀ P Q : Prop, P → Q → P ∧ Q))
  expectAccepted "HEq pin" (← `(∀ y : Nat, ∃ x : Nat, HEq x y))
  expectAccepted "proof ∃ with genuine body" (← `(∀ f : (0 : Nat) < 1 → Nat, ∃ h : (0 : Nat) < 1, f h = 5))
  expectAccepted "x%2=1" (← `(∃ x : Nat, x % 2 = 1))
  expectAccepted "x%4<2" (← `(∃ x : Nat, x % 4 < 2))
  expectAccepted "genuine proof binder" (← `(∀ P Q : Prop, ∃ _h : P, Q))
  expectAccepted "genuine precondition" (← `(∀ n : Nat, ∃ _h : 0 < n, n ≠ 0))
  expectAccepted "bound existential"
    (← `(∀ (f : Nat → Nat → Option Nat) (SpanValid : Nat → Nat → Prop) (input s sz : Nat),
          ∃ mkt, f input s = some mkt ∧ (SpanValid mkt sz → sz = 0)))
  expectAccepted "eq pin" (← `(∃ x : Nat, x = 5))
  expectAccepted "eq pin rhs expr" (← `(∀ n : Nat, ∃ x : Nat, x = n + 1 ∧ (n > 0 → x > 1)))
  expectAccepted "strict bound" (← `(∀ n : Nat, ∃ x : Nat, x * 2 < n))
  expectAccepted "bounded forall"
    (← `(∀ n : Nat, ∃ xs : List Nat, xs.length = n ∧ ∀ y ∈ xs, y = 0))

-- Recursive predicates (lean-svm#223). The first three constrain their arguments, the others do not.
-- They live only in a temporary environment: their equations would be findings in every later audit.
set_option hygiene false in
#eval show CommandElabM Unit from withoutModifyingEnv do
  let fixtures : List (CommandElabM (TSyntax `command)) := [
    `(command| def HygSums : Nat → List Nat → Nat → Prop
        | s, [], t => s = t
        | s, x :: xs, t => HygSums (s + x) xs t),
    -- One answer per offer. The answers are constrained by their number alone in the base case.
    `(command| def HygAnswers : Nat → List Nat → List Nat → Nat → Prop
        | s, [], [], s' => s' = s
        | s, o :: os, a :: as, s' => ∃ mid, mid = s + o + a ∧ HygAnswers mid os as s'
        | _, _, _, _ => False),
    `(command| def HygSwapTied : List Nat → Nat → Nat → Prop
        | [], v, w => v = 3 ∧ w = 4
        | _ :: xs, v, w => HygSwapTied xs w v),
    `(command| def HygIgnores : List Nat → Nat → Prop
        | [], _ => True
        | x :: xs, v => x = 1 ∧ HygIgnores xs v),
    `(command| def HygBaseIgnores : List Nat → Nat → Prop
        | [], _ => True
        | x :: xs, v => v = x ∧ HygBaseIgnores xs v),
    `(command| def HygStepIgnores : List Nat → Nat → Prop
        | [], v => v = 3
        | [_], _ => True
        | _ :: xs, v => HygStepIgnores xs v),
    `(command| def HygOneSide : List Nat → Nat → Prop
        | [], v => v = 3
        | x :: xs, v => x = 1 ∨ HygOneSide xs v),
    `(command| def HygNegated : List Nat → Nat → Prop
        | [], v => v = 3
        | _ :: xs, v => ¬ HygNegated xs v),
    `(command| def HygGuarded : List Nat → Nat → Prop
        | [], v => v = 3
        | x :: xs, v => x = 1 → HygGuarded xs v),
    `(command| def HygSwapLoose : List Nat → Nat → Nat → Prop
        | [], v, _ => v = 3
        | _ :: xs, v, w => HygSwapLoose xs w v),
    `(command| def HygChanged : List Nat → Nat → Prop
        | [], v => v = 0
        | _ :: xs, v => HygChanged xs (0 * v)),
    `(command| def HygEveryPattern : Nat → Prop
        | 0 => True
        | n + 1 => HygEveryPattern n),
    `(command| def HygSame : List Nat → Nat → Nat → Prop
        | [], a, b => a = b
        | _ :: xs, a, b => HygSame xs a b),
    -- For a list that is not empty, every `v` is allowed: `s'` follows it. The next three hide the same.
    `(command| def HygInner : List Nat → Nat → Nat → Prop
        | [], s, v => v = s
        | _ :: xs, _, v => ∃ s', HygInner xs s' v),
    `(command| def HygInnerPinned : List Nat → Nat → Nat → Prop
        | [], s, v => v = s
        | _ :: xs, s, v => s = 1 ∧ ∃ s', HygInnerPinned xs s' v),
    `(command| def HygInnerPair : List Nat → Nat → Nat → Prop
        | [], s, v => v = s
        | _ :: xs, _, v => ∃ s' u, s' = u ∧ HygInnerPair xs s' v),
    `(command| def HygInnerOr : List Nat → Nat → Nat → Prop
        | [], s, v => v = s
        | x :: xs, s, v => (x = 1 ∧ v = s) ∨ ∃ s', HygInnerOr xs s' v),
    `(command| def HygCarry : List Nat → Nat → Nat → Prop
        | [], s, v => v = s
        | _ :: xs, s, v => HygCarry xs s v),
    `(command| def HygCopy : List Nat → Nat → Nat → Prop
        | [], _, v => v = 3
        | _ :: xs, s, v => ∃ s', s' = s ∧ v = s' ∧ HygCopy xs s' 3),
    `(command| def HygCarryNamed (xs : List Nat) (s v : Nat) : Prop := HygCarry xs s v),
    `(command| def HygSameLength : List Nat → List Nat → Prop
        | [], [] => True
        | _ :: xs, _ :: ys => HygSameLength xs ys
        | _, _ => False),
    `(command| def HygTrivialBase : List Nat → Nat → Prop
        | [], v => 0 ≤ v
        | _ :: xs, v => HygTrivialBase xs v)]
  for fixture in fixtures do elabCommand (← fixture)
  liftTermElabM do
    -- Recursive predicates: tied through every equation, or by the shape of the other argument (lean-svm#223)
    expectAccepted "recursion fixes the result" (← `(∀ xs : List Nat, ∃ t, HygSums 0 xs t))
    expectAccepted "recursion fixes list and end" (← `(∀ os : List Nat, ∃ as s', HygAnswers 0 os as s'))
    expectAccepted "a second witness that is fixed" (← `(∀ xs : List Nat, ∃ v s, s = 5 ∧ HygCarry xs s v))
    expectAccepted "a second list of a given length" (← `(∀ ys : List Nat, ∃ v, HygSameLength v ys))
    expectAccepted "recursion with swapped arguments" (← `(∀ xs : List Nat, ∃ v, HygSwapTied xs v 4))
    -- The alarm stays when some path leaves the witness free
    expectUnconstrained "recursion ignores it" (← `(∀ xs : List Nat, ∃ v, HygIgnores xs v))
    expectUnconstrained "base case ignores it" (← `(∀ xs : List Nat, ∃ v, HygBaseIgnores xs v))
    expectUnconstrained "one step ignores it" (← `(∀ xs : List Nat, ∃ v, HygStepIgnores xs v))
    expectUnconstrained "one side of an or" (← `(∀ xs : List Nat, ∃ v, HygOneSide xs v))
    expectUnconstrained "under a negation" (← `(∀ xs : List Nat, ∃ v, HygNegated xs v))
    expectUnconstrained "under a premise" (← `(∀ xs : List Nat, ∃ v, HygGuarded xs v))
    expectUnconstrained "swapped with a free one" (← `(∀ xs : List Nat, ∃ v, HygSwapLoose xs v 0))
    expectUnconstrained "changed on the way" (← `(∀ xs : List Nat, ∃ v, HygChanged xs v))
    expectUnconstrained "every pattern allowed" (← `(∃ v, HygEveryPattern v))
    expectUnconstrained "both arguments" (← `(∀ xs : List Nat, ∃ v, HygSame xs v v))
    expectUnconstrained "free inner witness" (← `(∀ xs : List Nat, ∃ v, HygInner xs 0 v))
    expectUnconstrained "free inner witness, other argument fixed" (← `(∀ xs : List Nat, ∃ v, HygInnerPinned xs 0 v))
    expectUnconstrained "two free inner witnesses" (← `(∀ xs : List Nat, ∃ v, HygInnerPair xs 0 v))
    expectUnconstrained "free inner witness under an or" (← `(∀ xs : List Nat, ∃ v, HygInnerOr xs 0 v))
    expectUnconstrained "a second witness follows it" (← `(∀ xs : List Nat, ∃ v s, HygCarry xs s v))
    expectUnconstrained "the same behind a name" (← `(∀ xs : List Nat, ∃ v s, HygCarryNamed xs s v))
    expectUnconstrained "a copy of a second witness" (← `(∀ xs : List Nat, ∃ v s, HygCopy xs s v))
    expectUnconstrained "a second list follows it" (← `(∃ v ys, HygSameLength v ys))
    expectUnconstrained "trivial base" (← `(∀ xs : List Nat, ∃ v, HygTrivialBase xs v))

-- Bounded universal quantifiers (lean-svm#223): accepted when a non-empty bound does not mention the witness and the
-- conclusion constrains the witness using the bound variable; rejected when the range is empty, the bound mentions a
-- loose witness, or the bound variable does not participate in constraining the witness.
set_option hygiene false in
#eval show CommandElabM Unit from withoutModifyingEnv do
  elabCommand (← `(command| def HygSlotTaken (cnt : Nat) (slot : Nat → Nat) (i : Nat) : Nat :=
    (((List.range cnt).filter (slot · = i)).map (· + 1)).sum))
  elabCommand (← `(command| def HygAttributes (cnt : Nat) (cap : Nat → Nat) (slot : Nat → Nat) : Prop :=
    (∀ j < cnt, slot j < 8 ∧ cap (slot j) ≠ 0) ∧
    ∀ i < 8, HygSlotTaken cnt slot i ≤ cap i))
  liftTermElabM do
    expectAccepted "list indexed under ∀ j < n"
      (← `(∀ n : Nat, ∃ f : List Nat, ∀ j < n, f[j]? = some j))
    expectAccepted "function witness under ∀ j < count (Attributes shape)"
      (← `(∀ (cnt : Nat) (cap : Nat → Nat), ∃ slot : Nat → Nat, HygAttributes cnt cap slot))
    expectAccepted "chained two-sided bounds a ≤ j → j < b"
      (← `(∀ a b : Nat, ∃ f : Nat → Nat, ∀ j : Nat, a ≤ j → j < b → f j = j + 1))
    expectAccepted "nested 2D bounded quantifiers"
      (← `(∀ m n : Nat, ∃ g : Nat → Nat → Nat, ∀ i < m, ∀ j < n, g i j = i + j))
    expectAccepted "function witness over list membership"
      (← `(∀ xs : List Nat, ∃ f : Nat → Nat, ∀ x ∈ xs, f x = x + 1))
    -- Alarms stay when the bound is empty, controlled by a loose witness, or unused in the binding atom
    expectRejected "empty range ∀ j < 0"
      (← `(∃ v : List Nat, ∀ j < 0, v[j]? = some j))
    expectRejected "contradictory chained range 5 ≤ j → j < 3"
      (← `(∃ v : Nat → Nat, ∀ j : Nat, 5 ≤ j → j < 3 → v j = j))
    expectRejected "empty list membership ∀ x ∈ []"
      (← `(∃ v : Nat → Nat, ∀ x ∈ ([] : List Nat), v x = x))
    expectUnconstrained "dummy bound variable unused in atom"
      (← `(∀ n : Nat, ∃ v : Nat, ∀ _j < n, v = 5))
    expectUnconstrained "bound variable only in separate decoy conjunct"
      (← `(∀ n : Nat, ∃ v : Nat, ∀ j < n, j < n + 1 ∧ v = 5))
    expectUnconstrained "bound upper limit is itself an unconstrained existential"
      (← `(∃ (v : List Nat) (n : Nat), ∀ j < n, v[j]? = some j))
    expectUnconstrained "bound mentions the witness itself"
      (← `(∃ v : Nat, ∀ j < v, v = j))
    expectUnconstrained "inner loose existential inside bounded quantifier"
      (← `(∀ n : Nat, ∃ v : Nat → Nat, ∀ j < n, ∃ s : Nat, v j = s))
    expectUnconstrained "tautological body inside bounded quantifier"
      (← `(∀ n : Nat, ∃ v : Nat → Nat, ∀ j < n, 0 ≤ v j))

#eval show CommandElabM Unit from liftTermElabM do
  let r ← try
      auditNamespace "LeanSVM.Verify.Hygiene.NoSuchNamespace."
      pure false
    catch _ => pure true
  unless r do throwError "auditNamespace must reject an empty namespace prefix"
  auditNamespace "LeanSVM.Verify.Hygiene.NoSuchNamespace." (allowEmpty := true)

-- Negative fixtures live only in a temporary environment, so they cannot pollute downstream audits.
#eval show CommandElabM Unit from liftTermElabM do
  withoutModifyingEnv do
    let base := `LeanSVM.Verify.Hygiene.BatchTest
    let zero := mkNatLit 0
    let eq ← mkEq zero zero
    let refl ← mkEqRefl zero
    let addTheorem (name : Name) (type value : Expr) : MetaM Unit :=
      addDecl (.thmDecl { name, levelParams := [], type, value })
    addTheorem (base ++ `Clean.first) eq refl
    addTheorem (base ++ `Clean.second) eq (.const (base ++ `Clean.first) [])
    for name in [``Nat.add_comm, ``Classical.em] do
      addTheorem (base ++ name) (← getConstInfo name).type (mkConst name)
    let messages := (← getThe Core.State).messages
    withOptions (Elab.async.set · false) do
      addTheorem (base ++ `BadAxiom.first) eq
        (mkApp2 (.const ``sorryAx [Level.zero]) eq (.const ``Bool.true []))
    -- Discard the expected warning from constructing the deliberately contaminated fixture.
    modifyThe Core.State fun s => { s with messages }
    addTheorem (base ++ `BadAxiom.second) eq (.const (base ++ `BadAxiom.first) [])
    let existsType ← elabTerm (← `(∃ x : Nat, x ≠ 0)) none
    let existsValue ← elabTerm (← `(Exists.intro 1 (Nat.noConfusion))) (some existsType)
    synthesizeSyntheticMVarsNoPostponing
    addTheorem (base ++ `Unconstrained.witness)
      (← instantiateMVars existsType) (← instantiateMVars existsValue)
    let expectFailure (audit : String → MetaM Unit) (nsPrefix detail : String) : MetaM Unit := do
      let failure ← try
          audit nsPrefix
          pure none
        catch e => pure (some (← e.toMessageData.toString))
      let some message := failure | throwError "audit accepted {nsPrefix}"
      unless (message.splitOn detail).length > 1 do
        throwError "audit of {nsPrefix}: expected {detail}, got {message}"
    let batch (nsPrefix : String) := auditNamespaces ["LeanSVM.Verify.Hygiene.BatchTest.Clean.", nsPrefix]
    expectFailure batch "LeanSVM.Verify.Hygiene.BatchTest.BadAxiom." "DISALLOWED AXIOMS [sorryAx]"
    expectFailure batch "LeanSVM.Verify.Hygiene.BatchTest.Unconstrained." "UNCONSTRAINED existential"
    expectFailure batch "LeanSVM.Verify.Hygiene.BatchTest.Empty." "0 theorems matched prefix"
    auditNamespaces ["LeanSVM.Verify.Hygiene.BatchTest.Clean.",
      "LeanSVM.Verify.Hygiene.BatchTest.Clean.first", "LeanSVM.Verify.Hygiene.BatchTest.Clean."]
    auditNamespaces ["LeanSVM.Verify.Hygiene.BatchTest.Empty."] (allowEmpty := true)
    auditCurrentModule "LeanSVM.Verify.Hygiene.BatchTest.Clean."
    expectFailure (auditCurrentModule ·) "LeanSVM.Verify.Hygiene.BatchTest.BadAxiom." "DISALLOWED AXIOMS [sorryAx]"
    -- `reviewed` waives the unconstrained-existential rule for the named theorem, and nothing else.
    let addWitness (name : Name) (stx proof : Syntax) : TermElabM Unit := do
      let type ← elabTerm stx none
      let value ← elabTerm proof (some type)
      synthesizeSyntheticMVarsNoPostponing
      addTheorem name (← instantiateMVars type) (← instantiateMVars value)
    let loose ← `(∃ x : Nat, x ≠ 0)
    let looseProof ← `(Exists.intro 1 (Nat.noConfusion))
    for name in [`Reviewed.listed, `Reviewed.other, `OnlyListed.listed] do
      addWitness (base ++ name) loose looseProof
    addWitness (base ++ `AlsoTrivial.listed) (← `(∃ x : Nat, x ≠ 0 ∧ (∃ y : Nat, y = y)))
      (← `(⟨1, Nat.noConfusion, 0, rfl⟩))
    let listed (names : List Name) (ns : String) : MetaM Unit := auditNamespace ns (reviewed := names)
    let pre (ns : String) := s!"LeanSVM.Verify.Hygiene.BatchTest.{ns}."
    listed [base ++ `OnlyListed.listed] (pre "OnlyListed")
    expectFailure (listed [base ++ `Reviewed.listed]) (pre "Reviewed") "Reviewed.other: UNCONSTRAINED existential"
    expectFailure (listed [base ++ `Clean.first]) (pre "Clean") "stale or misspelled"
    expectFailure (listed [base ++ `Clean.missing]) (pre "Clean") "stale or misspelled"
    expectFailure (listed [base ++ `BadAxiom.first]) (pre "BadAxiom") "DISALLOWED AXIOMS [sorryAx]"
    expectFailure (listed [base ++ `AlsoTrivial.listed]) (pre "AlsoTrivial")
      "TAUTOLOGICAL existential binder"
    -- Imported theorems are never scanned, so an imported-only prefix must match nothing.
    expectFailure (auditCurrentModule ·) "Nat.add_comm" "0 theorems matched prefix"
    let custom := base ++ `custom
    addDecl (.axiomDecl { name := custom, levelParams := [], type := eq, isUnsafe := false })
    let cycle := base ++ `Cycle
    let first := cycle ++ `first
    let second := cycle ++ `second
    let customEq ← mkEq (mkConst custom) (mkConst custom)
    let secondType ← mkArrow customEq (mkConst cycle)
    addDecl (.inductDecl [] 0 [{ name := cycle, type := mkSort Level.zero, ctors := [
      { name := first, type := mkConst cycle },
      { name := second, type := secondType }] }] false)
    let env := (← getEnv).setExporting false
    let (_, clean) := auditAxioms env (base ++ `Clean.second) {}
    unless clean.contains (base ++ `Clean.first) && clean.contains (base ++ `Clean.second) do
      throwError "auditNamespaces failed to cache clean dependencies"
    let (bad, afterBad) := auditAxioms env (base ++ `BadAxiom.second) clean
    unless bad == [``sorryAx] && !afterBad.contains (base ++ `BadAxiom.first) &&
        !afterBad.contains (base ++ `BadAxiom.second) do
      throwError "auditNamespaces cached a forbidden dependency"
    let (cycleBad, afterCycle) := auditAxioms env cycle clean
    let (firstBad, _) := auditAxioms env first afterCycle
    unless cycleBad == [custom] && firstBad == [custom] && !afterCycle.contains first do
      throwError "auditNamespaces cached a cycle before checking all its constructors"
    for name in [base ++ `Clean.second, base ++ `BadAxiom.second, cycle, first, ``Nat.rec, ``Quot.sound,
        ``Nat.add_comm, ``Classical.em, base ++ ``Nat.add_comm, base ++ ``Classical.em] do
      let (actual, _) := auditAxioms env name clean
      let expected := (← collectAxioms name).toList.filter fun ax =>
        !([`propext, `Classical.choice, `Quot.sound].contains ax)
      unless actual == expected do
        throwError "auditNamespaces axiom traversal differs on {name}: {actual} vs {expected}"

#eval show CommandElabM Unit from liftTermElabM do
  -- Alpha-equivalent goals with fresh fvars share the exact same key and cache entry.
  let natTy := Lean.mkConst ``Nat
  let (k1, r1) ← withLocalDeclD `a natTy fun a => do
    let g ← mkEq a a
    return (← autoClosesKey? g, ← autoCloses g)
  let szAfter1 := ((← (← getAutoClosesCache).get).entries).size
  let (k2, r2) ← withLocalDeclD `b natTy fun b => do
    let g ← mkEq b b
    return (← autoClosesKey? g, ← autoCloses g)
  let szAfter2 := ((← (← getAutoClosesCache).get).entries).size
  unless k1.isSome && k1 == k2 && r1 && r2 && szAfter1 == szAfter2 do
    throwError "autoCloses cache failed to share alpha-equivalent key"
  -- Outer local hypothesis vs inner forall binder must not collide.
  let oneEqZero ← mkEq (mkNatLit 1) (mkNatLit 0)
  let fnTy ← mkArrow oneEqZero natTy
  let (kOuter, rOuter, kInner, rInner) ← withLocalDeclD `f fnTy fun f => do
    let (ko, ro) ← withLocalDeclD `h oneEqZero fun h => do
      let g ← mkEq (mkApp f h) (mkNatLit 5)
      return (← autoClosesKey? g, ← autoCloses g)
    let gInner ← withLocalDeclD `h oneEqZero fun h => do
      mkForallFVars #[h] (← mkEq (mkApp f h) (mkNatLit 5))
    return (ko, ro, ← autoClosesKey? gInner, ← autoCloses gInner)
  unless kOuter != kInner && !rOuter && rInner do
    throwError "autoCloses cache conflated outer local hypothesis with inner forall binder"
  -- Local typeclass instances are part of the key.
  let (kNoInst, kWithInst) ← withLocalDeclD `alpha (mkSort Level.one) fun alpha => do
    let g ← mkForallFVars #[] (← mkEq (mkNatLit 0) (mkNatLit 1))
    let k0 ← autoClosesKey? g
    let k1 ← withLocalDecl `inst .instImplicit (mkApp (Lean.mkConst ``Inhabited [Level.one]) alpha) fun _ =>
      autoClosesKey? g
    return (k0, k1)
  unless kNoInst != kWithInst do
    throwError "autoCloses cache ignored local typeclass instance"
  -- Environment updates (e.g. a new `@[simp]` lemma) invalidate the cached entries.
  withoutModifyingEnv do
    let base := `LeanSVM.Verify.Hygiene.AutoClosesEnvTest
    let pName := base ++ `P
    addDecl (.defnDecl {
      name := pName, levelParams := [], type := mkSort Level.zero,
      value := Lean.mkConst ``True, hints := .opaque, safety := .safe })
    let pExpr := Lean.mkConst pName
    if ← autoCloses pExpr then
      throwError "expected opaque P not to autoClose before simp lemma"
    let thmName := base ++ `p_true
    let env0 ← getEnv
    addDecl (.thmDecl { name := thmName, levelParams := [], type := pExpr, value := Lean.mkConst ``True.intro })
    unless sameEnv env0 (← getEnv) do
      throwError "sameEnv unexpectedly invalidated by plain declaration"
    Meta.addSimpTheorem simpExtension thmName (post := true) (inv := false)
      AttributeKind.local (prio := eval_prio default)
    unless ← autoCloses pExpr do
      throwError "autoCloses cache returned stale false after adding @[simp] theorem"

end Tests

end LeanSVM.Verify.Hygiene
