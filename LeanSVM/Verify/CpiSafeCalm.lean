import LeanSVM.Input
import LeanSVM.Compiler.StackHostFree
import LeanSVM.Verify.PassedWalkRun
import LeanSVM.Verify.OfferCallRun
import Lean.Elab.Tactic
import Lean.Elab.PreDefinition.WF.Eqns

/-!
# Code without a call, under the guard (`lean-svm#173`)

`Calm act`: the run of `act` reads neither the call handler nor the record of the accounts, replaces neither, and
leaves the stack pointer where it was. The tactic `calm` proves it for code made of loads, stores, checks and loops:
it unfolds definitions down to these, and proves a recursive one by the induction of its own recursion.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CpiSafeCalm

open LeanSVM LeanSVM.Verify

/-- The step with the handler and the record of its state replaced. -/
def patch {α : Type} (g : LeanSVM.Compiler.StackHostFree.Handler) (slots : List CpiCallerSlot) : SvmStep α → SvmStep α
  | .ok a t => .ok a { t with cpiHandler := g, callerSlots := slots }
  | .err c t => .err c { t with cpiHandler := g, callerSlots := slots }

structure Calm {α : Type} (act : SolanaM α) : Prop where
  quiet : ∀ (g : LeanSVM.Compiler.StackHostFree.Handler) (slots : List CpiCallerSlot) (s : SvmState),
    act { s with cpiHandler := g, callerSlots := slots } = patch g slots (act s)
  stack : ∀ (s : SvmState) (a : α) (t : SvmState), act s = .ok a t → t.stackSp = s.stackSp

theorem Calm.pure {α : Type} (a : α) : Calm (Pure.pure a : SolanaM α) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ run => by cases run; rfl⟩

theorem Calm.fail {α : Type} (code : UInt64) : Calm (SolanaM.fail code : SolanaM α) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ run => by cases run⟩

theorem Calm.bind {α β : Type} {act : SolanaM α} {next : α → SolanaM β} (first : Calm act)
    (rest : ∀ a, Calm (next a)) : Calm (act >>= next) := by
  refine ⟨fun g c s => ?_, fun s b u run => ?_⟩
  · change SolanaM.bind act next { s with cpiHandler := g, callerSlots := c } = patch g c (SolanaM.bind act next s)
    unfold SolanaM.bind
    rw [first.quiet g c s]
    cases act s with
    | ok a t => exact (rest a).quiet g c t
    | err e t => rfl
  · change SolanaM.bind act next s = .ok b u at run
    unfold SolanaM.bind at run
    cases h : act s with
    | ok a t =>
      rw [h] at run
      exact ((rest a).stack t b u run).trans (first.stack s a t h)
    | err e t =>
      rw [h] at run
      cases run

/-- A primitive that reads the state and leaves it. -/
private theorem Calm.read {α : Type} (f : SvmState → α)
    (same : ∀ (g : LeanSVM.Compiler.StackHostFree.Handler) (c : List CpiCallerSlot) (s : SvmState),
      f { s with cpiHandler := g, callerSlots := c } = f s) : Calm (fun s => SvmStep.ok (f s) s) :=
  ⟨fun g c s => congrArg (fun v => SvmStep.ok v { s with cpiHandler := g, callerSlots := c }) (same g c s),
    fun _ _ _ run => by cases run; rfl⟩

/-- A primitive that writes memory. -/
private theorem Calm.write (f : SvmState → SvmState)
    (same : ∀ (g : LeanSVM.Compiler.StackHostFree.Handler) (c : List CpiCallerSlot) (s : SvmState),
      f { s with cpiHandler := g, callerSlots := c } = { f s with cpiHandler := g, callerSlots := c })
    (sp : ∀ s, (f s).stackSp = s.stackSp) : Calm (fun s => SvmStep.ok () (f s)) :=
  ⟨fun g c s => congrArg (SvmStep.ok ()) (same g c s), fun s _ _ run => by cases run; exact sp s⟩

private theorem writeU8_patch (s : SvmState) (g : LeanSVM.Compiler.StackHostFree.Handler) (c : List CpiCallerSlot)
    (p : UInt64) (v : UInt8) : ({ s with cpiHandler := g, callerSlots := c } : SvmState).writeU8 p v =
      { s.writeU8 p v with cpiHandler := g, callerSlots := c } := rfl

private theorem writeU16_patch (s : SvmState) (g : LeanSVM.Compiler.StackHostFree.Handler) (c : List CpiCallerSlot)
    (p : UInt64) (v : UInt16) : ({ s with cpiHandler := g, callerSlots := c } : SvmState).writeU16 p v =
      { s.writeU16 p v with cpiHandler := g, callerSlots := c } := by
  simp only [SvmState.writeU16, writeU8_patch]

private theorem writeU32_patch (s : SvmState) (g : LeanSVM.Compiler.StackHostFree.Handler) (c : List CpiCallerSlot)
    (p : UInt64) (v : UInt32) : ({ s with cpiHandler := g, callerSlots := c } : SvmState).writeU32 p v =
      { s.writeU32 p v with cpiHandler := g, callerSlots := c } := by
  simp only [SvmState.writeU32, writeU16_patch]

private theorem writeU64_patch (s : SvmState) (g : LeanSVM.Compiler.StackHostFree.Handler) (c : List CpiCallerSlot)
    (p v : UInt64) : ({ s with cpiHandler := g, callerSlots := c } : SvmState).writeU64 p v =
      { s.writeU64 p v with cpiHandler := g, callerSlots := c } := by
  simp only [SvmState.writeU64, writeU32_patch]

theorem Calm.load8 (p : UInt64) : Calm (rawLoadU8 p) := Calm.read _ fun _ _ _ => rfl
theorem Calm.load16 (p : UInt64) : Calm (rawLoadU16 p) := Calm.read _ fun _ _ _ => rfl
theorem Calm.load32 (p : UInt64) : Calm (rawLoadU32 p) := Calm.read _ fun _ _ _ => rfl
theorem Calm.load64 (p : UInt64) : Calm (rawLoadU64 p) := Calm.read _ fun _ _ _ => rfl

theorem Calm.store8 (p : UInt64) (v : UInt8) : Calm (rawStoreU8 p v) :=
  Calm.write _ (fun g c s => writeU8_patch s g c p v) fun _ => rfl
theorem Calm.store16 (p : UInt64) (v : UInt16) : Calm (rawStoreU16 p v) :=
  Calm.write _ (fun g c s => writeU16_patch s g c p v) fun _ => rfl
theorem Calm.store32 (p : UInt64) (v : UInt32) : Calm (rawStoreU32 p v) :=
  Calm.write _ (fun g c s => writeU32_patch s g c p v) fun _ => rfl
theorem Calm.store64 (p v : UInt64) : Calm (rawStoreU64 p v) :=
  Calm.write _ (fun g c s => writeU64_patch s g c p v) fun _ => rfl

/-! ## The walk -/

open Lean Meta Elab Tactic

private def leaves : List Name :=
  [``Calm.pure, ``Calm.fail, ``Calm.load8, ``Calm.load16, ``Calm.load32, ``Calm.load64, ``Calm.store8, ``Calm.store16,
    ``Calm.store32, ``Calm.store64]

/-- The action of a goal `Calm act`. -/
private def action? (type : Expr) : Option Expr :=
  if type.isAppOfArity ``Calm 2 then some type.appArg! else none

private def run (goal : MVarId) (tactic : TacticM (TSyntax `tactic)) : TacticM (List MVarId) := do
  let saved ← getGoals
  setGoals [goal]
  goal.withContext do evalTactic (← tactic)
  let left ← getGoals
  setGoals saved
  return left

private def tryApply (goal : MVarId) (e : Expr) : MetaM (Option (List MVarId)) := do
  let saved ← saveState
  try return some (← withReducible <| goal.apply e)
  catch _ => saved.restore; return none

private partial def walk (goal : MVarId) (fuel : Nat) : TacticM Unit := do
  if (← goal.isAssigned) then return
  let fuel + 1 := fuel | throwError "calm: too deep at{indentExpr (← goal.getType)}"
  let type ← instantiateMVars (← goal.getType)
  if type.isForall then
    let (_, goal) ← goal.intro1
    return ← walk goal fuel
  goal.withContext do
  let type := type.consumeMData.headBeta
  let some act := action? type
    | -- a premise of an induction hypothesis
      for g in ← run goal `(tactic| first | assumption | omega | trivial) do
        throwError "calm: not proved:{indentExpr (← g.getType)}"
  let act := act.consumeMData.headBeta
  let again (goals : List MVarId) : TacticM Unit := goals.forM (walk · fuel)
  let change (e : Expr) : TacticM Unit := do
    walk (← goal.replaceTargetDefEq (mkApp type.appFn! e)) fuel
  if let .letE _ _ value body _ := act then return ← change (body.instantiate1 value)
  if act.isLambda then
    -- `pure` or `fail` already unfolded
    for leaf in [``Calm.pure, ``Calm.fail] do
      let saved ← saveState
      try
        let [] ← goal.apply (← mkConstWithFreshMVarLevels leaf) | saved.restore; continue
        return
      catch _ => saved.restore
    throwError "calm: cannot see what this does:{indentExpr act}"
  let head := act.getAppFn
  if let .const name _ := head then
    if name == ``Bind.bind then
      return ← again (← goal.apply (← mkConstWithFreshMVarLevels ``Calm.bind))
    if name == ``ite || name == ``dite then
      return ← again (← run goal `(tactic| split))
    if ← isMatcher name then
      match ← reduceMatcher? act with
      | .reduced e => return ← change e
      | _ => return ← again (← run goal `(tactic| split))
  -- an induction hypothesis
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if (← instantiateMVars decl.type).getForallBody.isAppOfArity ``Calm 2 then
      if let some goals ← tryApply goal decl.toExpr then return ← again goals
  for leaf in leaves do
    if let some goals ← tryApply goal (← mkConstWithFreshMVarLevels leaf) then return ← again goals
  let .const name _ := head
    | if let some e ← reduceProj? act then return ← change e
      throwError "calm: cannot see what this does:{indentExpr act}"
  if (Lean.Elab.WF.eqnInfoExt.find? (← getEnv) name).isSome then
    -- a loop: prove it for all arguments by the induction of its recursion
    let info ← getConstInfo name
    let statement ← forallTelescope info.type fun xs _ => do
      mkForallFVars xs (← mkAppM ``Calm #[mkAppN head xs])
    let loop ← mkFreshExprSyntheticOpaqueMVar statement
    let (xs, body) ← loop.mvarId!.introN (← forallTelescope info.type fun xs _ => pure xs.size)
    let ids ← body.withContext <| xs.mapM fun x => return mkIdent (← x.getUserName)
    let f := mkIdent name
    again (← run body `(tactic| fun_induction $f $ids*))
    let proof := mkAppN loop act.getAppArgs
    unless ← isDefEq (← goal.getType) (← inferType proof) do throwError "calm: the loop {name} does not fit"
    goal.assign proof
    return
  if let some e ← unfoldProjInst? act then return ← change e.headBeta
  if let some e ← withDefault <| unfoldDefinition? act then return ← change e.headBeta
  if let some e ← reduceProj? act then return ← change e
  throwError "calm: cannot see what this does:{indentExpr act}"

/-- Prove `Calm act` by walking `act`. -/
elab "calm" : tactic => do
  let goal ← getMainGoal
  Term.withoutErrToSorry <| walk goal 2000
  if (← instantiateMVars (.mvar goal)).hasExprMVar then
    let left ← getMVars (.mvar goal)
    let types ← left.mapM fun m => return indentExpr (← m.getType)
    throwError "calm: goals left:{MessageData.joinSep types.toList ""}"
  replaceMainGoal []

end LeanSVM.Verify.CpiSafeCalm
