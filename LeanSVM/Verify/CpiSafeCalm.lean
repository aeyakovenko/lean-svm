import LeanSVM.Input
import LeanSVM.Compiler.CpiSafe
import LeanSVM.Compiler.StackHostFree
import LeanSVM.Verify.CpiInvokeClear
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

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeClear
open LeanSVM.Compiler.CpiClear (setHandler)

/-- The step with the handler and the record of its state replaced. -/
def patch {α : Type} (g : LeanSVM.Compiler.StackHostFree.Handler) (slots : List CpiCallerSlot) : SvmStep α → SvmStep α
  | .ok a t => .ok a { t with cpiHandler := g, callerSlots := slots }
  | .err c t => .err c { t with cpiHandler := g, callerSlots := slots }

/-- The run does not read the handler or the record of the caller's slots, does not replace either, and leaves the
stack pointer where it was. Before a call the proof needs the record and the stack kept, which `Calm` says; after the
last call `Blind`, about the handler only, is enough. -/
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

/-- An `if` whose branches are given the state one by one. -/
theorem Calm.ite {α : Type} (c : Prop) [Decidable c] {yes no : SolanaM α} (first : c → Calm yes) (second : ¬ c → Calm no) :
    Calm (fun s => if c then yes s else no s) := by
  by_cases h : c
  · simp only [ite_eq_left h]
    exact first h
  · simp only [ite_eq_right h]
    exact second h

theorem Calm.branch {α : Type} (c : Prop) [Decidable c] {yes no : SolanaM α} (first : c → Calm yes)
    (second : ¬ c → Calm no) : Calm (if c then yes else no) := by
  by_cases h : c
  · simp only [ite_eq_left h]
    exact first h
  · simp only [ite_eq_right h]
    exact second h

theorem Calm.dbranch {α : Type} (c : Prop) [Decidable c] {yes : c → SolanaM α} {no : ¬ c → SolanaM α}
    (first : ∀ h, Calm (yes h)) (second : ∀ h, Calm (no h)) : Calm (dite c yes no) := by
  by_cases h : c
  · simp only [dite_eq_left h]
    exact first h
  · simp only [dite_eq_right h]
    exact second h

/-! ## `Blind`: the same without the stack pointer -/

theorem Calm.blind {α : Type} {act : SolanaM α} (calm : Calm act) : Blind act := by
  intro g s
  have own : act s = patch s.cpiHandler s.callerSlots (act s) := calm.quiet s.cpiHandler s.callerSlots s
  have other : act { s with cpiHandler := g } = patch g s.callerSlots (act s) := calm.quiet g s.callerSlots s
  rw [other]
  cases h : act s with
  | ok a t =>
    rw [h] at own
    have same := congrArg SvmState.callerSlots (SvmStep.ok.inj own).2
    have slots : t.callerSlots = s.callerSlots := same
    simp only [patch, setHandler, ← slots]
  | err c t =>
    rw [h] at own
    have same := congrArg SvmState.callerSlots (SvmStep.err.inj own).2
    have slots : t.callerSlots = s.callerSlots := same
    simp only [patch, setHandler, ← slots]

open LeanSVM.Compiler LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerRefusal
  LeanSVM.Compiler.LowerStackCell LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSource
  LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.EntrypointSemantics
  LeanSVM.Compiler.CpiClear LeanSVM.Compiler.LowerProgramReplay in
/-- An entry without a call runs the same under the guarded handler, at any input. -/
theorem runsSame_of_blind {C : Input → Clear} {f : Entrypoint} (blind : ∀ p, Blind (f p)) :
    LeanSVM.Compiler.CpiSafe.RunsSameGuarded C f := by
  intro x s _ _ _
  exact blind ACC_MEM_LO _ s

theorem stackAlloc_blind (size : UInt64) : Blind (LeanSVM.stackAlloc size) := fun _ _ => rfl

theorem getClock_blind (p : Ptr) : Blind (LeanSVM.getClock p) := by
  intro g s
  change sysGetClock p { s with cpiHandler := g } = setHandler g (sysGetClock p s)
  unfold sysGetClock
  by_cases null : (p == 0) = true
  · simp only [ite_eq_left null]
    rfl
  simp only [ite_eq_right null]
  by_cases bad : (decide (p.toNat ≥ ACC_MEM_LO.toNat) || p.toNat % 8 != 0) = true
  · simp only [ite_eq_left bad]
    rfl
  simp only [ite_eq_right bad]
  have write : ∀ (t : SvmState) (a v : UInt64),
      ({ t with cpiHandler := g } : SvmState).writeU64 a v = { t.writeU64 a v with cpiHandler := g } :=
    fun t a v => writeU64_patch t g t.callerSlots a v
  simp only [write]
  rfl

theorem Blind.branch {α : Type} (c : Prop) [Decidable c] {yes no : SolanaM α} (first : c → Blind yes)
    (second : ¬ c → Blind no) : Blind (if c then yes else no) := by
  by_cases h : c
  · simp only [ite_eq_left h]
    exact first h
  · simp only [ite_eq_right h]
    exact second h

theorem Blind.dbranch {α : Type} (c : Prop) [Decidable c] {yes : c → SolanaM α} {no : ¬ c → SolanaM α}
    (first : ∀ h, Blind (yes h)) (second : ∀ h, Blind (no h)) : Blind (dite c yes no) := by
  by_cases h : c
  · simp only [dite_eq_left h]
    exact first h
  · simp only [dite_eq_right h]
    exact second h

theorem Blind.fail {α : Type} (code : UInt64) : Blind (SolanaM.fail code : SolanaM α) := fun _ _ => rfl

theorem Blind.ite {α : Type} (c : Prop) [Decidable c] {yes no : SolanaM α} (first : c → Blind yes)
    (second : ¬ c → Blind no) : Blind (fun s => if c then yes s else no s) := by
  by_cases h : c
  · simp only [ite_eq_left h]
    exact first h
  · simp only [ite_eq_right h]
    exact second h

/-! ## The walk -/

open Lean Meta Elab Tactic

private def leaves : List Name :=
  [``Calm.pure, ``Calm.fail, ``Calm.load8, ``Calm.load16, ``Calm.load32, ``Calm.load64, ``Calm.store8, ``Calm.store16,
    ``Calm.store32, ``Calm.store64]

private def isGoal (type : Expr) : Bool :=
  type.isAppOfArity ``Calm 2 || type.isAppOfArity ``Blind 2

/-- The action of a goal `Calm act` or `Blind act`. -/
private def action? (type : Expr) : Option Expr :=
  if isGoal type then some type.appArg! else none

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

/-- Apply a hypothesis. One about the same definition may differ from the goal by `if` against `if h :`, which only
unfolding shows. -/
private def tryHypothesis (goal : MVarId) (decl : LocalDecl) (head : Expr) : MetaM (Option (List MVarId)) := do
  let about := (← instantiateMVars decl.type).getForallBody
  let some act := action? about | return none
  if let .const name _ := head then
    if act.getAppFn.constName? == some name then
      let saved ← saveState
      try return some (← withDefault <| goal.apply decl.toExpr)
      catch _ => saved.restore; return none
  tryApply goal decl.toExpr

private partial def walk (goal : MVarId) (fuel : Nat) : TacticM Unit := withCurrHeartbeats do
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
  let blind := type.isAppOfArity ``Blind 2
  let pick (calm_ blind_ : Name) : Name := if blind then blind_ else calm_
  let change (e : Expr) : TacticM Unit := do
    walk (← goal.replaceTargetDefEq (mkApp type.appFn! e)) fuel
  if let .letE _ _ value body _ := act then return ← change (body.instantiate1 value)
  if act.isLambda then
    let reduced := act.eta
    unless reduced.isLambda do return ← change reduced
    let branches? ← lambdaBoundedTelescope act 1 fun states body => do
      let body := body.consumeMData.headBeta
      unless body.isAppOfArity ``_root_.ite 5 do return none
      let #[_, c, inst, yes, no] := body.getAppArgs | return none
      if c.containsFVar states[0]!.fvarId! then return none
      let yes := (← mkLambdaFVars states yes).eta
      let no := (← mkLambdaFVars states no).eta
      return some (c, inst, yes, no)
    if let some (c, inst, yes, no) := branches? then
      let α := type.appFn!.appArg!
      let first ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `h c fun h => do
        mkForallFVars #[h] (mkApp type.appFn! yes))
      let second ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `h (mkNot c) fun h => do
        mkForallFVars #[h] (mkApp type.appFn! no))
      goal.assign (mkAppN (mkConst (pick ``Calm.ite ``Blind.ite)) #[α, c, inst, yes, no, first, second])
      return ← again [first.mvarId!, second.mvarId!]
    -- `pure` or `fail` already unfolded
    for leaf in [pick ``Calm.pure ``Blind.pure, pick ``Calm.fail ``Blind.fail] do
      let saved ← saveState
      try
        let [] ← goal.apply (← mkConstWithFreshMVarLevels leaf) | saved.restore; continue
        return
      catch _ => saved.restore
    throwError "calm: cannot see what this does:{indentExpr act}"
  -- the same after `eta`
  if act.isAppOf ``SvmStep.ok then
    let [] ← goal.apply (← mkConstWithFreshMVarLevels (pick ``Calm.pure ``Blind.pure)) | throwError "calm: pure"
    return
  if act.isAppOf ``SvmStep.err then
    let [] ← goal.apply (← mkConstWithFreshMVarLevels (pick ``Calm.fail ``Blind.fail)) | throwError "calm: fail"
    return
  let head := act.getAppFn
  -- a field of a structure that is still to be built, applied to arguments
  if let .proj structName field struct := head then
    -- one step of building the structure at a time: an `if` on the way has to stay an `if`
    let struct := struct.consumeMData.headBeta
    let env ← getEnv
    let back (s : Expr) : Expr := mkAppN (.proj structName field s) act.getAppArgs
    if let .letE _ _ value body _ := struct then return ← change (back (body.instantiate1 value))
    if let some name := struct.getAppFn.constName? then
      if env.isConstructor name then
        if let some value ← project? struct field then return ← change (value.beta act.getAppArgs)
      if (name == ``_root_.ite || name == ``_root_.dite) && struct.getAppNumArgs == 5 then
        let args := struct.getAppArgs
        let outer ← withLocalDeclD `v args[0]! fun v => mkLambdaFVars #[v] (back v)
        let lemma_ := if name == ``_root_.ite then ``apply_ite else ``apply_dite
        let equal ← mkAppOptM lemma_ #[none, none, some outer, some args[1]!, some args[2]!, some args[3]!, some args[4]!]
        let some (_, _, moved) := (← inferType equal).eq? | throwError "calm: no equation"
        let moved := moved.headBeta
        let branch (e : Expr) : MetaM Expr := do
          if name == ``_root_.ite then return e.headBeta
          lambdaBoundedTelescope e 1 fun hs body => mkLambdaFVars hs body.headBeta
        let margs := moved.getAppArgs
        let moved := mkAppN moved.getAppFn ((margs.set! 3 (← branch margs[3]!)).set! 4 (← branch margs[4]!))
        let next ← goal.replaceTargetEq (mkApp type.appFn! moved) (← mkCongrArg type.appFn! equal)
        return ← walk next fuel
    let reduced ← whnfCore struct
    unless reduced == struct do return ← change (back reduced)
    if let some e ← unfoldProjInst? struct then return ← change (back e)
    if let some e ← withDefault <| unfoldDefinition? struct then return ← change (back e)
    if let some e ← withDefault <| reduceProj? struct then return ← change (back e)
    throwError "calm: cannot see what this builds:{indentExpr struct}"
  if let .const name _ := head then
    -- unrolled code: walk what it was proved equal to, which is smaller
    if name == ``LeanSVM.Verify.DslEvent.verifiedBody && act.getAppNumArgs >= 4 then
      let args := act.getAppArgs
      let mut equal ← mkAppM ``LeanSVM.Verify.DslEvent.verifiedBody_eq #[args[1]!, args[3]!]
      for a in args[4:] do equal ← mkCongrFun equal a
      let next ← goal.replaceTargetEq (mkApp type.appFn! (mkAppN args[2]! args[4:]).headBeta)
        (← mkCongrArg type.appFn! equal)
      return ← walk next fuel
    if name == ``Bind.bind then
      return ← again (← goal.apply (← mkConstWithFreshMVarLevels (pick ``Calm.bind ``Blind.bind)))
    if name == ``_root_.ite && act.getAppNumArgs == 5 then
      return ← again (← goal.apply (← mkConstWithFreshMVarLevels (pick ``Calm.branch ``Blind.branch)))
    if name == ``_root_.dite && act.getAppNumArgs == 5 then
      return ← again (← goal.apply (← mkConstWithFreshMVarLevels (pick ``Calm.dbranch ``Blind.dbranch)))
    if ← isMatcher name then
      if let .reduced e ← reduceMatcher? act then return ← change e.headBeta
    let env ← getEnv
    let recursor? : Option (Name × Nat) := match env.find? name with
      | some (.recInfo info) => some (info.getMajorInduct, info.getMajorIdx)
      | some (.defnInfo _) =>
        if isCasesOnRecursor env name then
          match env.find? (name.getPrefix ++ `rec) with
          | some (.recInfo info) => some (info.getMajorInduct, info.numParams + info.numMotives + info.numIndices)
          | _ => none
        else none
      | _ => none
    if let some (inductive_, at_) := recursor? then
      if h : at_ < act.getAppArgs.size then
        let args := act.getAppArgs
        let major := args[at_]
        let reduced ← whnfCore act
        unless reduced == act do return ← change reduced.headBeta
        if isStructure (← getEnv) inductive_ then
          -- a pair or a structure not yet taken apart: its fields are its projections
          let majorType ← whnf (← inferType major)
          let .const _ levels := majorType.getAppFn | throwError "calm: no structure{indentExpr major}"
          let ctor := getStructureCtor (← getEnv) inductive_
          let fields := (Array.range ctor.numFields).map fun i => Expr.proj inductive_ i major
          let built := mkAppN (mkAppN (.const ctor.name levels) majorType.getAppArgs) fields
          return ← change (← whnfCore (mkAppN head (args.set at_ built))).headBeta
        if let .fvar x := major then
          let cases ← goal.cases x
          return ← again (cases.toList.map (·.mvarId))
        let name ← mkFreshUserName `x
        let general ← goal.withContext do
          let type ← instantiateMVars (← goal.getType)
          let abstracted ← kabstract type major
          pure (Expr.forallE name (← inferType major) abstracted .default)
        let next ← mkFreshExprSyntheticOpaqueMVar general
        goal.assign (mkApp next major)
        return ← again [next.mvarId!]
    if ← isMatcher name then
      if let some e ← withDefault <| unfoldDefinition? act then return ← change e.headBeta
  -- an induction hypothesis
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let some goals ← tryHypothesis goal decl head then return ← again goals
  if blind then
    for leaf in [``Blind.pure, ``Blind.fail, ``stackAlloc_blind, ``getClock_blind] do
      if let some goals ← tryApply goal (← mkConstWithFreshMVarLevels leaf) then return ← again goals
    let saved ← saveState
    if let some [calm] ← tryApply goal (← mkConstWithFreshMVarLevels ``Calm.blind) then
      -- what is calm is blind: the leaves, the hypotheses and the loops are proved calm
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        if (← instantiateMVars decl.type).getForallBody.isAppOfArity ``Calm 2 then
          if let some goals ← tryHypothesis calm decl head then return ← again goals
      for leaf in leaves do
        if let some goals ← tryApply calm (← mkConstWithFreshMVarLevels leaf) then return ← again goals
      if let .const name _ := head then
        if (Lean.Elab.WF.eqnInfoExt.find? (← getEnv) name).isSome then return ← walk calm fuel
      saved.restore
  else
    for leaf in leaves do
      if let some goals ← tryApply goal (← mkConstWithFreshMVarLevels leaf) then return ← again goals
  let .const name _ := head
    | if head.consumeMData.isLambda then
        return ← change (head.consumeMData.betaRev act.getAppRevArgs)
      if let some e ← reduceProj? act then return ← change e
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
  -- an `irreducible` step of the SDK, which `unfoldDefinition?` leaves closed
  if let some e ← delta? act (· == name) then return ← change e.headBeta
  throwError "calm: cannot see what this does:{indentExpr act}"

/-- Prove `Calm act` or `Blind act` by walking `act`. -/
elab "calm" : tactic => do
  let goal ← getMainGoal
  Term.withoutErrToSorry <| walk goal 100000
  if (← instantiateMVars (.mvar goal)).hasExprMVar then
    let left ← getMVars (.mvar goal)
    let types ← left.mapM fun m => return indentExpr (← m.getType)
    throwError "calm: goals left:{MessageData.joinSep types.toList ""}"
  replaceMainGoal []

end LeanSVM.Verify.CpiSafeCalm
