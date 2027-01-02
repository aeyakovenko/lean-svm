/-
  `calls_clear` (`lean-svm#173`): the one proof a certificate writes for a program that calls other programs. It
  walks the entry by its head (dispatch, entry of a handler), and at the call of each operation applies the theorem of
  that form of call. A lemma tagged `@[calls_clear_lemma]` is tried first.
-/
import LeanSVM.Verify.CpiSafeAttr
import LeanSVM.Verify.CpiSafeAsk
import LeanSVM.Verify.CpiSafeCreate
import LeanSVM.Verify.CpiSafeSpl
import LeanSVM.Verify.CpiSafeDispatch
import LeanSVM.Verify.CpiSafeOfferCall
import LeanSVM.Verify.DslAuto
import Lean.Elab.Tactic.SolveByElim

namespace LeanSVM.Verify.CallsClear

open Lean Meta Elab Tactic
open LeanSVM LeanSVM.Verify

private def clearC : TacticM Term :=
  `(fun _ => LeanSVM.Compiler.CpiSafe.Seen LeanSVM.Compiler.cpiPriv)

private def covers : TacticM Term := `(fun _ _ h => h)

/-- A wrapper around a handler that leaves its checks and writes as they are, such as `Handler.closes`, is taken off:
`Safe` and `Bounded` of the wrapped handler are those of the whole. -/
private def unwrap (body : Expr) : Nat → MetaM Expr
  | 0 => return body
  | fuel + 1 => do
    let value ← if body.getAppFn.isConstOf ``LeanSVM.Verify.Handler.closes then pure body else
      match ← unfoldDefinition? body with
      | some v => whnfCore v
      | none => return body
    -- `{ h with after := .. }` is a `Handler` whose other part is that of `h`.
    if value.getAppFn.isConstOf ``LeanSVM.Verify.Handler.mk then
      let args := value.getAppArgs
      let some inner := args[args.size - 2]? | return body
      if inner.getAppFn.isConstOf ``LeanSVM.Verify.Handler.toVerifiedHandlerN then return ← unwrap inner.appArg! fuel
      let env ← getEnv
      return match inner.getAppFn.constName?.bind env.find? with
        | some (.defnInfo _) => inner
        | _ => body
    unless value.getAppFn.isConstOf ``LeanSVM.Verify.Handler.closes do return body
    let rec explicit : Expr → Nat → Nat
      | .forallE _ _ b i, k => if i.isExplicit then k else explicit b (k + 1)
      | _, k => k
    match value.getAppArgs[explicit (← inferType value.getAppFn) 0]? with
    | some inner => unwrap inner fuel
    | none => return body

/-- `$h` applied to what it still takes, as the handler's name and arguments for `dsl_safe`. -/
private def handlerCall (h : Expr) (fvars : Array Expr) : MetaM (Name × Array Term) := do
  let body ← unwrap (mkAppN h fvars).headBeta 8
  let .const name _ := body.getAppFn
    | throwError "certify: a handler that is not a named definition applied to arguments:{indentExpr body}"
  let args ← body.getAppArgs.mapM fun a => do
    let stx ← PrettyPrinter.delab a
    pure (stx : Term)
  return (name, args)

/-- Run `tactic` on `goal` alone; it must close it. -/
private def closeWith (goal : MVarId) (tactic : TacticM (TSyntax `tactic)) (what : MessageData) : TacticM Unit := do
  let saved ← getGoals
  setGoals [goal]
  try withCurrHeartbeats do
    let before := (← Core.getMessageLog).toList.length
    goal.withContext do Term.withoutErrToSorry do evalTactic (← tactic)
    -- A tactic macro may log an error and go on.
    if let some logged := ((← Core.getMessageLog).toList.drop before).find? (·.severity == .error) then
      throwError "{← logged.data.toString}"
    unless (← getUnsolvedGoals).isEmpty do throwError "goals left"
  catch e =>
    throwError "certify: {what} is not proved:{indentExpr (← goal.getType)}\n{e.toMessageData}"
  setGoals saved

/-- The premise `safe` or `bounded`: introduce what the handler still takes and call `dsl_safe` or `dsl_bounded`. -/
private def premise (goal : MVarId) (h : Expr) (names : List Name) (safe : Bool) : TacticM Unit := do
  let (fvars, goal) ← goal.introN names.length names
  goal.withContext do
    let (name, args) ← handlerCall h (fvars.map mkFVar)
    let h := mkIdent name
    let which := if safe then "Safe" else "Bounded"
    closeWith goal
      (if safe then `(tactic| first | solve_by_elim (transparency := .reducible) using $(mkIdent `calls_clear_lemma):ident | (open $(mkIdent `LeanSVM.Verify):ident in dsl_safe $h $args*))
       else `(tactic| first | solve_by_elim (transparency := .reducible) using $(mkIdent `calls_clear_lemma):ident | (open $(mkIdent `LeanSVM.Verify):ident in dsl_bounded $h $args*)))
      m!"`{which}` of the handler `{name}`"

/-- The heads at which the call of an `after` is looked at. -/
private def stops (env : Environment) (name : Name) : Bool :=
  name == ``Pure.pure || name == ``Bind.bind || name == ``ite || name == ``dite
    || name == ``LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run
    || name == ``LeanSVM.Verify.DslBoundCpiExt.BoundCpiSpecExt.toAfter
    || name == ``LeanSVM.Verify.DslBoundCpiExt.BoundCpiSpecExt.toAfterSigned
    || name == ``LeanSVM.Verify.DslEvent.verifiedBody || name == ``LeanSVM.Verify.DslBoundCpiExt.invokeBoundExt
    || isMatcherCore env name || isCasesOnRecursor env name

private def sized : TacticM Term :=
  `(⟨by decide, Nat.le_of_ble_eq_true rfl, by decide, Nat.le_of_ble_eq_true rfl⟩)

/-- An entry with every `verifiedBody compiled h` replaced by what `h` says `compiled` is, and the proof of the
equality. `compiled` is that only by `h`, so `simp` cannot make this step. -/
private partial def unverified (e : Expr) : MetaM (Expr × Option Expr) := do
  if e.isAppOfArity ``LeanSVM.Verify.DslEvent.verifiedBody 4 then
    let args := e.getAppArgs
    return (args[2]!, some (← mkAppM ``LeanSVM.Verify.DslEvent.verifiedBody_eq #[args[1]!, args[3]!]))
  match e with
  | .lam name type body info =>
    withLocalDecl name info type fun x => do
      let (body', proof) ← unverified (body.instantiate1 x)
      let some proof := proof | return (e, none)
      return (← mkLambdaFVars #[x] body', some (← mkFunExt (← mkLambdaFVars #[x] proof)))
  | .app f a =>
    let (f', pf) ← unverified f
    let (a', pa) ← unverified a
    let proof ← match pf, pa with
      | none, none => return (e, none)
      | some pf, none => mkCongrFun pf a
      | none, some pa => mkCongrArg f pa
      | some pf, some pa => mkCongr pf pa
    return (mkApp f' a', some proof)
  | .mdata _ e => unverified e
  | _ => return (e, none)

/-- `GuardedAfter C top p step`: by the form of `step`. -/
private partial def after (operation : Name) (goal : MVarId) (fuel : Nat) : TacticM Unit := goal.withContext do
  if fuel == 0 then throwError "certify: `{operation}`: the step is nested too deeply"
  let type ← instantiateMVars (← goal.getType)
  let step := type.appArg!
  let env ← getEnv
  let step' ← whnfHeadPred step fun e => do
    let some name := e.getAppFn.constName? | return true
    return !stops env name
  let goal ← goal.change (mkApp type.appFn! step') (checkDefEq := false)
  let name := step'.getAppFn.constName?.getD .anonymous
  let covers ← covers
  let what := m!"`{operation}`: the call"
  if name == ``LeanSVM.Verify.DslEvent.verifiedBody then
    let (spec, some proof) ← unverified step' | throwError "certify: `{operation}`: an unrolled step"
    let goal ← goal.replaceTargetEq (mkApp type.appFn! spec) (← mkCongrArg type.appFn! proof)
    after operation goal (fuel - 1)
  else if name == ``Pure.pure then
    closeWith goal `(tactic| exact LeanSVM.Verify.CpiSafeEntry.guardedAfter_pure) what
  else if name == ``LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run then
    closeWith goal `(tactic| exact LeanSVM.Verify.CpiSafeSpl.spl_guarded $covers _ (by decide) (by decide) _ _ _) what
  else if name == ``LeanSVM.Verify.DslBoundCpiExt.BoundCpiSpecExt.toAfter then
    let sized ← sized
    closeWith goal
      `(tactic| exact LeanSVM.Verify.CpiSafeEntry.toAfter_guardedAfter $covers $sized (by decide) (by decide) _
        (by first | trivial | assumption)) what
  else if name == ``LeanSVM.Verify.DslBoundCpiExt.BoundCpiSpecExt.toAfterSigned then
    let sized ← sized
    closeWith goal
      `(tactic| exact LeanSVM.Verify.CpiSafeEntry.toAfterSigned_guardedAfter $covers $sized (by decide) (by decide) _
        (by assumption)) what
  else if name == ``LeanSVM.Verify.DslBoundCpiExt.invokeBoundExt then
    closeWith goal `(tactic| (
      refine LeanSVM.Verify.CpiSafeEntry.invoke_guardedAfter $covers (p := _) ?_ (by decide)
        (Nat.le_of_ble_eq_true rfl) (by decide) (Nat.le_of_ble_eq_true rfl) (by decide) (by decide)
        (fun keys => by first
          | trivial
          | assumption
          | (refine ⟨fun k h => ?_, fun k h => ?_⟩ <;> cases h <;> first | exact (keys _).1 | exact (keys _).2))
      repeat (refine Fin.cases ⟨_, rfl⟩ ?_)
      exact fun i => i.elim0)) what
  else if name == ``Bind.bind && (step'.appArg!.find? (·.isConstOf ``LeanSVM.Verify.Handler.closeTo)).isSome then
    let left ← run goal `(tactic| refine LeanSVM.Verify.CpiSafeEntry.guardedAfter_then ?_
      (LeanSVM.Verify.CpiSafePda.closeTo_blind _ _))
    match left with
    | [first] => after operation first (fuel - 1)
    | _ => throwError "certify: `{operation}`: two steps:{indentExpr step'}"
  else if name == ``ite || name == ``dite || isMatcherCore env name || isCasesOnRecursor env name then
    for branch in ← run goal `(tactic| split) do after operation branch (fuel - 1)
  else
    throwError "certify: `{operation}`: no theorem for this form of call:{indentExpr step'}"
where
  run (goal : MVarId) (tactic : TacticM (TSyntax `tactic)) : TacticM (List MVarId) := do
    let saved ← getGoals
    setGoals [goal]
    Term.withoutErrToSorry do evalTactic (← tactic)
    let left ← getUnsolvedGoals
    setGoals saved
    return left

/-- The premise `after` of an entry theorem. -/
private def afterPremise (operation : Name) (goal : MVarId) : TacticM Unit := do
  let (_, goal) ← goal.intros
  after operation goal 32

private def run (goal : MVarId) (tactic : TacticM (TSyntax `tactic)) : TacticM (List MVarId) := do
  let saved ← getGoals
  setGoals [goal]
  goal.withContext do Term.withoutErrToSorry do evalTactic (← tactic)
  let left ← getUnsolvedGoals
  setGoals saved
  return left

/-- The handler of an entry, named in the messages. -/
private def nameOf (h : Expr) : Name :=
  match h with
  | .lam _ _ b _ => nameOf b
  | _ => h.getAppFn.constName?.getD .anonymous

/-- An entry from a handler: `safe`, `bounded` and `after` are the goals the theorem leaves, in this order. -/
private def handlerEntry (goal : MVarId) (h : Expr) (names : List Name) (tactic : TacticM (TSyntax `tactic)) :
    TacticM Unit := do
  match ← run goal tactic with
  | [safe, bounded, aft] =>
    premise safe h names true
    premise bounded h names false
    afterPremise (nameOf h) aft
  | left => throwError "certify: `{nameOf h}`: the entry theorem left {left.length} goals:{goalsToMessageData left}"

/-- `gate` for the kinds of address check, and the check itself. -/
private def gateSafe : TacticM (TSyntax `tactic) :=
  `(tactic| first
    | exact LeanSVM.Verify.CpiSafePda.gateSafe_check _
    | exact LeanSVM.Verify.CpiSafePda.gateSafe_storedBump _ _ _
    | exact LeanSVM.Verify.CpiSafePda.gateSafe_also _ _ _ _)

/-- An entry from a handler and the call it signs: `safe` and `bounded` are asked of the handler, `sized` of the
call. -/
private def signedEntry (goal : MVarId) (h call : Expr) (names : List Name) (tactic : TacticM (TSyntax `tactic)) :
    TacticM Unit := do
  match ← run goal tactic with
  | [safe, bounded, size] =>
    premise safe h names true
    premise bounded h names false
    let sized ← sized
    closeWith size `(tactic| exact fun _ _ _ => $sized) m!"the size of the call `{nameOf call}`"
  | left => throwError "certify: `{nameOf h}`: the entry theorem left {left.length} goals:{goalsToMessageData left}"

/-- `AskHandler.entry`: `safe` and `bounded` are asked of its part up to the call, `sized` and `shown` of the call, and
`calm` proves that what it reads after the call makes no other. -/
private def askEntry (goal : MVarId) (h : Expr) : TacticM Unit := do
  let (front, call) ← withLocalDeclD `now (mkConst ``UInt64) fun now => do
    -- The fields as they are written: `simp` would take the queries in them apart.
    let written ← whnf (mkApp h now).headBeta
    let field (e : Expr) : TacticM TransformStep := do
      let some info ← e.getAppFn.constName?.bindM getProjectionFnInfo? | return .continue
      unless info.ctorName == ``LeanSVM.Verify.AskHandler.mk && e.getAppNumArgs > info.numParams do return .continue
      return .done (written.getAppArgs[info.numParams + info.i]!.beta e.getAppArgs[info.numParams + 1:])
    let some front ← unfoldDefinition? (← mkAppM ``LeanSVM.Verify.AskHandler.toHandler #[written]) | failure
    let call ← Core.transform (← mkAppM ``LeanSVM.Verify.AskHandler.call #[written]) field
    if call.containsFVar now.fvarId! then
      throwError "certify: `{nameOf h}`: the call depends on the slot:{indentExpr call}"
    return (← mkLambdaFVars #[now] (← Core.transform front field), call)
  -- `dsl_safe` and `dsl_bounded` unfold the handler by its name. The part up to the call gets a local one.
  let premise (goal : MVarId) (safe : Bool) : TacticM Unit := do
    let (_, goal) ← (← goal.define `front (← inferType front) front).intro1P
    let (_, goal) ← goal.introN 1 [`now]
    closeWith goal
      (if safe then `(tactic| (open $(mkIdent `LeanSVM.Verify):ident in dsl_safe $(mkIdent `front) $(mkIdent `now)))
       else `(tactic| (open $(mkIdent `LeanSVM.Verify):ident in dsl_bounded $(mkIdent `front) $(mkIdent `now))))
      m!"`{if safe then "Safe" else "Bounded"}` of `{nameOf h}` up to its call"
  match ← run goal do
      `(tactic| refine LeanSVM.Verify.CpiSafeAsk.entry_runsSame $(← clearC) (fun _ _ _ h => h) _
        $(← Term.exprToSyntax call) (fun _ => rfl) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ _) with
  | [safe, bounded, size, shown, reads] =>
    premise safe true
    premise bounded false
    let sized ← sized
    closeWith size `(tactic| exact fun _ _ _ => $sized) m!"the size of the call of `{nameOf h}`"
    closeWith shown `(tactic| exact fun _ _ _ _ => trivial) m!"the signer of the call of `{nameOf h}`"
    closeWith reads `(tactic| (intros; calm)) m!"no call after the one of `{nameOf h}`"
  | left => throwError "certify: `{nameOf h}`: the entry theorem left {left.length} goals:{goalsToMessageData left}"

/-- The applications of `name` in `e`, in the order they are written. -/
private partial def writtenIn (name : Name) (e : Expr) : Array (Array Expr) :=
  if e.isAppOf name then #[e.getAppArgs] else
  match e with
  | .app f a => writtenIn name f ++ writtenIn name a
  | .lam _ t b _ | .forallE _ t b _ => writtenIn name t ++ writtenIn name b
  | .letE _ t v b _ => writtenIn name t ++ writtenIn name v ++ writtenIn name b
  | .mdata _ b | .proj _ _ b => writtenIn name b
  | _ => #[]

/-- What the call `fun slot data len => ..` declares, read off the code that writes its tables: the stack it takes,
the program, the metas and the accounts of the infos, the last three as functions of `slot`. That the code is that call
is checked afterwards (`isCall`). -/
private def quoterOf (call : Expr) : MetaM (Expr × Expr × Expr × Expr) :=
  lambdaBoundedTelescope call 3 fun xs body => do
    let mut body := body.headBeta
    for _ in [0:8] do
      unless (writtenIn ``LeanSVM.CPI.writeInstruction body).isEmpty do break
      let some next ← unfoldDefinition? body | break
      body := next.headBeta
    let fail {α : Type} : MetaM α :=
      throwError "certify: the call is not one call with its data on the stack:{indentExpr body}"
    let #[alloc] := writtenIn ``LeanSVM.stackAlloc body | fail
    let #[instruction] := writtenIn ``LeanSVM.CPI.writeInstruction body | fail
    let some reserve := alloc[0]? | fail
    let some key := instruction[1]? | fail
    let some program := key.getAppArgs[0]? | fail
    let account := mkConst ``LeanSVM.AccountView
    let byte := mkConst ``UInt8
    let entries ← (writtenIn ``LeanSVM.CPI.writeMeta body).mapM fun a => do
      let some (acc, writable, signer) := (do some (← a[1]?, ← a[2]?, ← a[3]?)) | fail
      mkAppM ``Prod.mk #[acc, ← mkAppM ``Prod.mk #[writable, signer]]
    let views ← (writtenIn ``LeanSVM.CPI.writeAccountInfo body).mapM fun a => do
      let some acc := a[1]? | fail
      pure acc
    let entryType ← mkAppM ``Prod #[account, ← mkAppM ``Prod #[byte, byte]]
    let entries ← mkListLit entryType entries.toList
    let views ← mkListLit account views.toList
    let some slot := xs[0]? | fail
    for e in [reserve, program, entries, views] do
      for x in xs[1:] do
        if e.containsFVar x.fvarId! then throwError "certify: the accounts of the call depend on its data:{indentExpr e}"
      if e.hasLooseBVars then fail
    return (reserve, ← mkLambdaFVars #[slot] program, ← mkLambdaFVars #[slot] entries, ← mkLambdaFVars #[slot] views)

/-- `OfferCall.main`: what the call declares is read off the call, and `calm` proves the pieces that make none. -/
private def offerEntry (goal : MVarId) (call : Expr) : TacticM Unit := do
  let (reserve, program, entries, views) ← quoterOf call
  let term (e : Expr) : TacticM Term := do
    let stx ← withOptions (fun o => o.setBool `pp.fullNames true) <| PrettyPrinter.delab e
    pure stx
  let reserve ← term reserve
  let program ← term program
  let entries ← term entries
  let views ← term views
  closeWith goal `(tactic| (
    refine LeanSVM.Verify.CpiSafeOfferCall.main_runsSame _ _ (fun _ _ _ h => h) _ _ _ _ _
      (by decide)
      { reserve := $reserve
        program := $program
        entries := $entries
        views := $views
        isCall := fun _ _ _ => rfl
        aligned := by decide
        fit := fun _ => Nat.le_of_ble_eq_true rfl
        ofProgram := fun _ => ⟨_, rfl⟩
        ofEntries := fun _ => by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          repeat' apply And.intro
          all_goals exact ⟨_, rfl⟩
        ofViews := fun _ => by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          repeat' apply And.intro
          all_goals exact ⟨_, rfl⟩ }
      ⟨by decide, by decide, by decide⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals intros
    all_goals (try unfold LeanSVM.Verify.CpiSafeOfferCall.answered LeanSVM.Verify.CpiSafeOfferCall.tail)
    all_goals calm)) m!"the entry that asks a quoter"

/-- Whether the definitions that `e` uses, and theirs, include the syscall that calls another program. -/
private def reachesCall (e : Expr) : MetaM Bool := do
  let env ← getEnv
  let mut todo := e.getUsedConstants
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if name == ``LeanSVM.sysInvokeSignedC then return true
    if seen.contains name then continue
    seen := seen.insert name
    if let some (.defnInfo info) := env.find? name then todo := todo ++ info.value.getUsedConstants
  return false

/-- `RunsSameGuarded C entry`: by the head of `entry`. -/
private partial def entry (goal : MVarId) (fuel : Nat) : TacticM Unit := withCurrHeartbeats <| goal.withContext do
  if fuel == 0 then throwError "certify: the entry is nested too deeply:{indentExpr (← goal.getType)}"
  let type ← whnfR (← instantiateMVars (← goal.getType))
  unless type.isAppOfArity ``LeanSVM.Compiler.CpiSafe.RunsSameGuarded 2 do
    throwError "certify: not a goal of `calls_clear`:{indentExpr type}"
  let e := type.appArg!.consumeMData.eta
  let goal ← goal.change (mkApp type.appFn! e) (checkDefEq := false)
  let C ← clearC
  let covers ← `(fun _ _ _ h => h)
  let name := e.getAppFn.constName?.getD .anonymous
  let args := e.getAppArgs
  let rows (tactic : TacticM (TSyntax `tactic)) : TacticM Unit := do
    let [same] ← run goal tactic | throwError "certify: a dispatch did not leave its rows"
    -- Row by row, and not by `simp`: the list of a dispatch may be a named definition.
    let left ← run same `(tactic| (
      repeat' first
        | refine List.forall_mem_cons.2 ⟨?_, ?_⟩
        | exact List.forall_mem_nil _))
    for row in left do
      let [row] ← run row `(tactic| try dsimp only) | throwError "certify: a row of a dispatch"
      entry row (fuel - 1)
  let inner (tactic : TacticM (TSyntax `tactic)) : TacticM Unit := do
    let [same] ← run goal tactic | throwError "certify: `{name}` did not leave one goal"
    entry same (fuel - 1)
  -- First, for every entry: one that calls nothing needs no form and no premise. The constants are asked first only
  -- because `calm` can take very long to fail on an entry that does call; the proof is `calm`'s term, which the kernel
  -- checks.
  unless ← reachesCall e do
    if (← observing? (closeWith goal `(tactic| (
        refine LeanSVM.Verify.CpiSafeCalm.runsSame_of_blind fun _ => ?_
        calm)) m!"an entry without a call")).isSome then return
  match name with
  | ``LeanSVM.Verify.OfferCall.main =>
    let some call := args[args.size - 3]? | throwError "certify: `{name}` is not applied to its call"
    offerEntry goal call
  | ``LeanSVM.Verify.OfferCall.mainDirect =>
    closeWith goal `(tactic| (
      refine LeanSVM.Verify.CpiSafeCalm.runsSame_of_blind fun _ => ?_
      calm)) m!"an entry without a call"
  | ``LeanSVM.Verify.CheckedDispatch.dispatchRows =>
    rows `(tactic| refine LeanSVM.Verify.CpiSafeDispatch.dispatchRows_runsSame ?_ _)
  | ``LeanSVM.Verify.CheckedDispatch.selectOp =>
    rows `(tactic| refine LeanSVM.Verify.CpiSafeDispatch.selectOp_runsSame ?_ _ _)
  | ``LeanSVM.Verify.CheckedDispatch.exactly =>
    inner `(tactic| refine LeanSVM.Verify.CpiSafeDispatch.exactly_runsSame ?_ _ _)
  | ``LeanSVM.Verify.CheckedDispatch.upTo =>
    inner `(tactic| refine LeanSVM.Verify.CpiSafeDispatch.upTo_runsSame ?_ _ _ _)
  | ``LeanSVM.Verify.Handler.entry =>
    handlerEntry goal args[args.size - 3]! [`now]
      `(tactic| refine LeanSVM.Verify.CpiSafeEntry.entry_runsSame $C _ (by decide) ?_ ?_ ?_ _)
  | ``LeanSVM.Verify.Handler.entryTimed =>
    handlerEntry goal args[args.size - 3]! [`now]
      `(tactic| refine LeanSVM.Verify.CpiSafeEntry.entryTimed_runsSame $C _ (by decide) ?_ ?_ ?_ _)
  | ``LeanSVM.Verify.Handler.entryPda =>
    handlerEntry goal args[args.size - 3]! [`signer, `now] do
      let gateSafe ← gateSafe
      `(tactic| refine LeanSVM.Verify.CpiSafePda.entryPda_runsSame $C _ (by $gateSafe:tactic) _ (by decide)
        ?_ ?_ ?_ _ _)
  | ``LeanSVM.Verify.Handler.signedEntryWith =>
    signedEntry goal args[args.size - 6]! args[args.size - 5]! [`signer, `now] do
      let gateSafe ← gateSafe
      `(tactic| refine LeanSVM.Verify.CpiSafePda.signedEntryWith_runsSame $C $covers _ (by $gateSafe:tactic) _ _ _
        (by decide) (by decide) ?_ ?_ ?_ _ _ _)
  | ``LeanSVM.Verify.Handler.signedEntry =>
    signedEntry goal args[args.size - 6]! args[args.size - 5]! [`now] do
      let gateSafe ← gateSafe
      `(tactic| refine LeanSVM.Verify.CpiSafePda.signedEntry_runsSame $C $covers _ (by $gateSafe:tactic) _ _ _
        (by decide) (by decide) ?_ ?_ ?_ _ _ _)
  | ``LeanSVM.Verify.Handler.signedClosesEntry =>
    signedEntry goal args[args.size - 8]! args[args.size - 5]! [`now] do
      let gateSafe ← gateSafe
      `(tactic| refine LeanSVM.Verify.CpiSafePda.signedClosesEntry_runsSame $C $covers _ (by $gateSafe:tactic) _ _ _ _ _
        (by decide) (by decide) ?_ ?_ ?_ _ _ _)
  | ``LeanSVM.Verify.AskHandler.entry =>
    askEntry goal args[args.size - 3]!
  | ``LeanSVM.Verify.Handler.createEntry =>
    let [safe, bounded] ← run goal
        `(tactic| refine LeanSVM.Verify.CpiSafeCreate.createEntry_runsSame $C $covers _ _ (by decide) ?_ ?_
          (fun _ _ _ _ _ => rfl) _) | throwError "certify: `createEntry` did not leave two goals"
    let h := args[args.size - 2]!
    premise safe h [`now] true
    premise bounded h [`now] false
  | ``LeanSVM.Verify.Handler.createAccountEntry =>
    let [safe, bounded] ← run goal
        `(tactic| refine LeanSVM.Verify.CpiSafeCreate.createAccountEntry_runsSame $C $covers _ _ (by decide) ?_ ?_
          (fun _ _ _ _ _ _ => rfl) _) | throwError "certify: `createAccountEntry` did not leave two goals"
    let h := args[args.size - 2]!
    premise safe h [`signer, `now] true
    premise bounded h [`signer, `now] false
  | _ =>
    -- An unrolled entry is replaced by the entry it was proved equal to, before its own code is looked at.
    if let (spec, some proof) ← unverified e then
      let goal ← goal.replaceTargetEq (mkApp type.appFn! spec) (← mkCongrArg type.appFn! proof)
      entry goal (fuel - 1)
      return
    -- A dispatch written by hand: the byte read, then its `if` chain.
    if e.isLambda then
      if let some [same] ← observing? (run goal
          `(tactic| refine LeanSVM.Verify.CpiSafeDispatch.byteDispatch_runsSame ?_ _ _ _)) then
        let (_, same) ← same.intro `kind
        entry same (fuel - 1)
        return
    if e.isLambda && e.bindingBody!.isAppOfArity ``ite 5 then
      for branch in ← run goal `(tactic| refine LeanSVM.Verify.CpiSafeDispatch.ite_runsSame ?_ ?_) do
        entry branch (fuel - 1)
      return
    if e.isLambda && e.bindingBody!.getAppFn.isConstOf ``LeanSVM.SolanaM.fail then
      closeWith goal `(tactic| exact LeanSVM.Verify.CpiSafeDispatch.fail_runsSame _) m!"an instruction that fails"
      return
    -- A definition of the program: unfold it.
    let some value ← unfoldDefinition? e
      | throwError "certify: a call to another program is not shown to read only memory the program may show: \
          no theorem for this entry:{indentExpr e}"
    let goal ← goal.change (mkApp type.appFn! value) (checkDefEq := false)
    entry goal (fuel - 1)

elab "calls_entry" : tactic => do
  let goal ← getMainGoal
  entry goal 64
  replaceMainGoal []

end LeanSVM.Verify.CallsClear

/-- Prove that an entry runs the same under the guarded call handler (`CpiSafe.RunsSameGuarded`), from the lemmas
tagged `@[calls_clear_lemma]` or else by the entry theorems of the SDK. -/
syntax "calls_clear" : tactic

macro_rules
  | `(tactic| calls_clear) => do
    -- The name of the attribute must not get a macro scope.
    let tag := Lean.mkIdent `calls_clear_lemma
    `(tactic| first
      -- Reducible: a lemma about another program's entry must fail to fit, not be unfolded until the time limit.
      | (solve_by_elim (transparency := .reducible) (maxDepth := 30) using $tag:ident)
      | calls_entry)
