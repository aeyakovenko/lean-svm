/-
  LeanSVM.Compiler.SourceSimExecTac (`lean-svm#127`):
  `svm_safe_exec`, the driver of the `SourceSimExec` rules.

    svm_safe_exec [sourceDefs] (using [loopLemmaTerms])?

  Proves `SafeEntry m ro param body Adm f` (or any `SafePath m ro (.running ..) (.halted ..)`
  goal). It runs the lowered code symbolically, splitting on every undecided `Bool` branch, and
  at each leaf unfolds `sourceDefs` to check that the source program produces the same outcome.
  Helper calls are executed in place. A self-recursive callee with a symbolic bound needs a
  `using` lemma of the form
  `SafePath m ro (.running d.body env (.call dst body e0 :: k) mc) (.running body .. k mc')`.
  Such a lemma can itself be proved by induction with `svm_safe_exec`, which also accepts a
  `running` target state. A load whose address is not provably in account memory is left as a
  goal, unless the goal is over `stackWindow` and the address is a concrete live stack address.
-/
import Lean
import LeanSVM.Compiler.SourceSimExecReturnData
import LeanSVM.Compiler.SourceSimExecClock
import LeanSVM.Input
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.SourceSimExecTac

open Lean Meta Elab Tactic
open LeanSVM LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.SourceSimKit LeanSVM.Compiler.SourceSimExec

private structure Cfg where
  defs : Array Ident
  loops : Array (TSyntax `term)

/-- Normalize a lowered value: beta-reduce the primitive's closure and drop width masks. -/
private def normValue (x : Expr) : MetaM Simp.Result := do
  let names := [``u64_and_mask, ``u8_mask, ``u16_mask, ``u32_mask, ``u8_beq, ``u16_beq,
    ``u32_beq, ``u64_shl_mask, ``u64_shr_mask, ``Width.read, ``Width.write, ``UInt64.add_zero]
  let mut thms : SimpTheorems := {}
  for n in [``UInt8.toUInt64_and, ``UInt8.toUInt64_or] do
    thms ← thms.addConst n (inv := true)
  for n in names do
    if (← getConstInfo n).isDefinition then thms ← thms.addDeclToUnfold n
    else thms ← thms.addConst n
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (← Meta.simp x ctx #[← Simp.getSimprocs]).1

/-- Reduce a lowered value to constructor form with a normalized scalar payload. -/
private def reduceValue (x : Expr) : MetaM Expr := do
  let x ← whnf x
  match x.getAppFnArgs with
  | (``MonoVal.scalar, #[w]) => return mkApp x.appFn! (← whnfCore w)
  | _ => return x

private def someArg? (e : Expr) : MetaM (Option Expr) := do
  match (← whnf e).getAppFnArgs with
  | (``Option.some, #[_, a]) => return some a
  | _ => return none

private def run (g : MVarId) (tac : TSyntax `tactic) : TacticM (List MVarId) := do
  setGoals [g]
  evalTactic tac
  getUnsolvedGoals

/-- Apply lemma `n` with the given named arguments, returning its unproved premises. Data
arguments are left to unification with those premises. -/
private def applyWith (g : MVarId) (n : Name) (args : List (Name × Expr) := []) :
    MetaM (List MVarId) := g.withContext do
  let c ← mkConstWithFreshMVarLevels n
  let (xs, _, concl) ← forallMetaTelescopeReducing (← inferType c)
  for x in xs do
    let d ← x.mvarId!.getDecl
    if let some v := args.lookup d.userName then
      unless ← isDefEq x v do throwError "svm_safe_exec: bad argument `{d.userName}` of `{n}`"
  unless ← isDefEq concl (← g.getType) do
    throwError "svm_safe_exec: `{n}` does not apply to{indentD (← g.getType)}"
  g.assign (mkAppN c xs)
  let mut out := []
  for x in xs do
    if ← x.mvarId!.isAssigned then continue
    if ← isProp (← instantiateMVars (← x.mvarId!.getType)) then out := out ++ [x.mvarId!]
  return out

private def closeRfl (g : MVarId) : MetaM Unit := g.withContext do
  g.refl

private def closeAccess (g : MVarId) : TacticM (List MVarId) := do
  let s ← saveState
  try
    let gs ← Term.withoutErrToSorry <| withoutRecover <|
      run g (← `(tactic| exact ⟨by decide, by decide⟩))
    return gs
  catch _ => s.restore
  if ← g.assumptionCore then return []
  return [g]

/-- Decide a premise about a concrete stack address. The source state occurs only under
`stackSp`, so rewriting removes it: on a term with free variables the kernel would evaluate
`Nat` arithmetic in unary. -/
private def closeStack (g : MVarId) : TacticM Unit := do
  let gs ← run g (← `(tactic| (
    (try dsimp +instances only [machOf, setSp_stackSp, clockWrite_stackSp])
    (try simp only [write_stackSp, setSp_stackSp, clockWrite_stackSp])
    decide +kernel)))
  unless gs.isEmpty do throwError "svm_safe_exec: bad stack address{indentD g}"

private def closeLeaf (cfg : Cfg) (g : MVarId) : TacticM Unit := do
  let defs : Array (TSyntax ``Parser.Tactic.simpLemma) ←
    cfg.defs.mapM fun d => `(Parser.Tactic.simpLemma| $d:ident)
  let gs ← run g (← `(tactic| (
    simp +decide -failIfUnchanged only [$defs,*, SolanaM.bind, Bind.bind, SolanaM.pure, Pure.pure,
      SolanaM.fail, require_apply, ite_app, setReturnData,
      sysSetReturnData, sha256, sha256_ok, log64, sysLog64, stackAlloc, rawStackAlloc_eq, sysGetClock_ok, setSp_stackSp,
      rawLoadU8, rawLoadU16, rawLoadU32, rawLoadU64,
      rawStoreU8, rawStoreU16, rawStoreU32, rawStoreU64, loadU8, loadU16, loadU32, loadU64,
      storeU8, storeU16, storeU32, storeU64, AccountView.isSigner, AccountView.isWritable,
      AccountView.isExecutable, AccountView.dataLen, AccountView.dataPtr, AccountView.keyPtr,
      AccountView.ownerPtr, ABI.accIsSignerOffset, ABI.accIsWritableOffset,
      ABI.accIsExecutableOffset, ABI.accKeyOffset, ABI.accOwnerOffset, ABI.accLamportsOffset,
      ABI.accDataLenOffset, ABI.accDataOffset, outOf, machOf, Width.read, Width.write,
      u64_and_mask, UInt64.add_zero, UInt8.toUInt8_toUInt64, UInt16.toUInt16_toUInt64,
      UInt32.toUInt32_toUInt64, bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true,
      beq_iff_eq, beq_self_eq_true, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte,
      ↓reduceDIte, UInt64.reduceAdd, UInt64.reduceSub, UInt64.reduceMul, UInt64.reduceDiv,
      UInt64.reduceMod, *])))
  for g' in gs do
    try g'.withContext (withReducibleAndInstances g'.refl)
    catch _ => throwError "svm_safe_exec: source and lowered outcomes differ:{indentD g'}"
  setGoals []

/-- Apply a load or store rule. Returns the unproved address premises and the continuation. -/
private def memoryRule (g : MVarId) (lem w : Name) : TacticM (List MVarId × MVarId) := do
  let gs ← applyWith g lem [(`w, mkConst w)]
  let some last := gs.getLast? | throwError "svm_safe_exec: memory rule left no goal"
  let mut side := []
  for sg in gs.dropLast do
    if ← sg.isAssigned then continue
    sg.setType (← sg.withContext (instantiateMVars (← sg.getType)))
    let t ← sg.withContext (instantiateMVars (← sg.getType))
    if t.isAppOf ``LeanSVM.Compiler.LowerReachEndToEnd.BytesInAccountMem then
      side := side ++ (← closeAccess sg)
    else if lem == ``exec_stackLoad then
      -- `hNo` and `hArgs` mention the environment, the other premises are about addresses.
      match t.eq? with
      | some (_, lhs, _) =>
        if lhs.isAppOf ``List.all then closeStack sg else closeRfl sg
      | none => closeStack sg
    else closeRfl sg
  return (side, last)

private partial def exec (cfg : Cfg) (g : MVarId) (fuel : Nat) : TacticM (List MVarId) := do
  if fuel == 0 then throwError "svm_safe_exec: out of fuel (unbounded loop? add a `using` lemma)"
  g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
  let (``SafePathW, #[_, m, ro, st, t]) := ty.getAppFnArgs
    | throwError "svm_safe_exec: not a `SafePath` goal:{indentD ty}"
  unless (← whnfR t).isAppOf ``MonoState.halted do
    if ← withReducible (isDefEq st t) then
      let _ ← applyWith g ``SafePathW.refl
      return []
  let (``MonoState.running, #[code, env, k, mc]) := (← whnfR st).getAppFnArgs
    | throwError "svm_safe_exec: start state is not `running`:{indentD st}"
  let code ← whnf code
  let next (gs : List MVarId) : TacticM (List MVarId) := do
    let some last := gs.getLast? | return []
    exec cfg last (fuel - 1)
  match code.getAppFnArgs with
  | (``MonoCode.letBind, #[_, rhs, _]) =>
    let rhs ← whnf rhs
    if let (``MonoRhs.app, #[fn, _]) := rhs.getAppFnArgs then
      if ← isDefEq (toExpr `LeanSVM.rawStackAlloc) fn then
        let gs ← applyWith g ``exec_stackAlloc
        let some last := gs.getLast? | throwError "svm_safe_exec: allocation rule left no goal"
        for sg in gs.dropLast do
          if ← sg.isAssigned then continue
          closeRfl sg
        return ← exec cfg last (fuel - 1)
      for (w, isLoad) in [(``Width.b1, true), (``Width.b2, true), (``Width.b4, true),
          (``Width.b8, true), (``Width.b1, false), (``Width.b2, false), (``Width.b4, false),
          (``Width.b8, false)] do
        let fnOf := mkApp (mkConst (if isLoad then ``Width.loadFn else ``Width.storeFn))
          (mkConst w)
        if ← isDefEq fnOf fn then
          let lem := if isLoad then ``exec_load else ``exec_store
          let saved ← saveState
          let (side, last) ← memoryRule g lem w
          if side.isEmpty || !isLoad then return side ++ (← exec cfg last (fuel - 1))
          -- The address is not account memory: try the stack window, if the goal has one.
          let withAccount ← saveState
          saved.restore
          try
            let (side', last') ← memoryRule g ``exec_stackLoad w
            unless side'.isEmpty do throwError "svm_safe_exec: stack load side goals"
            return ← exec cfg last' (fuel - 1)
          catch ex =>
            if ex.isInterrupt then throw ex
            withAccount.restore
            return side ++ (← exec cfg last (fuel - 1))
    if let (``MonoRhs.externCall, #[sym, _]) := rhs.getAppFnArgs then
      if ← isDefEq sym (mkStrLit "sol_get_clock_sysvar") then
        let gs ← applyWith g ``exec_getClock
        let gArgs :: rest := gs.dropLast | throwError "svm_safe_exec: unexpected `exec_getClock` goals"
        let some last := gs.getLast? | throwError "svm_safe_exec: syscall rule left no goal"
        closeRfl gArgs
        for sg in rest do
          if ← sg.isAssigned then continue
          closeStack sg
        return ← exec cfg last (fuel - 1)
      if ← isDefEq sym (mkStrLit "sol_log_64_") then
        let gs ← applyWith g ``exec_log64
        let [gArgs, gNext] := gs | throwError "svm_safe_exec: unexpected `exec_log64` goals"
        closeRfl gArgs
        return ← exec cfg gNext (fuel - 1)
      let rule ← if ← isDefEq sym (mkStrLit "sol_set_return_data") then pure (some ``exec_setReturnData)
        else if ← isDefEq sym (mkStrLit "sol_sha256") then pure (some ``exec_sha256)
        else pure none
      if let some lem := rule then
        let gs ← applyWith g lem
        let some last := gs.getLast? | throwError "svm_safe_exec: syscall rule left no goal"
        let mut side := []
        for sg in gs.dropLast do
          if ← sg.isAssigned then continue
          sg.setType (← sg.withContext (instantiateMVars (← sg.getType)))
          let t ← sg.withContext (instantiateMVars (← sg.getType))
          if t.isAppOf ``Eq then closeRfl sg
          else if t.isAppOf ``LeanSVM.Compiler.LowerReachEndToEnd.BytesInAccountMem then
            side := side ++ (← closeAccess sg)
          else if t.isAppOf ``LeanSVM.Compiler.SourceSimKit.SlicesAccount then
            side := side ++ (← run sg (← `(tactic| (
              simp (disch := decide) only [SlicesAccount, Width.write, SvmState.readU64_writeU64_same,
                LeanSVM.Verify.MemBytes.readU64_writeU64_disj,
                LeanSVM.Compiler.LowerReachEndToEnd.BytesInAccountMem, UInt64.toNat_one, UInt64.add_assoc,
                UInt64.reduceAdd, and_true]
              try decide))))
          else
            side := side ++ (← run sg (← `(tactic| first | decide | exact Or.inr (by decide))))
        -- The source side asks for this again at the leaf.
        let mut last := last
        if lem == ``exec_sha256 then
          let gs ← run (← last.intro `hNull).2 (← `(tactic| (try simp only [Width.write] at *)))
          let [g'] := gs | throwError "svm_safe_exec: unexpected goals after `sol_sha256`"
          last := g'
        return side ++ (← exec cfg last (fuel - 1))
    let out ← whnf (← mkAppM ``evalRhs #[m, ro, env, mc, rhs])
    match out.getAppFnArgs with
    | (``RhsOut.val, #[x, _]) =>
      let x ← reduceValue x
      let r ← normValue x
      let gs ← applyWith g ``exec_let [(`x, r.expr)]
      let [gPure, gEval, gNext] := gs | throwError "svm_safe_exec: unexpected `exec_let` goals"
      closeRfl gPure
      match r.proof? with
      | none => closeRfl gEval
      | some pf => gEval.withContext do
        let some (_, lhs, _) := (← instantiateMVars (← gEval.getType)).eq?
          | throwError "svm_safe_exec: malformed evaluation goal"
        let valFn ← withLocalDeclD `z (← inferType x) fun z => do
          mkLambdaFVars #[z] (← mkAppM ``RhsOut.val #[z, mc])
        let h0 ← mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs (mkApp valFn x).headBeta)
        gEval.assign (← mkEqTrans h0 (← mkCongrArg valFn pf))
      exec cfg gNext (fuel - 1)
    | (``RhsOut.call, _) =>
      let gs ← applyWith g ``exec_call
      let [gPure, gEval, gNext] := gs | throwError "svm_safe_exec: unexpected `exec_call` goals"
      closeRfl gPure
      closeRfl gEval
      for l in cfg.loops do
        let s ← saveState
        try
          let gsT ← applyWith gNext ``SafePathW.trans
          let [gLoop, gRest] := gsT | throwError "svm_safe_exec: unexpected `trans` goals"
          let side ← gLoop.withContext do
            setGoals [gLoop]
            let lem ← elabTermForApply l.raw
            gLoop.apply lem { newGoals := .nonDependentOnly }
          let mut left := []
          for sg in side do
            left := left ++ (← closeAccess sg)
          return left ++ (← exec cfg gRest (fuel - 1))
        catch ex =>
          if ex.isInterrupt then throw ex
          s.restore
      exec cfg gNext (fuel - 1)
    | _ => throwError "svm_safe_exec: instruction traps or is stuck:{indentD rhs}"
  | (``MonoCode.jp, _) => next (← applyWith g ``exec_jp)
  | (``MonoCode.jmp, _) =>
    let gs ← applyWith g ``exec_jmp
    let [gT, gNext] := gs | throwError "svm_safe_exec: unexpected `exec_jmp` goals"
    closeRfl gT
    exec cfg gNext (fuel - 1)
  | (``MonoCode.cases, #[v, alts, dflt]) =>
    let target ← whnf (← mkAppM ``casesTarget #[env, v, alts, dflt])
    if target.isAppOf ``Option.some then
      let gs ← applyWith g ``exec_cases
      let [gT, gNext] := gs | throwError "svm_safe_exec: unexpected `exec_cases` goals"
      closeRfl gT
      exec cfg gNext (fuel - 1)
    else
      let some val ← someArg? (← mkAppM ``MonoEnv.vars #[env, v])
        | throwError "svm_safe_exec: unbound scrutinee"
      let (``MonoVal.scalar, #[w]) := (← whnfR val).getAppFnArgs
        | throwError "svm_safe_exec: cannot branch on{indentD val}"
      let (``boolW, #[c]) := w.getAppFnArgs
        | throwError "svm_safe_exec: cannot branch on non-`Bool` scalar{indentD w}"
      let gs ← applyWith g ``exec_cases_bool [(`c, c)]
      let [gV, gT, gF] := gs | throwError "svm_safe_exec: unexpected `exec_cases_bool` goals"
      closeRfl gV
      let mut left := []
      for side in [gT, gF] do
        let (h, side) ← side.intro `hc
        let hId := mkIdent (← side.withContext h.getUserName)
        let branches ← run side (← `(tactic| (
          (try simp only [beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq,
            decide_eq_false_iff_not] at $hId:ident)
          try contradiction)))
        for b in branches do
          left := left ++ (← exec cfg b (fuel - 1))
      return left
  | (``MonoCode.ret, #[v]) =>
    let some x ← someArg? (← mkAppM ``MonoEnv.vars #[env, v])
      | throwError "svm_safe_exec: returning an unbound variable"
    let x ← reduceValue x
    match (← whnf k).getAppFnArgs with
    | (``List.nil, _) =>
      let some r ← someArg? (← mkAppM ``entryCode #[x])
        | throwError "svm_safe_exec: no exit code for{indentD x}"
      let gs ← applyWith g ``exec_retTop [(`x, x), (`r, r)]
      let [gV, gR, gOut] := gs | throwError "svm_safe_exec: unexpected `exec_retTop` goals"
      closeRfl gV
      closeRfl gR
      closeLeaf cfg gOut
      return []
    | _ =>
      let gs ← applyWith g ``exec_retFrame [(`x, x)]
      let [gV, gNext] := gs | throwError "svm_safe_exec: unexpected `exec_retFrame` goals"
      closeRfl gV
      exec cfg gNext (fuel - 1)
  | _ => throwError "svm_safe_exec: reached{indentD code}"

syntax (name := svmSafeExec) "svm_safe_exec" " [" ident,* "]" (" using " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| svm_safe_exec [ $defs,* ] $[using [ $loops,* ] ]?) => do
    let cfg : Cfg := ⟨defs.getElems, (loops.map (·.getElems)).getD #[]⟩
    let g ← getMainGoal
    let others := (← getGoals).tail
    let g ← g.withContext do
      if (← instantiateMVars (← g.getType)).getAppFn.isConstOf ``SafeEntry then
        let (_, g) ← (← g.deltaTarget (· == ``SafeEntry)).introNP 2
        pure g
      else pure g
    let left ← exec cfg g 4000
    setGoals (left ++ others)

end LeanSVM.Compiler.SourceSimExecTac

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SourceSimExecTac."
