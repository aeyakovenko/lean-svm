import Lean
import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.DslLoop
import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslCpiEffect
import LeanSVM.Verify.DslCpiEffectExt
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.DslPdaExtCpi
import LeanSVM.Verify.DslPdaStoredBump

/-!
Compilable generic entry point (`parsePrefixFlat`, `withPrefixFlat`, `dsl_entry`, `unroll_entry`,
`unroll_entry_flat`) eliminating per-port `unpackN`, `slotN`, and manual unfold lists:
- `withPrefixFlat n input dupErr kont` / `parsePrefixFlat n input dupErr` provide a generic
  zero-allocation flat CPS prefix parser for arbitrary `n : Nat` with 1-line equivalence
  `parsePrefixFlat_eq_parsePrefixStrict` and `withPrefixFlat_eq_parsePrefixStrict`.
- `dsl_entry h clock dupErr input` / `unroll_entry (h.entry clock dupErr input)` automatically
  discovers `h` and all transitive declarative DSL helpers (`AccountSpec`, `Query`, `Scalar`,
  `Writes`, `SplTransferCall`, `List` spec/distinct tables), unfolds `parsePrefixStrict` +
  `h.run` (including real `getClockSlot`), eliminates all `Fin.cases` slot closures via
  kernel-definitional beta reduction, and anchors the resulting zero-allocation `SolanaM Unit`
  directly to `h.entry clock dupErr input` via `DslEvent.verifiedBody`.
- `unroll_entry_flat` performs pure kernel-`rfl` (`Eq.refl`) unrolling over `withPrefixFlat`,
  so `compiled = withPrefixFlat n input dupErr (h.run clock)` holds by `rfl`.
-/
namespace LeanSVM.Verify.DslGenericEntry

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslEvent LeanSVM.Verify.DslLoop
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslBranch LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslCpiEffectExt LeanSVM.Verify.DslPdaExt

/-! ### 1. `SolanaM` Monad Normalization Lemmas -/

theorem solanaM_pure_bind {α β : Type} (a : α) (f : α → SolanaM β) :
    (Pure.pure a >>= f) = f a := rfl

/-- `solanaM_pure_bind` with a proof that is not `rfl`, so that `simp` records each use of it. With `rfl` lemmas
    only, the kernel has to find the removed `pure`s again by comparing the two programs, and the time for that
    doubles with each store (`lean-svm#212`). -/
theorem solanaM_pure_bind_step {α β : Type} (a : α) (f : α → SolanaM β) : (Pure.pure a >>= f) = f a := by
  funext s
  rfl

theorem solanaM_bind_pure {α : Type} (m : SolanaM α) :
    (m >>= Pure.pure) = m := by
  funext s
  change (match m s with | .ok a s' => .ok a s' | .err c s' => .err c s') = m s
  cases m s with
  | ok a s' => rfl
  | err c s' => rfl

theorem solanaM_bind_assoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) :
    ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  change (match (match m s with | .ok a s' => f a s' | .err c s' => .err c s') with
    | .ok b s'' => g b s'' | .err c s'' => .err c s'') =
    match m s with
    | .ok a s' => match f a s' with | .ok b s'' => g b s'' | .err c s'' => .err c s''
    | .err c s' => .err c s'
  cases m s with
  | ok a s' => rfl
  | err c s' => rfl

theorem solanaM_seqRight_eq {α β : Type} (m : SolanaM α) (k : SolanaM β) :
    (m *> k) = (m >>= fun _ => k) := rfl

/-! ### 2. Generic Zero-Allocation Flat Prefix Parser (`withPrefixFlat` / `parsePrefixFlat`) -/

theorem fin_cases_zero {motive : Fin (n + 1) → Sort u}
    (zero : motive 0) (succ : (i : Fin n) → motive i.succ) :
    Fin.cases (motive := motive) zero succ 0 = zero := rfl

theorem fin_cases_succ {motive : Fin (n + 1) → Sort u}
    (zero : motive 0) (succ : (i : Fin n) → motive i.succ) (i : Fin n) :
    Fin.cases (motive := motive) zero succ i.succ = succ i := rfl

theorem fin_cases_mk_zero {n : Nat} {motive : Fin (n + 1) → Sort u}
    (zero : motive 0) (succ : (i : Fin n) → motive i.succ) (h : 0 < n + 1) :
    Fin.cases (motive := motive) zero succ ⟨0, h⟩ = zero := rfl

theorem fin_cases_mk_succ {n k : Nat} {motive : Fin (n + 1) → Sort u}
    (zero : motive 0) (succ : (i : Fin n) → motive i.succ) (h : k + 1 < n + 1) :
    Fin.cases (motive := motive) zero succ ⟨k + 1, h⟩ =
      succ ⟨k, Nat.lt_of_succ_lt_succ h⟩ := rfl

/-- Generic straight-line CPS slot parser for arbitrary `k : Nat`, eliminating intermediate
    `(Fin k → AccountView) × Ptr` bind allocations. -/
@[inline] def parseSlotsFlat : (k : Nat) → Ptr → UInt64 →
    ((Fin k → AccountView) → Ptr → SolanaM α) → SolanaM α
  | 0, cur, _, kont => kont Fin.elim0 cur
  | k + 1, cur, dupErr, kont => do
    AccountView.requireNonDup cur dupErr
    let next ← AccountView.nextCursor cur
    parseSlotsFlat k next dupErr fun rest after =>
      kont (Fin.cases cur rest) after

/-- Flat CPS prefix parser: parses `n` non-duplicate accounts, skips trailing accounts, reads the
    instruction slice and program-id pointer, and invokes `kont cur` directly. -/
@[inline] def withPrefixFlat (n : Nat) (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData)
    (kont : Query.Cursor (Fin n) → SolanaM α) : SolanaM α := do
  let num ← Input.numAccounts input
  SolanaM.require (num >= UInt64.ofNat n) Err.notEnoughAccountKeys
  parseSlotsFlat n (Input.firstAccount input) dupErr fun slots cur => do
    let after ← Input.skipAccounts cur (num - UInt64.ofNat n)
    let ixLen ← rawLoadU64 after
    let ixPtr := after + 8
    kont (Query.Cursor.fixed slots { ptr := ixPtr, len := ixLen } (ixPtr + ixLen))

/-- Direct cursor-returning flat prefix parser (`withPrefixFlat n input dupErr pure`). -/
@[inline] def parsePrefixFlat (n : Nat) (input : Ptr)
    (dupErr : UInt64 := Err.invalidAccountData) : SolanaM (Query.Cursor (Fin n)) :=
  withPrefixFlat n input dupErr Pure.pure

theorem parseSlotsFlat_eq_parseSlotsStrict {α : Type} :
    ∀ (k : Nat) (cur : Ptr) (dupErr : UInt64) (kont : (Fin k → AccountView) → Ptr → SolanaM α),
      parseSlotsFlat k cur dupErr kont =
        (parseSlotsStrict k cur dupErr >>= fun p => kont p.1 p.2)
  | 0, _, _, _ => rfl
  | k + 1, cur, dupErr, kont => by
    simp only [parseSlotsFlat, parseSlotsStrict, solanaM_bind_assoc, solanaM_pure_bind,
      parseSlotsFlat_eq_parseSlotsStrict k]

theorem withPrefixFlat_eq_parsePrefixStrict {α : Type} (n : Nat) (input : Ptr) (dupErr : UInt64)
    (kont : Query.Cursor (Fin n) → SolanaM α) :
    withPrefixFlat n input dupErr kont = (parsePrefixStrict n input dupErr >>= kont) := by
  simp only [withPrefixFlat, parsePrefixStrict, solanaM_bind_assoc, solanaM_pure_bind,
    parseSlotsFlat_eq_parseSlotsStrict]

theorem parsePrefixFlat_eq_parsePrefixStrict (n : Nat) (input : Ptr)
    (dupErr : UInt64 := Err.invalidAccountData) :
    parsePrefixFlat n input dupErr = parsePrefixStrict n input dupErr := by
  rw [parsePrefixFlat, withPrefixFlat_eq_parsePrefixStrict, solanaM_bind_pure]

/-! ### 3. Automatic Zero-Boilerplate `dsl_entry` / `unroll_entry` Elaborator -/

section GenericEntryElab
open Lean Meta Elab Term

private def dslCarrierTypes : NameSet :=
  [ ``VerifiedHandler, ``VerifiedHandler2, ``VerifiedHandlerEv,
    ``VerifiedHandlerN, ``VerifiedHandlerNEv, ``BranchHandlerN, ``BranchHandlerNEv,
    ``VerifiedCpiHandler2, ``VerifiedCpiEffectHandler, ``VerifiedCpiClockHandler,
    ``VerifiedCloseHandler,
    ``Query.Update, ``Query.Update2, ``UpdateEv, ``UpdateN, ``UpdateNEv,
    ``BranchUpdateN, ``BranchUpdateNEv,
    ``Query.CpiUpdate2, ``Query.Close,
    ``AccountSpec, ``Query, ``Query.Scalar, ``Query.Event,
    ``DslEvent.DeclEvent, ``LeanSVM.Writes,
    ``DslLoop.SlotTable, ``DslLoop.ByteWrites,
    ``SplTransferCall, ``SplAuthKind, ``TokenPrograms, ``CpiEffect, ``CalleePostSpec,
    ``PdaCheck, ``VerifiedPdaCheckExt, ``PdaGate, ``PdaSeeds, ``PdaSeedSpecExt, ``PdaSeedItem, ``PdaBump,
    ``List, `LeanSVM.Verify.Handler, `LeanSVM.Verify.AskHandler, `LeanSVM.Verify.CreateCall,
    `LeanSVM.Verify.CreateTokenCall, `LeanSVM.Verify.NewAccount, `LeanSVM.Verify.DslBoundCpiExt.BoundCpiSpecExt,
    `LeanSVM.Verify.DslPdaExt.PdaSigner, `LeanSVM.Verify.DslBoundCpiExt.CallSigner,
    `LeanSVM.Verify.DslBoundCpiExt.TargetKey, `LeanSVM.Verify.DslBoundCpiExt.IxBytes,
    `LeanSVM.Verify.DslBoundCpiExt.BoundEntries,
    `LeanSVM.Verify.DslCpiMintBurn.SplBurnCall, `LeanSVM.Verify.DslCpiMintBurn.SplBurnSignedCall
  ].foldl (fun s n => s.insert n) {}

/-- Entry/multi-write/branch/CPI/close declarations extending shared `DslEvent.unrollBaseDecls`. -/
private def entryExtraDecls : Array Name := #[
  -- Entry wrappers & prefix parsers
  ``CheckedDispatch.dispatchRows, ``CheckedDispatch.selectOp,
  ``VerifiedHandler.entry,
  ``VerifiedHandler2.entry, ``VerifiedHandler2.run, ``VerifiedHandler2.toUpdate2,
  ``VerifiedHandlerEv.entry,
  ``VerifiedHandlerN.entry, ``VerifiedHandlerN.run, ``VerifiedHandlerN.toUpdateN,
  ``VerifiedHandlerN.mk3, ``VerifiedHandlerN.mk4,
  ``VerifiedHandlerNEv.entry, ``VerifiedHandlerNEv.run, ``VerifiedHandlerNEv.toUpdateNEv,
  ``VerifiedHandlerNEv.mk2, ``VerifiedHandlerNEv.mk3, ``VerifiedHandlerNEv.mk4,
  ``BranchHandlerN.entry, ``BranchHandlerN.run, ``BranchHandlerN.toUpdate,
  ``BranchHandlerN.mk1, ``BranchHandlerN.mk2, ``BranchHandlerN.mk3, ``BranchHandlerN.mk4,
  ``BranchHandlerNEv.entry, ``BranchHandlerNEv.run, ``BranchHandlerNEv.toUpdateEv,
  ``BranchHandlerNEv.mk2,
  ``VerifiedCpiHandler2.entry, ``VerifiedCpiHandler2.run, ``VerifiedCpiHandler2.toCpiUpdate2,
  ``VerifiedCpiEffectHandler.entry, ``VerifiedCpiEffectHandler.run,
  ``VerifiedCpiEffectHandler.toCpiHandler, ``VerifiedCpiEffectHandler.toCpiUpdate2,
  ``VerifiedCpiEffectHandler.withPreRead, ``VerifiedCpiEffectHandler.withPreReadClock,
  ``VerifiedCpiClockHandler.entry, ``VerifiedCpiClockHandler.run,
  ``DslCpiEffectExt.allSlotsClockPred,
  ``CpiEffect.toAfter, ``CpiEffect.runSplTransfer2022,
  ``VerifiedCloseHandler.entry, ``VerifiedCloseHandler.entryNoClock,
  ``VerifiedCloseHandler.run, ``VerifiedCloseHandler.toClose,
  ``parsePrefixStrict, ``parseSlotsStrict,
  ``withPrefixFlat, ``parseSlotsFlat, ``parsePrefixFlat,
  -- Multi-target, branch, CPI, and close update engines
  ``Query.Update2.run, ``UpdateN.run, ``UpdateNEv.run,
  ``BranchUpdateN.run, ``BranchUpdateNEv.run,
  ``Query.CpiUpdate2.run, ``Query.Close.run, ``Query.Close.tail, ``Query.Close.release, ``storePubkeyAt,
  ``Query.Close.runNoClock,
  ``DslMultiWrite.emitTargets, ``DslMultiWrite.vec3, ``DslMultiWrite.vec4,
  ``DslBranch.vec1, ``DslBranch.vec2,
  ``DslBranch.condWrites, ``DslBranch.whenWrites, ``DslBranch.appendWrites,
  ``DslBranch.condEvent, ``DslBranch.condDeclEvent, ``DslBranch.condScalar,
  -- CPI helpers & Fin elimination
  ``VerifiedCpiHandler.splAfter, ``SplTransferCall.after, ``SplTransferCall.run,
  ``SplTransferCall.send, ``TokenPrograms.check,
  ``SplTransferCall.authAcct, ``SplAuthKind.acct,
  -- PDA checks
  ``entryWithPda, ``runWithPda, ``runUpdateWithPdaExt, ``runCloseWithPda, ``runCloseSilentWithPda,
  ``runCreateWithPda, ``runCpiWithPda, ``runCpiEffectWithPda,
  ``PdaCheck.gate, ``PdaCheck.run, ``PdaCheck.storedBump, ``PdaCheck.runStoredBump, ``PdaCheck.withBump,
  ``VerifiedPdaCheckExt.gate, ``VerifiedPdaCheckExt.run, ``requirePdaMatchesExt,
  ``PdaSeeds.requireFits, ``PdaSeeds.findUnchecked, ``PdaSeeds.writeTable,
  ``PdaSeedItem.account, ``PdaSeedItem.requireFits, ``PdaSeedItem.pair, ``PdaSeedItem.constVal,
  ``PdaBump.requireFits, ``PdaBump.ptr, ``PdaBump.constVal, ``PdaBump.read, ``requireKeyFits, ``requireSpanFits,
  ``Fin.succ, ``Fin.elim0
]

private def entryBaseDecls : Array Name :=
  DslEvent.unrollBaseDecls ++ DslLoop.unrollLoopDecls ++ entryExtraDecls

private def entryRflLemmas : Array Name :=
  DslEvent.unrollCoreRflLemmas ++ #[
    ``solanaM_seqRight_eq,
    ``fin_cases_zero, ``fin_cases_succ, ``fin_cases_mk_zero, ``fin_cases_mk_succ,
    ``DslMultiWrite.vec3_0, ``DslMultiWrite.vec3_1, ``DslMultiWrite.vec3_2,
    ``DslMultiWrite.vec4_0, ``DslMultiWrite.vec4_1, ``DslMultiWrite.vec4_2, ``DslMultiWrite.vec4_3,
    ``DslBranch.vec1_0, ``DslBranch.vec2_0, ``DslBranch.vec2_1
  ]

/-- Return `true` when `ty` (stripped of leading `∀` binders and unfolded via abbrevs) has head
    in `dslCarrierTypes`. -/
private def isDslCarrierType (ty : Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun _ body => do
    let head := body.getAppFn
    match head with
    | .const n _ =>
      if dslCarrierTypes.contains n then return true
      let body' ← whnfR body
      match body'.getAppFn with
      | .const n' _ => return dslCarrierTypes.contains n'
      | _ => return false
    | _ => return false

/-- Automatically collect all non-recursive user DSL helper definitions (`VerifiedHandler*`,
    `AccountSpec`, `Query`, `Scalar`, `Writes`, `SplTransferCall`, `List` spec tables, etc.)
    transitively referenced from `root`. -/
private partial def collectDslDecls (root : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let baseSet : NameSet := entryBaseDecls.foldl (fun s n => s.insert n) {}
  let rec go (fuel : Nat) (e : Expr) (seen : NameSet) (acc : Array Name) :
      MetaM (NameSet × Array Name) := do
    if fuel == 0 then return (seen, acc)
    let consts := e.getUsedConstants
    let mut seen := seen
    let mut acc := acc
    for nm in consts do
      if seen.contains nm || baseSet.contains nm then
        continue
      seen := seen.insert nm
      if let some (.defnInfo info) := env.find? nm then
        if info.all.length == 1 && !info.value.getUsedConstants.contains nm then
          if ← isDslCarrierType info.type then
            acc := acc.push nm
            let (seen', acc') ← go (fuel - 1) info.value seen acc
            seen := seen'
            acc := acc'
    return (seen, acc)
  let (_, acc) ← go 16 root {} #[]
  return acc

private partial def exprNat? (e : Expr) : MetaM (Option Nat) := do
  if let some n := e.rawNatLit? then return some n
  if let some n := e.nat? then return some n
  let e ← whnf e
  if let some n := e.rawNatLit? then return some n
  if let some n := e.nat? then return some n
  match e with
  | .const ``Nat.zero _ => return some 0
  | .app (.const ``Nat.succ _) p => return (← exprNat? p).map (· + 1)
  | _ => return none

private def finIdxNat? (nPred : Expr) (idx : Expr) : MetaM (Option Nat) := do
  let some np ← exprNat? nPred | return none
  let bound := np + 1
  if idx.isAppOfArity ``OfNat.ofNat 3 then
    if let some raw ← exprNat? (idx.getArg! 1) then
      return some (raw % bound)
  if idx.isAppOfArity ``Fin.mk 3 then
    if let some raw ← exprNat? (idx.getArg! 1) then
      return some raw
  let idx' ← whnf idx
  if idx'.isAppOfArity ``Fin.mk 3 then
    if let some raw ← exprNat? (idx'.getArg! 1) then
      return some raw
  return none

/-- Kernel-definitional (`rfl`) reduction of `Fin.cases zero succ k` on any concrete `Fin` index
    for arbitrary `n : Nat`, eliminating all slot-table closures before LCNF lowering. -/
private partial def betaReduceFinCases (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun sub => do
    if sub.isAppOfArity ``Fin.cases 5 then
      let args := sub.getAppArgs
      if let some k ← finIdxNat? args[0]! args[4]! then
        if k == 0 then
          return .done args[2]!
        else
          let prf ← mkDecideProof (← mkLt (mkNatLit (k - 1)) (args[0]!))
          let pred ← mkAppOptM ``Fin.mk #[args[0]!, mkNatLit (k - 1), prf]
          let reduced ← betaReduceFinCases (args[3]!.beta #[pred])
          return .done reduced
    return .done sub)

/-- Peel up to 3 outer entry wrappers (`VerifiedHandler*.entry`, `entryNoClock`, etc.) and, if the
    head is `parsePrefixStrict n input dupErr >>= kont`, replace it with `withPrefixFlat n input
    dupErr kont` using a single O(1) `withPrefixFlat_eq_parsePrefixStrict` proof node. -/
private def peelEntryToFlat (e : Expr) : MetaM (Expr × Option Expr) := do
  let mut cur := e
  for _ in [:4] do
    let cur' := cur.headBeta
    if cur'.isAppOfArity ``Bind.bind 6 then
      let bArgs := cur'.getAppArgs
      let lhs := bArgs[4]!
      let kont := bArgs[5]!
      if lhs.isAppOfArity ``parsePrefixStrict 3 then
        let pArgs := lhs.getAppArgs
        let flat ← mkAppOptM ``withPrefixFlat #[bArgs[3]!, pArgs[0]!, pArgs[1]!, pArgs[2]!, kont]
        let prf ← mkAppOptM ``withPrefixFlat_eq_parsePrefixStrict
          #[bArgs[3]!, pArgs[0]!, pArgs[1]!, pArgs[2]!, kont]
        return (flat, some prf)
      break
    match ← unfoldDefinition? cur' with
    | some u => cur := u
    | none => break
  return (e, none)

/-- `dsimp` to `rfl` normal form, with each `pure x >>= f` removed by `simp`, which leaves a proof step for it.
    Returns the result and a proof of `e = result` where one of those steps was taken; the unfolding between the
    steps is left to the kernel. -/
private partial def reduceRecording (ctx : Simp.Context) (simprocs : Simp.SimprocsArray) (e : Expr) :
    MetaM (Expr × Option Expr) := do
  let mut thms : SimpTheorems := {}
  thms ← thms.addConst ``solanaM_pure_bind_step
  let stepCtx ← Simp.mkContext
    (config := { zeta := false, beta := true, iota := false, proj := false, decide := false })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let rec go (fuel : Nat) (e : Expr) (proof? : Option Expr) : MetaM (Expr × Option Expr) := do
    let (e1, _) ← dsimp e ctx (simprocs := simprocs)
    let e1 ← betaReduceFinCases e1
    let (res, _) ← Simp.main e1 stepCtx (methods := Simp.mkDefaultMethodsCore #[])
    let some step := res.proof? | return (e1, proof?)
    let proof ← match proof? with
      | none => pure step
      | some prev => mkEqTrans prev step
    match fuel with
    | 0 => return (res.expr, some proof)
    | fuel + 1 => go fuel res.expr (some proof)
  go 16 e none

/-- Core elaborator: replaces `parsePrefixStrict >>= kont` with `withPrefixFlat` in one O(1)
    proof step, then runs pure kernel-`rfl` `dsimp` + `betaReduceFinCases` to produce straight-line
    zero-allocation `SolanaM Unit` anchored to the original spec via `verifiedBody`. -/
private def unrollEntryCore (allowPeel : Bool) (extra : Array Name) (e : Expr) : TermElabM Expr :=
    DslEvent.withUnrollDepth do
  let autoDecls ← collectDslDecls e
  let base := entryBaseDecls ++ (← LeanSVM.Verify.DslUnroll.dslUnrollDecls)
  let (workExpr, stepPrf?) ← if allowPeel then peelEntryToFlat e else pure (e, none)
  let mut thms : SimpTheorems := {}
  for n in base ++ autoDecls ++ extra do
    thms ← thms.addDeclToUnfold n
  for n in entryRflLemmas do
    thms ← thms.addConst n
  let simprocs ← Simp.getSimprocs
  let ctx ← Simp.mkContext
    (config := { zeta := true, beta := true, iota := true, proj := true, decide := true })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let ty ← inferType e
  let (e1, hBind?) ← reduceRecording ctx #[simprocs] workExpr
  let (e2, hCtrl?) ← DslEvent.lowerDslControl (base ++ autoDecls ++ extra)
    (entryRflLemmas.push ``solanaM_pure_bind_step) e1
  let e2 ← betaReduceFinCases e2
  let (e3, hPk?) ← DslEvent.lowerPubkeyEq4 e2
  let mut hMid? : Option Expr := none
  for h? in [hBind?, hCtrl?, hPk?] do
    if let some h := h? then
      hMid? ← match hMid? with
        | none => pure (some h)
        | some prev => pure (some (← mkEqTrans prev h))
  let proof ← match stepPrf?, hMid? with
    | some p, none => pure p
    | some p, some hM => mkEqTrans (← mkEqSymm hM) p
    | none, none => mkAppOptM ``Eq.refl #[ty, e]
    | none, some hM => mkEqSymm hM
  -- `proof` can state `workExpr = e` where `e3 = e` is wanted, equal by unfolding only. `mkAppM` would check that
  -- with the elaborator's `isDefEq`, which does not finish on three stores; the kernel checks it anyway.
  return mkApp4 (mkConst ``verifiedBody) ty e3 e proof

/-- Elaborate with nothing left to fill in, such as the coercion of a `PdaCheck` to a `PdaGate`: the unroller only
    unfolds what is in the term. -/
private def elabWhole (t : Term) : TermElabM Expr := do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- Pure kernel-`rfl` (`Eq.refl`) entry unroller for `withPrefixFlat`-based entrypoints. -/
elab "unroll_entry_flat " "[" ds:ident,* "]" t:term : term => do
  let mut extra : Array Name := #[]
  for id in ds.getElems do
    extra := extra.push (← realizeGlobalConstNoOverloadWithInfo id)
  let e ← elabWhole t
  unrollEntryCore false extra e

elab "unroll_entry_flat " t:term : term => do
  let e ← elabWhole t
  unrollEntryCore false #[] e

/-- Zero-boilerplate generic entry unroller: flattens `h.entry clock dupErr input` directly
    into straight-line zero-allocation `SolanaM Unit` anchored to `h.entry clock dupErr input`
    via `verifiedBody`. Supports optional `[extra1, ...]` for non-DSL helper constants. -/
elab "unroll_entry " "[" ds:ident,* "]" t:term : term => do
  let mut extra : Array Name := #[]
  for id in ds.getElems do
    extra := extra.push (← realizeGlobalConstNoOverloadWithInfo id)
  let e ← elabWhole t
  unrollEntryCore true extra e

elab "unroll_entry " t:term : term => do
  let e ← elabWhole t
  unrollEntryCore true #[] e

/-- The head of the type of `h`, after the arguments that `h` still takes, and the arguments of that type. -/
private def handlerType (h : Term) : TermElabM (Name × Array Expr) := do
  let ty ← inferType (← elabTerm h none)
  forallTelescopeReducing ty fun _ body => do
    let body ← whnfR body
    let mut args := #[]
    for arg in body.getAppArgs do
      args := args.push (← whnfR arg)
    return (body.getAppFn.constName?.getD .anonymous, args)

/-- Shorthand `dsl_entry h clock dupErr input`, expanding to `unroll_entry (h.entry clock dupErr input)`. For the
    general form, where `h` takes the clock slot, to `unroll_entry (Handler.entry h clock dupErr input)`, and where
    it takes a `Handler.ClockNow` to `Handler.entryTimed` (with `clock` then `Handler.getClockNow`). -/
elab "dsl_entry " h:term:max clock:term:max dupErr:term:max input:term:max : term <= expected => do
  let stx ← if (← handlerType h).1 == `LeanSVM.Verify.Handler then
      let ty ← whnfR (← inferType (← elabTerm h none))
      let timed := ty.isForall && ty.bindingDomain!.isConstOf `LeanSVM.Verify.Handler.ClockNow
      let entry := if timed then `LeanSVM.Verify.Handler.entryTimed else `LeanSVM.Verify.Handler.entry
      `(unroll_entry ($(mkIdent entry) $h $clock $dupErr $input))
    else `(unroll_entry (($h).entry $clock $dupErr $input))
  elabTerm stx expected

/-- `dsl_entry` for a handler that takes its declared accounts and no more: `exactly n` around the same entry, with `n`
    from the type of `h`. For an entry of another form write `CheckedDispatch.exactly n` around it. -/
elab "dsl_entry " &"exactly " h:term:max clock:term:max dupErr:term:max input:term:max : term => do
  for arg in (← handlerType h).2 do
    if arg.isAppOfArity ``Fin 1 then
      let .lit (.natVal n) ← whnf arg.appArg! | break
      let entry ← `(fun i => dsl_entry $h $clock $dupErr i)
      return ← elabTerm (← `(CheckedDispatch.exactly $(quote n) $entry Err.invalidArgument $input)) none
  throwError "dsl_entry exactly: the number of accounts is not a constant in the type of {h}"

end GenericEntryElab

end LeanSVM.Verify.DslGenericEntry
