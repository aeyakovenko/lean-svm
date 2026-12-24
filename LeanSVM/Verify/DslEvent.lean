import LeanSVM.Verify.DslUnrollAttr
import Lean
import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.DslArith

/-!
An optional log line (`DeclEvent`), and what makes a declared handler a straight-line program: `verifiedBody` (the
program equals its declaration), `slot2` to `slot5` (accounts by position) and `unroll_handler`.
-/
namespace LeanSVM.Verify.DslEvent

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler

/-! ### 1. Optional Declarative Events (`DeclEvent`) -/

/-- Optional declared event output: `none` emits nothing (`Pure.pure ()`, 0 CU), and `some e` emits `log64`. -/
abbrev DeclEvent := Option Query.Event

namespace DeclEvent

/-- Silent event output (no `log64` syscall). -/
@[inline] def silent : DeclEvent := none

/-- Construct a 5-word `log64` event output. -/
@[inline] def of (id a b c d : UInt64) : DeclEvent := some ⟨id, a, b, c, d⟩

/-- Formatted log entry produced by `Event.emit`. -/
def logEntry (e : Query.Event) : String :=
  s!"{e.id} {e.a} {e.b} {e.c} {e.d}"

/-- Pure log-list transition for a declared optional event. -/
def applyLogs (ev : DeclEvent) (logs : List String) : List String :=
  match ev with
  | none => logs
  | some e => logs ++ [logEntry e]

/-- Post-state produced by emitting `ev` from `s`. -/
def nextState (ev : DeclEvent) (s : SvmState) : SvmState :=
  { s with logs := ev.applyLogs s.logs }

/-- Zero-overhead emission: `none` compiles to `Pure.pure ()`, `some e` compiles to `e.emit`. -/
@[inline] def emit : DeclEvent → SolanaM Unit
  | none => Pure.pure ()
  | some e => e.emit

theorem emit_eq (ev : DeclEvent) (s : SvmState) :
    ev.emit s = .ok () (ev.nextState s) := by
  cases ev with
  | none => rfl
  | some e => rfl

theorem emit_ok_iff (ev : DeclEvent) (s post : SvmState) :
    ev.emit s = .ok () post ↔ post = ev.nextState s := by
  rw [emit_eq]
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    rfl

theorem silent_applyLogs (logs : List String) :
    DeclEvent.applyLogs none logs = logs := rfl

theorem some_applyLogs (e : Query.Event) (logs : List String) :
    DeclEvent.applyLogs (some e) logs = logs ++ [logEntry e] := rfl

end DeclEvent

/-! ### 2. Zero-Alloc `verifiedBody`, `slot2`..`slot5`, and Kernel-`rfl` `unroll_handler` -/

/-- Kernel-checked identity anchoring an unrolled handler body to its declarative spec by `rfl`. -/
@[inline] def verifiedBody {α : Type} (compiled : α) {spec : α} (_ : compiled = spec) : α :=
  compiled

theorem verifiedBody_eq {α : Type} (compiled : α) {spec : α} (h : compiled = spec) :
    verifiedBody compiled h = spec := h

@[inline] def slot2 (a0 a1 : AccountView) (i : Fin 2) : AccountView :=
  match i.val with
  | 0 => a0
  | _ => a1

@[inline] def slot3 (a0 a1 a2 : AccountView) (i : Fin 3) : AccountView :=
  match i.val with
  | 0 => a0
  | 1 => a1
  | _ => a2

@[inline] def slot4 (a0 a1 a2 a3 : AccountView) (i : Fin 4) : AccountView :=
  match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | _ => a3

@[inline] def slot5 (a0 a1 a2 a3 a4 : AccountView) (i : Fin 5) : AccountView :=
  match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | _ => a4

theorem slot2_0 (a0 a1 : AccountView) : slot2 a0 a1 0 = a0 := rfl
theorem slot2_1 (a0 a1 : AccountView) : slot2 a0 a1 1 = a1 := rfl
theorem slot3_0 (a0 a1 a2 : AccountView) : slot3 a0 a1 a2 0 = a0 := rfl
theorem slot3_1 (a0 a1 a2 : AccountView) : slot3 a0 a1 a2 1 = a1 := rfl
theorem slot3_2 (a0 a1 a2 : AccountView) : slot3 a0 a1 a2 2 = a2 := rfl
theorem slot4_0 (a0 a1 a2 a3 : AccountView) : slot4 a0 a1 a2 a3 0 = a0 := rfl
theorem slot4_1 (a0 a1 a2 a3 : AccountView) : slot4 a0 a1 a2 a3 1 = a1 := rfl
theorem slot4_2 (a0 a1 a2 a3 : AccountView) : slot4 a0 a1 a2 a3 2 = a2 := rfl
theorem slot4_3 (a0 a1 a2 a3 : AccountView) : slot4 a0 a1 a2 a3 3 = a3 := rfl
theorem slot5_0 (a0 a1 a2 a3 a4 : AccountView) : slot5 a0 a1 a2 a3 a4 0 = a0 := rfl
theorem slot5_1 (a0 a1 a2 a3 a4 : AccountView) : slot5 a0 a1 a2 a3 a4 1 = a1 := rfl
theorem slot5_2 (a0 a1 a2 a3 a4 : AccountView) : slot5 a0 a1 a2 a3 a4 2 = a2 := rfl
theorem slot5_3 (a0 a1 a2 a3 a4 : AccountView) : slot5 a0 a1 a2 a3 a4 3 = a3 := rfl
theorem slot5_4 (a0 a1 a2 a3 a4 : AccountView) : slot5 a0 a1 a2 a3 a4 4 = a4 := rfl

theorem query_run_seqRight {ι α β : Type} {l : Nat} (q : Query ι l α) (r : Query ι l β)
    (p : Query.Cursor ι) :
    (q *> r).run p = (q.run p >>= fun _ => r.run p) := rfl

theorem scalar_run_seqRight {α β : Type} (v : Scalar α) (w : Scalar β) :
    (v *> w).run = (v.run >>= fun _ => w.run) := rfl

theorem dsl_ite_true {α : Type} (a b : α) : (if True then a else b) = a := rfl
theorem dsl_ite_false {α : Type} (a b : α) : (if False then a else b) = b := rfl
theorem dsl_bool_ite_true {α : Type} (a b : α) : (if (true = true) then a else b) = a := rfl
theorem dsl_bool_ite_false {α : Type} (a b : α) : (if (false = true) then a else b) = b := rfl

theorem scalar_run_ite {α : Type} (c : Prop) [Decidable c] (a b : Scalar α) :
    (if c then a else b).run = fun s => if c then a.run s else b.run s := by
  split
  all_goals rfl

theorem scalar_run_dite {α : Type} (c : Prop) [Decidable c]
    (a : c → Scalar α) (b : ¬ c → Scalar α) :
    (if h : c then a h else b h).run =
      fun s => if h : c then (a h).run s else (b h).run s := by
  split
  all_goals rfl

theorem scalar_run_cond {α : Type} (c : Bool) (a b : Scalar α) :
    (cond c a b).run = fun s => if c then a.run s else b.run s := by
  cases c
  all_goals rfl

theorem scalar_run_option {α β : Type} (o : Option β) (n : Scalar α) (f : β → Scalar α) :
    (match o with | none => n | some v => f v).run =
      fun s => match o with | none => n.run s | some v => (f v).run s := by
  cases o
  all_goals rfl

theorem query_run_ite {ι α : Type} {l : Nat} (c : Prop) [Decidable c]
    (a b : Query ι l α) (p : Query.Cursor ι) :
    (if c then a else b).run p = fun s => if c then a.run p s else b.run p s := by
  split
  all_goals rfl

theorem query_run_dite {ι α : Type} {l : Nat} (c : Prop) [Decidable c]
    (a : c → Query ι l α) (b : ¬ c → Query ι l α) (p : Query.Cursor ι) :
    (if h : c then a h else b h).run p =
      fun s => if h : c then (a h).run p s else (b h).run p s := by
  split
  all_goals rfl

theorem query_run_cond {ι α : Type} {l : Nat} (c : Bool)
    (a b : Query ι l α) (p : Query.Cursor ι) :
    (cond c a b).run p = fun s => if c then a.run p s else b.run p s := by
  cases c
  all_goals rfl

theorem query_run_option {ι α β : Type} {l : Nat} (o : Option β)
    (n : Query ι l α) (f : β → Query ι l α) (p : Query.Cursor ι) :
    (match o with | none => n | some v => f v).run p =
      fun s => match o with | none => n.run p s | some v => (f v).run p s := by
  cases o
  all_goals rfl

theorem writes_emit_ite (c : Prop) [Decidable c] (a b : LeanSVM.Writes)
    (p : Ptr) (done : SolanaM Unit) :
    (if c then a else b).emit p done =
      fun s => if c then a.emit p done s else b.emit p done s := by
  split
  all_goals rfl

theorem writes_emit_dite (c : Prop) [Decidable c]
    (a : c → LeanSVM.Writes) (b : ¬ c → LeanSVM.Writes) (p : Ptr) (done : SolanaM Unit) :
    (if h : c then a h else b h).emit p done =
      fun s => if h : c then (a h).emit p done s else (b h).emit p done s := by
  split
  all_goals rfl

theorem solanaM_ite_eta {α : Type} (c : Prop) [Decidable c] (a b : SolanaM α) :
    (if c then a else b) = fun s => if c then a s else b s := by
  split
  all_goals rfl

theorem solanaM_dite_eta {α : Type} (c : Prop) [Decidable c]
    (a : c → SolanaM α) (b : ¬ c → SolanaM α) :
    (if h : c then a h else b h) = fun s => if h : c then a h s else b h s := by
  split
  all_goals rfl

section UnrollElab
open Lean Meta Elab Term

/-- Shared base unfold table for declarative handler unrolling (`unroll_handler`, `dsl_entry`, etc.). -/
def unrollBaseDecls : Array Name := #[
  ``VerifiedHandler.run, ``VerifiedHandler.toUpdate,
  ``Query.Update.run,
  ``VerifiedHandler.guardedRead, ``VerifiedHandler.checkSpecs,
  ``VerifiedHandler.checkDistinct, ``VerifiedHandler.AccountSpec.check,
  ``VerifiedHandler.noClock,
  ``Query.pure, ``Query.bind, ``Query.check, ``Query.branch, ``Query.same, ``Query.Key.ptr,
  ``Query.size, ``Query.lamports, ``Query.requireLamports,
  ``Query.writable, ``Query.signer, ``Query.tag, ``Query.word, ``Query.byte, ``Query.u16,
  ``Query.arg, ``Query.ixLen, ``Query.argAt, ``Query.add, ``Query.satAdd, ``Query.sub,
  ``Query.min, ``Query.mulDiv,
  ``Query.Scalar.query, ``Query.Scalar.pure, ``Query.Scalar.bind, ``Query.Scalar.require,
  ``Query.Scalar.ite, ``Query.Scalar.when, ``Query.Scalar.add, ``Query.Scalar.satAdd,
  ``Query.Scalar.sub, ``Query.Scalar.min, ``Query.Scalar.mulDiv,
  ``DslArith.checkedAdd, ``DslArith.checkedSub, ``DslArith.checkedMul, ``DslArith.checkedDiv,
  ``DslArith.mulDivFloor, ``DslArith.mulDivCeil, ``DslArith.bpsFloor, ``DslArith.bpsCeil,
  ``DslArith.satSub, ``DslArith.requireLe, ``DslArith.requireLt, ``DslArith.requireEq,
  ``DslArith.requireNe, ``DslArith.requirePos,
  ``DslArith.pubkeyEq4, ``DslArith.requirePubkeyEq4,
  ``DeclEvent.emit, ``DeclEvent.silent, ``DeclEvent.of, ``Query.Event.emit,
  ``LeanSVM.Writes.emit, ``LeanSVM.Writes.put, ``LeanSVM.Writes.nil
]

/-- Shared kernel-`rfl` rewrite table (bind/pure/seqRight + `if` reductions) for handler unrolling. -/
def unrollCoreRflLemmas : Array Name := #[
  ``Query.run_bind, ``Query.run_pure, ``query_run_seqRight,
  ``Query.Scalar.run_bind, ``Query.Scalar.run_pure, ``scalar_run_seqRight,
  ``dsl_ite_true, ``dsl_ite_false, ``dsl_bool_ite_true, ``dsl_bool_ite_false
]

/-- Shared `slot2`..`slot5` projection `rfl` lemmas used by `unroll_handler`. -/
def unrollSlotRflLemmas : Array Name := #[
  ``slot2_0, ``slot2_1,
  ``slot3_0, ``slot3_1, ``slot3_2,
  ``slot4_0, ``slot4_1, ``slot4_2, ``slot4_3,
  ``slot5_0, ``slot5_1, ``slot5_2, ``slot5_3, ``slot5_4
]

/-- Full `rfl` rewrite table for `unroll_handler`. -/
def unrollRflLemmas : Array Name :=
  unrollCoreRflLemmas ++ unrollSlotRflLemmas

/-- Reduce `(Prod.mk a b).1` and `(Prod.mk a b).2` definitionally (`rfl`). -/
private partial def reduceProdProj (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun sub => do
    if sub.isAppOfArity ``Prod.fst 3 then
      let arg := sub.getArg! 2
      if arg.isAppOfArity ``Prod.mk 4 then
        return .done (arg.getArg! 2)
    else if sub.isAppOfArity ``Prod.snd 3 then
      let arg := sub.getArg! 2
      if arg.isAppOfArity ``Prod.mk 4 then
        return .done (arg.getArg! 3)
    else if sub.isProj then
      match sub with
      | .proj ``Prod idx s =>
        if s.isAppOfArity ``Prod.mk 4 then
          return .done (if idx == 0 then s.getArg! 2 else s.getArg! 3)
      | _ => pure ()
    return .done sub)

/-- Given `k : ty → retTy` where `ty` is a (possibly nested) `Prod`, construct `(k', h : k = k')`
    where `k'` destructures every `Prod` layer via `Prod.casesOn` so LCNF mono unboxes all tuple
    elements at join points (no `lcAny` join-point parameters). -/
private partial def destructureProdFun (k : Expr) : MetaM (Option (Expr × Expr)) := do
  let kTy ← whnfR (← inferType k)
  let .forallE _ dom retTy _ := kTy | return none
  if retTy.hasLooseBVars then return none
  let domWhnf ← whnfR dom
  if !domWhnf.isAppOfArity ``Prod 2 then return none
  -- Skip if `k` already immediately pattern-matches its `Prod` parameter.
  if let .lam _ _ body _ := k then
    if body.isAppOf ``Prod.casesOn then return none
  let uRet ← getLevel retTy
  let rec go (vars : List (Expr × Expr)) (mkVal : List Expr → Expr) : MetaM (Expr × Expr) := do
    match vars with
    | [] =>
      let arg := mkVal []
      let orig := k.beta #[arg]
      let reduced ← reduceProdProj orig
      let reflPrf := mkApp2 (mkConst ``Eq.refl [uRet]) retTy reduced
      return (reduced, reflPrf)
    | (v, vTy) :: rest =>
      let vTyW ← whnfR vTy
      if vTyW.isAppOfArity ``Prod 2 then
        let uA := vTyW.getAppFn.constLevels![0]!
        let uB := vTyW.getAppFn.constLevels![1]!
        let tyA := vTyW.getArg! 0
        let tyB := vTyW.getArg! 1
        withLocalDeclD `x tyA fun x =>
        withLocalDeclD `y tyB fun y => do
          let pair := mkApp4 (mkConst ``Prod.mk [uA, uB]) tyA tyB x y
          let (innerBody, innerPrf) ← go ((x, tyA) :: (y, tyB) :: rest)
            (fun vals => match vals with
              | x' :: y' :: tail =>
                let p' := mkApp4 (mkConst ``Prod.mk [uA, uB]) tyA tyB x' y'
                mkVal (p' :: tail)
              | _ => mkVal (pair :: vals))
          let motiveBody ← mkLambdaFVars #[v] retTy
          let altBody ← mkLambdaFVars #[x, y] innerBody
          let body := mkApp5 (mkConst ``Prod.casesOn [uRet, uA, uB]) tyA tyB motiveBody v altBody
          let origAtV := k.beta #[mkVal (v :: (rest.map Prod.fst))]
          let motiveEq ← mkLambdaFVars #[v] (mkApp3 (mkConst ``Eq [uRet]) retTy origAtV body)
          let altPrf ← mkLambdaFVars #[x, y] innerPrf
          let prf := mkApp5 (mkConst ``Prod.casesOn [Level.zero, uA, uB]) tyA tyB motiveEq v altPrf
          return (body, prf)
      else
        go rest (fun tail => mkVal (v :: tail))
  withLocalDeclD `p domWhnf fun p => do
    let (body, prfAtP) ← go [(p, domWhnf)] (fun vs => vs.headD p)
    let k' ← mkLambdaFVars #[p] body
    let eqPrf ← mkAppOptM ``funext #[domWhnf, none, k, k', ← mkLambdaFVars #[p] prfAtP]
    return some (k', eqPrf)

/-- Simproc rewriting `m >>= k` (for `SolanaM (α × β)`) to destructure `k`'s `Prod` argument so
    join points pass unboxed scalar registers instead of `lcAny` boxed `Prod` projections. -/
private def destructureSolanaMProdBind : Simp.Simproc := fun e => do
  if !e.isAppOfArity ``Bind.bind 6 then return .continue
  let args := e.getAppArgs
  let mTy := args[0]!
  if !mTy.isConstOf ``LeanSVM.SolanaM then return .continue
  let k := args[5]!
  let some (k', hK) ← destructureProdFun k | return .continue
  let e' := mkAppN e.getAppFn (args.set! 5 k')
  let prf ← mkCongrArg (mkAppN e.getAppFn (args.extract 0 5)) hK
  return .continue (some { expr := e', proof? := some prf })

/-- Push stuck `.run` / `.emit` projections inside `if`/`dite`/`cond`/`Option` branches and
    destructure `Prod`-typed `SolanaM.bind` continuations so nested `Scalar.bind` / `Query.branch`
    / `Writes` do-blocks lower directly to scalar sBPF join points (zero closure join points,
    zero `lcAny` join params, zero heap). Returns `(e, none)` when no stuck projection occurs,
    preserving kernel `rfl` on straight-line handlers. -/
def lowerDslControl (unfoldDecls rflLemmas : Array Name) (e : Expr) :
    MetaM (Expr × Option Expr) := do
  let used := e.getUsedConstants
  if !used.contains ``Query.Scalar.run && !used.contains ``Query.run &&
      !used.contains ``LeanSVM.Writes.emit then
    return (e, none)
  let mut thms : SimpTheorems := {}
  for n in unfoldDecls do
    thms ← thms.addDeclToUnfold n
  for n in rflLemmas do
    thms ← thms.addConst n
  for n in #[``scalar_run_ite, ``scalar_run_dite, ``scalar_run_cond, ``scalar_run_option,
             ``query_run_ite, ``query_run_dite, ``query_run_cond, ``query_run_option,
             ``writes_emit_ite, ``writes_emit_dite] do
    thms ← thms.addConst n
  let simprocs ← Simp.getSimprocs
  let ctx ← Simp.mkContext
    (config := { zeta := true, beta := true, iota := true, proj := true, decide := true })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (res1, _) ← Simp.main e ctx (methods := Simp.mkDefaultMethodsCore #[simprocs])
  if res1.proof?.isNone then
    return (e, none)
  let mut thmsEta : SimpTheorems := {}
  for n in #[``solanaM_ite_eta, ``solanaM_dite_eta] do
    thmsEta ← thmsEta.addConst n
  let ctxEta ← Simp.mkContext
    (config := { zeta := true, beta := true, iota := true, proj := true, decide := true })
    (simpTheorems := #[thmsEta]) (congrTheorems := ← getSimpCongrTheorems)
  let (resEta, _) ← Simp.main res1.expr ctxEta
  let mut prodProcs : Simp.Simprocs := {}
  prodProcs := prodProcs.addCore
    #[.const ``Bind.bind 6, .star, .star, .star, .star, .star, .star]
    ``destructureSolanaMProdBind false (.inl destructureSolanaMProdBind)
  let ctx2 ← Simp.mkContext
    (config := { zeta := false, beta := false, iota := false, proj := false, decide := false })
    (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let (res2, _) ← Simp.main resEta.expr ctx2 (methods := Simp.mkDefaultMethodsCore #[prodProcs])
  let prf12? ← match res1.proof?, resEta.proof? with
    | none, none => pure none
    | some p1, none => pure (some p1)
    | none, some pe => pure (some pe)
    | some p1, some pe => pure (some (← mkEqTrans p1 pe))
  let prf? ← match prf12?, res2.proof? with
    | none, none => pure none
    | some p12, none => pure (some p12)
    | none, some p2 => pure (some p2)
    | some p12, some p2 => pure (some (← mkEqTrans p12 p2))
  return (res2.expr, prf?)

/-- Lower any `Pubkey` `BEq`/`bne` (`instBEqPubkey`) comparisons to inline 4-word `UInt64` compares.
    Returns `(e, none)` without running `simp` when `instBEqPubkey` does not occur, preserving `rfl`. -/
def lowerPubkeyEq4 (e : Expr) : MetaM (Expr × Option Expr) := do
  if !e.getUsedConstants.contains ``LeanSVM.Verify.instBEqPubkey then
    return (e, none)
  let mut thms : SimpTheorems := {}
  thms ← thms.addConst ``DslArith.pubkey_beq_eq_pubkeyEq4
  thms ← thms.addConst ``DslArith.pubkey_bne_eq_not_pubkeyEq4
  thms ← thms.addDeclToUnfold ``DslArith.pubkeyEq4
  let ctx ← Simp.mkContext
    (config := { zeta := true, beta := true, iota := true, proj := true })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (res, _) ← Simp.main e ctx
  return (res.expr, res.proof?)

/-- Unrolling recurses once per bound value, past Lean's default limit of 512, so the unrolling
elaborators set their own. The limit is the elaborator's only: the kernel checks the result as always. -/
def withUnrollDepth {α : Type} (x : TermElabM α) : TermElabM α :=
  withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 4096 }) x

private def unrollHandlerCore (extra : Array Name) (e : Expr) : TermElabM Expr := withUnrollDepth do
  let base := unrollBaseDecls ++ (← LeanSVM.Verify.DslUnroll.dslUnrollDecls)
  let mut thms : SimpTheorems := {}
  for n in base ++ extra do
    thms ← thms.addDeclToUnfold n
  for n in unrollRflLemmas do
    thms ← thms.addConst n
  let ctx ← Simp.mkContext
    (config := { zeta := true, beta := true, iota := true, proj := true, decide := true })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (e1, _) ← dsimp e ctx
  let (e2, hCtrl?) ← lowerDslControl (base ++ extra) unrollRflLemmas e1
  let (e3, hPk?) ← lowerPubkeyEq4 e2
  let ty ← inferType e
  let proof ← match hCtrl?, hPk? with
    | none, none => mkAppOptM ``Eq.refl #[ty, e]
    | some hC, none => mkEqSymm hC
    | none, some hP => mkEqSymm hP
    | some hC, some hP => mkEqSymm (← mkEqTrans hC hP)
  mkAppOptM ``verifiedBody #[ty, e3, e, proof]

/-- Flatten a declarative handler application into straight-line, zero-allocation `SolanaM`,
    anchored to the original spec by kernel `Eq.refl` via `verifiedBody`. -/
elab "unroll_handler " "[" ds:ident,* "]" t:term : term => do
  let mut extra : Array Name := #[]
  for id in ds.getElems do
    extra := extra.push (← realizeGlobalConstNoOverloadWithInfo id)
  let e ← elabTerm t none
  unrollHandlerCore extra e

elab "unroll_handler " t:term : term => do
  let e ← elabTerm t none
  unrollHandlerCore #[] e

end UnrollElab

end LeanSVM.Verify.DslEvent
