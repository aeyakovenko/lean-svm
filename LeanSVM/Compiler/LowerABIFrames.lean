import LeanSVM.Compiler.LowerEndToEnd
import LeanSVM.Compiler.LowerScratchCore
import LeanSVM.Compiler.LowerStackAlloc
import LeanSVM.Compiler.LowerFoldedBoolArm

/-!
ABI whole-program composition with explicit reachable scratch ownership.
The ABI path currently supports value actions, layouts, scalar operations, observable memory,
scalar helper calls and returns, packed calls, fallible calls, tagged returns, entry returns,
control flow, zero folds, arithmetic diamonds, immutable rodata, memset, and log64.
Inline source frames retain the surrounding hardware ABI stack and its hidden output pointer.
Programs accepted by the legacy validator retain that complete validation path.
This module is a verified partial implementation of roadmap Steps 58–65.
-/
namespace LeanSVM.Compiler.LowerABIEndToEnd

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.LowerHelpers LeanSVM.Compiler.LowerHelpers.Support
open LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerScratchObs
open LeanSVM.Compiler.LowerRegFacts

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-- Source reachability provides scratch ownership and separation of observable loads. -/
def ABIInvariant (ctx : LowerCtx) (x : Input) (ms : MonoState) : Prop :=
  ABIScratch ctx x ms ∧ LowerMemory.LoadsOutsidePrivate x ms

/-- A scalarized call is identified by its checked resume representation. -/
def scalarizedOkLabel (ctx : LowerCtx) (label : Option String) : Bool :=
  ctx.cert.nodes.toList.any fun n =>
    match n.srcCode, n.succs with
    | .letBind dst (.app _ _) _, [jc, jr] =>
      match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]? with
      | some c, some r => decide (c.irLoc.helperLabel? = label) &&
        match r.varMap.lookup? dst with
        | some (.ctorTag 0 [.reg _, .erased]) | some (.ctorTag 0 [.boolReg _, .erased])
        | some (.ctorTag 0 [.erased, .erased]) | some (.ctorTag 0 [.ctorTag 0 [], .erased])
        | some (.ctorTag 0 [.unitAny, .erased]) => true
        | _ => false
      | _, _ => false
    | _, _ => false

/-- All callers of this label agree on a Bool payload when any caller requires one. -/
def scalarizedOkBoolLabel (ctx : LowerCtx) (label : Option String) : Bool :=
  ctx.cert.nodes.toList.any fun n =>
    match n.srcCode, n.succs with
    | .letBind dst (.app _ _) _, [jc, jr] =>
      match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]? with
      | some c, some r => decide (c.irLoc.helperLabel? = label) &&
        match r.varMap.lookup? dst with
        | some (.ctorTag 0 [.boolReg _, .erased]) => true
        | _ => false
      | _, _ => false
    | _, _ => false

/-- All callers of this label agree on an erased payload when any caller uses one. -/
def scalarizedOkErasedLabel (ctx : LowerCtx) (label : Option String) : Bool :=
  ctx.cert.nodes.toList.any fun n =>
    match n.srcCode, n.succs with
    | .letBind dst (.app _ _) _, [jc, jr] =>
      match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]? with
      | some c, some r => decide (c.irLoc.helperLabel? = label) &&
        match r.varMap.lookup? dst with
        | some (.ctorTag 0 [.erased, .erased]) => true
        | _ => false
      | _, _ => false
    | _, _ => false

/-- All callers of this label agree on a zero-field unit-ctor payload when any caller uses one. -/
def scalarizedOkUnitLabel (ctx : LowerCtx) (label : Option String) : Bool :=
  ctx.cert.nodes.toList.any fun n =>
    match n.srcCode, n.succs with
    | .letBind dst (.app _ _) _, [jc, jr] =>
      match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]? with
      | some c, some r => decide (c.irLoc.helperLabel? = label) &&
        match r.varMap.lookup? dst with
        | some (.ctorTag 0 [.ctorTag 0 [], .erased]) => true
        | _ => false
      | _, _ => false
    | _, _ => false

/-- All callers of this label agree on a mixed unit/erased (`unitAny`) payload when any caller uses one. -/
def scalarizedOkUnitAnyLabel (ctx : LowerCtx) (label : Option String) : Bool :=
  ctx.cert.nodes.toList.any fun n =>
    match n.srcCode, n.succs with
    | .letBind dst (.app _ _) _, [jc, jr] =>
      match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]? with
      | some c, some r => decide (c.irLoc.helperLabel? = label) &&
        match r.varMap.lookup? dst with
        | some (.ctorTag 0 [.unitAny, .erased]) => true
        | _ => false
      | _, _ => false
    | _, _ => false

/-- Hardware continuations resume at ordinary source sites. Inline frames live in the layer below. -/
def DirectKont (ctx : LowerCtx) (k : MonoKont) : Prop :=
  ∀ dst body env, MonoFrame.call dst body env ∈ k →
    ∀ (j : Nat) (t : LowerNode), ctx.cert.nodes[j]? = some t → t.srcCode = body →
      t.kont = .direct none ∧ scalarizedOkLabel ctx t.irLoc.helperLabel? = false

/-- Labels entered by hardware calls from a suspended continuation (or a continuation body
    sharing syntax with a non-direct or scalarized-ok node), closed under nested calls. -/
def suspendedLabels (ctx : LowerCtx) : List String :=
  let calls := ctx.cert.nodes.toList.filter fun n =>
    n.rule == .helperCall || n.rule == .argPack
  let scalarOkLbls : List (Option String) := (ctx.cert.nodes.toList.filterMap fun n =>
    match n.srcCode, n.succs with
    | .letBind dst (.app _ _) _, [jc, jr] =>
      match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]? with
      | some c, some r =>
        match r.varMap.lookup? dst with
        | some (.ctorTag 0 [.reg _, .erased]) | some (.ctorTag 0 [.boolReg _, .erased])
        | some (.ctorTag 0 [.erased, .erased]) | some (.ctorTag 0 [.ctorTag 0 [], .erased])
        | some (.ctorTag 0 [.unitAny, .erased]) => some c.irLoc.helperLabel?
        | _ => none
      | _, _ => none
    | _, _ => none).eraseDups
  let badNodes := ctx.cert.nodes.toList.filter fun t =>
    decide (t.kont ≠ .direct none) || scalarOkLbls.contains t.irLoc.helperLabel?
  let seed : List String := (calls.filterMap fun n =>
    let nonDirect := decide (n.kont ≠ .direct none) ||
      match n.srcCode with
      | .letBind _ _ body => badNodes.any (fun t => decide (t.srcCode = body))
      | _ => false
    if nonDirect then
      match n.succs with
      | j :: _ => (ctx.cert.nodes[j]?).bind (fun c => c.irLoc.helperLabel?)
      | [] => none
    else none).eraseDups
  let step (ls : List String) : List String :=
    let next := calls.filterMap fun n =>
      match n.irLoc.helperLabel? with
      | some p =>
        if ls.contains p then
          match n.succs with
          | j :: _ => (ctx.cert.nodes[j]?).bind (fun c => c.irLoc.helperLabel?)
          | [] => none
        else none
      | none => none
    (ls ++ next).eraseDups
  Nat.repeat step (ctx.target.helpers.size + 1) seed

/-- Whether `label` can be entered while a source-only continuation is suspended. -/
def suspendedLabel (ctx : LowerCtx) (label : Option String) : Bool :=
  match label with
  | none => false
  | some l => (suspendedLabels ctx).contains l

/-- Precomputed per-program tables eliminating repeated full-certificate scans per node. -/
structure ABITables where
  modes : ModeTable
  scalarOk : List (Option String)
  scalarOkBool : List (Option String)
  scalarOkErased : List (Option String)
  scalarOkUnit : List (Option String)
  scalarOkUnitAny : List (Option String)
  suspended : List String
  badBodyNodes : List LowerNode

private def isScalarOkRep : VarRep → Bool
  | .ctorTag 0 [.reg _, .erased] | .ctorTag 0 [.boolReg _, .erased]
  | .ctorTag 0 [.erased, .erased] | .ctorTag 0 [.ctorTag 0 [], .erased]
  | .ctorTag 0 [.unitAny, .erased] => true
  | _ => false

private def isScalarOkBoolRep : VarRep → Bool
  | .ctorTag 0 [.boolReg _, .erased] => true
  | _ => false

private def isScalarOkErasedRep : VarRep → Bool
  | .ctorTag 0 [.erased, .erased] => true
  | _ => false

private def isScalarOkUnitRep : VarRep → Bool
  | .ctorTag 0 [.ctorTag 0 [], .erased] => true
  | _ => false

private def isScalarOkUnitAnyRep : VarRep → Bool
  | .ctorTag 0 [.unitAny, .erased] => true
  | _ => false

private def scalarOkMatchPred? (pred : VarRep → Bool) (ctx : LowerCtx) (n : LowerNode) :
    Option (Option String) :=
  match n.srcCode, n.succs with
  | .letBind dst (.app _ _) _, [jc, jr] =>
    match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]? with
    | some c, some r =>
      match r.varMap.lookup? dst with
      | some rep => if pred rep then some c.irLoc.helperLabel? else none
      | none => none
    | _, _ => none
  | _, _ => none

private def addOptLabel (f : LowerNode → Option (Option String))
    (acc : List (Option String)) (n : LowerNode) : List (Option String) :=
  match f n with
  | some a => if acc.contains a then acc else a :: acc
  | none => acc

/-- Build all per-program ABI lookup tables once per program. -/
def buildABITables (ctx : LowerCtx) : ABITables :=
  let ns := ctx.cert.nodes.toList
  let modes := buildModeTable ctx
  let scalarOk := ns.foldl (addOptLabel (scalarOkMatchPred? isScalarOkRep ctx)) []
  let scalarOkBool := ns.foldl (addOptLabel (scalarOkMatchPred? isScalarOkBoolRep ctx)) []
  let scalarOkErased := ns.foldl (addOptLabel (scalarOkMatchPred? isScalarOkErasedRep ctx)) []
  let scalarOkUnit := ns.foldl (addOptLabel (scalarOkMatchPred? isScalarOkUnitRep ctx)) []
  let scalarOkUnitAny := ns.foldl (addOptLabel (scalarOkMatchPred? isScalarOkUnitAnyRep ctx)) []
  let suspended := suspendedLabels ctx
  let badBodyNodes := ns.filter fun t =>
    decide (t.kont ≠ .direct none) || scalarOk.contains t.irLoc.helperLabel?
  { modes, scalarOk, scalarOkBool, scalarOkErased, scalarOkUnit, scalarOkUnitAny,
    suspended, badBodyNodes }

def ABITables.classification? (tbl : ABITables) (label : String) : Option Mode :=
  classificationWith tbl.modes label

def ABITables.modeOf (tbl : ABITables) (label : Option String) : Mode :=
  modeOfWith tbl.modes label

def ABITables.scalarizedOkLabel (tbl : ABITables) (label : Option String) : Bool :=
  tbl.scalarOk.contains label

def ABITables.scalarizedOkBoolLabel (tbl : ABITables) (label : Option String) : Bool :=
  tbl.scalarOkBool.contains label

def ABITables.scalarizedOkErasedLabel (tbl : ABITables) (label : Option String) : Bool :=
  tbl.scalarOkErased.contains label

def ABITables.scalarizedOkUnitLabel (tbl : ABITables) (label : Option String) : Bool :=
  tbl.scalarOkUnit.contains label

def ABITables.scalarizedOkUnitAnyLabel (tbl : ABITables) (label : Option String) : Bool :=
  tbl.scalarOkUnitAny.contains label

def ABITables.suspendedLabel (tbl : ABITables) (label : Option String) : Bool :=
  match label with
  | none => false
  | some l => tbl.suspended.contains l

private theorem foldl_addOptLabel_contains (f : LowerNode → Option (Option String))
    (ns : List LowerNode) (x : Option String) :
    ∀ (acc : List (Option String)),
      (ns.foldl (addOptLabel f) acc).contains x =
        (acc.contains x ||
          ns.any (fun n => match f n with | some a => decide (a = x) | none => false)) := by
  induction ns with
  | nil =>
    intro acc
    simp
  | cons n rest ih =>
    intro acc
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    unfold addOptLabel
    cases hf : f n with
    | none => simp
    | some a =>
      dsimp only
      by_cases hax : a = x
      · subst hax
        cases hc : acc.contains a with
        | true =>
          have hmem : a ∈ acc := List.contains_iff_mem.mp hc
          simp [hmem]
        | false => simp
      · cases hc : acc.contains a with
        | true => simp [hax]
        | false => simp [hax, Ne.symm hax]

theorem ABITables.classification?_build (ctx : LowerCtx) (label : String) :
    (buildABITables ctx).classification? label = LowerHelperABI.classification? ctx label :=
  classificationWith_buildModeTable ctx label

theorem ABITables.modeOf_build (ctx : LowerCtx) (label : Option String) :
    (buildABITables ctx).modeOf label = LowerHelperABI.modeOf ctx label :=
  modeOfWith_buildModeTable ctx label

private theorem any_congr_eq {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [h a, ih]

private theorem scalarOkMatchPred_any_eq (pred : VarRep → Bool)
    (ctx : LowerCtx) (label : Option String) :
    (ctx.cert.nodes.toList.foldl (addOptLabel (scalarOkMatchPred? pred ctx)) []).contains label =
      ctx.cert.nodes.toList.any (fun n =>
        match n.srcCode, n.succs with
        | .letBind dst (.app _ _) _, [jc, jr] =>
          match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]? with
          | some c, some r => decide (c.irLoc.helperLabel? = label) &&
            match r.varMap.lookup? dst with
            | some rep => pred rep
            | none => false
          | _, _ => false
        | _, _ => false) := by
  rw [foldl_addOptLabel_contains]
  simp only [List.contains_nil, Bool.false_or]
  apply any_congr_eq
  intro n
  unfold scalarOkMatchPred?
  cases hsrc : n.srcCode with
  | letBind dst rhs body =>
    cases hrhs : rhs with
    | app fn args =>
      cases hsucc : n.succs with
      | nil => rfl
      | cons jc rest =>
        cases hrest : rest with
        | nil => rfl
        | cons jr rest2 =>
          cases hrest2 : rest2 with
          | nil =>
            cases hjc : ctx.cert.nodes[jc]? with
            | none => simp [hjc]
            | some c =>
              cases hjr : ctx.cert.nodes[jr]? with
              | none => simp [hjc, hjr]
              | some r =>
                cases hlu : r.varMap.lookup? dst with
                | none => simp [hjc, hjr, hlu]
                | some rep =>
                  cases hpr : pred rep with
                  | true => simp [hjc, hjr, hlu, hpr]
                  | false => simp [hjc, hjr, hlu, hpr]
          | cons _ _ => rfl
    | _ => rfl
  | _ => rfl

private theorem lookup_isScalarOkRep (o : Option VarRep) :
    (match o with | some rep => isScalarOkRep rep | none => false) =
      match o with
      | some (.ctorTag 0 [.reg _, .erased]) | some (.ctorTag 0 [.boolReg _, .erased])
      | some (.ctorTag 0 [.erased, .erased]) | some (.ctorTag 0 [.ctorTag 0 [], .erased])
      | some (.ctorTag 0 [.unitAny, .erased]) => true
      | _ => false := by
  cases o with
  | none => rfl
  | some rep =>
    dsimp only
    unfold isScalarOkRep
    split
    all_goals try rfl
    split
    all_goals simp_all

private theorem lookup_isScalarOkBoolRep (o : Option VarRep) :
    (match o with | some rep => isScalarOkBoolRep rep | none => false) =
      match o with
      | some (.ctorTag 0 [.boolReg _, .erased]) => true
      | _ => false := by
  cases o with
  | none => rfl
  | some rep =>
    dsimp only
    unfold isScalarOkBoolRep
    split
    all_goals try rfl
    split
    all_goals simp_all

private theorem lookup_isScalarOkErasedRep (o : Option VarRep) :
    (match o with | some rep => isScalarOkErasedRep rep | none => false) =
      match o with
      | some (.ctorTag 0 [.erased, .erased]) => true
      | _ => false := by
  cases o with
  | none => rfl
  | some rep =>
    dsimp only
    unfold isScalarOkErasedRep
    split
    all_goals try rfl
    split
    all_goals simp_all

private theorem lookup_isScalarOkUnitRep (o : Option VarRep) :
    (match o with | some rep => isScalarOkUnitRep rep | none => false) =
      match o with
      | some (.ctorTag 0 [.ctorTag 0 [], .erased]) => true
      | _ => false := by
  cases o with
  | none => rfl
  | some rep =>
    dsimp only
    unfold isScalarOkUnitRep
    split
    all_goals try rfl
    split
    all_goals simp_all

private theorem lookup_isScalarOkUnitAnyRep (o : Option VarRep) :
    (match o with | some rep => isScalarOkUnitAnyRep rep | none => false) =
      match o with
      | some (.ctorTag 0 [.unitAny, .erased]) => true
      | _ => false := by
  cases o with
  | none => rfl
  | some rep =>
    dsimp only
    unfold isScalarOkUnitAnyRep
    split
    all_goals try rfl
    split
    all_goals simp_all

theorem ABITables.scalarizedOkLabel_build (ctx : LowerCtx) (label : Option String) :
    (buildABITables ctx).scalarizedOkLabel label =
      LowerABIEndToEnd.scalarizedOkLabel ctx label := by
  unfold ABITables.scalarizedOkLabel buildABITables LowerABIEndToEnd.scalarizedOkLabel
  dsimp only
  rw [scalarOkMatchPred_any_eq]
  apply any_congr_eq
  intro n
  simp only [lookup_isScalarOkRep]

theorem ABITables.scalarizedOkBoolLabel_build (ctx : LowerCtx) (label : Option String) :
    (buildABITables ctx).scalarizedOkBoolLabel label =
      LowerABIEndToEnd.scalarizedOkBoolLabel ctx label := by
  unfold ABITables.scalarizedOkBoolLabel buildABITables LowerABIEndToEnd.scalarizedOkBoolLabel
  dsimp only
  rw [scalarOkMatchPred_any_eq]
  apply any_congr_eq
  intro n
  simp only [lookup_isScalarOkBoolRep]

theorem ABITables.scalarizedOkErasedLabel_build (ctx : LowerCtx) (label : Option String) :
    (buildABITables ctx).scalarizedOkErasedLabel label =
      LowerABIEndToEnd.scalarizedOkErasedLabel ctx label := by
  unfold ABITables.scalarizedOkErasedLabel buildABITables LowerABIEndToEnd.scalarizedOkErasedLabel
  dsimp only
  rw [scalarOkMatchPred_any_eq]
  apply any_congr_eq
  intro n
  simp only [lookup_isScalarOkErasedRep]

theorem ABITables.scalarizedOkUnitLabel_build (ctx : LowerCtx) (label : Option String) :
    (buildABITables ctx).scalarizedOkUnitLabel label =
      LowerABIEndToEnd.scalarizedOkUnitLabel ctx label := by
  unfold ABITables.scalarizedOkUnitLabel buildABITables LowerABIEndToEnd.scalarizedOkUnitLabel
  dsimp only
  rw [scalarOkMatchPred_any_eq]
  apply any_congr_eq
  intro n
  simp only [lookup_isScalarOkUnitRep]

theorem ABITables.scalarizedOkUnitAnyLabel_build (ctx : LowerCtx) (label : Option String) :
    (buildABITables ctx).scalarizedOkUnitAnyLabel label =
      LowerABIEndToEnd.scalarizedOkUnitAnyLabel ctx label := by
  unfold ABITables.scalarizedOkUnitAnyLabel buildABITables
    LowerABIEndToEnd.scalarizedOkUnitAnyLabel
  dsimp only
  rw [scalarOkMatchPred_any_eq]
  apply any_congr_eq
  intro n
  simp only [lookup_isScalarOkUnitAnyRep]

theorem ABITables.suspendedLabel_build (ctx : LowerCtx) (label : Option String) :
    (buildABITables ctx).suspendedLabel label = LowerABIEndToEnd.suspendedLabel ctx label :=
  rfl

theorem ABITables.badBodyNodes_build (ctx : LowerCtx) (body : MonoCode) :
    (buildABITables ctx).badBodyNodes.all (fun t => decide (t.srcCode ≠ body)) =
      ctx.cert.nodes.toList.all (fun t =>
        if t.srcCode = body then
          decide (t.kont = .direct none ∧
            LowerABIEndToEnd.scalarizedOkLabel ctx t.irLoc.helperLabel? = false)
        else true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h t ht
    by_cases hsb : t.srcCode = body
    · simp only [hsb, ↓reduceIte, decide_eq_true_eq]
      have hnotbad : (decide (t.kont ≠ .direct none) ||
          (buildABITables ctx).scalarOk.contains t.irLoc.helperLabel?) = false := by
        cases hb : (decide (t.kont ≠ .direct none) ||
            (buildABITables ctx).scalarOk.contains t.irLoc.helperLabel?) with
        | false => rfl
        | true =>
          have hmem : t ∈ (buildABITables ctx).badBodyNodes := by
            unfold buildABITables
            exact List.mem_filter.mpr ⟨ht, hb⟩
          exact absurd hsb (h t hmem)
      rw [Bool.or_eq_false_iff] at hnotbad
      have hk : t.kont = .direct none :=
        Classical.not_not.mp (of_decide_eq_false hnotbad.1)
      have hs : LowerABIEndToEnd.scalarizedOkLabel ctx t.irLoc.helperLabel? = false := by
        have hs' : (buildABITables ctx).scalarizedOkLabel t.irLoc.helperLabel? = false := hnotbad.2
        rw [ABITables.scalarizedOkLabel_build] at hs'
        exact hs'
      exact ⟨hk, hs⟩
    · simp [hsb]
  · intro h t hmem
    have hfilt : t ∈ ctx.cert.nodes.toList ∧
        (decide (t.kont ≠ .direct none) ||
          (buildABITables ctx).scalarOk.contains t.irLoc.helperLabel?) = true :=
      List.mem_filter.mp hmem
    intro hsb
    have ht := h t hfilt.1
    simp only [hsb, ↓reduceIte, decide_eq_true_eq] at ht
    obtain ⟨hk, hs⟩ := ht
    have hsc : (buildABITables ctx).scalarOk.contains t.irLoc.helperLabel? = false := by
      change (buildABITables ctx).scalarizedOkLabel t.irLoc.helperLabel? = false
      rw [ABITables.scalarizedOkLabel_build]
      exact hs
    rw [hk, hsc] at hfilt
    simp at hfilt

def ScalarizedOkWait (ctx : LowerCtx) (x : Input) (dst : MonoVar) (body : MonoCode) (e : MonoEnv)
    (fr : CallFrameRel) (c : IRCursor) (depth : Nat) (boolMode : Bool)
    (erasedMode : Bool := false) (unitMode : Bool := false) (unitAnyMode : Bool := false) : Prop :=
  ∃ lbl args rest s,
    c.stmts = .call fr.dst? lbl args :: rest ∧ ctx.cert.nodes[fr.retNode]? = some s ∧
    s.srcCode = body ∧ s.irLoc.func? ctx.target = some c.func ∧ s.irLoc.blockId = c.bid ∧
    (∃ blk, findBlock? c.func.blocks.toList c.bid = some blk ∧
      rest = blk.stmts.toList.drop s.irLoc.stmtIdx) ∧
    c.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * depth) ∧
    c.st.rodataBytes = ctx.target.rodata ∧
    (∀ p ∈ s.varMap, p.1 ≠ dst → ∃ v, e.vars p.1 = some v ∧ p.2.Matches c.st v) ∧
    JpEnvRel ctx s.jpMap e.jps c.st ∧
    (∀ d, s.callDepth? = some d → depth = d) ∧
    (∀ p ∈ s.varMap, p.1 = dst →
      if erasedMode then p.2 = .ctorTag 0 [.erased, .erased]
      else if unitMode then p.2 = .ctorTag 0 [.ctorTag 0 [], .erased]
      else if unitAnyMode then p.2 = .ctorTag 0 [.unitAny, .erased]
      else ∃ r, fr.dst? = some r ∧ p.2 = .ctorTag 0 [okResultRep boolMode r, .erased]) ∧
    (∀ r, fr.dst? = some r →
      (∀ p ∈ s.varMap, p.1 ≠ dst → avoids r p.2 = true) ∧ jpProtected ctx r s.jpMap)

/-- Join-point environment preserved across every local path until `resume`. -/
def JpSavedTo (ctx : LowerCtx) (resume : IRLoc) (ic : IRCursor)
    (jpMap : List (MonoVar × Nat)) (jps : List (MonoVar × MonoJp)) : Prop :=
  ∀ c, InlineFutureTo ctx.target resume ic c → JpEnvRel ctx jpMap jps c.st

theorem JpSavedTo.transport {ctx resume a b jpMap jps}
    (h : JpSavedTo ctx resume a jpMap jps) (hstep : InlineFutureTo ctx.target resume a b) :
    JpSavedTo ctx resume b jpMap jps :=
  fun c hbc => h c (hstep.trans hbc)

theorem JpSavedTo.nil (ctx : LowerCtx) (resume : IRLoc) (ic : IRCursor)
    (jps : List (MonoVar × MonoJp)) : JpSavedTo ctx resume ic [] jps :=
  fun c _ => JpEnvRel.nil ctx jps c.st

/-- Minimum prefix length of `m` whose total `slotWidth` is `k`. -/
def livePrefixLen : VarMap → Nat → Nat
  | _, 0 => 0
  | [], _ + 1 => 0
  | p :: rest, k + 1 =>
    let w := p.2.slotWidth
    if w == 0 then 1 + livePrefixLen rest (k + 1)
    else if k + 1 < w then 0
    else 1 + livePrefixLen rest (k + 1 - w)

theorem livePrefixLen_le :
    ∀ (m : VarMap) (k n : Nat),
      ((m.take n).map (fun p => p.2.slotWidth)).sum = k →
      livePrefixLen m k ≤ n := by
  intro m
  induction m with
  | nil =>
    intro k n _
    cases k
    all_goals exact Nat.zero_le _
  | cons p rest ih =>
    intro k n h
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      cases n with
      | zero => simp at h
      | succ n' =>
        simp only [livePrefixLen]
        by_cases hw : p.2.slotWidth = 0
        · simp only [hw, beq_self_eq_true, ↓reduceIte]
          have h' : ((rest.take n').map (fun q => q.2.slotWidth)).sum = k' + 1 := by
            simpa [List.take_succ_cons, hw] using h
          have hle := ih (k' + 1) n' h'
          omega
        · have hne : (p.2.slotWidth == 0) = false := beq_false_of_ne hw
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          split
          · exact Nat.zero_le _
          · next hge =>
            have h' : ((rest.take n').map (fun q => q.2.slotWidth)).sum =
                k' + 1 - p.2.slotWidth := by
              have hs : p.2.slotWidth +
                  ((rest.take n').map (fun q => q.2.slotWidth)).sum = k' + 1 := by
                simpa [List.take_succ_cons] using h
              omega
            have hle := ih (k' + 1 - p.2.slotWidth) n' h'
            omega

private theorem mem_take_mono {α : Type} {xs : List α} {x : α} :
    ∀ {a b : Nat}, a ≤ b → x ∈ xs.take a → x ∈ xs.take b := by
  induction xs with
  | nil =>
    intro a b _ h
    simp at h
  | cons y ys ih =>
    intro a b hab h
    cases a with
    | zero => simp at h
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.take_succ_cons, List.mem_cons] at h ⊢
        rcases h with rfl | h'
        · exact Or.inl rfl
        · exact Or.inr (ih (Nat.le_of_succ_le_succ hab) h')

/-- Syntactic check that all captured variables of `roots` (and their nested join points) survive
    along every local execution path from `n` to `t`. -/
def jpMapSavedTo (ctx : LowerCtx) (n t : LowerNode) (roots : List (MonoVar × Nat)) : Bool :=
  let ids := jpClosure ctx roots
  let cache := LowerInline.mkSavedToCache ctx n t
  roots.all (fun q => decide (q ∈ n.jpMap ∧ q.2 ∈ ids)) &&
  ids.all fun i =>
    match ctx.cert.nodes[i]? with
    | none => false
    | some e =>
      match e.irLoc.func? ctx.target with
      | none => false
      | some f =>
        match findBlock? f.blocks.toList e.irLoc.blockId with
        | none => false
        | some blk =>
          (e.varMap.drop (livePrefixLen e.varMap blk.params.size)).all
            (fun p => cache.check ctx n t p.2) &&
          e.jpMap.all (fun q => decide (q.2 ∈ ids))

private theorem jpEnvRel_future_aux {ctx : LowerCtx} {n t : LowerNode} {ids : List Nat}
    {ic c : IRCursor} {blk0 : Block}
    (hf0 : n.irLoc.func? ctx.target = some ic.func) (hb0 : ic.bid = n.irLoc.blockId)
    (hblk0 : findBlock? ic.func.blocks.toList ic.bid = some blk0)
    (hstmts0 : ic.stmts = blk0.stmts.toList.drop n.irLoc.stmtIdx)
    (hfut : InlineFutureTo ctx.target t.irLoc ic c)
    (hclosed : ∀ i ∈ ids, ∃ e f blk, ctx.cert.nodes[i]? = some e ∧
      e.irLoc.func? ctx.target = some f ∧ findBlock? f.blocks.toList e.irLoc.blockId = some blk ∧
      (∀ p ∈ e.varMap.drop (livePrefixLen e.varMap blk.params.size),
        LowerInline.savedTo ctx n t p.2 = true) ∧
      ∀ q ∈ e.jpMap, q.2 ∈ ids) :
    ∀ {jm jps st0}, st0 = ic.st → (∀ q ∈ jm, q.2 ∈ ids) → JpEnvRel ctx jm jps st0 →
      JpEnvRel ctx jm jps c.st := by
  intro jm jps st0 hst hmem hj
  induction hj with
  | @mk jm' js' _ hv hj' ih =>
    subst hst
    refine .mk ?_ ?_
    · intro q hq
      obtain ⟨jp, e, hfind, he, hbody, hpar, hlive, hvars⟩ := hv q hq
      obtain ⟨e', f, blk, he', hfe, hbe, hdrop, _⟩ := hclosed q.2 (hmem q hq)
      have heq : e' = e := Option.some.inj (he'.symm.trans he)
      subst heq
      refine ⟨jp, e', hfind, he, hbody, hpar, hlive, ?_⟩
      intro p hp hnot
      obtain ⟨val, hval, hmatch⟩ := hvars p hp hnot
      have hle : livePrefixLen e'.varMap blk.params.size ≤ jp.params.length :=
        livePrefixLen_le e'.varMap blk.params.size jp.params.length (hlive f blk hfe hbe)
      have hsplit : p ∈ e'.varMap.take (livePrefixLen e'.varMap blk.params.size) ∨
          p ∈ e'.varMap.drop (livePrefixLen e'.varMap blk.params.size) := by
        rw [← List.mem_append, List.take_append_drop]
        exact hp
      have hpDrop : p ∈ e'.varMap.drop (livePrefixLen e'.varMap blk.params.size) := by
        rcases hsplit with htk | hdr
        · exfalso
          have htk' := mem_take_mono hle htk
          have hin : p.1 ∈ (e'.varMap.take jp.params.length).map Prod.fst :=
            List.mem_map.mpr ⟨p, htk', rfl⟩
          rw [hpar] at hin
          exact hnot hin
        · exact hdr
      exact ⟨val, hval,
        LowerInline.savedTo_sound (hdrop p hpDrop) hmatch hf0 hb0 ⟨blk0, hblk0, hstmts0⟩ c hfut⟩
    · intro q hq jp e hfind he
      obtain ⟨e', _, _, he', _, _, _, hsub⟩ := hclosed q.2 (hmem q hq)
      have heq : e' = e := Option.some.inj (he'.symm.trans he)
      subst heq
      exact ih q hq jp e' hfind he rfl hsub

theorem jpMapSavedTo_sound {ctx : LowerCtx} {n t : LowerNode} {roots : List (MonoVar × Nat)}
    {jps : List (MonoVar × MonoJp)} {ic : IRCursor} {blk0 : Block}
    (hsaved : jpMapSavedTo ctx n t roots = true)
    (hf0 : n.irLoc.func? ctx.target = some ic.func) (hb0 : ic.bid = n.irLoc.blockId)
    (hblk0 : findBlock? ic.func.blocks.toList ic.bid = some blk0)
    (hstmts0 : ic.stmts = blk0.stmts.toList.drop n.irLoc.stmtIdx)
    (hj : JpEnvRel ctx n.jpMap jps ic.st) :
    JpSavedTo ctx t.irLoc ic roots jps := by
  unfold jpMapSavedTo at hsaved
  obtain ⟨hroots, hids⟩ := Bool.and_eq_true_iff.mp hsaved
  have hroots' : ∀ q ∈ roots, q ∈ n.jpMap ∧ q.2 ∈ jpClosure ctx roots := by
    intro q hq
    exact of_decide_eq_true (List.all_eq_true.mp hroots q hq)
  have hclosed : ∀ i ∈ jpClosure ctx roots, ∃ e f blk, ctx.cert.nodes[i]? = some e ∧
      e.irLoc.func? ctx.target = some f ∧ findBlock? f.blocks.toList e.irLoc.blockId = some blk ∧
      (∀ p ∈ e.varMap.drop (livePrefixLen e.varMap blk.params.size),
        LowerInline.savedTo ctx n t p.2 = true) ∧
      ∀ q ∈ e.jpMap, q.2 ∈ jpClosure ctx roots := by
    intro i hi
    have hh := List.all_eq_true.mp hids i hi
    cases he : ctx.cert.nodes[i]? with
    | none => simp [he] at hh
    | some e =>
      simp only [he] at hh
      cases hfe : e.irLoc.func? ctx.target with
      | none => simp [hfe] at hh
      | some f =>
        simp only [hfe] at hh
        cases hbe : findBlock? f.blocks.toList e.irLoc.blockId with
        | none => simp [hbe] at hh
        | some blk =>
          simp only [hbe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hh
          exact ⟨e, f, blk, rfl, hfe, hbe,
            fun p hp => LowerInline.savedToCache_sound (hh.1 p hp), hh.2⟩
  intro c hfut
  exact jpEnvRel_future_aux hf0 hb0 hblk0 hstmts0 hfut hclosed rfl
    (fun q hq => (hroots' q hq).2) (jp_subset (fun q hq => (hroots' q hq).1) hj)

/-- Source-only continuations surround the existing hardware ABI stack. -/
inductive ABIFramesWith
    (cap : LowerCtx → IRLoc → IRCursor → VarRep → MonoVal → Prop)
    (jcap : LowerCtx → IRLoc → IRCursor → List (MonoVar × Nat) → List (MonoVar × MonoJp) → Prop)
    (ctx : LowerCtx) (x : Input) :
    Mode → IRCursor → Option String → KontMode → MonoKont → List CallFrameRel → List IRCursor → Prop
  | base {m ic label k ks cs} : Frames ctx x m k ks cs → DirectKont ctx k →
      scalarizedOkLabel ctx label = false →
      ABIFramesWith cap jcap ctx x m ic label (.direct none) k ks cs
  | inline {m ic label j dst body env k ks cs t} :
      ctx.cert.nodes[j]? = some t → t.srcCode = body →
      jcap ctx t.irLoc ic t.jpMap env.jps →
      (∀ d, t.callDepth? = some d → ks.length = d) →
      (∀ p ∈ t.varMap, p.1 ≠ dst →
        ∃ v, env.vars p.1 = some v ∧ cap ctx t.irLoc ic p.2 v) →
      ABIFramesWith cap jcap ctx x m ic label t.kont k ks cs →
      ABIFramesWith cap jcap ctx x m ic label (.direct (some (j, dst))) (.call dst body env :: k) ks cs
  | lift {m ic label i ds k ks cs} : ABIFramesWith cap jcap ctx x m ic label (.direct i) k ks cs →
      ABIFramesWith cap jcap ctx x m ic label (.loop i ds) k ks cs
  | tail {m ic label i ds dst env k ks cs} : dst ∈ ds →
      ABIFramesWith cap jcap ctx x m ic label (.loop i ds) k ks cs →
      ABIFramesWith cap jcap ctx x m ic label (.loop i ds) (.call dst (.ret dst) env :: k) ks cs
  | scalarCall {m ic label dst body env k fr ks caller cs t} :
      m = none → suspendedLabel ctx label = true → scalarizedOkLabel ctx label = false →
      ScalarWait ctx x dst body env fr caller ks.length →
      ctx.cert.nodes[fr.retNode]? = some t →
      (∀ l, Pending ctx t.kont.site l → ¬ l.AtCursor ctx.target caller) →
      ABIFramesWith cap jcap ctx x (modeOf ctx t.irLoc.helperLabel?) caller t.irLoc.helperLabel?
        t.kont k ks cs →
      ABIFramesWith cap jcap ctx x m ic label (.direct none) (.call dst body env :: k)
        (fr :: ks) (caller :: cs)
  | okCall {m ic label dst body env k fr ks caller cs t} :
      m = none → scalarizedOkLabel ctx label = true →
      ScalarizedOkWait ctx x dst body env fr caller ks.length
        (scalarizedOkBoolLabel ctx label) (scalarizedOkErasedLabel ctx label)
        (scalarizedOkUnitLabel ctx label) (scalarizedOkUnitAnyLabel ctx label) →
      ctx.cert.nodes[fr.retNode]? = some t →
      (∀ l, Pending ctx t.kont.site l → ¬ l.AtCursor ctx.target caller) →
      ABIFramesWith cap jcap ctx x (modeOf ctx t.irLoc.helperLabel?) caller t.irLoc.helperLabel?
        t.kont k ks cs →
      ABIFramesWith cap jcap ctx x m ic label (.direct none) (.call dst body env :: k)
        (fr :: ks) (caller :: cs)
  | fallibleCall {m ic label dst body env k fr ks caller cs parent sg errNode ok err callerKont} :
      m = some sg → suspendedLabel ctx label = true → scalarizedOkLabel ctx label = false →
      FallibleWaitFor ctx x dst body env fr caller ks.length parent sg errNode ok err →
      ok.kont = callerKont → err.kont = callerKont →
      (∀ l, Pending ctx callerKont.site l → ¬ l.AtCursor ctx.target caller) →
      (∀ l, Pending ctx callerKont.site l →
        ∀ c : IRCursor, c.func = caller.func → c.bid = caller.bid → c.stmts = [] →
          ¬ l.AtCursor ctx.target c) →
      (∀ l, Pending ctx callerKont.site l →
        ∀ (b : Block) (c : IRCursor), c.func = caller.func → c.bid = ok.irLoc.blockId →
          findBlock? caller.func.blocks.toList ok.irLoc.blockId = some b →
          c.stmts = b.stmts.toList → ¬ l.AtCursor ctx.target c) →
      (∀ l, Pending ctx callerKont.site l →
        ∀ (b : Block) (c : IRCursor), c.func = caller.func → c.bid = err.irLoc.blockId →
          findBlock? caller.func.blocks.toList err.irLoc.blockId = some b →
          c.stmts = b.stmts.toList → ¬ l.AtCursor ctx.target c) →
      ABIFramesWith cap jcap ctx x (modeOf ctx parent) caller parent callerKont k ks cs →
      ABIFramesWith cap jcap ctx x m ic label (.direct none) (.call dst body env :: k)
        (fr :: ks) (caller :: cs)

/-- Legacy frames keep unrestricted capture preservation. -/
abbrev ABIFrames := ABIFramesWith (fun ctx _ => InlineSaved ctx) (fun _ _ _ jm _ => jm = [])

/-- Scoped frames preserve each capture only until its own matching resume. -/
abbrev ABIFramesScoped := ABIFramesWith InlineSavedTo JpSavedTo

namespace ABIFrames
abbrev base := @ABIFramesWith.base (fun ctx _ => InlineSaved ctx) (fun _ _ _ jm _ => jm = [])
abbrev inline := @ABIFramesWith.inline (fun ctx _ => InlineSaved ctx) (fun _ _ _ jm _ => jm = [])
abbrev lift := @ABIFramesWith.lift (fun ctx _ => InlineSaved ctx) (fun _ _ _ jm _ => jm = [])
abbrev tail := @ABIFramesWith.tail (fun ctx _ => InlineSaved ctx) (fun _ _ _ jm _ => jm = [])
abbrev scalarCall :=
  @ABIFramesWith.scalarCall (fun ctx _ => InlineSaved ctx) (fun _ _ _ jm _ => jm = [])
abbrev okCall :=
  @ABIFramesWith.okCall (fun ctx _ => InlineSaved ctx) (fun _ _ _ jm _ => jm = [])
abbrev fallibleCall :=
  @ABIFramesWith.fallibleCall (fun ctx _ => InlineSaved ctx) (fun _ _ _ jm _ => jm = [])
end ABIFrames

namespace ABIFramesScoped
abbrev base := @ABIFramesWith.base InlineSavedTo JpSavedTo
abbrev inline := @ABIFramesWith.inline InlineSavedTo JpSavedTo
abbrev lift := @ABIFramesWith.lift InlineSavedTo JpSavedTo
abbrev tail := @ABIFramesWith.tail InlineSavedTo JpSavedTo
abbrev scalarCall := @ABIFramesWith.scalarCall InlineSavedTo JpSavedTo
abbrev okCall := @ABIFramesWith.okCall InlineSavedTo JpSavedTo
abbrev fallibleCall := @ABIFramesWith.fallibleCall InlineSavedTo JpSavedTo
end ABIFramesScoped

theorem ABIFramesScoped.transport {ctx x m ic ic' label km k ks cs}
    (h : ABIFramesScoped ctx x m ic label km k ks cs) (hr : GuardedFuture ctx km.site ic ic') :
    ABIFramesScoped ctx x m ic' label km k ks cs := by
  induction h generalizing ic' with
  | base hk hd ho => exact .base hk hd ho
  | inline ht hb hj hd hv _ ih =>
    refine .inline ht hb (hj.transport (hr.2 _ (.head ht))) hd ?_ (ih (hr.pop ht))
    intro p hp hn
    obtain ⟨v, he, hm⟩ := hv p hp hn
    exact ⟨v, he, hm.transport (hr.2 _ (.head ht))⟩
  | lift _ ih => exact .lift (ih hr)
  | tail hd _ ih => exact .tail hd (ih hr)
  | scalarCall hm hl ho hw ht hg hk _ => exact .scalarCall hm hl ho hw ht hg hk
  | okCall hm hl hw ht hg hk _ => exact .okCall hm hl hw ht hg hk
  | fallibleCall hm hl ho hw hok herr hg0 hg1 hgOk hgErr hk _ =>
    exact .fallibleCall hm hl ho hw hok herr hg0 hg1 hgOk hgErr hk

theorem ABIFrames.transport {ctx x m ic ic' label km k ks cs}
    (h : ABIFrames ctx x m ic label km k ks cs) (hr : InlineFuture ctx.target ic ic') :
    ABIFrames ctx x m ic' label km k ks cs := by
  induction h generalizing ic' with
  | base hk hd ho => exact .base hk hd ho
  | inline ht hb hj hd hv _ ih =>
    refine .inline ht hb hj hd ?_ (ih hr)
    intro p hp hn
    obtain ⟨v, he, hm⟩ := hv p hp hn
    exact ⟨v, he, fun c hc => hm c (.trans hr hc)⟩
  | lift _ ih => exact .lift (ih hr)
  | tail hd _ ih => exact .tail hd (ih hr)
  | scalarCall hm hl ho hw ht hg hk _ => exact .scalarCall hm hl ho hw ht hg hk
  | okCall hm hl hw ht hg hk _ => exact .okCall hm hl hw ht hg hk
  | fallibleCall hm hl ho hw hok herr hg0 hg1 hgOk hgErr hk _ =>
    exact .fallibleCall hm hl ho hw hok herr hg0 hg1 hgOk hgErr hk

theorem ABIFramesWith.start {cap jcap ctx x m ic label km k ks cs}
    (hsite : km.site = none) (h : ABIFramesWith cap jcap ctx x m ic label (.direct none) k ks cs) :
    ABIFramesWith cap jcap ctx x m ic label km k ks cs := by
  cases km with
  | direct i =>
    change i = none at hsite
    subst i
    exact h
  | loop i ds =>
    change i = none at hsite
    subst i
    exact .lift h

abbrev ABIFrames.start :=
  @ABIFramesWith.start (fun ctx _ => InlineSaved ctx) (fun _ _ _ jm _ => jm = [])
abbrev ABIFramesScoped.start := @ABIFramesWith.start InlineSavedTo JpSavedTo

def abiScopedK : KontSpec :=
  fun ctx n x ic => ABIFramesScoped ctx x (modeOf ctx n.irLoc.helperLabel?) ic n.irLoc.helperLabel? n.kont

abbrev abiK := abiScopedK

theorem ABIFramesScoped.empty {ctx x m ic label km k ks cs}
    (h : ABIFramesScoped ctx x m ic label km k ks cs) (he : k = []) : ks = [] ∧ cs = [] := by
  induction h with
  | base h _ _ =>
    cases he
    cases h
    exact ⟨rfl, rfl⟩
  | inline => cases he
  | lift _ ih => exact ih he
  | tail => cases he
  | scalarCall => cases he
  | okCall => cases he
  | fallibleCall => cases he

theorem ABIFramesScoped.length_le {ctx x m ic label km k ks cs}
    (h : ABIFramesScoped ctx x m ic label km k ks cs) : ks.length ≤ k.length := by
  induction h with
  | base hk _ _ => exact Nat.le_of_eq (Frames.length hk).symm
  | inline _ _ _ _ _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  | lift _ ih => exact ih
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  | scalarCall _ _ _ _ _ _ _ ih => exact Nat.succ_le_succ ih
  | okCall _ _ _ _ _ _ ih => exact Nat.succ_le_succ ih
  | fallibleCall _ _ _ _ _ _ _ _ _ _ _ ih => exact Nat.succ_le_succ ih

theorem abi_empty : EmptyOK abiK := by
  intro ctx n x ic ks cs hk
  exact ABIFramesScoped.empty hk rfl

abbrev NodeSimulationABI (ctx : LowerCtx) (n : LowerNode) :=
  NodeSimulationWith abiK (ABIInvariant ctx) ctx n

abbrev CoreSimulationABI (ctx : LowerCtx) (n : LowerNode) :=
  NodeSimulationWith LowerHelperABI.abiK (ABIInvariant ctx) ctx n

end LeanSVM.Compiler.LowerABIEndToEnd
