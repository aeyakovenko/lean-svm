/-
  Helper ABI validation: syntax-derived modes, continuation frames, shared call parsing, resume checks
  and tagged returns.
  Tagged scalar-payload and Unit returns have complete per-node soundness proofs.
  Fallible-call soundness uses explicit certificate membership.
-/
import LeanSVM.Compiler.LowerHelpers
import LeanSVM.Compiler.LowerControl
import LeanSVM.Compiler.LowerReturn
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerHelperABI

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.LowerHelpers LeanSVM.Compiler.LowerHelpers.Support
open LeanSVM.Compiler.ProgramRefinement

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-- How a fallible helper's success word is read by its callers. -/
structure Sig where
  unitOK : Bool
  unitCtor : Bool := false
  boolOK : Bool := false
  anyUnit : Bool := false
  deriving DecidableEq

/-- The source representation of a unit-success payload (`erased`, `Unit.unit`, or `unitAny`). -/
def Sig.unitPayload (sg : Sig) : VarRep :=
  if sg.anyUnit then .unitAny else if sg.unitCtor then .ctorTag 0 [] else .erased

/-- Source payload representations accepted by a unit/erased fallible success return. -/
def Sig.unitPayloadAccepts (sg : Sig) (r : VarRep) : Bool :=
  if sg.anyUnit then r == .erased || r == .ctorTag 0 [] || r == .unitAny
  else if sg.unitCtor then r == .ctorTag 0 []
  else r == .erased

/-- Payload representation for a non-unit fallible success arm. -/
def Sig.okPayloadRep (sg : Sig) (r : VReg) : VarRep :=
  LowerHelpers.okResultRep sg.boolOK r

/-- `none` uses the scalar return register. -/
abbrev Mode := Option Sig

/-- Integer offsets are checked before conversion to the machine's signed displacement. -/
def exactOffset (i : Int) : Bool :=
  decide ((Int16.ofInt i).toInt = i)

/-- Eight-byte slots must lie in both the allocated area and the current 4096-byte frame. -/
def slotInFrame (f : Func) (off : Int16) : Prop :=
  off.toInt % 8 = 0 ∧ -(Int.ofNat f.stackAllocBytes) ≤ off.toInt ∧
    -4096 ≤ off.toInt ∧ off.toInt + 8 ≤ 0

instance (f : Func) (off : Int16) : Decidable (slotInFrame f off) := by
  unfold slotInFrame
  infer_instance

/-- Separation is expressed on signed displacements, before modular address arithmetic. -/
def separated (a b : Int16) : Prop :=
  Int.natAbs (a.toInt - b.toInt) ≥ 8

instance (a b : Int16) : Decidable (separated a b) := by
  unfold separated
  infer_instance

/-- Relate signed displacements to the modular integer conversion used by address arithmetic. -/
theorem signExt16_ofInt (off : Int16) : signExt16 off = UInt64.ofInt off.toInt := by
  apply UInt64.toNat_inj.mp
  simp [signExt16, Int64.ofInt, UInt64.ofInt, BitVec.toNat_ofInt]
  have hlo := Int.emod_nonneg off.toInt (show (18446744073709551616 : Int) ≠ 0 by decide)
  have hhi := Int.emod_lt_of_pos off.toInt (show (0 : Int) < 18446744073709551616 by decide)
  omega

/-- A tagged exit materializes its constant tag and returns it with the word. -/
theorem tagged_return_run (p : Program) (ic : IRCursor) (blk : Block)
    (source tagReg : VReg) (tag : UInt64)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hstmts : ic.stmts = [.constImm tagReg tag])
    (hterm : blk.term = .retTagWord tagReg source) (hne : source ≠ tagReg) :
    ∃ ce, IRSegs p ic ce ∧ ce.RetTagWord tag (ic.st.vregs source) ic.st.mem ic.env := by
  let c1 : IRCursor := { ic with stmts := [], st := ic.st.setVReg tagReg tag }
  refine ⟨c1, .step (.plain (c := ic) hstmts rfl rfl) (.refl _), rfl, blk, hblk, ?_, rfl, rfl⟩
  simp [hterm, evalIRTerm, c1, IRState.setVReg, hne]

/-- The result registers of a call statement: one optional word, or a tag and a word (`callTagWord`). -/
inductive CallResult where
  | word (dst : Option VReg)
  | tagWord (tag word : VReg)
  deriving DecidableEq

/-- The register that receives `r0`. -/
def CallResult.dst? : CallResult → Option VReg
  | .word d => d
  | .tagWord t _ => some t

/-- A call is parsed at its certificate location, before its materialization prefix. -/
structure CallSyntax where
  result : CallResult
  label : String
  args : Array VReg
  constPrefix : List (VReg × UInt64) := []
  deriving DecidableEq

/-- The call statement itself. -/
def CallSyntax.stmt (call : CallSyntax) : Stmt :=
  match call.result with
  | .word d => .call d call.label call.args
  | .tagWord t w => .callTagWord t w call.label call.args

theorem callee?_stmt (call : CallSyntax) : callee? call.stmt = some (call.label, call.args) := by
  cases call with
  | mk result label args _ =>
    cases result
    all_goals rfl

/-- Parse a leading prefix of `Stmt.constImm` materializations followed by a call statement. -/
def parseCallStmts : List Stmt → Option (CallSyntax × List Stmt)
  | .call dst lbl args :: rest => some (⟨.word dst, lbl, args, []⟩, rest)
  | .callTagWord t w lbl args :: rest => some (⟨.tagWord t w, lbl, args, []⟩, rest)
  | .constImm r v :: rest =>
    (parseCallStmts rest).map fun (c, tail) =>
      ({ c with constPrefix := (r, v) :: c.constPrefix }, tail)
  | _ => none

theorem parseCallStmts_eq {stmts : List Stmt} {call : CallSyntax} {rest : List Stmt}
    (h : parseCallStmts stmts = some (call, rest)) :
    stmts = call.constPrefix.map (fun q => Stmt.constImm q.1 q.2) ++ call.stmt :: rest := by
  induction stmts generalizing call rest with
  | nil => simp [parseCallStmts] at h
  | cons s tl ih =>
    cases s with
    | call dst lbl args =>
      simp only [parseCallStmts, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | callTagWord t w lbl args =>
      simp only [parseCallStmts, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | constImm r v =>
      simp only [parseCallStmts, Option.map_eq_some_iff] at h
      obtain ⟨⟨c, tail⟩, hc, hpair⟩ := h
      cases hpair
      have htl := ih hc
      simp only [List.map_cons, List.cons_append, CallSyntax.stmt]
      exact congrArg (Stmt.constImm r v :: ·) htl
    | _ => simp [parseCallStmts] at h

/-- The call statement at a node's certificate location (after any leading `constImm` prefix). -/
def callSyntax? (ctx : LowerCtx) (n : LowerNode) : Option CallSyntax := do
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  (parseCallStmts (b.stmts.toList.drop n.irLoc.stmtIdx)).map (·.1)

/-- The source destination, both resume nodes, and the `(unitOK, unitCtor, boolOK, anyUnit)` mode. -/
def fallibleArms? (ctx : LowerCtx) (n : LowerNode) :
    Option (LowerNode × LowerNode × Bool × Bool × Bool × Bool) := do
  let .letBind dst (.app _ _) _ := n.srcCode | none
  let [_, ok, err] := n.succs | none
  let s ← ctx.cert.nodes[ok]?
  let e ← ctx.cert.nodes[err]?
  let some (.ctorTag 1 [.reg _, .erased]) := e.varMap.lookup? dst | none
  match s.varMap.lookup? dst with
  | some (.ctorTag 0 [.reg _, .erased]) => pure (s, e, false, false, false, false)
  | some (.ctorTag 0 [.boolReg _, .erased]) => pure (s, e, false, false, true, false)
  | some (.ctorTag 0 [.erased, .erased]) => pure (s, e, true, false, false, false)
  | some (.ctorTag 0 [.ctorTag 0 [], .erased]) => pure (s, e, true, true, false, false)
  | some (.ctorTag 0 [.unitAny, .erased]) => pure (s, e, true, false, false, true)
  | _ => none

/-- Classification of an individual call site. Failure is distinct from scalar mode. -/
def siteMode? (ctx : LowerCtx) (n : LowerNode) : Option Mode := do
  let _ ← callSyntax? ctx n
  match n.rule, n.succs with
  | .helperCall, [_, _] => pure none
  | .helperCall, [_, _, _] => do
    let (_, _, unitOK, unitCtor, boolOK, anyUnit) ← fallibleArms? ctx n
    pure (some ⟨unitOK, unitCtor, boolOK, anyUnit⟩)
  | _, _ => none

/-- Only call-rule nodes select the convention, even when other nodes share their IR location. -/
def classification? (ctx : LowerCtx) (label : String) : Option Mode := do
  let sites := ctx.cert.nodes.toList.filter (fun n =>
    n.rule == .helperCall &&
      match callSyntax? ctx n with
      | some c => c.label == label
      | none => false)
  let first :: rest := sites | pure none
  let m ← siteMode? ctx first
  if rest.all (fun n => siteMode? ctx n == some m) then pure m else none

/-- Entry functions have scalar mode. Inconsistent helper classifications are rejected separately. -/
def modeOf (ctx : LowerCtx) (label : Option String) : Mode :=
  label.bind (fun l => (classification? ctx l).getD none)

/-- Precomputed per-helper calling-convention classification table (kernel-reducible). -/
abbrev ModeTable := List (String × Option Mode)

private def updateModeEntry (label : String) (sm : Option Mode) : ModeTable → ModeTable
  | [] => [(label, sm)]
  | (k, cur) :: rest =>
    if k == label then
      let next := match cur with
        | some m => if sm == some m then some m else none
        | none => none
      (k, next) :: rest
    else (k, cur) :: updateModeEntry label sm rest

/-- Single-node update for building `ModeTable` in one linear pass over certificate nodes. -/
def modeTableStep (ctx : LowerCtx) (acc : ModeTable) (n : LowerNode) : ModeTable :=
  if n.rule == .helperCall then
    match callSyntax? ctx n with
    | some c => updateModeEntry c.label (siteMode? ctx n) acc
    | none => acc
  else acc

/-- Build the per-helper mode classification table in one linear pass. -/
def buildModeTable (ctx : LowerCtx) : ModeTable :=
  ctx.cert.nodes.toList.foldl (modeTableStep ctx) []

/-- Look up a helper's calling-convention classification in a precomputed `ModeTable`. -/
def classificationWith (mt : ModeTable) (label : String) : Option Mode :=
  (mt.lookup label).getD (some none)

/-- Look up an optional helper label's calling-convention mode in a precomputed `ModeTable`. -/
def modeOfWith (mt : ModeTable) (label : Option String) : Mode :=
  label.bind (fun l => (classificationWith mt l).getD none)

private def siteMatch (ctx : LowerCtx) (label : String) (n : LowerNode) : Bool :=
  n.rule == .helperCall &&
    match callSyntax? ctx n with
    | some c => c.label == label
    | none => false

private def classifySites (ctx : LowerCtx) : List LowerNode → Option (Option Mode)
  | [] => none
  | first :: rest =>
    some (do
      let m ← siteMode? ctx first
      if rest.all (fun n => siteMode? ctx n == some m) then pure m else none)

private def combineSite (cur : Option (Option Mode)) (sm : Option Mode) : Option (Option Mode) :=
  match cur with
  | none => some sm
  | some (some m) => if sm == some m then some (some m) else some none
  | some none => some none

private theorem classifySites_append_singleton (ctx : LowerCtx)
    (sites : List LowerNode) (n : LowerNode) :
    classifySites ctx (sites ++ [n]) =
      combineSite (classifySites ctx sites) (siteMode? ctx n) := by
  cases sites with
  | nil =>
    cases hsm : siteMode? ctx n with
    | none => simp [classifySites, combineSite, hsm]
    | some m => simp [classifySites, combineSite, hsm]
  | cons first rest =>
    simp only [List.cons_append, classifySites, Bind.bind, Option.bind]
    cases hf : siteMode? ctx first with
    | none => simp [combineSite]
    | some m =>
      cases hall : rest.all (fun x => siteMode? ctx x == some m) with
      | false =>
        simp [combineSite, List.all_append, hall]
      | true =>
        cases hsm : (siteMode? ctx n == some m) with
        | true => simp [combineSite, List.all_append, hall, hsm]
        | false => simp [combineSite, List.all_append, hall, hsm]

private theorem updateModeEntry_lookup_self (label : String) (sm : Option Mode) (acc : ModeTable) :
    (updateModeEntry label sm acc).lookup label = combineSite (acc.lookup label) sm := by
  induction acc with
  | nil =>
    simp [updateModeEntry, List.lookup, combineSite]
  | cons hd rest ih =>
    rcases hd with ⟨k, cur⟩
    unfold updateModeEntry
    by_cases hkl : k = label
    · subst hkl
      simp only [beq_self_eq_true, ↓reduceIte, List.lookup]
      cases cur with
      | none => simp [combineSite]
      | some m =>
        cases hsm : (sm == some m) with
        | true => simp [combineSite, hsm]
        | false => simp [combineSite, hsm]
    · have hkl' : (k == label) = false := beq_false_of_ne hkl
      have hlk' : (label == k) = false := beq_false_of_ne (Ne.symm hkl)
      simp only [hkl', Bool.false_eq_true, ↓reduceIte, List.lookup, hlk']
      exact ih

private theorem updateModeEntry_lookup_ne (l label : String) (sm : Option Mode)
    (h : l ≠ label) (acc : ModeTable) :
    (updateModeEntry l sm acc).lookup label = acc.lookup label := by
  induction acc with
  | nil =>
    have hne : (label == l) = false := beq_false_of_ne (Ne.symm h)
    simp [updateModeEntry, List.lookup, hne]
  | cons hd rest ih =>
    rcases hd with ⟨k, cur⟩
    unfold updateModeEntry
    by_cases hkl : k = l
    · subst hkl
      have hne : (label == k) = false := beq_false_of_ne (Ne.symm h)
      simp [List.lookup, hne]
    · have hkl' : (k == l) = false := beq_false_of_ne hkl
      simp only [hkl', Bool.false_eq_true, ↓reduceIte, List.lookup]
      by_cases hlb : label = k
      · subst hlb
        simp
      · have hlb' : (label == k) = false := beq_false_of_ne hlb
        simp only [hlb']
        exact ih

private theorem modeTableStep_lookup (ctx : LowerCtx) (acc : ModeTable)
    (n : LowerNode) (label : String) :
    (modeTableStep ctx acc n).lookup label =
      if siteMatch ctx label n then combineSite (acc.lookup label) (siteMode? ctx n)
      else acc.lookup label := by
  unfold modeTableStep siteMatch
  cases hrule : n.rule == .helperCall with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    cases hcall : callSyntax? ctx n with
    | none => simp
    | some c =>
      simp only []
      by_cases hl : c.label = label
      · subst hl
        simp [updateModeEntry_lookup_self]
      · have heq : (c.label == label) = false := beq_false_of_ne hl
        simp [heq, updateModeEntry_lookup_ne c.label label _ hl]

private theorem foldl_modeTableStep_lookup (ctx : LowerCtx) (label : String)
    (ns : List LowerNode) :
    ∀ (acc : ModeTable) (prev : List LowerNode),
      acc.lookup label = classifySites ctx (prev.filter (siteMatch ctx label)) →
      (ns.foldl (modeTableStep ctx) acc).lookup label =
        classifySites ctx ((prev ++ ns).filter (siteMatch ctx label)) := by
  induction ns with
  | nil =>
    intro acc prev hacc
    simpa using hacc
  | cons n rest ih =>
    intro acc prev hacc
    simp only [List.foldl_cons]
    have hstep : (modeTableStep ctx acc n).lookup label =
        classifySites ctx ((prev ++ [n]).filter (siteMatch ctx label)) := by
      rw [modeTableStep_lookup, hacc, List.filter_append]
      cases hm : siteMatch ctx label n with
      | false =>
        simp [hm]
      | true =>
        simp [hm, classifySites_append_singleton]
    have hres := ih (modeTableStep ctx acc n) (prev ++ [n]) hstep
    simpa [List.append_assoc] using hres

theorem classificationWith_buildModeTable (ctx : LowerCtx) (label : String) :
    classificationWith (buildModeTable ctx) label = classification? ctx label := by
  unfold classificationWith buildModeTable classification?
  have hfold := foldl_modeTableStep_lookup ctx label ctx.cert.nodes.toList [] [] (by
    simp [classifySites])
  rw [hfold, List.nil_append]
  change (classifySites ctx (ctx.cert.nodes.toList.filter (siteMatch ctx label))).getD (some none) = _
  cases hf : ctx.cert.nodes.toList.filter (siteMatch ctx label) with
  | nil =>
    have hf' : ctx.cert.nodes.toList.filter (fun n =>
        n.rule == .helperCall &&
          match callSyntax? ctx n with
          | some c => c.label == label
          | none => false) = [] := hf
    simp [classifySites, hf']
  | cons first rest =>
    have hf' : ctx.cert.nodes.toList.filter (fun n =>
        n.rule == .helperCall &&
          match callSyntax? ctx n with
          | some c => c.label == label
          | none => false) = first :: rest := hf
    simp [classifySites, hf']

theorem modeOfWith_buildModeTable (ctx : LowerCtx) (label : Option String) :
    modeOfWith (buildModeTable ctx) label = modeOf ctx label := by
  unfold modeOfWith modeOf
  cases label with
  | none => rfl
  | some l => simp [classificationWith_buildModeTable]

/-- The nonrecursive premises of the legacy scalar waiting-frame relation. -/
def ScalarWait (ctx : LowerCtx) (x : Input) (dst : MonoVar) (body : MonoCode) (e : MonoEnv)
    (fr : CallFrameRel) (c : IRCursor) (depth : Nat) : Prop :=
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
    (∀ p ∈ s.varMap, p.1 = dst → ∃ r, fr.dst? = some r ∧ p.2 = .reg r) ∧
    (∀ r, fr.dst? = some r →
      (∀ p ∈ s.varMap, p.1 ≠ dst → avoids r p.2 = true) ∧ jpProtected ctx r s.jpMap)

/-- Saved source facts and protection against the two result registers and the reload destination. -/
def ResumeWait (ctx : LowerCtx) (dst : MonoVar) (body : MonoCode) (e : MonoEnv)
    (caller : IRCursor) (depth : Nat) (parent : Option String)
    (tag word : VReg) (payload : Option VReg) (rep : VarRep) (s : LowerNode) : Prop :=
  s.srcCode = body ∧ s.irLoc.helperLabel? = parent ∧
    s.irLoc.func? ctx.target = some caller.func ∧
    (∀ d, s.callDepth? = some d → depth = d) ∧
    (dst, rep) ∈ s.varMap ∧
    (∀ p ∈ s.varMap, p.1 = dst → p.2 = rep) ∧
    (∀ p ∈ s.varMap, p.1 ≠ dst → ∃ v, e.vars p.1 = some v ∧ p.2.Matches caller.st v) ∧
    JpEnvRel ctx s.jpMap e.jps caller.st ∧
    (∀ r ∈ tag :: word :: payload.toList,
      (∀ p ∈ s.varMap, p.1 ≠ dst → avoids r p.2 = true) ∧ jpProtected ctx r s.jpMap)

/-- Runtime and finite syntax evidence for a waiting two-result call, exposing its nodes: the caller
    branches on the tag, and each arm copies the word first (a unit success has no copy).
    This relation contains no execution or simulation conclusion. -/
def FallibleWaitFor (ctx : LowerCtx) (x : Input) (dst : MonoVar) (body : MonoCode) (e : MonoEnv)
    (fr : CallFrameRel) (c : IRCursor) (depth : Nat) (parent : Option String) (sg : Sig)
    (errNode : Nat) (ok err : LowerNode) : Prop :=
  ∃ (lbl : String) (args : Array VReg) (rest : List Stmt) (tag word : VReg)
      (blk okBlk errBlk : Block) (okPayload : Option VReg) (errPayload : VReg),
    c.stmts = .callTagWord tag word lbl args :: rest ∧ fr.dst? = some tag ∧ tag ≠ word ∧
    classification? ctx lbl = some (some sg) ∧
    c.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * depth) ∧
    c.st.rodataBytes = ctx.target.rodata ∧
    (IRLoc.mk parent c.bid 0).func? ctx.target = some c.func ∧
    ctx.cert.nodes[fr.retNode]? = some ok ∧ ctx.cert.nodes[errNode]? = some err ∧
    findBlock? c.func.blocks.toList c.bid = some blk ∧ rest = [] ∧
    blk.term = .brCmpImm .eq tag 0 ok.irLoc.blockId #[] err.irLoc.blockId #[] ∧
    findBlock? c.func.blocks.toList ok.irLoc.blockId = some okBlk ∧
    findBlock? c.func.blocks.toList err.irLoc.blockId = some errBlk ∧
    okBlk.params = #[] ∧ errBlk.params = #[] ∧
    (if sg.unitOK then
      okPayload = none ∧ ok.irLoc.stmtIdx = 0 ∧
      ResumeWait ctx dst body e c depth parent tag word none (.ctorTag 0 [sg.unitPayload, .erased]) ok
    else ∃ r, okPayload = some r ∧ okBlk.stmts.toList.head? = some (.mov r word) ∧
      ok.irLoc.stmtIdx = 1 ∧
      ResumeWait ctx dst body e c depth parent tag word (some r)
        (.ctorTag 0 [sg.okPayloadRep r, .erased]) ok) ∧
    errBlk.stmts.toList.head? = some (.mov errPayload word) ∧ err.irLoc.stmtIdx = 1 ∧
    ResumeWait ctx dst body e c depth parent tag word (some errPayload)
      (.ctorTag 1 [.reg errPayload, .erased]) err

/-- Existential form of `FallibleWaitFor` for legacy hardware frames. -/
def FallibleWait (ctx : LowerCtx) (x : Input) (dst : MonoVar) (body : MonoCode) (e : MonoEnv)
    (fr : CallFrameRel) (c : IRCursor) (depth : Nat) (parent : Option String) (sg : Sig) : Prop :=
  ∃ errNode ok err, FallibleWaitFor ctx x dst body e fr c depth parent sg errNode ok err

/-- Additional return protocol indexed by the existing structural call-frame record. -/
def Wait (ctx : LowerCtx) (x : Input) (srcFrame : MonoFrame) (fr : CallFrameRel)
    (caller : IRCursor) (depth : Nat) (parent : Option String) (mode : Mode) : Prop :=
  match srcFrame, mode with
  | .call dst body e, none =>
    ScalarWait ctx x dst body e fr caller depth ∧
      (IRLoc.mk parent caller.bid 0).func? ctx.target = some caller.func
  | .call dst body e, some sg => FallibleWait ctx x dst body e fr caller depth parent sg

/-- ABI-aware source frames, sharing the legacy structural stack index. -/
inductive Frames (ctx : LowerCtx) (x : Input) :
    Mode → MonoKont → List CallFrameRel → List IRCursor → Prop
  | nil : Frames ctx x none [] [] []
  | cons {m dst body e k fr ks c cs parent} :
      Wait ctx x (.call dst body e) fr c ks.length parent m →
      Frames ctx x (modeOf ctx parent) k ks cs →
      Frames ctx x m (.call dst body e :: k) (fr :: ks) (c :: cs)

/-- The ABI protocol keeps source continuation depth equal to the structural frame depth. -/
theorem Frames.length {ctx x m k ks cs} (h : Frames ctx x m k ks cs) :
    k.length = ks.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- ABI continuation protocol exported through the generalized certificate interface. -/
def abiK : KontSpec :=
  fun ctx n x _ => Frames ctx x (modeOf ctx n.irLoc.helperLabel?)

/-- ABI frames supply their own continuation protocol, independently of `n.kont`.
    Scalar rules continue to use `PlainK`, which preserves the node's `KontMode`. -/
abbrev ABIK : KontSpec := abiK

theorem abi_empty : EmptyOK abiK := by
  intro ctx n x ic ks cs hk
  unfold abiK at hk
  generalize modeOf ctx n.irLoc.helperLabel? = m at hk
  cases hk
  exact ⟨rfl, rfl⟩

abbrev ABISim (ctx : LowerCtx) (n : LowerNode) :=
  NodeSimulationWith ABIK (fun _ _ => True) ctx n

/-- Definitional compatibility of the legacy invariant-aware interface. -/
theorem plain_simulation (ctx : LowerCtx) (n : LowerNode) (P : Input → MonoState → Prop) :
    NodeSimulationWith PlainK P ctx n = NodeSimulationFor P ctx n := rfl

theorem plain_entry (ctx : LowerCtx) : EntryRelWith PlainK ctx = EntryRel ctx := rfl

private theorem bindParallelVals_append (st : IRState) (a b : List (VReg × UInt64)) :
    bindParallelVals st (a ++ b) = bindParallelVals (bindParallelVals st a) b := by
  induction a generalizing st with
  | nil => rfl
  | cons w a ih => exact ih (st.setVReg w.1 w.2)

/-- Either kind of call statement enters its helper. -/
theorem push_call (p : Program) (c : IRCursor) (call : CallSyntax) (rest : List Stmt) (f : Func)
    (blk : Block) (cs : List IRCursor) (hs : c.stmts = call.stmt :: rest)
    (hf : findHelper? p.helpers.toList call.label = some f) (hlen : call.args.size = f.params.size)
    (hb : findBlock? f.blocks.toList 0 = some blk) :
    StackSegs p (c :: cs) (calleeInit c f blk call.args :: c :: cs) := by
  cases call with
  | mk result label args =>
    cases result with
    | word d => exact .step (.push hs hf (by simpa using hlen) hb) (.refl _)
    | tagWord t w => exact .step (.pushTagWord hs hf (by simpa using hlen) hb) (.refl _)

/-- A helper binding names a source function and a node at the start of the helper's body. -/
def checkHelperBinding (ctx : LowerCtx) (hb : HelperBinding) : Bool := Id.run do
  let some decl := findDecl ctx.source hb.declName | return false
  let some f := findHelper? ctx.target.helpers.toList hb.helperLabel | return false
  let some _ := findBlock? f.blocks.toList 0 | return false
  let some n := ctx.cert.nodes[hb.entryNode]? | return false
  return decide (f.isEntry = false ∧ n.irLoc = ⟨some hb.helperLabel, 0, 0⟩ ∧ n.srcCode = decl.body ∧
    f.params.toList.Nodup)

/-- What `checkHelperBinding` accepts. -/
def HelperBindingValid (ctx : LowerCtx) (hb : HelperBinding) : Prop :=
  ∃ decl f blk n,
    findDecl ctx.source hb.declName = some decl ∧
    findHelper? ctx.target.helpers.toList hb.helperLabel = some f ∧
    findBlock? f.blocks.toList 0 = some blk ∧ ctx.cert.nodes[hb.entryNode]? = some n ∧
    f.isEntry = false ∧ n.irLoc = ⟨some hb.helperLabel, 0, 0⟩ ∧ n.srcCode = decl.body ∧
    f.params.toList.Nodup

theorem checkHelperBinding_sound (ctx : LowerCtx) (hb : HelperBinding)
    (h : checkHelperBinding ctx hb = true) : HelperBindingValid ctx hb := by
  unfold checkHelperBinding at h
  dsimp only [Id.run, Bind.bind, Pure.pure] at h
  split at h
  all_goals try contradiction
  rename_i decl hdecl
  split at h
  all_goals try contradiction
  rename_i f hf
  split at h
  all_goals try contradiction
  rename_i blk hblk
  split at h
  all_goals try contradiction
  rename_i n hn
  exact ⟨decl, f, blk, n, hdecl, hf, hblk, hn, of_decide_eq_true h⟩

/-- Generalized helper links preserve all the original non-helper graph checks. -/
def checkNodeLinksABI (ctx : LowerCtx) : Bool :=
  checkNodeLinks { ctx with cert := { ctx.cert with helpers := #[] } } &&
    ctx.cert.helpers.toList.all (checkHelperBinding ctx)

/-- `checkNodeLinksABI` from its parts. A large certificate proves the one over all nodes block
    by block. -/
theorem checkNodeLinksABI_of_parts (ctx : LowerCtx)
    (hEntry : decide (ctx.cert.entry < ctx.cert.nodes.size) = true)
    (hNodes : ctx.cert.nodes.toList.all (checkNodeLink ctx) = true)
    (hRodata : decide (RodataBound ctx.rodata ctx.target) = true)
    (hHelpers : ctx.cert.helpers.toList.all (checkHelperBinding ctx) = true) :
    checkNodeLinksABI ctx = true := by
  have hNodes' : ctx.cert.nodes.toList.all
      (checkNodeLink { ctx with cert := { ctx.cert with helpers := #[] } }) = true := hNodes
  simp only [checkNodeLinksABI, checkNodeLinks, hEntry, hNodes', hRodata, hHelpers,
    List.all_nil, Bool.and_self]

/-- ABI link checking retains ordinary entry, successor, join, location, and rodata checks. -/
theorem checkNodeLinksABI_graph (ctx : LowerCtx) (h : checkNodeLinksABI ctx = true) :
    NodeLinksValid { ctx with cert := { ctx.cert with helpers := #[] } } := by
  exact checkNodeLinks_sound _ (Bool.and_eq_true_iff.mp h).1

/-- Each original helper binding is checked independently of the non-helper graph checks. -/
theorem checkNodeLinksABI_helpers (ctx : LowerCtx) (h : checkNodeLinksABI ctx = true)
    (b : HelperBinding) (hb : b ∈ ctx.cert.helpers.toList) :
    checkHelper ctx b = true ∨ HelperBindingValid ctx b := by
  have hh := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2) b hb
  exact Or.inr (checkHelperBinding_sound ctx b hh)

/-- Composition keeps the structural checker premise at the ABI-facing boundary. -/
theorem simulation_compose_abi (ctx : LowerCtx) (hLinks : checkNodeLinksABI ctx = true)
    (hEntry : EntryRelWith abiK ctx) (hSim : ∀ n ∈ ctx.cert.nodes.toList, ABISim ctx n) :
    ∀ x y, MonoHalts ctx.source ctx.rodata x y → ∃ z, IRHalts ctx.target x z ∧ ObsEq x y z := by
  have _hValid := checkNodeLinksABI_graph ctx hLinks
  intro x y hy
  exact simulation_compose_with abi_empty (fun _ _ => True) ctx hEntry hSim x y hy (fun _ _ => trivial)

private theorem ctor_fields_sound {m : VarMap} {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {args fs} (h : checkFields m args fs = true) :
    ∃ vs, evalAtoms env args = some vs ∧ VarRep.MatchesList st fs vs := by
  induction args generalizing fs with
  | nil =>
    cases fs
    · exact ⟨[], rfl, True.intro⟩
    · simp [checkFields] at h
  | cons a args ih =>
    cases fs with
    | nil => simp [checkFields] at h
    | cons r fs =>
      obtain ⟨ha, hs⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨v, hv, hr⟩ := value_sound hm (of_decide_eq_true ha)
      obtain ⟨vs, hvs, hrs⟩ := ih hs
      exact ⟨v :: vs, by simp [evalAtoms, hv, hvs], hr, hrs⟩

/-- The constructor case of layout lowering emits no instructions. -/
def checkLayoutABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .layout && match n.srcCode, n.succs with
  | .letBind dst (.ctor tag args) body, [j] =>
    match ctx.cert.nodes[j]? with
    | none => false
    | some s =>
      decide (s.srcCode = body ∧ s.irLoc = n.irLoc ∧
        (s.callDepth? = none ∨ s.callDepth? = n.callDepth?) ∧
        (∀ q ∈ s.jpMap, q ∈ n.jpMap) ∧ ∃ p ∈ s.varMap, p.1 = dst) &&
      VarMap.allMem n.varMap s.varMap (fun p kept =>
        if p.1 = dst then match p.2 with
          | .ctorTag t fs => tag == t && checkFields n.varMap args fs
          | _ => false
        else kept)
  | _, _ => false

/-- This direct lift uses unchanged IR state, rather than assuming arbitrary rules preserve ABI state. -/
theorem checkLayoutABI_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkLayoutABI ctx n = true) : ABISim ctx n := by
  simp only [checkLayoutABI, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst tag args body j hcode hsucc =>
    split at h
    next => contradiction
    next s hn =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true] at h
      obtain ⟨⟨hbody, hloc, hdepth, hjps, _⟩, hvars⟩ := h
      intro ks x ms ic cs hrel _
      obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hblk,
        hm, hh, hsp, hro, hv, hj⟩ := hrel
      subst ms
      rw [hc, hcode]
      refine ⟨?_, ?_⟩
      · intro y hstep
        cases hstep
      · intro code' env' k' mc' hstep
        cases hstep with
        | letVal heval =>
          rename_i val
          cases he : evalAtoms env args with
          | none => simp [evalRhs, he] at heval
          | some vs =>
            simp only [evalRhs, he, RhsOut.val.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, ic, cs, hn, .refl _, ?_⟩
            refine ⟨body, env.bind dst (.ctor tag vs), k, mc, rfl, hbody.symm,
              ?_, ?_, ?_, ?_, ?_, hm, hh, hsp, hro, ?_, ?_⟩
            · simpa only [abiK, hloc] using hk
            · intro d hs
              rcases hdepth with hz | hz
              · simp [hz] at hs
              · exact hd d (hz ▸ hs)
            · simpa only [hloc] using hf
            · simpa only [hloc] using hb
            · simpa only [hloc] using hblk
            · intro p hp
              have hpv := hvars p hp
              by_cases heq : p.1 = dst
              · simp only [heq, ↓reduceIte] at hpv
                refine ⟨.ctor tag vs, by simp [MonoEnv.bind, heq], ?_⟩
                cases hr : p.2 with
                | ctorTag t fs =>
                  simp only [hr, Bool.and_eq_true, beq_iff_eq] at hpv
                  obtain ⟨ht, hfs⟩ := hpv
                  obtain ⟨vs', hev, hmatch⟩ := ctor_fields_sound hv hfs
                  have hvseq := Option.some.inj (he.symm.trans hev)
                  subst vs'
                  exact ⟨ht.symm, hmatch⟩
                | reg | boolReg | constScalar | constNat | erased | unitAny | joinedStep | joinedPair |
                  joinedStruct => simp [hr] at hpv
              · simp only [heq, ↓reduceIte, decide_eq_true_eq] at hpv
                obtain ⟨v, hev, hmatch⟩ := hv p hpv
                exact ⟨v, by simpa [MonoEnv.bind, heq] using hev, hmatch⟩
            · exact jp_subset hjps hj
        | letCall heval =>
          simp only [evalRhs] at heval
          split at heval
          all_goals contradiction
  next => contradiction

/-- Finite caller facts retained by both tagged resume arms. -/
def resumeArmSafe (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar) (body : MonoCode)
    (tag word : VReg) (payload : Option VReg) (rep : VarRep) : Prop :=
  s.srcCode = body ∧ s.irLoc.helperLabel? = n.irLoc.helperLabel? ∧
  (s.callDepth? = none ∨ s.callDepth? = n.callDepth?) ∧
  (dst, rep) ∈ s.varMap ∧
  (∀ p ∈ s.varMap, if p.1 = dst then p.2 = rep else p ∈ n.varMap) ∧
  s.jpMap = n.jpMap ∧
  (∀ r ∈ tag :: word :: payload.toList,
    (∀ p ∈ s.varMap, p.1 ≠ dst → avoids r p.2 = true) ∧ jpProtected ctx r s.jpMap)

instance (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar) (body : MonoCode)
    (tag word : VReg) (payload : Option VReg) (rep : VarRep) :
    Decidable (resumeArmSafe ctx n s dst body tag word payload rep) := by
  unfold resumeArmSafe
  infer_instance

/-- Validate the actual branch and both copies of the word, including all saved-value protections. -/
def checkFallibleResumes (ctx : LowerCtx) (n : LowerNode) (call : CallSyntax)
    (sg : Sig) : Bool := Id.run do
  let .letBind dst (.app _ _) body := n.srcCode | return false
  let [_, ji, je] := n.succs | return false
  let some ok := ctx.cert.nodes[ji]? | return false
  let some err := ctx.cert.nodes[je]? | return false
  let some f := n.irLoc.func? ctx.target | return false
  let some blk := findBlock? f.blocks.toList n.irLoc.blockId | return false
  let some okBlk := findBlock? f.blocks.toList ok.irLoc.blockId | return false
  let some errBlk := findBlock? f.blocks.toList err.irLoc.blockId | return false
  let .tagWord tag word := call.result | return false
  let some (.ctorTag 1 [.reg errReg, .erased]) := err.varMap.lookup? dst | return false
  let common := decide (tag ≠ word ∧
    blk.term = .brCmpImm .eq tag 0 ok.irLoc.blockId #[] err.irLoc.blockId #[] ∧
    blk.stmts.size = n.irLoc.stmtIdx + call.constPrefix.length + 1 ∧
    okBlk.params = #[] ∧ errBlk.params = #[] ∧
    errBlk.stmts.toList.head? = some (.mov errReg word) ∧
    err.irLoc.stmtIdx = 1 ∧
    resumeArmSafe ctx n err dst body tag word (some errReg) (.ctorTag 1 [.reg errReg, .erased]))
  if sg.unitOK then
    return common && decide (ok.irLoc.stmtIdx = 0 ∧
      resumeArmSafe ctx n ok dst body tag word none (.ctorTag 0 [sg.unitPayload, .erased]))
  else
    let okReg? : Option VReg := match ok.varMap.lookup? dst with
      | some (.ctorTag 0 [.reg r, .erased]) => if !sg.boolOK then some r else none
      | some (.ctorTag 0 [.boolReg r, .erased]) => if sg.boolOK then some r else none
      | _ => none
    let some okReg := okReg? | return false
    return common && decide (okBlk.stmts.toList.head? = some (.mov okReg word) ∧
      ok.irLoc.stmtIdx = 1 ∧
      resumeArmSafe ctx n ok dst body tag word (some okReg)
        (.ctorTag 0 [sg.okPayloadRep okReg, .erased]))

/-- The parser of a two-result helper call. It returns the call statement it accepted. -/
def checkedCall? (ctx : LowerCtx) (n : LowerNode) : Option CallSyntax := do
  let .letBind _ (.app fn args) _ := n.srcCode | none
  let call ← callSyntax? ctx n
  let some sg ← siteMode? ctx n | none
  let jc :: jr :: _ := n.succs | none
  let decl ← findDecl ctx.source fn
  let f ← findHelper? ctx.target.helpers.toList call.label
  let _ ← findBlock? f.blocks.toList 0
  let c ← ctx.cert.nodes[jc]?
  let _ ← ctx.cert.nodes[jr]?
  let rs ← argumentRepsWith call.constPrefix n.varMap args call.args.toList
  let sm ← bindReps [] decl.params rs
  let im ← bindReps [] f.params.toList (call.args.toList.map VarRep.reg)
  if classification? ctx call.label ≠ some (some sg) ∨ modeOf ctx c.irLoc.helperLabel? ≠ some sg ∨
      f.isEntry ≠ false ∨ decl.params.length ≠ args.length ∨ call.args.size ≠ f.params.size ∨
      ¬ (call.args.size ≤ 7) ∨ c.srcCode ≠ decl.body ∨ c.irLoc ≠ ⟨some call.label, 0, 0⟩ ∨
      ¬ (c.callDepth? = none ∨ c.callDepth? = n.callDepth?.map (· + 1)) ∨ c.jpMap ≠ [] ∨
      ¬ f.params.toList.Nodup ∨
      ¬ (∀ p ∈ decl.params, ∃ e ∈ c.varMap, e.1 = p) ∨
      ¬ (∀ q ∈ call.constPrefix, (∀ p ∈ n.varMap, avoids q.1 p.2 = true) ∧
        jpProtected ctx q.1 n.jpMap) ∨
      !(ctx.cert.helpers.toList.any (fun hb =>
        decide (hb.declName = fn ∧ hb.helperLabel = call.label ∧ hb.entryNode = jc))) then none else do
    if !(c.varMap.all (fun p => match sm.lookup? p.1 with
      | some sr => argMatchesCallee call.constPrefix im p.2 sr
      | none => false)) then none else
      if checkFallibleResumes ctx n call sg then pure call else none

/-- Validate a two-result call. -/
def checkFallibleCall (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .helperCall && (checkedCall? ctx n).isSome

/-- `checkedCall?` with a precomputed `ModeTable`. -/
def checkedCallWith? (mt : ModeTable) (ctx : LowerCtx) (n : LowerNode) : Option CallSyntax := do
  let .letBind _ (.app fn args) _ := n.srcCode | none
  let call ← callSyntax? ctx n
  let some sg ← siteMode? ctx n | none
  let jc :: jr :: _ := n.succs | none
  let decl ← findDecl ctx.source fn
  let f ← findHelper? ctx.target.helpers.toList call.label
  let _ ← findBlock? f.blocks.toList 0
  let c ← ctx.cert.nodes[jc]?
  let _ ← ctx.cert.nodes[jr]?
  let rs ← argumentRepsWith call.constPrefix n.varMap args call.args.toList
  let sm ← bindReps [] decl.params rs
  let im ← bindReps [] f.params.toList (call.args.toList.map VarRep.reg)
  if classificationWith mt call.label ≠ some (some sg) ∨ modeOfWith mt c.irLoc.helperLabel? ≠ some sg ∨
      f.isEntry ≠ false ∨ decl.params.length ≠ args.length ∨ call.args.size ≠ f.params.size ∨
      ¬ (call.args.size ≤ 7) ∨ c.srcCode ≠ decl.body ∨ c.irLoc ≠ ⟨some call.label, 0, 0⟩ ∨
      ¬ (c.callDepth? = none ∨ c.callDepth? = n.callDepth?.map (· + 1)) ∨ c.jpMap ≠ [] ∨
      ¬ f.params.toList.Nodup ∨
      ¬ (∀ p ∈ decl.params, ∃ e ∈ c.varMap, e.1 = p) ∨
      ¬ (∀ q ∈ call.constPrefix, (∀ p ∈ n.varMap, avoids q.1 p.2 = true) ∧
        jpProtected ctx q.1 n.jpMap) ∨
      !(ctx.cert.helpers.toList.any (fun hb =>
        decide (hb.declName = fn ∧ hb.helperLabel = call.label ∧ hb.entryNode = jc))) then none else do
    if !(c.varMap.all (fun p => match sm.lookup? p.1 with
      | some sr => argMatchesCallee call.constPrefix im p.2 sr
      | none => false)) then none else
      if checkFallibleResumes ctx n call sg then pure call else none

theorem checkedCallWith?_buildModeTable (ctx : LowerCtx) (n : LowerNode) :
    checkedCallWith? (buildModeTable ctx) ctx n = checkedCall? ctx n := by
  unfold checkedCallWith? checkedCall?
  simp only [classificationWith_buildModeTable, modeOfWith_buildModeTable]

/-- Validate standalone fallible calls using a precomputed `ModeTable`. -/
def checkFallibleCallWith (mt : ModeTable) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .helperCall && (checkedCallWith? mt ctx n).isSome

theorem checkFallibleCallWith_buildModeTable (ctx : LowerCtx) (n : LowerNode) :
    checkFallibleCallWith (buildModeTable ctx) ctx n = checkFallibleCall ctx n := by
  simp only [checkFallibleCallWith, checkFallibleCall, checkedCallWith?_buildModeTable]

private theorem bindReps_length {m ps rs bs} (h : bindReps m ps rs = some bs) :
    ps.length = rs.length := by
  induction ps generalizing m rs with
  | nil =>
    cases rs
    · rfl
    · contradiction
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons r rs => exact congrArg Nat.succ (ih h)

private theorem bindReps_lookup {m ps rs bs} (h : bindReps m ps rs = some bs)
    (r : Nat) (q : VarRep) (hq : bs.lookup? r = some q) :
    m.lookup? r = some q ∨ q ∈ rs := by
  induction ps generalizing m rs with
  | nil =>
    cases rs
    · cases h
      exact Or.inl hq
    · contradiction
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons a rs =>
      rcases ih h with hm | hr
      · by_cases he : p = r
        · simp [VarMap.lookup?, he] at hm
          exact Or.inr (by simp [hm])
        · exact Or.inl (by simpa [VarMap.lookup?, he] using hm)
      · exact Or.inr (List.mem_cons_of_mem a hr)

private theorem bindParallelVals_agree (a b : IRState) (ps : List VReg) (vs : List UInt64)
    (r : VReg) (hr : r ∈ ps) (hlen : ps.length = vs.length) :
    (bindParallelVals a (ps.zip vs)).vregs r = (bindParallelVals b (ps.zip vs)).vregs r := by
  induction ps generalizing a b vs with
  | nil => contradiction
  | cons p ps ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.zip_cons_cons, bindParallelVals]
      by_cases ht : r ∈ ps
      · exact ih _ _ vs ht (Nat.succ.inj hlen)
      · have he : r = p := (List.mem_cons.mp hr).resolve_right ht
        have hn : ∀ p u, (p, u) ∈ ps.zip vs → p ≠ r := by
          intro p u hp heq
          exact ht (heq ▸ (List.of_mem_zip hp).1)
        rw [bindParallelVals_vregs_not_mem _ _ _ hn, bindParallelVals_vregs_not_mem _ _ _ hn]
        simp [he]

private theorem bindReps_key {m ps rs bs} (h : bindReps m ps rs = some bs)
    (r : Nat) (hq : bs.lookup? r ≠ none) : m.lookup? r ≠ none ∨ r ∈ ps := by
  induction ps generalizing m rs with
  | nil =>
    cases rs
    · cases h
      exact Or.inl hq
    · contradiction
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons a rs =>
      rcases ih h with hm | hr
      · by_cases he : r = p
        · exact Or.inr (by simp [he])
        · exact Or.inl (by simpa [VarMap.lookup?, he, Ne.symm he] using hm)
      · exact Or.inr (List.mem_cons_of_mem p hr)

private theorem bind_regs_of_values (st base ce : IRState) {ps rs : List VReg} {im : VarMap}
    (h : bindReps [] ps (rs.map VarRep.reg) = some im)
    (hv : ∀ r ∈ ps,
      ce.vregs r = (bindParallelVals base (ps.zip (rs.map st.vregs))).vregs r) :
    ∀ r, im.lookup? r ≠ none → ce.vregs r = word st ((im.lookup? r).getD (.constScalar 0)) := by
  intro r hr
  have hm : r ∈ ps := (bindReps_key h r hr).resolve_left (by simp [VarMap.lookup?])
  rw [hv r hm]
  let zero : IRState := { base with vregs := fun _ => 0 }
  rw [bindParallelVals_agree base zero ps (rs.map st.vregs) r hm (by
    simpa using bindReps_length h)]
  simpa only [List.map_map, Function.comp_def, word] using
    bind_regs st zero (by
      intro r
      rfl) h r

private theorem resumeArmSafe_wait {ctx : LowerCtx} {n s : LowerNode}
    {dst : MonoVar} {body : MonoCode} {tag word : VReg} {payload : Option VReg} {rep : VarRep}
    {caller : IRCursor} {env : MonoEnv} {depth : Nat}
    (h : resumeArmSafe ctx n s dst body tag word payload rep)
    (hf : n.irLoc.func? ctx.target = some caller.func)
    (hd : ∀ d, n.callDepth? = some d → depth = d)
    (hv : ∀ p ∈ n.varMap, ∃ v, env.vars p.1 = some v ∧ p.2.Matches caller.st v)
    (hj : JpEnvRel ctx n.jpMap env.jps caller.st) :
    ResumeWait ctx dst body env caller depth n.irLoc.helperLabel? tag word payload rep s := by
  obtain ⟨hbody, hparent, hdepth, hmem, hvars, hjps, hprotect⟩ := h
  refine ⟨hbody, hparent, ?_, ?_, hmem, ?_, ?_, ?_, hprotect⟩
  · simpa only [IRLoc.func?, hparent] using hf
  · intro d heq
    rcases hdepth with hz | hz
    · simp [hz] at heq
    · exact hd d (hz ▸ heq)
  · intro p hp heq
    simpa only [heq, ↓reduceIte] using hvars p hp
  · intro p hp heq
    have hmem' : p ∈ n.varMap := by simpa only [heq, ↓reduceIte] using hvars p hp
    exact hv p hmem'
  · simpa only [hjps] using hj

private theorem checkFallibleResumes_wait {ctx : LowerCtx} {n s : LowerNode}
    {dst : MonoVar} {fn : Lean.Name} {args : List MonoAtom} {body : MonoCode}
    {jc jr : Nat} {tail : List Nat} {call : CallSyntax} {sg : Sig}
    {x : Input} {caller : IRCursor} {blk : Block} {rest : List Stmt}
    {env : MonoEnv} {depth : Nat}
    (h : checkFallibleResumes ctx n call sg = true)
    (hcode : n.srcCode = .letBind dst (.app fn args) body)
    (hsucc : n.succs = jc :: jr :: tail) (hs : ctx.cert.nodes[jr]? = some s)
    (hfunc : n.irLoc.func? ctx.target = some caller.func) (hbid : caller.bid = n.irLoc.blockId)
    (hblock : findBlock? caller.func.blocks.toList caller.bid = some blk)
    (hlen : (blk.stmts.toList.drop n.irLoc.stmtIdx).length = call.constPrefix.length + 1 + rest.length)
    (hstmts : caller.stmts = call.stmt :: rest)
    (hclass : classification? ctx call.label = some (some sg))
    (hsp : caller.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * depth))
    (hro : caller.st.rodataBytes = ctx.target.rodata)
    (hd : ∀ d, n.callDepth? = some d → depth = d)
    (hv : ∀ p ∈ n.varMap, ∃ v, env.vars p.1 = some v ∧ p.2.Matches caller.st v)
    (hj : JpEnvRel ctx n.jpMap env.jps caller.st) :
    ∃ je err, tail = [je] ∧ ctx.cert.nodes[je]? = some err ∧
      FallibleWaitFor ctx x dst body env ⟨jr, call.result.dst?⟩ caller depth n.irLoc.helperLabel?
        sg je s err := by
  cases tail with
  | nil => simp [checkFallibleResumes, hcode, hsucc] at h
  | cons je more =>
    cases more with
    | cons j more => simp [checkFallibleResumes, hcode, hsucc] at h
    | nil =>
      simp only [checkFallibleResumes, hcode, hsucc, Id.run, Pure.pure, hs] at h
      split at h
      all_goals try contradiction
      rename_i err he
      simp only [hfunc, ← hbid, hblock] at h
      split at h
      all_goals try contradiction
      rename_i okBlk hokblk
      split at h
      all_goals try contradiction
      rename_i errBlk herrblk
      split at h
      all_goals try contradiction
      rename_i tag word hresult
      split at h
      all_goals try contradiction
      rename_i errReg herrreg
      have hstmt : call.stmt = .callTagWord tag word call.label call.args := by
        simp [CallSyntax.stmt, hresult]
      have hdst : call.result.dst? = some tag := by simp [hresult, CallResult.dst?]
      have hparent : (IRLoc.mk n.irLoc.helperLabel? caller.bid 0).func? ctx.target =
          some caller.func := by
        simpa only [IRLoc.func?] using hfunc
      have finish (payload : Option VReg)
          (hcommon : tag ≠ word ∧
            blk.term = .brCmpImm .eq tag 0 s.irLoc.blockId #[] err.irLoc.blockId #[] ∧
            blk.stmts.size = n.irLoc.stmtIdx + call.constPrefix.length + 1 ∧
            okBlk.params = #[] ∧ errBlk.params = #[] ∧
            errBlk.stmts.toList.head? = some (.mov errReg word) ∧
            err.irLoc.stmtIdx = 1 ∧
            resumeArmSafe ctx n err dst body tag word (some errReg)
              (.ctorTag 1 [.reg errReg, .erased]))
          (hgood : if sg.unitOK then
            payload = none ∧ s.irLoc.stmtIdx = 0 ∧
              ResumeWait ctx dst body env caller depth n.irLoc.helperLabel? tag word none
                (.ctorTag 0 [sg.unitPayload, .erased]) s
            else ∃ r, payload = some r ∧ okBlk.stmts.toList.head? = some (.mov r word) ∧
              s.irLoc.stmtIdx = 1 ∧
              ResumeWait ctx dst body env caller depth n.irLoc.helperLabel? tag word (some r)
                (.ctorTag 0 [sg.okPayloadRep r, .erased]) s) :
          ∃ je' err, [je] = [je'] ∧ ctx.cert.nodes[je']? = some err ∧
            FallibleWaitFor ctx x dst body env ⟨jr, call.result.dst?⟩ caller depth
              n.irLoc.helperLabel? sg je' s err := by
        obtain ⟨hne, hbranch, hsize, hokparams, herrparams, herrload, herridx, herrsafe⟩ := hcommon
        have hrest : rest = [] := by
          have hl := hlen
          simp only [List.length_drop, Array.length_toList, hsize] at hl
          have hz : rest.length = 0 := by omega
          exact List.eq_nil_of_length_eq_zero hz
        exact ⟨je, err, rfl, he, call.label, call.args, rest, tag, word, blk, okBlk, errBlk, payload,
          errReg, by simpa only [hstmt] using hstmts, hdst, hne, hclass, hsp, hro, hparent, hs, he,
          hblock, hrest, hbranch, hokblk, herrblk, hokparams, herrparams, hgood, herrload, herridx,
          resumeArmSafe_wait herrsafe hfunc hd hv hj⟩
      split at h
      next hunit =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hcommon, hidx, hsafe⟩ := h
        apply finish none hcommon
        simp only [hunit, ↓reduceIte]
        exact ⟨True.intro, hidx, resumeArmSafe_wait hsafe hfunc hd hv hj⟩
      next hunit =>
        split at h
        all_goals try contradiction
        rename_i okReg hokreg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hcommon, hload, hidx, hsafe⟩ := h
        apply finish (some okReg) hcommon
        simp only [hunit]
        exact ⟨okReg, rfl, hload, hidx, resumeArmSafe_wait hsafe hfunc hd hv hj⟩

theorem checkedCall_sound_with {K : KontSpec} (ctx : LowerCtx) (n : LowerNode) (call : CallSyntax)
    (h : checkedCall? ctx n = some call)
    (hpush : ∀ {x dst body env k ks cs ic ic1 ce jc jr tail c s sg blk rest},
      callSyntax? ctx n = some call → siteMode? ctx n = some (some sg) →
      n.succs = jc :: jr :: tail → ctx.cert.nodes[jc]? = some c → ctx.cert.nodes[jr]? = some s →
      modeOf ctx c.irLoc.helperLabel? = some sg →
      n.irLoc.func? ctx.target = some ic.func → ic.bid = n.irLoc.blockId →
      ic1.func = ic.func → ic1.bid = ic.bid →
      findBlock? ic.func.blocks.toList ic.bid = some blk →
      ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx →
      ic.stmts = call.constPrefix.map (fun q => Stmt.constImm q.1 q.2) ++ call.stmt :: rest →
      ic1 = { ic with st := applyConstPrefix ic.st call.constPrefix, stmts := call.stmt :: rest } →
      ic1.stmts = blk.stmts.toList.drop (n.irLoc.stmtIdx + call.constPrefix.length) →
      ic1.stmts = call.stmt :: rest →
      (∃ je err, tail = [je] ∧ ctx.cert.nodes[je]? = some err ∧
        FallibleWaitFor ctx x dst body env ⟨jr, call.result.dst?⟩ ic1 ks.length n.irLoc.helperLabel?
          sg je s err) →
      K ctx n x ic k ks cs →
      K ctx c x ce (.call dst body env :: k) (⟨jr, call.result.dst?⟩ :: ks) (ic1 :: cs)) :
    NodeSimulationWith K (fun _ _ => True) ctx n := by
  unfold checkedCall? at h
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i dst fn args body hcode
  split at h
  all_goals try contradiction
  rename_i call' hcall
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i mode hmode
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i sg
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i jc jr tail hsucc
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i decl hdecl
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i f hf
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i cb hcb
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i c hc
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i s hs
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i rs hrs
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i sm hsm
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  all_goals try contradiction
  rename_i im him
  try dsimp only [Bind.bind, Option.bind] at h
  split at h
  next => contradiction
  next hgood =>
    simp only [not_or, ne_eq, Decidable.not_not, Bool.not_eq_true, Bool.not_eq_false'] at hgood
    obtain ⟨hclass, hcmode, hentry, harity, hsize, _, hbody, hloc, hdepthNeg, hjnil, hparams,
      hcoverage, hpreSafe, hbinding⟩ := hgood
    have hdepth := Decidable.or_iff_not_not_and_not.mpr hdepthNeg
    try dsimp only [Bind.bind, Option.bind] at h
    split at h
    next => contradiction
    next hvars =>
      try dsimp only [Bind.bind, Option.bind] at h
      split at h
      next hresume =>
        cases h
        intro ks x ms ic cs hrel _
        obtain ⟨code, env, k, mc, hms, he, hk, hd, hfunc, hb,
          ⟨blk, hblock, hstmts⟩, hm, hh, hsp, hro, hvarsrel, hjps⟩ := hrel
        have hcode' : code = .letBind dst (.app fn args) body := he.trans hcode
        subst code
        subst ms
        obtain ⟨rest, hhead⟩ : ∃ rest,
            ic.stmts = call.constPrefix.map (fun q => Stmt.constImm q.1 q.2) ++ call.stmt :: rest := by
          have hc := hcall
          simp only [callSyntax?, hfunc, Bind.bind, Option.bind, ← hb, hblock, ← hstmts,
            Option.map_eq_some_iff] at hc
          obtain ⟨⟨c', rest⟩, hp, rfl⟩ := hc
          exact ⟨rest, parseCallStmts_eq hp⟩
        let ic1 : IRCursor :=
          { ic with st := applyConstPrefix ic.st call.constPrefix, stmts := call.stmt :: rest }
        have hpreSeg : IRSegs ctx.target ic ic1 :=
          applyConstPrefix_run ctx.target ic call.constPrefix (call.stmt :: rest) hhead
        have hvars1 : ∀ p ∈ n.varMap, ∃ v, env.vars p.1 = some v ∧ p.2.Matches ic1.st v := by
          intro p hp
          obtain ⟨v, hv, hmv⟩ := hvarsrel p hp
          exact ⟨v, hv, applyConstPrefix_avoids (fun q hq => (hpreSafe q hq).1 p hp) hmv⟩
        have hjps1 : JpEnvRel ctx n.jpMap env.jps ic1.st :=
          applyConstPrefix_jp (fun q hq => (hpreSafe q hq).2) hjps
        have hsp1 : ic1.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * ks.length) := by
          simpa [ic1] using hsp
        have hro1 : ic1.st.rodataBytes = ctx.target.rodata := by
          simpa [ic1] using hro
        have hm1 : ic1.st.mem = ic.st.mem := by simp [ic1]
        have hstmts1 : ic1.stmts = blk.stmts.toList.drop (n.irLoc.stmtIdx + call.constPrefix.length) := by
          rw [← List.drop_drop, ← hstmts, hhead]
          simp [ic1]
        let ce := calleeInit ic1 f cb call.args
        have hrun : StackSegs ctx.target (ic :: cs) (ce :: ic1 :: cs) :=
          (StackSegs.of_segs hpreSeg cs).trans
            (push_call ctx.target ic1 call rest f cb cs rfl hf hsize hcb)
        have hvalues : ∀ r ∈ f.params.toList, ce.st.vregs r = (bindParallelVals
            { vregs := fun _ => 0, mem := ic1.st.mem, stackPtr := ic1.st.stackPtr + 4096
              rodataBase := ic1.st.rodataBase, rodataBytes := ic1.st.rodataBytes }
            (f.params.toList.zip (call.args.toList.map ic1.st.vregs))).vregs r := fun _ _ => rfl
        have hbound := bind_regs_of_values ic1.st
          { vregs := fun _ => 0, mem := ic1.st.mem, stackPtr := ic1.st.stackPtr + 4096,
            rodataBase := ic1.st.rodataBase, rodataBytes := ic1.st.rodataBytes }
          ce.st him hvalues
        obtain ⟨vs, hev, hvs⟩ := argumentsWith_sound_ex hvars1 hrs
        obtain ⟨e', hbind, he'⟩ := bind_source_ex ic1.st (e := MonoEnv.empty)
          (fun _ _ hnil => by simp [VarMap.lookup?] at hnil) hvs hsm
        have happ : evalRhs ctx.source ctx.rodata env mc (.app fn args) =
            .call decl.body e' := by
          simp only [evalRhs, hev, hdecl, hbind]
        have hlen : (blk.stmts.toList.drop n.irLoc.stmtIdx).length =
            call.constPrefix.length + 1 + rest.length := by
          rw [← hstmts, hhead, List.length_append, List.length_map, List.length_cons]
          omega
        obtain ⟨je, err, htail, herr, hwait⟩ := checkFallibleResumes_wait hresume hcode hsucc hs
          (by simpa [ic1] using hfunc) (by simpa [ic1] using hb)
          (by simpa [ic1] using hblock) hlen rfl hclass hsp1 hro1 hd hvars1 hjps1
        have hnewK : K ctx c x ce (.call dst body env :: k)
            (⟨jr, call.result.dst?⟩ :: ks) (ic1 :: cs) :=
          hpush hcall hmode hsucc hc hs hcmode hfunc hb rfl rfl hblock hstmts hhead rfl hstmts1 rfl
            ⟨je, err, htail, herr, hwait⟩ hk
        rw [hcode]
        constructor
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          cases hstep with
          | letVal heq => cases happ.symm.trans heq
          | letCall heq =>
            cases happ.symm.trans heq
            refine ⟨jc, by simp [LowerCtx.succsOf, hsucc], c, ⟨jr, call.result.dst?⟩ :: ks, ce, ic1 :: cs, hc,
              hrun, ?_⟩
            refine ⟨_, _, _, _, rfl, hbody.symm, hnewK, ?_, ?_, ?_, ⟨cb, hcb, ?_⟩,
              ?_, hh, ?_, ?_, ?_, ?_⟩
            · intro d heq
              rcases hdepth with hz | hz
              · simp [hz] at heq
              · cases hn : n.callDepth? with
                | none => simp [hz, hn] at heq
                | some depth =>
                  simp only [hn, Option.map_some] at hz
                  have hdd := Option.some.inj (hz.symm.trans heq)
                  simp [List.length_cons, hd depth hn, hdd]
            · simpa [hloc, IRLoc.func?, ce, calleeInit] using hf
            · simp [hloc, ce, calleeInit]
            · simp [hloc, ce, calleeInit]
            · simpa [ce, calleeInit, initFuncIRState, hm1] using hm
            · simpa [ce, List.length_cons] using calleeInit_depth ic1 f cb call.args x ks.length hsp1
            · simpa [ce, calleeInit, initFuncIRState] using hro1
            · simp only [Bool.not_eq_true, Bool.not_eq_false'] at hvars
              intro p hp
              have hvp := List.all_eq_true.mp hvars p hp
              cases hsm' : sm.lookup? p.1 with
              | none => simp [hsm'] at hvp
              | some sr =>
                simp only [hsm'] at hvp
                obtain ⟨v, hvv, hmv⟩ := he' p.1 sr hsm'
                refine ⟨v, hvv, ?_⟩
                apply argMatchesCallee_transport (pre := call.constPrefix) (im := im)
                  ?_ (fun r w hw => applyConstPrefix_lookup ic.st call.constPrefix r w hw)
                  p.2 sr v hvp hmv
                intro r s hrs'
                simpa [hrs', word] using hbound r (by simp [hrs'])
            · rw [hjnil]
              exact JpEnvRel.nil _ _ _
      next => contradiction

private theorem checkedCall_sound (ctx : LowerCtx) (n : LowerNode) (call : CallSyntax)
    (h : checkedCall? ctx n = some call) : ABISim ctx n := by
  apply checkedCall_sound_with (K := abiK) ctx n call h
  intro x dst body env k ks cs ic ic1 ce jc jr tail c s sg blk rest
    _ _ _ _ _ hcmode _ _ _ _ _ _ _ _ _ _ hwait hk
  obtain ⟨je, err, _, _, hwf⟩ := hwait
  have hwait' : Wait ctx x (.call dst body env) ⟨jr, call.result.dst?⟩ ic1 ks.length
      n.irLoc.helperLabel? (some sg) := ⟨je, s, err, hwf⟩
  simpa only [abiK, hcmode] using Frames.cons hwait' hk

/-- An accepted listed two-result call establishes its callee and both tagged resume arms. -/
theorem checkFallibleCall_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkFallibleCall ctx n = true) : ABISim ctx n := by
  have hp := (Bool.and_eq_true_iff.mp h).2
  cases hc : checkedCall? ctx n with
  | none => simp [hc] at hp
  | some call => exact checkedCall_sound ctx n call hc

/-- Copying the returned word restores the caller's source constructor. -/
private theorem resume_payload_with {K : KontSpec} {ctx : LowerCtx} {x : Input} {dst : MonoVar}
    {body : MonoCode} {e : MonoEnv} {caller : IRCursor} {depth : Nat}
    {parent : Option String} {tag word payload : VReg} {t : Nat} {boolPayload : Bool} {s : LowerNode}
    {blk : Block} {mem : UInt64 → UInt8} {host : CompileProofs.SvmMeta}
    {mc : MonoMach} {k : MonoKont} {ks : List CallFrameRel} {cs : List IRCursor}
    (hw : ResumeWait ctx dst body e caller depth parent tag word (some payload)
      (.ctorTag t [LowerHelpers.okResultRep boolPayload payload, .erased]) s)
    (hb : findBlock? caller.func.blocks.toList s.irLoc.blockId = some blk)
    (hl : blk.stmts.toList.head? = some (.mov payload word))
    (hi : s.irLoc.stmtIdx = 1)
    (hm : MemAgreeOutside x.privateRegion mc.mem mem)
    (hh : host = mc.host)
    (hsp : caller.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * ks.length))
    (hro : caller.st.rodataBytes = ctx.target.rodata)
    (hd : depth = ks.length)
    (v : UInt64) (payVal : MonoVal)
    (hpay : ∀ st' : IRState, st'.vregs payload = v →
      (LowerHelpers.okResultRep boolPayload payload).Matches st' payVal)
    (hk : K ctx s x
        { caller with bid := s.irLoc.blockId, stmts := blk.stmts.toList.tail
                      st := (((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg word v).setVReg
                        payload v
                      env := host } k ks cs) :
    let cr : IRCursor :=
      { caller with bid := s.irLoc.blockId, stmts := blk.stmts.toList
                    st := ((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg word v
                    env := host }
    ∃ ce, IRSegs ctx.target cr ce ∧
      StateRelWith K ctx s ks x
        (.running body (e.bind dst (.ctor t [payVal, .erased])) k mc) ce cs := by
  dsimp only
  let st := (((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg word v).setVReg payload v
  let ce : IRCursor :=
    { caller with bid := s.irLoc.blockId, stmts := blk.stmts.toList.tail
                  st := st, env := host }
  have hhead : blk.stmts.toList = .mov payload word :: blk.stmts.toList.tail := by
    obtain ⟨rest, hr⟩ := List.head?_eq_some_iff.mp hl
    simp [hr]
  refine ⟨ce, IRSegs.single (.plain hhead rfl ?_), ?_⟩
  · simp [evalIRStmt, IRState.setVReg, IRState.setMem, st]
  obtain ⟨hbody, hparent, hf, hdepth, hmem, hdst, hvars, hjps, hprotect⟩ := hw
  refine ⟨body, _, k, mc, rfl, hbody.symm, hk, ?_, hf, rfl, ?_, hm, hh, hsp, hro, ?_, ?_⟩
  · intro d h
    exact hd ▸ hdepth d h
  · exact ⟨blk, hb, by simp [ce, hi, List.drop_one]⟩
  · intro p hpm
    by_cases heq : p.1 = dst
    · refine ⟨.ctor t [payVal, .erased], by simp [MonoEnv.bind, heq], ?_⟩
      rw [hdst p hpm heq]
      exact ⟨rfl, hpay st (by simp [st, IRState.setVReg]), True.intro, True.intro⟩
    · obtain ⟨w, he, hw⟩ := hvars p hpm heq
      refine ⟨w, by simpa [MonoEnv.bind, heq] using he, ?_⟩
      exact matches_write payload v _ p.2 w ((hprotect payload (by simp)).1 p hpm heq)
        (matches_write word v _ p.2 w ((hprotect word (by simp)).1 p hpm heq)
          (matches_write tag (UInt64.ofNat t) _ p.2 w ((hprotect tag (by simp)).1 p hpm heq)
            (matches_mem caller.st mem p.2 w hw)))
  · exact jp_write (hprotect payload (by simp)).2
      (jp_write (hprotect word (by simp)).2
        (jp_write (hprotect tag (by simp)).2 (jp_mem hjps mem) (UInt64.ofNat t)) v) v

/-- Pop the helper, take its tag branch, and execute the selected copy of the word. -/
private theorem return_payload_step_with {K : KontSpec} {ctx : LowerCtx} {x : Input} {dst : MonoVar}
    {body : MonoCode} {e : MonoEnv} {caller ic ce : IRCursor}
    {parent : Option String} {tag word payload : VReg} {t : Nat} {boolPayload : Bool} {s : LowerNode}
    {blk resume : Block} {mem : UInt64 → UInt8}
    {mc : MonoMach} {k : MonoKont} {ks : List CallFrameRel} {cs : List IRCursor}
    {lbl : String} {args : Array VReg} {v : UInt64}
    (hw : ResumeWait ctx dst body e caller ks.length parent tag word (some payload)
      (.ctorTag t [LowerHelpers.okResultRep boolPayload payload, .erased]) s)
    (hc : caller.stmts = .callTagWord tag word lbl args :: [])
    (hb : findBlock? caller.func.blocks.toList caller.bid = some blk)
    (hbranch : evalIRTerm blk.term (((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg word v) =
      .jump s.irLoc.blockId #[])
    (hr : findBlock? caller.func.blocks.toList s.irLoc.blockId = some resume)
    (hp : resume.params = #[])
    (hl : resume.stmts.toList.head? = some (.mov payload word))
    (hi : s.irLoc.stmtIdx = 1)
    (hm : MemAgreeOutside x.privateRegion mc.mem mem)
    (hh : ic.env = mc.host)
    (hsp : caller.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * ks.length))
    (hro : caller.st.rodataBytes = ctx.target.rodata)
    (payVal : MonoVal)
    (hpay : ∀ st' : IRState, st'.vregs payload = v →
      (LowerHelpers.okResultRep boolPayload payload).Matches st' payVal)
    (hseg : IRSegs ctx.target ic ce)
    (hret : ce.RetTagWord (UInt64.ofNat t) v mem ic.env)
    (hk : K ctx s x
        { caller with bid := s.irLoc.blockId, stmts := resume.stmts.toList.tail
                      st := (((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg word v).setVReg
                        payload v
                      env := ic.env } k ks cs) :
    ∃ cf, StackSegs ctx.target (ic :: caller :: cs) (cf :: cs) ∧
      StateRelWith K ctx s ks x
        (.running body (e.bind dst (.ctor t [payVal, .erased])) k mc) cf cs := by
  obtain ⟨cf, hload, hrel⟩ := resume_payload_with hw hr hl hi hm hh hsp hro rfl v payVal hpay hk
  refine ⟨cf, (StackSegs.of_segs hseg _).trans
    (.step (.popTagWord hc hret) (StackSegs.of_segs ?_ _)), hrel⟩
  refine .step (.jump rfl hb hbranch hr (by simp [hp])) ?_
  simpa [callRetTagWord, LowerProofs.bindBlockParams, hp, bindParallelVals] using hload

/-- The statically tagged scalar-payload return protocol recognized from actual IR syntax. -/
structure TaggedReturn where
  sourceVar : MonoVar
  signature : Sig
  tag : Nat
  payload : VReg
  tagReg : VReg

/-- Payload compatibility check for a tagged fallible return. -/
def checkTaggedPayload (facts : List LowerRegFacts.RegFact) (t : Nat) (sg : Sig)
    (payRep : VarRep) (source : VReg) : Bool :=
  if t == 0 && sg.boolOK then
    LowerHelpers.checkPayloadReturn true facts payRep source &&
      LowerHelpers.payloadModeCompatible true payRep
  else payRep == .reg source

/-- Resolve the return slice directly, or across one empty parameterless `jmp` forwarding block. -/
def resolveReturnSlice (f : Func) (b : Block) (idx : Nat) : Option (List Stmt × Term) :=
  match b.stmts.toList.drop idx, b.term with
  | [], .jmp tgt args =>
    if args == #[] then
      match findBlock? f.blocks.toList tgt with
      | some tb => if tb.params == #[] then some (tb.stmts.toList, tb.term) else none
      | none => none
    else none
  | ss, term => some (ss, term)

private theorem tagged_return_run_resolved (p : Program) (ic : IRCursor) (blk : Block)
    (idx : Nat) (source tagReg : VReg) (tag : UInt64)
    (hb : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (htail : ic.stmts = blk.stmts.toList.drop idx)
    (hres : resolveReturnSlice ic.func blk idx =
      some ([.constImm tagReg tag], .retTagWord tagReg source))
    (hne : source ≠ tagReg) :
    ∃ ce, IRSegs p ic ce ∧ ce.RetTagWord tag (ic.st.vregs source) ic.st.mem ic.env := by
  unfold resolveReturnSlice at hres
  cases hdrop : blk.stmts.toList.drop idx with
  | nil =>
    simp only [hdrop] at hres
    cases hterm : blk.term with
    | jmp tgt args =>
      simp only [hterm] at hres
      split at hres
      next ha =>
        have ha' : args = #[] := eq_of_beq ha
        subst ha'
        cases htb : findBlock? ic.func.blocks.toList tgt with
        | none => simp [htb] at hres
        | some tb =>
          simp only [htb] at hres
          split at hres
          next hp =>
            have hp' : tb.params = #[] := eq_of_beq hp
            injection hres with hpair
            have hstmts : tb.stmts.toList = [.constImm tagReg tag] := congrArg Prod.fst hpair
            have hterm' : tb.term = .retTagWord tagReg source := congrArg Prod.snd hpair
            have hst : LowerProofs.bindBlockParams tb.params #[] ic.st = ic.st := by
              simp [hp', LowerProofs.bindBlockParams, bindParallelVals]
            let ic1 : IRCursor :=
              { ic with
                bid := tgt
                stmts := tb.stmts.toList
                st := LowerProofs.bindBlockParams tb.params #[] ic.st }
            have hj : IRStep p ic ic1 :=
              .jump (htail.trans hdrop) hb (by simp [hterm, evalIRTerm]) htb (by simp [hp'])
            obtain ⟨ce, hseg, hret⟩ := tagged_return_run p ic1 tb source tagReg tag
              htb hstmts hterm' hne
            simpa only [ic1, hst] using (⟨ce, .step hj hseg, hret⟩ :
              ∃ ce, IRSegs p ic ce ∧
                ce.RetTagWord tag (ic1.st.vregs source) ic1.st.mem ic1.env)
          next => simp at hres
      next => simp at hres
    | br _ _ _ _ _ | brCmp _ _ _ _ _ _ _ | brCmpImm _ _ _ _ _ _ _ | ret _ | retTagWord _ _ | unreach =>
      simp [hterm] at hres
  | cons s rest =>
    simp only [hdrop, Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨hstmts, hterm⟩ := hres
    exact tagged_return_run p ic blk source tagReg tag hb
      (htail.trans (hdrop.trans hstmts)) hterm hne

/-- Unsupported representations, including unproved dynamic tags, are rejected. -/
def taggedReturnWithFacts? (facts : List LowerRegFacts.RegFact) (ctx : LowerCtx)
    (n : LowerNode) : Option TaggedReturn := do
  let .ret v := n.srcCode | none
  let some sg := modeOf ctx n.irLoc.helperLabel? | none
  let some (.ctorTag t [payRep, .erased]) := n.varMap.lookup? v | none
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  let ([.constImm tagReg tag], .retTagWord tagReg' source) ←
    resolveReturnSlice f b n.irLoc.stmtIdx | none
  if checkTaggedPayload facts t sg payRep source = true ∧
      tag = UInt64.ofNat t ∧ tagReg' = tagReg ∧ source ≠ tagReg ∧
      (t = 0 ∨ t = 1) ∧ (t = 0 → sg.unitOK = false) then
    pure ⟨v, sg, t, source, tagReg⟩
  else none

def taggedReturn? (ctx : LowerCtx) (n : LowerNode) : Option TaggedReturn :=
  taggedReturnWithFacts? [] ctx n

/-- Tagged returns require a pinned positive helper depth and a node that any node may follow. -/
def checkPayloadReturnWithFacts (facts : List LowerRegFacts.RegFact) (ctx : LowerCtx)
    (n : LowerNode) : Bool :=
  n.rule == .fallibleRet && n.irLoc.helperLabel?.isSome &&
  (match n.irLoc.func? ctx.target with | some f => f.isEntry == false | none => false) &&
  (match n.callDepth? with | some (_ + 1) => true | _ => false) &&
  n.anyNode &&
  (taggedReturnWithFacts? facts ctx n).isSome

def checkPayloadReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkPayloadReturnWithFacts [] ctx n

private theorem okResultRep_transfer {boolPayload : Bool} {src dst : VReg}
    {st st' : IRState} {v : MonoVal}
    (h : (LowerHelpers.okResultRep boolPayload src).Matches st v)
    (heq : st'.vregs dst = st.vregs src) :
    (LowerHelpers.okResultRep boolPayload dst).Matches st' v := by
  cases boolPayload with
  | false =>
    cases v
    all_goals simp_all [LowerHelpers.okResultRep, VarRep.Matches]
  | true =>
    cases v
    all_goals simp_all [LowerHelpers.okResultRep, VarRep.Matches]

private theorem ctor_pair_matches {st : IRState} {t : Nat} {rep : VarRep} {val : MonoVal}
    (h : VarRep.Matches st (.ctorTag t [rep, .erased]) val) :
    ∃ a, val = .ctor t [a, .erased] ∧ rep.Matches st a := by
  cases val with
  | scalar => contradiction
  | nat => contradiction
  | erased => contradiction
  | ctor tag vs =>
    obtain ⟨rfl, h⟩ := h
    cases vs with
    | nil => contradiction
    | cons a vs =>
      cases vs with
      | nil => simp [VarRep.MatchesList] at h
      | cons b vs =>
        cases vs with
        | cons => simp [VarRep.MatchesList] at h
        | nil =>
          obtain ⟨ha, hb, _⟩ := h
          have hb' : b = .erased := by
            cases b
            all_goals simp [VarRep.Matches] at hb
            rfl
          exact ⟨a, by rw [hb'], ha⟩

theorem scalar_ctor_matches {st : IRState} {t : Nat} {r : VReg} {val : MonoVal}
    (h : VarRep.Matches st (.ctorTag t [.reg r, .erased]) val) :
    ∃ v, val = .ctor t [.scalar v, .erased] ∧ st.vregs r = v := by
  obtain ⟨a, rfl, ha⟩ := ctor_pair_matches h
  cases a
  all_goals simp_all [VarRep.Matches]

/-- A checked tagged helper return returns the exact payload (with optional register facts) and
    resumes its selected caller arm. -/
theorem checkPayloadReturnWithFacts_step {K : KontSpec}
    (facts : List LowerRegFacts.RegFact) (ctx : LowerCtx) (n : LowerNode)
    (h : checkPayloadReturnWithFacts facts ctx n = true)
    (hempty : ∀ {x ic ks cs sg}, modeOf ctx n.irLoc.helperLabel? = some sg →
      K ctx n x ic [] ks cs → False)
    (hpop : ∀ {x ic dst body e k ks cs sg}, modeOf ctx n.irLoc.helperLabel? = some sg →
      K ctx n x ic (.call dst body e :: k) ks cs →
      ∃ fr ks' caller cs' parent errNode ok err,
        ks = fr :: ks' ∧ cs = caller :: cs' ∧
        FallibleWaitFor ctx x dst body e fr caller ks'.length parent sg errNode ok err ∧
        (∀ (s : LowerNode) (j : Nat) (resume blk : Block) (tag word reload : VReg) (t : Nat)
            (mem : UInt64 → UInt8) (host : CompileProofs.SvmMeta) (lbl : String) (args : Array VReg)
            (v : UInt64),
          (s = ok ∨ s = err) → ctx.cert.nodes[j]? = some s →
          s.irLoc.helperLabel? = parent → s.srcCode = body →
          caller.stmts = .callTagWord tag word lbl args :: [] →
          findBlock? caller.func.blocks.toList caller.bid = some blk →
          evalIRTerm blk.term (((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg word v) =
            .jump s.irLoc.blockId #[] →
          findBlock? caller.func.blocks.toList s.irLoc.blockId = some resume →
          resume.params = #[] →
          resume.stmts.toList.head? = some (.mov reload word) →
          K ctx s x
            { caller with bid := s.irLoc.blockId, stmts := resume.stmts.toList.tail
                          st := (((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg word v).setVReg
                            reload v
                          env := host } k ks' cs')) :
    ∀ ks x ms ic cs, StateRelWith K ctx n ks x ms ic cs →
      LowerRegFacts.FactsHold facts ic.st →
      (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧ ObsEq x y z) ∧
      (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
        ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          StateRelWith K ctx n' ks' x (.running code env k mc) ic' cs') := by
  simp only [checkPayloadReturnWithFacts, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hedges⟩, h⟩ := h
  obtain ⟨site, hsite⟩ := Option.isSome_iff_exists.mp h
  unfold taggedReturnWithFacts? at hsite
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hsite
  split at hsite
  all_goals try contradiction
  rename_i v hcode
  split at hsite
  all_goals try contradiction
  rename_i sg hmode
  split at hsite
  all_goals try contradiction
  rename_i t payRep hlookup
  split at hsite
  all_goals try contradiction
  rename_i f hf
  try dsimp only at hsite
  split at hsite
  all_goals try contradiction
  rename_i blk hblk
  try dsimp only at hsite
  split at hsite
  all_goals try contradiction
  rename_i _ hres
  dsimp only at hsite
  split at hsite
  all_goals try contradiction
  rename_i tagReg tag tagReg' source
  split at hsite
  all_goals try contradiction
  rename_i hchecks
  obtain ⟨hpayOK, htag, hterm, hne, htags, hunit⟩ := hchecks
  subst tag tagReg'
  have hres' : resolveReturnSlice f blk n.irLoc.stmtIdx =
      some ([.constImm tagReg (UInt64.ofNat t)], .retTagWord tagReg source) :=
    hres
  intro ks x ms ic cs hrel hhere
  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hfunc, hb,
    ⟨b, hblock, htail⟩, hm, hh, hsp, hro, hv, hj⟩ := hrel
  have hff : f = ic.func := Option.some.inj (hf.symm.trans hfunc)
  subst f
  rw [← hb, hblock] at hblk
  cases Option.some.inj hblk
  obtain ⟨val, heval, hmatch⟩ := hv _ (LowerControl.lookup_mem hlookup)
  obtain ⟨payVal, rfl, hpayMatch⟩ := ctor_pair_matches hmatch
  have hboolMatch : (LowerHelpers.okResultRep (t == 0 && sg.boolOK) source).Matches ic.st payVal := by
    unfold checkTaggedPayload at hpayOK
    by_cases htb : (t == 0 && sg.boolOK) = true
    · simp only [htb, ↓reduceIte, Bool.and_eq_true] at hpayOK ⊢
      exact LowerHelpers.payloadReturn_sound hpayOK.1 hpayOK.2 hhere hpayMatch
    · have htbf : (t == 0 && sg.boolOK) = false := Bool.eq_false_iff.mpr htb
      simp only [htbf, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hpayOK ⊢
      subst payRep
      exact hpayMatch
  let value : UInt64 := ic.st.vregs source
  obtain ⟨ce, hseg, hret⟩ := tagged_return_run_resolved ctx.target ic blk n.irLoc.stmtIdx
    source tagReg (UInt64.ofNat t) hblock htail hres' hne
  subst ms
  rw [hc, hcode]
  refine ⟨?_, ?_⟩
  · intro y hstep
    cases hstep with
    | retTop he =>
      exact False.elim (hempty hmode hk)
  · intro code' env' k' mc' hstep
    cases hstep with
    | @retFrame _ _ dst _ saved _ _ _ he =>
      rw [heval] at he
      cases he
      obtain ⟨fr, ks, caller, cs, parent, errNode, ok, err, rfl, rfl, hw, hrestore⟩ :=
        hpop hmode hk
      obtain ⟨lbl, args, rest, tag, word, blk, okBlk, errBlk, okPayload, errPayload, hcall, hdst,
        hne', hclass, hstack, hro', hparent, hok, herr, hb', hrest, hbranch,
        hokBlk, herrBlk, hokParams, herrParams, hokWait, herrLoad, herrIdx, herrWait⟩ := hw
      subst rest
      have finish (boolPayload : Bool) (s : LowerNode) (j : Nat) (resume : Block) (reload : VReg)
          (hchoice : s = ok ∨ s = err)
          (hbm : (LowerHelpers.okResultRep boolPayload source).Matches ic.st payVal)
          (hs : ctx.cert.nodes[j]? = some s)
          (hsBlk : findBlock? caller.func.blocks.toList s.irLoc.blockId = some resume)
          (hsParams : resume.params = #[])
          (hsLoad : resume.stmts.toList.head? = some (.mov reload word))
          (hsIdx : s.irLoc.stmtIdx = 1)
          (hsWait : ResumeWait ctx dst code' saved caller ks.length parent tag word (some reload)
            (.ctorTag t [LowerHelpers.okResultRep boolPayload reload, .erased]) s)
          (hsBranch : evalIRTerm blk.term
            (((caller.st.setMem ic.st.mem).setVReg tag (UInt64.ofNat t)).setVReg word value) =
              .jump s.irLoc.blockId #[]) :
          ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
            StackSegs ctx.target (ic :: caller :: cs) (ic' :: cs') ∧
            StateRelWith K ctx n' ks' x
              (.running code' (saved.bind dst (.ctor t [payVal, .erased])) k' mc) ic' cs' := by
        obtain ⟨cf, hsteps, hrel⟩ := return_payload_step_with hsWait hcall hb' hsBranch hsBlk
          hsParams hsLoad hsIdx hm hh hstack hro' payVal
          (fun st' hreg => okResultRep_transfer hbm hreg) hseg hret
          (hrestore s j resume blk tag word reload t _ ic.env lbl args value
            hchoice hs hsWait.2.1 hsWait.1 hcall hb' hsBranch hsBlk hsParams hsLoad)
        have hj : j ∈ ctx.succsOf n := by
          exact ctx.mem_succsOf_any hedges (NodeTable.lt_size_of_getElem? hs)
        exact ⟨j, hj, s, ks, cf, cs, hs, hsteps, hrel⟩
      rcases htags with ht | ht
      · subst t
        have hu := hunit rfl
        simp only [hu, Bool.false_eq_true, ↓reduceIte] at hokWait
        obtain ⟨r, hr, hload, hidx, hwait⟩ := hokWait
        apply finish sg.boolOK ok fr.retNode okBlk r (Or.inl rfl)
          (by simpa using hboolMatch) hok hokBlk hokParams hload hidx
          (by simpa [Sig.okPayloadRep] using hwait)
        simp [hbranch, evalIRTerm, IRState.setVReg, CmpOp.evalU64, hne',
          show signExt32 (0 : Int32) = 0 from rfl]
      · subst t
        apply finish false err errNode errBlk errPayload (Or.inr rfl)
          (by simpa using hboolMatch) herr herrBlk herrParams
          herrLoad herrIdx (by simpa [LowerHelpers.okResultRep] using herrWait)
        simp [hbranch, evalIRTerm, IRState.setVReg, CmpOp.evalU64, hne',
          show signExt32 (0 : Int32) = 0 from rfl]

/-- A checked tagged helper return returns the exact payload and resumes its selected caller arm. -/
theorem checkPayloadReturn_sound_with {K : KontSpec} (ctx : LowerCtx) (n : LowerNode)
    (h : checkPayloadReturn ctx n = true)
    (hempty : ∀ {x ic ks cs sg}, modeOf ctx n.irLoc.helperLabel? = some sg →
      K ctx n x ic [] ks cs → False)
    (hpop : ∀ {x ic dst body e k ks cs sg}, modeOf ctx n.irLoc.helperLabel? = some sg →
      K ctx n x ic (.call dst body e :: k) ks cs →
      ∃ fr ks' caller cs' parent errNode ok err,
        ks = fr :: ks' ∧ cs = caller :: cs' ∧
        FallibleWaitFor ctx x dst body e fr caller ks'.length parent sg errNode ok err ∧
        (∀ (s : LowerNode) (j : Nat) (resume blk : Block) (tag word reload : VReg) (t : Nat)
            (mem : UInt64 → UInt8) (host : CompileProofs.SvmMeta) (lbl : String) (args : Array VReg)
            (v : UInt64),
          (s = ok ∨ s = err) → ctx.cert.nodes[j]? = some s →
          s.irLoc.helperLabel? = parent → s.srcCode = body →
          caller.stmts = .callTagWord tag word lbl args :: [] →
          findBlock? caller.func.blocks.toList caller.bid = some blk →
          evalIRTerm blk.term (((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg word v) =
            .jump s.irLoc.blockId #[] →
          findBlock? caller.func.blocks.toList s.irLoc.blockId = some resume →
          resume.params = #[] →
          resume.stmts.toList.head? = some (.mov reload word) →
          K ctx s x
            { caller with bid := s.irLoc.blockId, stmts := resume.stmts.toList.tail
                          st := (((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg word v).setVReg
                            reload v
                          env := host } k ks' cs')) :
    NodeSimulationWith K (fun _ _ => True) ctx n :=
  fun ks x ms ic cs hrel _ =>
    checkPayloadReturnWithFacts_step [] ctx n h hempty hpop ks x ms ic cs hrel
      (fun _ hf => nomatch hf)

theorem checkPayloadReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkPayloadReturn ctx n = true) : ABISim ctx n := by
  apply checkPayloadReturn_sound_with (K := abiK) ctx n h
  · intro x ic ks cs sg hmode hk
    change Frames ctx x (modeOf ctx n.irLoc.helperLabel?) [] ks cs at hk
    rw [hmode] at hk
    cases hk
  · intro x ic dst body e k ks cs sg hmode hk
    change Frames ctx x (modeOf ctx n.irLoc.helperLabel?) _ ks cs at hk
    rw [hmode] at hk
    cases hk with
    | @cons _ _ _ _ _ fr ks' caller cs' parent hw hrest =>
      obtain ⟨errNode, ok, err, hwf⟩ := hw
      refine ⟨fr, ks', caller, cs', parent, errNode, ok, err, rfl, rfl, hwf, ?_⟩
      intro s j resume blk tag word reload t mem host lbl args v _ _ hpar _ _ _ _ _ _ _
      simpa only [abiK, hpar] using hrest

/-- Unit success materializes a zero word and returns it with the zero tag. -/
def unitReturn? (ctx : LowerCtx) (n : LowerNode) : Option (Sig × VReg × VReg) := do
  let .ret v := n.srcCode | none
  let some sg := modeOf ctx n.irLoc.helperLabel? | none
  let some (.ctorTag 0 [payRep, .erased]) := n.varMap.lookup? v | none
  if sg.unitOK = false ∨ sg.unitPayloadAccepts payRep = false then none else do
    let f ← n.irLoc.func? ctx.target
    let b ← findBlock? f.blocks.toList n.irLoc.blockId
    let [.constImm payload 0, .constImm tagReg 0] := b.stmts.toList.drop n.irLoc.stmtIdx | none
    if payload ≠ tagReg ∧ b.term = .retTagWord tagReg payload then pure (sg, payload, tagReg) else none

/-- Unit returns share the same structural depth and successor requirements. -/
def checkUnitReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .fallibleRet && n.irLoc.helperLabel?.isSome &&
  (match n.irLoc.func? ctx.target with | some f => f.isEntry == false | none => false) &&
  (match n.callDepth? with | some (_ + 1) => true | _ => false) &&
  n.anyNode && (unitReturn? ctx n).isSome

private theorem unit_return_run (p : Program) (ic : IRCursor) (blk : Block)
    (payload tagReg : VReg)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hstmts : ic.stmts = [.constImm payload 0, .constImm tagReg 0])
    (hterm : blk.term = .retTagWord tagReg payload) (hne : payload ≠ tagReg) :
    ∃ ce, IRSegs p ic ce ∧ ce.RetTagWord 0 0 ic.st.mem ic.env := by
  let c1 : IRCursor :=
    { ic with stmts := [.constImm tagReg 0], st := ic.st.setVReg payload 0 }
  obtain ⟨ce, hs, hr⟩ := tagged_return_run p c1 blk payload tagReg 0 hblk rfl hterm hne
  refine ⟨ce, .step (.plain hstmts rfl rfl) hs, ?_⟩
  simpa [c1, IRState.setVReg] using hr

private theorem unitPayload_of_accepts (sg : Sig) (r : VarRep) (st st' : IRState) (a : MonoVal)
    (ha : sg.unitPayloadAccepts r = true) (hm : r.Matches st a) :
    sg.unitPayload.Matches st' a := by
  cases hany : sg.anyUnit with
  | true =>
    simp only [Sig.unitPayloadAccepts, Sig.unitPayload, hany, ↓reduceIte,
      Bool.or_eq_true, beq_iff_eq] at ha ⊢
    rcases ha with (rfl | rfl) | rfl
    · cases a
      all_goals simp_all [VarRep.Matches]
    · cases a with
      | ctor t fs =>
        obtain ⟨rfl, hfs⟩ := hm
        cases fs
        · exact Or.inr rfl
        · simp [VarRep.MatchesList] at hfs
      | _ => simp [VarRep.Matches] at hm
    · exact hm
  | false =>
    cases huc : sg.unitCtor with
    | true =>
      simp only [Sig.unitPayloadAccepts, Sig.unitPayload, hany, huc, Bool.false_eq_true,
        ↓reduceIte, beq_iff_eq] at ha ⊢
      subst r
      cases a with
      | ctor t fs =>
        obtain ⟨rfl, hfs⟩ := hm
        cases fs
        · exact ⟨rfl, True.intro⟩
        · simp [VarRep.MatchesList] at hfs
      | _ => simp [VarRep.Matches] at hm
    | false =>
      simp only [Sig.unitPayloadAccepts, Sig.unitPayload, hany, huc, Bool.false_eq_true,
        ↓reduceIte, beq_iff_eq] at ha ⊢
      subst r
      cases a
      all_goals simp_all [VarRep.Matches]

private theorem resume_unit_with {K : KontSpec} {ctx : LowerCtx} {x : Input} {dst : MonoVar} {sg : Sig}
    {body : MonoCode} {e : MonoEnv} {caller : IRCursor} {parent : Option String}
    {tag word : VReg} {v : UInt64} {s : LowerNode} {blk : Block} {mem : UInt64 → UInt8}
    {host : CompileProofs.SvmMeta}
    {mc : MonoMach} {k : MonoKont} {ks : List CallFrameRel} {cs : List IRCursor}
    (pay : MonoVal)
    (hpay : sg.unitPayload.Matches (((caller.st.setMem mem).setVReg tag 0).setVReg word v) pay)
    (hw : ResumeWait ctx dst body e caller ks.length parent tag word none
      (.ctorTag 0 [sg.unitPayload, .erased]) s)
    (hb : findBlock? caller.func.blocks.toList s.irLoc.blockId = some blk)
    (hi : s.irLoc.stmtIdx = 0)
    (hm : MemAgreeOutside x.privateRegion mc.mem mem)
    (hh : host = mc.host)
    (hsp : caller.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * ks.length))
    (hro : caller.st.rodataBytes = ctx.target.rodata)
    (hk : K ctx s x
        { caller with bid := s.irLoc.blockId, stmts := blk.stmts.toList
                      st := ((caller.st.setMem mem).setVReg tag 0).setVReg word v, env := host } k ks cs) :
    StateRelWith K ctx s ks x
      (.running body (e.bind dst (.ctor 0 [pay, .erased])) k mc)
      { caller with bid := s.irLoc.blockId, stmts := blk.stmts.toList
                    st := ((caller.st.setMem mem).setVReg tag 0).setVReg word v, env := host } cs := by
  obtain ⟨hbody, hparent, hf, hdepth, hmem, hdst, hvars, hjps, hprotect⟩ := hw
  refine ⟨body, _, k, mc, rfl, hbody.symm, hk, hdepth, hf, rfl,
    ⟨blk, hb, by simp [hi]⟩, hm, hh, hsp, hro, ?_, ?_⟩
  · intro p hp
    by_cases heq : p.1 = dst
    · refine ⟨.ctor 0 [pay, .erased], by simp [MonoEnv.bind, heq], ?_⟩
      rw [hdst p hp heq]
      exact ⟨rfl, hpay, True.intro, True.intro⟩
    · obtain ⟨u, he, hw⟩ := hvars p hp heq
      exact ⟨u, by simpa [MonoEnv.bind, heq] using he,
        matches_write word v _ p.2 u ((hprotect word (by simp)).1 p hp heq)
          (matches_write tag 0 _ p.2 u ((hprotect tag (by simp)).1 p hp heq)
            (matches_mem caller.st mem p.2 u hw))⟩
  · exact jp_write (hprotect word (by simp)).2
      (jp_write (hprotect tag (by simp)).2 (jp_mem hjps mem) 0) v

/-- A checked erased or unit-ctor success returns the zero tag and resumes without a copy. -/
theorem checkUnitReturn_sound_with {K : KontSpec} (ctx : LowerCtx) (n : LowerNode)
    (h : checkUnitReturn ctx n = true)
    (hempty : ∀ {x ic ks cs sg}, modeOf ctx n.irLoc.helperLabel? = some sg →
      K ctx n x ic [] ks cs → False)
    (hpop : ∀ {x ic dst body e k ks cs sg}, modeOf ctx n.irLoc.helperLabel? = some sg →
      K ctx n x ic (.call dst body e :: k) ks cs →
      ∃ fr ks' caller cs' parent errNode ok err,
        ks = fr :: ks' ∧ cs = caller :: cs' ∧
        FallibleWaitFor ctx x dst body e fr caller ks'.length parent sg errNode ok err ∧
        (∀ (blk okBlk : Block) (tag word : VReg) (mem : UInt64 → UInt8) (host : CompileProofs.SvmMeta)
            (lbl : String) (args : Array VReg) (v : UInt64),
          ctx.cert.nodes[fr.retNode]? = some ok →
          ok.irLoc.helperLabel? = parent → ok.srcCode = body →
          caller.stmts = .callTagWord tag word lbl args :: [] →
          findBlock? caller.func.blocks.toList caller.bid = some blk →
          evalIRTerm blk.term (((caller.st.setMem mem).setVReg tag 0).setVReg word v) =
            .jump ok.irLoc.blockId #[] →
          findBlock? caller.func.blocks.toList ok.irLoc.blockId = some okBlk →
          okBlk.params = #[] →
          K ctx ok x
            { caller with bid := ok.irLoc.blockId, stmts := okBlk.stmts.toList
                          st := ((caller.st.setMem mem).setVReg tag 0).setVReg word v, env := host } k ks' cs')) :
    NodeSimulationWith K (fun _ _ => True) ctx n := by
  simp only [checkUnitReturn, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hedges⟩, h⟩ := h
  obtain ⟨site, hsite⟩ := Option.isSome_iff_exists.mp h
  unfold unitReturn? at hsite
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hsite
  split at hsite
  all_goals try contradiction
  rename_i v hcode
  split at hsite
  all_goals try contradiction
  rename_i sg hmode
  split at hsite
  all_goals try contradiction
  rename_i payRep hlookup
  split at hsite
  all_goals try contradiction
  rename_i hchecks
  have hunit : sg.unitOK = true := by
    cases hu : sg.unitOK
    · exact False.elim (hchecks (Or.inl hu))
    · rfl
  have hacc : sg.unitPayloadAccepts payRep = true := by
    cases ha : sg.unitPayloadAccepts payRep
    · exact False.elim (hchecks (Or.inr ha))
    · rfl
  try dsimp only at hsite
  split at hsite
  all_goals try contradiction
  rename_i f hf
  try dsimp only at hsite
  split at hsite
  all_goals try contradiction
  rename_i blk hblk
  try dsimp only at hsite
  split at hsite
  all_goals try contradiction
  rename_i payload tagReg hstmts
  split at hsite
  all_goals try contradiction
  rename_i hchecks'
  obtain ⟨hne, hterm⟩ := hchecks'
  intro ks x ms ic cs hrel _
  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hfunc, hb,
    ⟨b, hblock, htail⟩, hm, hh, hsp, hro, hv, hj⟩ := hrel
  have hff : f = ic.func := Option.some.inj (hf.symm.trans hfunc)
  subst f
  rw [← hb, hblock] at hblk
  cases Option.some.inj hblk
  obtain ⟨val, heval, hmatch⟩ := hv _ (LowerControl.lookup_mem hlookup)
  obtain ⟨pay, rfl, hpayMatch⟩ := ctor_pair_matches hmatch
  obtain ⟨ce, hseg, hret⟩ := unit_return_run ctx.target ic blk payload tagReg
    hblock (htail.trans hstmts) hterm hne
  subst ms
  rw [hc, hcode]
  refine ⟨?_, ?_⟩
  · intro y hstep
    cases hstep with
    | retTop he =>
      exact False.elim (hempty hmode hk)
  · intro code' env' k' mc' hstep
    cases hstep with
    | @retFrame _ _ dst _ saved _ _ _ he =>
      rw [heval] at he
      cases he
      obtain ⟨fr, ks, caller, cs, parent, errNode, ok, err, rfl, rfl, hw, hrestore⟩ :=
        hpop hmode hk
      obtain ⟨lbl, args, rest, tag, word, blk, okBlk, errBlk, okPayload, errPayload, hcall, hdst,
        hne', hclass, hstack, hro', hparent, hok, herr, hb', hrest, hbranch,
        hokBlk, herrBlk, hokParams, herrParams, hokWait, herrLoad, herrIdx, herrWait⟩ := hw
      simp only [hunit, ↓reduceIte] at hokWait
      obtain ⟨_, hidx, hwait⟩ := hokWait
      subst rest
      let cr := callRetTagWord caller tag word [] 0 0 ic.st.mem ic.env
      let cf : IRCursor := { cr with bid := ok.irLoc.blockId, stmts := okBlk.stmts.toList }
      have hbr : evalIRTerm blk.term cr.st = .jump ok.irLoc.blockId #[] := by
        simp [cr, callRetTagWord, hbranch, evalIRTerm, IRState.setVReg, CmpOp.evalU64, hne',
          show signExt32 (0 : Int32) = 0 from rfl]
      have hload : IRSegs ctx.target cr cf := by
        simpa [cf, LowerProofs.bindBlockParams, hokParams, bindParallelVals] using
          (IRSegs.single (IRStep.jump (p := ctx.target) (c := cr) rfl hb' hbr hokBlk
            (by simp [hokParams])))
      have hrel := resume_unit_with pay
        (unitPayload_of_accepts sg payRep ic.st _ pay hacc hpayMatch)
        hwait hokBlk hidx hm hh hstack hro'
        (hrestore blk okBlk tag word ic.st.mem ic.env lbl args 0 hok hwait.2.1 hwait.1
          hcall hb' hbr hokBlk hokParams)
      have hj : fr.retNode ∈ ctx.succsOf n := by
        exact ctx.mem_succsOf_any hedges (NodeTable.lt_size_of_getElem? hok)
      refine ⟨fr.retNode, hj, ok, ks, cf, cs, hok,
        (StackSegs.of_segs hseg _).trans
          (.step (.popTagWord hcall hret) (StackSegs.of_segs hload _)), ?_⟩
      simpa [cf, cr, callRetTagWord] using hrel

theorem checkUnitReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkUnitReturn ctx n = true) : ABISim ctx n := by
  apply checkUnitReturn_sound_with (K := abiK) ctx n h
  · intro x ic ks cs sg hmode hk
    change Frames ctx x (modeOf ctx n.irLoc.helperLabel?) [] ks cs at hk
    rw [hmode] at hk
    cases hk
  · intro x ic dst body e k ks cs sg hmode hk
    change Frames ctx x (modeOf ctx n.irLoc.helperLabel?) _ ks cs at hk
    rw [hmode] at hk
    cases hk with
    | @cons _ _ _ _ _ fr ks' caller cs' parent hw hrest =>
      obtain ⟨errNode, ok, err, hwf⟩ := hw
      refine ⟨fr, ks', caller, cs', parent, errNode, ok, err, rfl, rfl, hwf, ?_⟩
      intro blk okBlk tag word mem host lbl args v _ hpar _ _ _ _ _ _
      simpa only [abiK, hpar] using hrest


/-- Parse the two-arm IR tag-branch return shape for a `joinedStep`/`joinedStruct` return. -/
def joinedStepReturnBlocks? (f : Func) (loc : IRLoc) (sg : Sig) (tag okPay errReg : VReg) :
    Option (BlockId × BlockId × VReg × VReg × VReg) := do
  let b ← findBlock? f.blocks.toList loc.blockId
  if !(b.stmts.toList.drop loc.stmtIdx).isEmpty then none else
  match b.term with
  | .brCmpImm .eq brTag imm okBid okArgs errBid errArgs =>
    if imm == 0 && brTag == tag && okArgs.isEmpty && errArgs.isEmpty then
      match findBlock? f.blocks.toList okBid, findBlock? f.blocks.toList errBid with
      | some okB, some errB =>
        if okB.params.isEmpty && errB.params.isEmpty then
          match okB.stmts.toList, okB.term, errB.stmts.toList, errB.term with
          | [.constImm t0 0], .retTagWord rt0 rw0, [.constImm t1 1], .retTagWord rt1 rw1 =>
            if rt0 == t0 && (sg.unitOK || (rw0 == okPay && t0 != okPay)) &&
                rt1 == t1 && rw1 == errReg && t1 != errReg then
              some (okBid, errBid, t0, rw0, t1)
            else none
          | _, _, _, _ => none
        else none
      | _, _ => none
    else none
  | _ => none

private theorem joinedStepReturnBlocks?_sound {f : Func} {loc : IRLoc} {sg : Sig}
    {tag okPay errReg : VReg} {okBid errBid : BlockId} {t0 rw0 t1 : VReg}
    (h : joinedStepReturnBlocks? f loc sg tag okPay errReg = some (okBid, errBid, t0, rw0, t1)) :
    ∃ blk okB errB,
      findBlock? f.blocks.toList loc.blockId = some blk ∧
      blk.stmts.toList.drop loc.stmtIdx = [] ∧
      blk.term = .brCmpImm .eq tag 0 okBid #[] errBid #[] ∧
      findBlock? f.blocks.toList okBid = some okB ∧
      findBlock? f.blocks.toList errBid = some errB ∧
      okB.params = #[] ∧ errB.params = #[] ∧
      okB.stmts.toList = [.constImm t0 0] ∧
      okB.term = .retTagWord t0 rw0 ∧
      errB.stmts.toList = [.constImm t1 1] ∧
      errB.term = .retTagWord t1 errReg ∧
      (sg.unitOK = true ∨ (rw0 = okPay ∧ t0 ≠ okPay)) ∧
      t1 ≠ errReg := by
  unfold joinedStepReturnBlocks? at h
  cases hb : findBlock? f.blocks.toList loc.blockId with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb, Bind.bind, Option.bind] at h
    split at h
    · contradiction
    · rename_i hdrop
      have hdropNil : blk.stmts.toList.drop loc.stmtIdx = [] :=
        List.isEmpty_iff.mp (by simpa using hdrop)
      cases ht : blk.term with
      | brCmpImm op brTag imm okBId okArgs errBId errArgs =>
        cases op <;> simp only [ht] at h
        all_goals try contradiction
        split at h
        · rename_i hbr
          simp only [Bool.and_eq_true, beq_iff_eq] at hbr
          obtain ⟨⟨⟨rfl, rfl⟩, hokA⟩, herrA⟩ := hbr
          have hokA' : okArgs = #[] := Array.isEmpty_iff.mp hokA
          have herrA' : errArgs = #[] := Array.isEmpty_iff.mp herrA
          subst hokA' herrA'
          cases hok : findBlock? f.blocks.toList okBId with
          | none => simp [hok] at h
          | some okB =>
            cases herr : findBlock? f.blocks.toList errBId with
            | none => simp [hok, herr] at h
            | some errB =>
              simp only [hok, herr] at h
              split at h
              · rename_i hps
                simp only [Bool.and_eq_true] at hps
                have hokP : okB.params = #[] := Array.isEmpty_iff.mp hps.1
                have herrP : errB.params = #[] := Array.isEmpty_iff.mp hps.2
                cases hokS : okB.stmts.toList with
                | nil => simp [hokS] at h
                | cons s0 s0s =>
                  cases s0s with
                  | cons _ _ => simp [hokS] at h
                  | nil =>
                    cases s0 with
                    | constImm t0' v0 =>
                      cases hokT : okB.term with
                      | retTagWord rt0 rw0' =>
                        cases herrS : errB.stmts.toList with
                        | nil => simp [hokS, hokT, herrS] at h
                        | cons s1 s1s =>
                          cases s1s with
                          | cons _ _ => simp [hokS, hokT, herrS] at h
                          | nil =>
                            cases s1 with
                            | constImm t1' v1 =>
                              cases herrT : errB.term with
                              | retTagWord rt1 rw1 =>
                                by_cases hv0 : v0 = 0
                                · subst hv0
                                  by_cases hv1 : v1 = 1
                                  · subst hv1
                                    simp only [hokS, hokT, herrS, herrT] at h
                                    split at h
                                    · rename_i hcond
                                      cases h
                                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hcond
                                      obtain ⟨⟨⟨⟨rfl, hokC⟩, rfl⟩, rfl⟩, hne1⟩ := hcond
                                      exact ⟨blk, okB, errB, rfl, hdropNil, ht, hok, herr,
                                        hokP, herrP, hokS, hokT, herrS, herrT, hokC, hne1⟩
                                    · contradiction
                                  · simp [hokS, hokT, herrS, herrT, hv1] at h
                                · simp [hokS, hokT, herrS, herrT, hv0] at h
                              | _ => simp [hokS, hokT, herrS, herrT] at h
                            | _ => simp [hokS, hokT, herrS] at h
                      | _ => simp [hokS, hokT] at h
                    | _ => simp [hokS] at h
              · contradiction
        · contradiction
      | _ => simp [ht] at h

/-- A helper returning a `joinedStep` or `joinedStruct` directly via a tag branch into
    `const 0; retTagWord` (ok) and `const 1; retTagWord` (err). -/
def joinedStepReturn? (ctx : LowerCtx) (n : LowerNode) :
    Option (Sig × VReg × VReg × VReg × BlockId × BlockId × VReg × VReg × VReg) := do
  let .ret v := n.srcCode | none
  let some sg := modeOf ctx n.irLoc.helperLabel? | none
  let (tag, okPay, errReg) ← match n.varMap.lookup? v with
    | some (.joinedStep t p) =>
      if !sg.unitOK && !sg.boolOK then some (t, p, p) else none
    | some (.joinedStruct t okRep e) =>
      if sg.unitOK && sg.unitPayloadAccepts okRep then some (t, e, e)
      else if !sg.unitOK && sg.boolOK && okRep == .boolReg e then some (t, e, e)
      else none
    | _ => none
  let f ← n.irLoc.func? ctx.target
  let (okBid, errBid, t0, rw0, t1) ← joinedStepReturnBlocks? f n.irLoc sg tag okPay errReg
  pure (sg, tag, okPay, errReg, okBid, errBid, t0, rw0, t1)

def checkJoinedStepReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .fallibleRet && n.irLoc.helperLabel?.isSome &&
  (match n.irLoc.func? ctx.target with | some f => f.isEntry == false | none => false) &&
  (match n.callDepth? with | some (_ + 1) => true | _ => false) &&
  n.anyNode && (joinedStepReturn? ctx n).isSome

theorem checkJoinedStepReturn_sound_with {K : KontSpec} (ctx : LowerCtx) (n : LowerNode)
    (h : checkJoinedStepReturn ctx n = true)
    (hempty : ∀ {x ic ks cs sg}, modeOf ctx n.irLoc.helperLabel? = some sg →
      K ctx n x ic [] ks cs → False)
    (hpopPay : ∀ {x ic dst body e k ks cs sg}, modeOf ctx n.irLoc.helperLabel? = some sg →
      K ctx n x ic (.call dst body e :: k) ks cs →
      ∃ fr ks' caller cs' parent errNode ok err,
        ks = fr :: ks' ∧ cs = caller :: cs' ∧
        FallibleWaitFor ctx x dst body e fr caller ks'.length parent sg errNode ok err ∧
        (∀ (s : LowerNode) (j : Nat) (resume blk : Block) (tag word reload : VReg) (t : Nat)
            (mem : UInt64 → UInt8) (host : CompileProofs.SvmMeta) (lbl : String) (args : Array VReg)
            (v : UInt64),
          (s = ok ∨ s = err) → ctx.cert.nodes[j]? = some s →
          s.irLoc.helperLabel? = parent → s.srcCode = body →
          caller.stmts = .callTagWord tag word lbl args :: [] →
          findBlock? caller.func.blocks.toList caller.bid = some blk →
          evalIRTerm blk.term (((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg word v) =
            .jump s.irLoc.blockId #[] →
          findBlock? caller.func.blocks.toList s.irLoc.blockId = some resume →
          resume.params = #[] →
          resume.stmts.toList.head? = some (.mov reload word) →
          K ctx s x
            { caller with bid := s.irLoc.blockId, stmts := resume.stmts.toList.tail
                          st := (((caller.st.setMem mem).setVReg tag (UInt64.ofNat t)).setVReg word v).setVReg
                            reload v
                          env := host } k ks' cs'))
    (hpopUnit : ∀ {x ic dst body e k ks cs sg}, modeOf ctx n.irLoc.helperLabel? = some sg →
      K ctx n x ic (.call dst body e :: k) ks cs →
      ∃ fr ks' caller cs' parent errNode ok err,
        ks = fr :: ks' ∧ cs = caller :: cs' ∧
        FallibleWaitFor ctx x dst body e fr caller ks'.length parent sg errNode ok err ∧
        (∀ (blk okBlk : Block) (tag word : VReg) (mem : UInt64 → UInt8)
            (host : CompileProofs.SvmMeta) (lbl : String) (args : Array VReg) (v : UInt64),
          ctx.cert.nodes[fr.retNode]? = some ok →
          ok.irLoc.helperLabel? = parent → ok.srcCode = body →
          caller.stmts = .callTagWord tag word lbl args :: [] →
          findBlock? caller.func.blocks.toList caller.bid = some blk →
          evalIRTerm blk.term (((caller.st.setMem mem).setVReg tag 0).setVReg word v) =
            .jump ok.irLoc.blockId #[] →
          findBlock? caller.func.blocks.toList ok.irLoc.blockId = some okBlk →
          okBlk.params = #[] →
          K ctx ok x
            { caller with bid := ok.irLoc.blockId, stmts := okBlk.stmts.toList
                          st := ((caller.st.setMem mem).setVReg tag 0).setVReg word v
                          env := host } k ks' cs')) :
    NodeSimulationWith K (fun _ _ => True) ctx n := by
  simp only [checkJoinedStepReturn, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hedges⟩, hret⟩ := h
  obtain ⟨⟨sg, tag, okPay, errReg, okBid, errBid, t0, rw0, t1⟩, hparse⟩ :=
    Option.isSome_iff_exists.mp hret
  unfold joinedStepReturn? at hparse
  try dsimp only [Bind.bind, Option.bind] at hparse
  split at hparse
  all_goals try contradiction
  rename_i v hcode
  split at hparse
  all_goals try contradiction
  rename_i sg' hmode
  cases hrep : n.varMap.lookup? v with
  | none => simp [hrep] at hparse
  | some rep =>
    simp only [hrep] at hparse
    have hrepMem : (v, rep) ∈ n.varMap := LowerControl.lookup_mem hrep
    -- Extract the IR block checks common to both joinedStep and joinedStruct
    have htail :
        ∃ (f : Func) (blk okB errB : Block),
          sg = sg' ∧
          ((rep = .joinedStep tag okPay ∧ okPay = errReg ∧ sg.unitOK = false ∧ sg.boolOK = false) ∨
           (∃ okRep, rep = .joinedStruct tag okRep errReg ∧ okPay = errReg ∧
              ((sg.unitOK = true ∧ sg.unitPayloadAccepts okRep = true) ∨
               (sg.unitOK = false ∧ sg.boolOK = true ∧ okRep = .boolReg errReg)))) ∧
          n.irLoc.func? ctx.target = some f ∧
          findBlock? f.blocks.toList n.irLoc.blockId = some blk ∧
          blk.stmts.toList.drop n.irLoc.stmtIdx = [] ∧
          blk.term = .brCmpImm .eq tag 0 okBid #[] errBid #[] ∧
          findBlock? f.blocks.toList okBid = some okB ∧
          findBlock? f.blocks.toList errBid = some errB ∧
          okB.params = #[] ∧ errB.params = #[] ∧
          okB.stmts.toList = [.constImm t0 0] ∧
          okB.term = .retTagWord t0 rw0 ∧
          errB.stmts.toList = [.constImm t1 1] ∧
          errB.term = .retTagWord t1 errReg ∧
          (sg.unitOK = true ∨ (rw0 = okPay ∧ t0 ≠ okPay)) ∧
          t1 ≠ errReg := by
      cases rep with
      | joinedStep rt rp =>
        dsimp only at hparse
        split at hparse
        · rename_i hfl
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfl
          cases hf : n.irLoc.func? ctx.target with
          | none => simp [hf] at hparse
          | some f =>
            simp only [hf] at hparse
            cases hbl : joinedStepReturnBlocks? f n.irLoc sg' rt rp rp with
            | none => simp [hbl] at hparse
            | some res =>
              rcases res with ⟨okBid', errBid', t0', rw0', t1'⟩
              simp only [hbl] at hparse
              cases hparse
              obtain ⟨blk, okB, errB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
                joinedStepReturnBlocks?_sound hbl
              exact ⟨f, blk, okB, errB, rfl,
                Or.inl ⟨rfl, rfl, hfl.1, hfl.2⟩,
                rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
        · contradiction
      | joinedStruct rt rok re =>
        dsimp only at hparse
        split at hparse
        · rename_i hfl
          simp only [Bool.and_eq_true] at hfl
          cases hf : n.irLoc.func? ctx.target with
          | none => simp [hf] at hparse
          | some f =>
            simp only [hf] at hparse
            cases hbl : joinedStepReturnBlocks? f n.irLoc sg' rt re re with
            | none => simp [hbl] at hparse
            | some res =>
              rcases res with ⟨okBid', errBid', t0', rw0', t1'⟩
              simp only [hbl] at hparse
              cases hparse
              obtain ⟨blk, okB, errB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
                joinedStepReturnBlocks?_sound hbl
              exact ⟨f, blk, okB, errB, rfl,
                Or.inr ⟨rok, rfl, rfl, Or.inl hfl⟩,
                rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
        · split at hparse
          · rename_i hfl
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hfl
            cases hf : n.irLoc.func? ctx.target with
            | none => simp [hf] at hparse
            | some f =>
              simp only [hf] at hparse
              cases hbl : joinedStepReturnBlocks? f n.irLoc sg' rt re re with
              | none => simp [hbl] at hparse
              | some res =>
                rcases res with ⟨okBid', errBid', t0', rw0', t1'⟩
                simp only [hbl] at hparse
                cases hparse
                obtain ⟨blk, okB, errB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
                  joinedStepReturnBlocks?_sound hbl
                exact ⟨f, blk, okB, errB, rfl,
                  Or.inr ⟨rok, rfl, rfl, Or.inr ⟨hfl.1.1, hfl.1.2, hfl.2⟩⟩,
                  rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
          · contradiction
      | _ => simp at hparse
    obtain ⟨f, blk, okB, errB, hsgEq, hkind,
      hf, hblk, hdropNil, hterm, hokB, herrB, hokP, herrP, hokS, hokT, herrS, herrT,
      hokC, hne1⟩ := htail
    subst hsgEq
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, _, hfunc, hb,
      ⟨b, hblock, hstmts⟩, hm, hh, hsp, hro, hv, hj⟩ := hrel
    have hff : f = ic.func := Option.some.inj (hf.symm.trans hfunc)
    subst f
    rw [← hb, hblock] at hblk
    cases Option.some.inj hblk
    have hEmpty : ic.stmts = [] := hstmts.trans hdropNil
    obtain ⟨val, heval, hmatch⟩ := hv _ hrepMem
    subst ms
    rw [hc, hcode]
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep with
      | retTop _ => exact False.elim (hempty hmode hk)
    · intro code' env' k' mc' hstep
      cases hstep with
      | @retFrame _ _ dst _ saved _ _ _ he =>
        rw [heval] at he
        cases he
        by_cases htag0 : ic.st.vregs tag = 0
        · -- Tag == 0: jump to okB, return (0, rw0)
          have hbr : evalIRTerm blk.term ic.st = .jump okBid #[] := by
            simp [hterm, evalIRTerm, CmpOp.evalU64, htag0,
              show signExt32 (0 : Int32) = 0 from rfl]
          let icOk : IRCursor := { ic with bid := okBid, stmts := [.constImm t0 0] }
          have hstepOk : IRSegs ctx.target ic icOk := by
            simpa [icOk, LowerProofs.bindBlockParams, hokP, bindParallelVals, hokS] using
              (IRSegs.single (IRStep.jump (p := ctx.target) (c := ic) hEmpty hblock hbr hokB
                (by simp [hokP])))
          let ceOk : IRCursor := { icOk with stmts := [], st := ic.st.setVReg t0 0 }
          have hstepOk2 : IRSegs ctx.target icOk ceOk :=
            IRSegs.single (.plain rfl rfl rfl)
          have hsegOk : IRSegs ctx.target ic ceOk := hstepOk.trans hstepOk2
          cases hunit : sg.unitOK with
          | true =>
            obtain ⟨fr, ks', caller, cs', parent, errNode, ok, err, rfl, rfl, hw, hrestore⟩ :=
              hpopUnit hmode hk
            obtain ⟨lbl, args, rest, ctag, word, cblk, okBlk, errBlk, okPayload, errPayload,
              hcall, hdst, hne', hclass, hstack, hro', hparent, hok, herr, hb', hrest, hbranch,
              hokBlk, herrBlk, hokParams, herrParams, hokWait, herrLoad, herrIdx, herrWait⟩ := hw
            simp only [hunit, ↓reduceIte] at hokWait
            obtain ⟨_, hidx, hwait⟩ := hokWait
            subst rest
            rcases hkind with ⟨_, _, hfalse, _⟩ | ⟨okRep, rfl, _, hcases⟩
            · simp [hunit] at hfalse
            · rcases hcases with ⟨_, hacc⟩ | ⟨hfalse, _, _⟩
              · simp only [VarRep.Matches, htag0, ite_true] at hmatch
                obtain ⟨pay, rfl, hpayMatch⟩ := hmatch
                let wv := (ic.st.setVReg t0 0).vregs rw0
                have hretOk : ceOk.RetTagWord 0 wv ic.st.mem ic.env := by
                  refine ⟨rfl, okB, hokB, ?_, rfl, rfl⟩
                  simp [ceOk, hokT, evalIRTerm, IRState.setVReg, wv]
                let cr := callRetTagWord caller ctag word [] 0 wv ic.st.mem ic.env
                let cf : IRCursor := { cr with bid := ok.irLoc.blockId, stmts := okBlk.stmts.toList }
                have hbrC : evalIRTerm cblk.term cr.st = .jump ok.irLoc.blockId #[] := by
                  simp [cr, callRetTagWord, hbranch, evalIRTerm, IRState.setVReg, CmpOp.evalU64, hne',
                    show signExt32 (0 : Int32) = 0 from rfl]
                have hload : IRSegs ctx.target cr cf := by
                  simpa [cf, LowerProofs.bindBlockParams, hokParams, bindParallelVals] using
                    (IRSegs.single (IRStep.jump (p := ctx.target) (c := cr) rfl hb' hbrC hokBlk
                      (by simp [hokParams])))
                have hrel := resume_unit_with pay
                  (unitPayload_of_accepts sg okRep ic.st _ pay hacc hpayMatch)
                  hwait hokBlk hidx hm hh hstack hro'
                  (hrestore cblk okBlk ctag word ic.st.mem ic.env lbl args wv hok hwait.2.1 hwait.1
                    hcall hb' hbrC hokBlk hokParams)
                have hj : fr.retNode ∈ ctx.succsOf n :=
                  ctx.mem_succsOf_any hedges (NodeTable.lt_size_of_getElem? hok)
                refine ⟨fr.retNode, hj, ok, ks', cf, cs', hok,
                  (StackSegs.of_segs hsegOk _).trans
                    (.step (.popTagWord hcall hretOk) (StackSegs.of_segs hload _)), ?_⟩
                simpa [cf, cr, callRetTagWord] using hrel
              · simp [hunit] at hfalse
          | false =>
            simp only [hunit, Bool.false_eq_true, false_or] at hokC
            obtain ⟨hpayEq, hne0⟩ := hokC
            rw [hpayEq] at hokT
            obtain ⟨fr, ks', caller, cs', parent, errNode, ok, err, rfl, rfl, hw, hrestore⟩ :=
              hpopPay hmode hk
            obtain ⟨lbl, args, rest, ctag, word, cblk, okBlk, errBlk, okPayload, errPayload,
              hcall, hdst, hne', hclass, hstack, hro', hparent, hok, herr, hb', hrest, hbranch,
              hokBlk, herrBlk, hokParams, herrParams, hokWait, herrLoad, herrIdx, herrWait⟩ := hw
            simp only [hunit, Bool.false_eq_true, ↓reduceIte] at hokWait
            obtain ⟨reload, _, hload, hidx, hwait⟩ := hokWait
            subst rest
            have hretOk : ceOk.RetTagWord 0 (ic.st.vregs okPay) ic.st.mem ic.env := by
              refine ⟨rfl, okB, hokB, ?_, rfl, rfl⟩
              simp [ceOk, hokT, evalIRTerm, IRState.setVReg, Ne.symm hne0]
            have hbrC : evalIRTerm cblk.term
                (((caller.st.setMem ic.st.mem).setVReg ctag (UInt64.ofNat 0)).setVReg word
                  (ic.st.vregs okPay)) = .jump ok.irLoc.blockId #[] := by
              simp [hbranch, evalIRTerm, IRState.setVReg, CmpOp.evalU64, hne',
                show signExt32 (0 : Int32) = 0 from rfl]
            rcases hkind with ⟨rfl, hpe, _, hboolF⟩ | ⟨okRep, rfl, hpe, hcases⟩
            · simp only [VarRep.Matches, htag0, ite_true] at hmatch
              subst hmatch
              obtain ⟨cf, hsteps, hrel⟩ := return_payload_step_with (boolPayload := false)
                (by simpa [Sig.okPayloadRep, hboolF, LowerHelpers.okResultRep] using hwait)
                hcall hb' hbrC hokBlk hokParams hload hidx hm hh hstack hro'
                (.scalar (ic.st.vregs okPay))
                (fun st' hreg => by simpa [LowerHelpers.okResultRep, VarRep.Matches] using hreg)
                hsegOk hretOk
                (hrestore ok fr.retNode okBlk cblk ctag word reload 0 ic.st.mem ic.env lbl args
                  (ic.st.vregs okPay) (Or.inl rfl) hok hwait.2.1 hwait.1 hcall hb' hbrC
                  hokBlk hokParams hload)
              exact ⟨fr.retNode, ctx.mem_succsOf_any hedges (NodeTable.lt_size_of_getElem? hok),
                ok, ks', cf, cs', hok, hsteps, hrel⟩
            · rcases hcases with ⟨hunitT, _⟩ | ⟨_, hboolT, rfl⟩
              · simp [hunit] at hunitT
              · subst hpe
                simp only [VarRep.Matches, htag0, ite_true] at hmatch
                obtain ⟨payVal, rfl, hpayM⟩ := hmatch
                obtain ⟨cf, hsteps, hrel⟩ := return_payload_step_with (boolPayload := true)
                  (by simpa [Sig.okPayloadRep, hboolT, LowerHelpers.okResultRep] using hwait)
                  hcall hb' hbrC hokBlk hokParams hload hidx hm hh hstack hro'
                  payVal
                  (fun st' hreg => okResultRep_transfer (boolPayload := true) hpayM hreg)
                  hsegOk hretOk
                  (hrestore ok fr.retNode okBlk cblk ctag word reload 0 ic.st.mem ic.env lbl args
                    (ic.st.vregs okPay) (Or.inl rfl) hok hwait.2.1 hwait.1 hcall hb' hbrC
                    hokBlk hokParams hload)
                exact ⟨fr.retNode, ctx.mem_succsOf_any hedges (NodeTable.lt_size_of_getElem? hok),
                  ok, ks', cf, cs', hok, hsteps, hrel⟩
        · -- Tag != 0: jump to errB, return (1, errReg)
          have hbr : evalIRTerm blk.term ic.st = .jump errBid #[] := by
            simp [hterm, evalIRTerm, CmpOp.evalU64, htag0,
              show signExt32 (0 : Int32) = 0 from rfl]
          let icErr : IRCursor := { ic with bid := errBid, stmts := [.constImm t1 1] }
          have hstepErr : IRSegs ctx.target ic icErr := by
            simpa [icErr, LowerProofs.bindBlockParams, herrP, bindParallelVals, herrS] using
              (IRSegs.single (IRStep.jump (p := ctx.target) (c := ic) hEmpty hblock hbr herrB
                (by simp [herrP])))
          let ceErr : IRCursor := { icErr with stmts := [], st := ic.st.setVReg t1 1 }
          have hstepErr2 : IRSegs ctx.target icErr ceErr :=
            IRSegs.single (.plain rfl rfl rfl)
          have hsegErr : IRSegs ctx.target ic ceErr := hstepErr.trans hstepErr2
          have hretErr : ceErr.RetTagWord 1 (ic.st.vregs errReg) ic.st.mem ic.env := by
            refine ⟨rfl, errB, herrB, ?_, rfl, rfl⟩
            simp [ceErr, herrT, evalIRTerm, IRState.setVReg, Ne.symm hne1]
          have hvalErr : val = .ctor 1 [.scalar (ic.st.vregs errReg), .erased] := by
            rcases hkind with ⟨rfl, rfl, _, _⟩ | ⟨okRep, rfl, _, _⟩
            · simpa [VarRep.Matches, htag0] using hmatch
            · simpa [VarRep.Matches, htag0] using hmatch
          subst hvalErr
          obtain ⟨fr, ks', caller, cs', parent, errNode, ok, err, rfl, rfl, hw, hrestore⟩ :=
            hpopPay hmode hk
          obtain ⟨lbl, args, rest, ctag, word, cblk, okBlk, errBlk, okPayload, errPayload,
            hcall, hdst, hne', hclass, hstack, hro', hparent, hok, herr, hb', hrest, hbranch,
            hokBlk, herrBlk, hokParams, herrParams, hokWait, herrLoad, herrIdx, herrWait⟩ := hw
          subst rest
          have hbrC : evalIRTerm cblk.term
              (((caller.st.setMem ic.st.mem).setVReg ctag (UInt64.ofNat 1)).setVReg word
                (ic.st.vregs errReg)) = .jump err.irLoc.blockId #[] := by
            simp [hbranch, evalIRTerm, IRState.setVReg, CmpOp.evalU64, hne',
              show signExt32 (0 : Int32) = 0 from rfl]
          obtain ⟨cf, hsteps, hrel⟩ := return_payload_step_with (boolPayload := false)
            (by simpa [LowerHelpers.okResultRep] using herrWait)
            hcall hb' hbrC herrBlk herrParams herrLoad herrIdx hm hh hstack hro'
            (.scalar (ic.st.vregs errReg))
            (fun st' hreg => by simpa [LowerHelpers.okResultRep, VarRep.Matches] using hreg)
            hsegErr hretErr
            (hrestore err errNode errBlk cblk ctag word errPayload 1 ic.st.mem ic.env lbl args
              (ic.st.vregs errReg) (Or.inr rfl) herr herrWait.2.1 herrWait.1 hcall hb' hbrC
              herrBlk herrParams herrLoad)
          exact ⟨errNode, ctx.mem_succsOf_any hedges (NodeTable.lt_size_of_getElem? herr),
            err, ks', cf, cs', herr, hsteps, hrel⟩

theorem checkJoinedStepReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkJoinedStepReturn ctx n = true) : ABISim ctx n := by
  apply checkJoinedStepReturn_sound_with (K := abiK) ctx n h
  · intro x ic ks cs sg hmode hk
    change Frames ctx x (modeOf ctx n.irLoc.helperLabel?) [] ks cs at hk
    rw [hmode] at hk
    cases hk
  · intro x ic dst body e k ks cs sg hmode hk
    change Frames ctx x (modeOf ctx n.irLoc.helperLabel?) _ ks cs at hk
    rw [hmode] at hk
    cases hk with
    | @cons _ _ _ _ _ fr ks' caller cs' parent hw hrest =>
      obtain ⟨errNode, ok, err, hwf⟩ := hw
      refine ⟨fr, ks', caller, cs', parent, errNode, ok, err, rfl, rfl, hwf, ?_⟩
      intro s j resume blk tag word reload t mem host lbl args v _ _ hpar _ _ _ _ _ _ _
      simpa only [abiK, hpar] using hrest
  · intro x ic dst body e k ks cs sg hmode hk
    change Frames ctx x (modeOf ctx n.irLoc.helperLabel?) _ ks cs at hk
    rw [hmode] at hk
    cases hk with
    | @cons _ _ _ _ _ fr ks' caller cs' parent hw hrest =>
      obtain ⟨errNode, ok, err, hwf⟩ := hw
      refine ⟨fr, ks', caller, cs', parent, errNode, ok, err, rfl, rfl, hwf, ?_⟩
      intro blk okBlk tag word mem host lbl args v _ hpar _ _ _ _ _ _
      simpa only [abiK, hpar] using hrest

def joinedStepReturnWith? (mt : ModeTable) (ctx : LowerCtx) (n : LowerNode) :
    Option (Sig × VReg × VReg × VReg × BlockId × BlockId × VReg × VReg × VReg) := do
  let .ret v := n.srcCode | none
  let some sg := modeOfWith mt n.irLoc.helperLabel? | none
  let (tag, okPay, errReg) ← match n.varMap.lookup? v with
    | some (.joinedStep t p) =>
      if !sg.unitOK && !sg.boolOK then some (t, p, p) else none
    | some (.joinedStruct t okRep e) =>
      if sg.unitOK && sg.unitPayloadAccepts okRep then some (t, e, e)
      else if !sg.unitOK && sg.boolOK && okRep == .boolReg e then some (t, e, e)
      else none
    | _ => none
  let f ← n.irLoc.func? ctx.target
  let (okBid, errBid, t0, rw0, t1) ← joinedStepReturnBlocks? f n.irLoc sg tag okPay errReg
  pure (sg, tag, okPay, errReg, okBid, errBid, t0, rw0, t1)

theorem joinedStepReturnWith?_buildModeTable (ctx : LowerCtx) (n : LowerNode) :
    joinedStepReturnWith? (buildModeTable ctx) ctx n = joinedStepReturn? ctx n := by
  unfold joinedStepReturnWith? joinedStepReturn?
  simp only [modeOfWith_buildModeTable]

def checkJoinedStepReturnWith (mt : ModeTable) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .fallibleRet && n.irLoc.helperLabel?.isSome &&
  (match n.irLoc.func? ctx.target with | some f => f.isEntry == false | none => false) &&
  (match n.callDepth? with | some (_ + 1) => true | _ => false) &&
  n.anyNode && (joinedStepReturnWith? mt ctx n).isSome

theorem checkJoinedStepReturnWith_buildModeTable (ctx : LowerCtx) (n : LowerNode) :
    checkJoinedStepReturnWith (buildModeTable ctx) ctx n = checkJoinedStepReturn ctx n := by
  simp only [checkJoinedStepReturnWith, checkJoinedStepReturn, joinedStepReturnWith?_buildModeTable]

/-- Public tagged-return validator with register facts, including Bool, Unit, and joined-step conventions. -/
def checkFallibleReturnWithFacts (facts : List LowerRegFacts.RegFact) (ctx : LowerCtx)
    (n : LowerNode) : Bool :=
  checkPayloadReturnWithFacts facts ctx n || checkUnitReturn ctx n || checkJoinedStepReturn ctx n

/-- Public tagged-return validator, including the erased Unit-success and joined-step conventions. -/
def checkFallibleReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkFallibleReturnWithFacts [] ctx n

/-- Every accepted tagged return follows the saved caller protocol. -/
theorem checkFallibleReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkFallibleReturn ctx n = true) : ABISim ctx n := by
  rcases Bool.or_eq_true_iff.mp h with hpu | hj
  · rcases Bool.or_eq_true_iff.mp hpu with hp | hu
    · exact checkPayloadReturn_sound ctx n hp
    · exact checkUnitReturn_sound ctx n hu
  · exact checkJoinedStepReturn_sound ctx n hj

/-- Tagged return parser using a precomputed `ModeTable`. -/
def taggedReturnWithFactsMode? (mt : ModeTable) (facts : List LowerRegFacts.RegFact)
    (ctx : LowerCtx) (n : LowerNode) : Option TaggedReturn := do
  let .ret v := n.srcCode | none
  let some sg := modeOfWith mt n.irLoc.helperLabel? | none
  let some (.ctorTag t [payRep, .erased]) := n.varMap.lookup? v | none
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  let ([.constImm tagReg tag], .retTagWord tagReg' source) ←
    resolveReturnSlice f b n.irLoc.stmtIdx | none
  if checkTaggedPayload facts t sg payRep source = true ∧
      tag = UInt64.ofNat t ∧ tagReg' = tagReg ∧ source ≠ tagReg ∧
      (t = 0 ∨ t = 1) ∧ (t = 0 → sg.unitOK = false) then
    pure ⟨v, sg, t, source, tagReg⟩
  else none

theorem taggedReturnWithFactsMode?_buildModeTable (facts : List LowerRegFacts.RegFact)
    (ctx : LowerCtx) (n : LowerNode) :
    taggedReturnWithFactsMode? (buildModeTable ctx) facts ctx n =
      taggedReturnWithFacts? facts ctx n := by
  unfold taggedReturnWithFactsMode? taggedReturnWithFacts?
  simp only [modeOfWith_buildModeTable]

/-- Payload return validator using a precomputed `ModeTable`. -/
def checkPayloadReturnWithFactsMode (mt : ModeTable) (facts : List LowerRegFacts.RegFact)
    (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .fallibleRet && n.irLoc.helperLabel?.isSome &&
  (match n.irLoc.func? ctx.target with | some f => f.isEntry == false | none => false) &&
  (match n.callDepth? with | some (_ + 1) => true | _ => false) &&
  n.anyNode &&
  (taggedReturnWithFactsMode? mt facts ctx n).isSome

theorem checkPayloadReturnWithFactsMode_buildModeTable (facts : List LowerRegFacts.RegFact)
    (ctx : LowerCtx) (n : LowerNode) :
    checkPayloadReturnWithFactsMode (buildModeTable ctx) facts ctx n =
      checkPayloadReturnWithFacts facts ctx n := by
  simp only [checkPayloadReturnWithFactsMode, checkPayloadReturnWithFacts,
    taggedReturnWithFactsMode?_buildModeTable]

/-- Unit return parser using a precomputed `ModeTable`. -/
def unitReturnWith? (mt : ModeTable) (ctx : LowerCtx) (n : LowerNode) :
    Option (Sig × VReg × VReg) := do
  let .ret v := n.srcCode | none
  let some sg := modeOfWith mt n.irLoc.helperLabel? | none
  let some (.ctorTag 0 [payRep, .erased]) := n.varMap.lookup? v | none
  if sg.unitOK = false ∨ sg.unitPayloadAccepts payRep = false then none else do
    let f ← n.irLoc.func? ctx.target
    let b ← findBlock? f.blocks.toList n.irLoc.blockId
    let [.constImm payload 0, .constImm tagReg 0] := b.stmts.toList.drop n.irLoc.stmtIdx | none
    if payload ≠ tagReg ∧ b.term = .retTagWord tagReg payload then pure (sg, payload, tagReg) else none

theorem unitReturnWith?_buildModeTable (ctx : LowerCtx) (n : LowerNode) :
    unitReturnWith? (buildModeTable ctx) ctx n = unitReturn? ctx n := by
  unfold unitReturnWith? unitReturn?
  simp only [modeOfWith_buildModeTable]

/-- Unit return validator using a precomputed `ModeTable`. -/
def checkUnitReturnWith (mt : ModeTable) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .fallibleRet && n.irLoc.helperLabel?.isSome &&
  (match n.irLoc.func? ctx.target with | some f => f.isEntry == false | none => false) &&
  (match n.callDepth? with | some (_ + 1) => true | _ => false) &&
  n.anyNode && (unitReturnWith? mt ctx n).isSome

theorem checkUnitReturnWith_buildModeTable (ctx : LowerCtx) (n : LowerNode) :
    checkUnitReturnWith (buildModeTable ctx) ctx n = checkUnitReturn ctx n := by
  simp only [checkUnitReturnWith, checkUnitReturn, unitReturnWith?_buildModeTable]

/-- Fallible return validator with register facts using a precomputed `ModeTable`. -/
def checkFallibleReturnWithFactsMode (mt : ModeTable) (facts : List LowerRegFacts.RegFact)
    (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkPayloadReturnWithFactsMode mt facts ctx n || checkUnitReturnWith mt ctx n ||
    checkJoinedStepReturnWith mt ctx n

theorem checkFallibleReturnWithFactsMode_buildModeTable (facts : List LowerRegFacts.RegFact)
    (ctx : LowerCtx) (n : LowerNode) :
    checkFallibleReturnWithFactsMode (buildModeTable ctx) facts ctx n =
      checkFallibleReturnWithFacts facts ctx n := by
  simp only [checkFallibleReturnWithFactsMode, checkFallibleReturnWithFacts,
    checkPayloadReturnWithFactsMode_buildModeTable, checkUnitReturnWith_buildModeTable,
    checkJoinedStepReturnWith_buildModeTable]

/-- Fallible return validator using a precomputed `ModeTable`. -/
def checkFallibleReturnWith (mt : ModeTable) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkFallibleReturnWithFactsMode mt [] ctx n

theorem checkFallibleReturnWith_buildModeTable (ctx : LowerCtx) (n : LowerNode) :
    checkFallibleReturnWith (buildModeTable ctx) ctx n = checkFallibleReturn ctx n := by
  simp only [checkFallibleReturnWith, checkFallibleReturn,
    checkFallibleReturnWithFactsMode_buildModeTable]

/-! Concrete regressions for the foundational parsers and the generalized interface. -/

namespace Examples

def fallBody (tag : Nat) : MonoCode :=
  .letBind 11 (.ctor tag [.var 10, .erased]) (.ret 11)

def fallEntry : MonoCode := .letBind 1 (.app `fall [.var 0]) (.ret 1)

def fallSrc (tag : Nat) : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], fallEntry⟩, ⟨`fall, [10], fallBody tag⟩]⟩

def fallHelper (tag : Nat) : Func :=
  { name := "fall", labelPrefix := "fall", isEntry := false, params := #[0]
    blocks := #[⟨0, #[], #[.constImm 2 (UInt64.ofNat tag)], .retTagWord 2 0⟩] }

/-- `errSrc` is the register the error arm copies; the returned word is in register 7. -/
def fallIR (tag : Nat) (errSrc : VReg) : Program :=
  { entry :=
      { name := "entry", params := #[0]
        blocks := #[
          ⟨0, #[], #[.callTagWord 2 7 "fall" #[0]], .brCmpImm .eq 2 0 1 #[] 2 #[]⟩,
          ⟨1, #[], #[.mov 4 7, .constImm 5 0], .ret 5⟩,
          ⟨2, #[], #[.mov 3 errSrc], .brCmpImm .eq 3 0 3 #[] 4 #[]⟩,
          ⟨3, #[], #[.constImm 6 Err.customBase], .ret 6⟩,
          ⟨4, #[], #[], .ret 3⟩] }
    helpers := #[fallHelper tag], rodata := ByteArray.empty }

def callN : LowerNode :=
  ⟨0, fallEntry, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .helperCall, [1, 3, 4], .direct none⟩

def layoutN (tag : Nat) : LowerNode :=
  ⟨1, fallBody tag, ⟨some "fall", 0, 0⟩, [(10, .reg 0)], [], some 1, .layout, [2], .direct none⟩

def retN (tag : Nat) : LowerNode :=
  ⟨2, .ret 11, ⟨some "fall", 0, 0⟩,
    [(11, .ctorTag tag [.reg 0, .erased])], [], some 1, .fallibleRet, List.range 5, .direct none⟩

def okN : LowerNode :=
  ⟨3, .ret 1, ⟨none, 1, 1⟩, [(1, .ctorTag 0 [.reg 4, .erased])], [], some 0, .ret, [], .direct none⟩

def errN : LowerNode :=
  ⟨4, .ret 1, ⟨none, 2, 1⟩, [(1, .ctorTag 1 [.reg 3, .erased])], [], some 0, .ret, [], .direct none⟩

def fallCtx (tag : Nat) (errSrc : VReg) : LowerCtx :=
  ⟨fallSrc tag, [], fallIR tag errSrc,
    { nodes := #[callN, layoutN tag, retN tag, okN, errN]
      entry := 0
      helpers := #[⟨`fall, "fall", 1⟩] }⟩

theorem fallible_mode_checked :
    classification? (fallCtx 1 7) "fall" = some (some ⟨false, false, false, false⟩) := by
  decide

theorem fallible_layout_checked :
    checkLayoutABI (fallCtx 1 7) (layoutN 1) = true ∧
      checkLayoutABI (fallCtx 0 7) (layoutN 0) = true := by decide

theorem fallible_layout_simulates (tag : Nat) (r : VReg) : ABISim (fallCtx tag r) (layoutN tag) := by
  apply checkLayoutABI_sound
  simp [checkLayoutABI, fallCtx, layoutN, retN, fallBody, checkFields, ValueRel]

theorem fallible_existing_checks :
    checkMonoProgram (fallSrc 1) = true ∧ checkProgramCFG (fallIR 1 7) = true ∧
    checkNodeLinksABI (fallCtx 1 7) = true ∧
    LowerReturn.checkReturn (fallCtx 1 7) okN = true ∧
    LowerReturn.checkReturn (fallCtx 1 7) errN = true := by decide

theorem fallible_success_halts (x : Input) :
    MonoHalts (fallSrc 0) [] x ⟨0, x.initMem, x.hostState⟩ := by
  refine .step (.letCall rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.retFrame rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem fallible_error_halts (x : Input) :
    MonoHalts (fallSrc 1) [] x
      ⟨if x.ptr == 0 then Err.customBase else x.ptr, x.initMem, x.hostState⟩ := by
  refine .step (.letCall rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.retFrame rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem fallible_checked :
    checkFallibleCall (fallCtx 1 7) callN = true ∧
      checkFallibleReturn (fallCtx 1 7) (retN 1) = true := by decide

theorem fallible_simulates : ABISim (fallCtx 1 7) (retN 1) :=
  checkFallibleReturn_sound _ _ fallible_checked.2

theorem fallible_success_checked :
    checkFallibleCall (fallCtx 0 7) callN = true ∧
      checkFallibleReturn (fallCtx 0 7) (retN 0) = true := by decide

theorem fallible_success_simulates : ABISim (fallCtx 0 7) (retN 0) :=
  checkFallibleReturn_sound _ _ fallible_success_checked.2

/-- An error arm that copies the tag register, not the returned word, is refused. -/
theorem wrong_word_rejected :
    checkProgramCFG (fallIR 1 2) = true ∧ checkFallibleCall (fallCtx 1 2) callN = false := by decide

def unitBody : MonoCode := .letBind 11 (.ctor 0 [.erased, .erased]) (.ret 11)

def unitSrc : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], fallEntry⟩, ⟨`fall, [10], unitBody⟩]⟩

def unitRet : LowerNode := { retN 0 with varMap := [(11, .ctorTag 0 [.erased, .erased])] }

def unitCtx : LowerCtx :=
  { fallCtx 0 7 with
    source := unitSrc
    target :=
      { fallIR 0 7 with
        entry := { (fallIR 0 7).entry with
          blocks := (fallIR 0 7).entry.blocks.set! 1
            ⟨1, #[], #[.constImm 5 0], .ret 5⟩ }
        helpers := #[{ fallHelper 0 with blocks := #[⟨0, #[],
          #[.constImm 3 0, .constImm 2 0], .retTagWord 2 3⟩] }] }
    cert := { (fallCtx 0 7).cert with jpMasks := JpMasks.empty _, nodes := .ofArray #[callN,
      { layoutN 0 with srcCode := unitBody },
      unitRet,
      { okN with irLoc := ⟨none, 1, 0⟩, varMap := [(1, .ctorTag 0 [.erased, .erased])] }, errN] } }

theorem unit_checked :
    checkFallibleCall unitCtx callN = true ∧
      checkFallibleReturn unitCtx unitRet = true := by decide

theorem unit_simulates : ABISim unitCtx unitRet :=
  checkFallibleReturn_sound _ _ unit_checked.2

theorem unit_source_halts (x : Input) : MonoHalts unitSrc [] x ⟨0, x.initMem, x.hostState⟩ := by
  refine .step (.letCall rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.retFrame rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem unpinned_fallible_return_rejected :
    checkFallibleReturn (fallCtx 1 7) { retN 1 with callDepth? := none } = false := by decide

theorem entry_fallible_return_rejected :
    checkFallibleReturn (fallCtx 1 7) { retN 1 with irLoc := ⟨none, 0, 0⟩ } = false := by decide

/-- Conflicting scalar and fallible call classifications for a label are rejected. -/
def inconsistentCtx : LowerCtx :=
  { fallCtx 1 7 with cert :=
      { (fallCtx 1 7).cert with
        jpMasks := JpMasks.empty _, nodes := .ofArray ((fallCtx 1 7).cert.nodes.toList.toArray.push { callN with succs := [1, 3] }) } }

theorem inconsistent_mode_rejected : classification? inconsistentCtx "fall" = none := by decide

end Examples

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerHelperABI."

end LeanSVM.Compiler.LowerHelperABI
