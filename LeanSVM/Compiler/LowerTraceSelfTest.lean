import LeanSVM.Compiler.CheckedCounter

namespace LeanSVM.Compiler.LowerTrace

open LeanSVM LowerSource LowerSemantics LowerCertificate LowerEndToEnd LowerValue

/-- Independent kernel check of the extracted, state-erased checked counter and its final IR. -/
theorem checkedCounter_accepted :
    validateLowerProgram checkedCounterEvidence.monoProg checkedCounterEvidence.rodata
      checkedCounterProgram checkedCounterEvidence.lowerCert = true := by
  decide

/-- Refinement follows from the validator soundness theorem. -/
theorem checkedCounter_refines :
    LowerSemantics.LowerRefines checkedCounterEvidence.monoProg checkedCounterEvidence.rodata
      checkedCounterProgram :=
  validateLowerProgram_sound _ _ _ _ checkedCounter_accepted

/-- Change the emitted addition while preserving destinations and the CFG. -/
def mutateAddToSub (p : Program) : Program :=
  { p with entry := { p.entry with blocks := (p.entry.blocks.toList.map fun b =>
      { b with stmts := (b.stmts.toList.map fun s => match s with
        | .binOp .add64 dst a b => .binOp .sub64 dst a b
        | s => s).toArray }).toArray } }

def checkedCounterSub : Program := mutateAddToSub checkedCounterProgram

theorem checkedCounter_sub_cfg : checkProgramCFG checkedCounterSub = true := by decide

/-- Kernel mutation rejection uses the same extracted source and emitted certificate. -/
theorem checkedCounter_sub_rejected :
    validateLowerProgram checkedCounterEvidence.monoProg checkedCounterEvidence.rodata
      checkedCounterSub checkedCounterEvidence.lowerCert = false := by
  decide

/-- Exercise a syscall outside the former memset/log64 specialization. -/
def returnInput (input : Ptr) : SolanaM Unit := fun s => sysSetReturnData input 0 s

open Lean Elab Term in
elab "return_input_result" : term => do
  let env ← getEnv
  match lowerEntrypointWithCert env ``returnInput with
  | .ok (p, .ok ev) => return toExpr (p, ev)
  | .ok (_, .error msg) => throwError "return-data evidence: {msg}"
  | .error msg => throwError "return-data lowering: {msg}"

/-- Reified actual source extraction, syscall arguments, target, and certificate. -/
def returnInputResult : Program × LowerEvidence := return_input_result

/-- The general syscall dispatcher accepts the production return-data fixture in the kernel. -/
theorem returnInput_accepted :
    validateLowerProgram returnInputResult.2.monoProg returnInputResult.2.rodata
      returnInputResult.1 returnInputResult.2.lowerCert = true := by
  decide

open Lean Elab Term in
elab "captured_join_certificate" : term => do
  match LowerTrace.replayCert capturedJoinSource capturedJoinTarget 32 capturedJoinCode
      ⟨none, 0, 0⟩ [(0, .reg 0)] [] (.direct none) (some 0) with
  | .error msg => throwError "captured join replay: {msg}"
  | .ok cert => return toExpr cert

/-- The graph is emitted by replay, rather than supplied as a handwritten certificate. -/
def capturedJoinCert : LowerCert := captured_join_certificate

/-- The entire emitted captured-variable join graph passes the independent kernel checker. -/
theorem capturedJoin_accepted :
    validateLowerProgram capturedJoinSource [] capturedJoinTarget capturedJoinCert = true := by
  decide

/-- The two branch edges have one successor node, and the join body retains the entry pointer. -/
theorem capturedJoin_shared :
    capturedJoinCert.nodes.size = 8 ∧
      capturedJoinCert.nodes[3]?.map (·.succs) = some [4, 4] ∧
      capturedJoinCert.nodes[2]?.map (fun n => n.varMap.lookup? 0) = some (some (.reg 0)) := by
  decide

/-- Permute block parameters without changing the source, statements or emitted certificate. -/
def capturedJoinPermuted : Program :=
  { capturedJoinTarget with entry.blocks := capturedJoinTarget.entry.blocks.modify 2 fun b =>
      { b with params := #[3, 2] } }

theorem capturedJoin_permutation_cfg : checkProgramCFG capturedJoinPermuted = true := by
  decide

/-- Ordered parameter validation rejects the mutation even though its CFG is well formed. -/
theorem capturedJoin_permutation_rejected :
    validateLowerProgram capturedJoinSource [] capturedJoinPermuted capturedJoinCert = false := by
  decide

theorem capturedJoin_refines : LowerRefines capturedJoinSource [] capturedJoinTarget :=
  validateLowerProgram_sound _ _ _ _ capturedJoin_accepted

/-- Distinct callees resume at the same non-return continuation and IR cursor. -/
def sharedInlineCont : MonoCode := .letBind 2 (.atom (.var 1)) (.ret 2)

def sharedInlineCode : MonoCode :=
  .cases 0 [(0, [], .letBind 1 (.app `inlineFirst [.var 0]) sharedInlineCont),
    (1, [], .letBind 1 (.app `inlineSecond [.var 0]) sharedInlineCont)] none

def sharedInlineSource : MonoProgram :=
  ⟨`sharedInline, [⟨`sharedInline, [0], sharedInlineCode⟩,
    ⟨`inlineFirst, [3], .ret 3⟩, ⟨`inlineSecond, [3], .ret 3⟩]⟩

def sharedInlineTarget : Program :=
  { entry := { name := "sharedInline", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .br 0 1 #[] 1 #[] }, { id := 1, term := .ret 0 }] }
    rodata := ByteArray.empty }

/-- The same calls also run while a join binding is in scope. -/
def joinInlineCode : MonoCode := .jp 10 [3] (.ret 0) sharedInlineCode

def joinInlineSource : MonoProgram :=
  { sharedInlineSource with decls :=
      ⟨`sharedInline, [0], joinInlineCode⟩ :: sharedInlineSource.decls.tail }

def joinInlineTarget : Program :=
  { sharedInlineTarget with entry.blocks := sharedInlineTarget.entry.blocks.push (
      { id := 2, params := #[3], term := .ret 0 }) }

open Lean Elab Term in
elab "inline_regression_cert" scopeName:ident : term => do
  let inJoin := scopeName.getId == `join
  let source := if inJoin then joinInlineSource else sharedInlineSource
  let code := if inJoin then joinInlineCode else sharedInlineCode
  let target := if inJoin then joinInlineTarget else sharedInlineTarget
  match LowerTrace.replayCert source target 32 code
      ⟨none, 0, 0⟩ [(0, .reg 0)] [] (.direct none) (some 0) with
  | .error msg => throwError "inline regression replay: {msg}"
  | .ok cert => return toExpr cert

def sharedInlineCert : LowerCert := inline_regression_cert shared
def joinInlineCert : LowerCert := inline_regression_cert join

/-- Both distinct inline calls, including the copied resume slot, pass every node checker. -/
theorem sharedInline_accepted :
    validateLowerProgram sharedInlineSource [] sharedInlineTarget sharedInlineCert = true := by
  decide

/-- Inline resumes have empty join maps even when their callers have a join in scope. -/
theorem joinInline_accepted :
    validateLowerProgram joinInlineSource [] joinInlineTarget joinInlineCert = true := by
  decide

/-- The second reserved resume is filled and shares the first resume's successor. -/
theorem sharedInline_resumes :
    sharedInlineCert.nodes.size = 8 ∧
      sharedInlineCert.nodes[2]?.map (fun n => (n.rule, n.succs)) = some (.val, [4]) ∧
      sharedInlineCert.nodes[6]?.map (fun n => (n.id, n.rule, n.succs)) = some (6, .val, [4]) := by
  decide

/-- A reserved graph header can be revisited with no remaining expansion budget. -/
private def memoBackEdge : ReplayM Nat := do
  let code : MonoCode := .jmp 10 []
  let loc : IRLoc := ⟨none, 0, 0⟩
  let jps := [(10, 0)]
  let id ← node code loc [] .control (.direct none) jps (some 0)
  let key : ReplayKey := ⟨code, loc, [], jps, .direct none, some 0⟩
  modify fun st => { st with memo := memoInsert [] key id }
  let back ← replay capturedJoinSource capturedJoinTarget 0 code loc [] jps (.direct none) (some 0) none
  link id [back]
  return id

/-- Graph construction closes a finite back-edge without allocating a duplicate header. -/
theorem replay_reserved_backEdge :
    (memoBackEdge.run {}).toOption.map (fun (root, st) =>
      (root, st.nodes.size, st.nodes[0]?.map (·.succs))) = some (0, 1, some [0]) := by
  simp only [memoBackEdge, replay]
  cbv

private def replayKeyProbe : ReplayM Nat := do
  let code : MonoCode := .ret 0
  let loc : IRLoc := ⟨none, 0, 0⟩
  let vars : VarMap := [(0, .reg 0)]
  let _ ← replay capturedJoinSource capturedJoinTarget 1 code loc vars [] (.direct none) (some 0) none
  let _ ← replay capturedJoinSource capturedJoinTarget 0 code loc vars [] (.direct none) (some 0) none
  let _ ← replay capturedJoinSource capturedJoinTarget 1 (.ret 1) loc vars [] (.direct none) (some 0) none
  let _ ← replay capturedJoinSource capturedJoinTarget 1 code ⟨none, 1, 0⟩ vars [] (.direct none) (some 0) none
  let _ ← replay capturedJoinSource capturedJoinTarget 1 code loc [] [] (.direct none) (some 0) none
  let _ ← replay capturedJoinSource capturedJoinTarget 1 code loc vars [(10, 0)] (.direct none) (some 0) none
  let _ ← replay capturedJoinSource capturedJoinTarget 1 code loc vars [] (.loop none [1]) (some 0) none
  replay capturedJoinSource capturedJoinTarget 1 code loc vars [] (.direct none) none none

/-- Equality reuses a node at zero fuel. Changing any of the six key fields reserves a new node. -/
theorem replay_key_fields :
    (replayKeyProbe.run {}).toOption.map (fun (last, st) => (last, st.nodes.size)) = some (6, 7) := by
  simp only [replayKeyProbe, replay]
  cbv

private def replayFlowProbe : ReplayM Nat :=
  replay capturedJoinSource capturedJoinTarget 2
    (.letBind 1 (.atom (.lit (.uint64 7))) (.ret 1)) ⟨none, 0, 0⟩ [(0, .reg 0)]
    [(10, 7)] (.loop none [8]) (some 3) none

/-- Nonzero depth, join maps and nontrivial continuation modes survive an ordinary binding. -/
theorem replay_flow_fields :
    (replayFlowProbe.run {}).toOption.map (fun (_, st) =>
      st.nodes.toList.map (fun n => (n.jpMap, n.kont, n.callDepth?))) =
        some [([(10, 7)], .loop none [8], some 3), ([(10, 7)], .loop none [8], some 3)] := by
  cbv

/-! #229: Mixed `.reg` (proven 0/1 bit) and `.boolReg` returns at a shared inline resume join. -/

private def mkFalseDecl : MonoDecl :=
  ⟨`mkFalse, [], .letBind 3 (.ctor 0 []) (.ret 3)⟩

private def pickBoolDecl : MonoDecl :=
  ⟨`pickBool, [20, 21, 22],
    .cases 20 [(0, [], .ret 21), (1, [], .ret 22)] none⟩

private def mixedBoolInlineCode : MonoCode :=
  .letBind 1 (.atom (.lit (.uint64 0)))
    (.letBind 2 (.app ``UInt64.decEq [.var 0, .var 1])
      (.letBind 3 (.app `mkFalse [])
        (.letBind 4 (.app `pickBool [.var 2, .var 2, .var 3])
          (.cases 4
            [(0, [], .letBind 10 (.atom (.lit (.uint64 2))) (.ret 10)),
             (1, [], .letBind 5 (.app `pickBool [.var 2, .var 3, .var 2])
               (.cases 5
                 [(0, [], .letBind 11 (.atom (.lit (.uint64 3))) (.ret 11)),
                  (1, [], .letBind 12 (.atom (.lit (.uint64 0))) (.ret 12))]
                 none))]
            none))))

private def mixedBoolInlineSource : MonoProgram :=
  ⟨`mixedBoolInline, [⟨`mixedBoolInline, [0], mixedBoolInlineCode⟩, mkFalseDecl, pickBoolDecl]⟩

private def mixedBoolInlineTarget : Program :=
  { entry := { name := "mixedBoolInline", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 1 0, .cmp .eq 2 0 1, .constImm 3 0],
        term := .brCmpImm .eq 2 0 1 #[] 2 #[] },
      { id := 1, term := .jmp 3 #[2] },
      { id := 2, term := .jmp 3 #[3] },
      { id := 3, params := #[4], term := .brCmpImm .eq 4 0 4 #[] 5 #[] },
      { id := 4, stmts := #[.constImm 10 2], term := .ret 10 },
      { id := 5, term := .brCmpImm .eq 2 0 6 #[] 7 #[] },
      { id := 6, term := .jmp 8 #[3] },
      { id := 7, term := .jmp 8 #[2] },
      { id := 8, params := #[5], term := .brCmpImm .eq 5 0 9 #[] 10 #[] },
      { id := 9, stmts := #[.constImm 11 3], term := .ret 11 },
      { id := 10, stmts := #[.constImm 12 0], term := .ret 12 }] }
    rodata := ByteArray.empty }

private def mixedBoolInlineValid : Bool :=
  match emitRaw `mixedBoolInline mixedBoolInlineTarget mixedBoolInlineSource [] with
  | .ok ev =>
    let rf := LowerRegFacts.computeRegFacts mixedBoolInlineTarget
    let ctx : LowerCtx := ⟨ev.monoProg, ev.rodata, mixedBoolInlineTarget, ev.lowerCert⟩
    let promotedCount := (ev.lowerCert.nodes.toList.filter fun n =>
      LowerScalarJoin.checkScalarBoolJoinReturn
        (LowerRegFacts.atLoc mixedBoolInlineTarget rf n.irLoc) ctx n).length
    promotedCount == 2 &&
      LowerABIEndToEnd.validateLowerProgramABI ev.monoProg ev.rodata mixedBoolInlineTarget ev.lowerCert
  | .error _ => false

-- Sequential inline calls mixing `.reg` (proven `isBit`) and `.boolReg` in both arm orders
-- certify under the strict ABI validator while preserving distinct error codes 2 and 3.
#guard mixedBoolInlineValid == true

-- Negative control: collapsing failure code 2 to 3 in IR is rejected by the validator.
private def mixedBoolCollapsedErrTarget : Program :=
  { mixedBoolInlineTarget with entry.blocks := mixedBoolInlineTarget.entry.blocks.modify 4 fun b =>
      { b with stmts := #[.constImm 10 3] } }

#guard (match emitRaw `mixedBoolInline mixedBoolInlineTarget mixedBoolInlineSource [] with
  | .ok ev =>
    !LowerABIEndToEnd.validateLowerProgramABI ev.monoProg ev.rodata mixedBoolCollapsedErrTarget ev.lowerCert
  | .error _ => false) == true

-- Negative controls (both arm orders): replay succeeds (`emitRaw = .ok`), but the strict ABI
-- validators must reject an unproved non-bit `.reg 0` arm mixed with `.boolReg 3`.
private def mkNonBitInline (entry : Lean.Name) (a b : MonoVar) (r1 r2 : VReg) :
    MonoProgram × Program :=
  let code : MonoCode :=
    .letBind 1 (.atom (.lit (.uint64 0)))
      (.letBind 2 (.app ``UInt64.decEq [.var 0, .var 1])
        (.letBind 3 (.app `mkFalse [])
          (.letBind 4 (.app `pickBool [.var 2, .var a, .var b])
            (.cases 4
              [(0, [], .letBind 10 (.atom (.lit (.uint64 2))) (.ret 10)),
               (1, [], .letBind 11 (.atom (.lit (.uint64 0))) (.ret 11))]
              none))))
  let source : MonoProgram := ⟨entry, [⟨entry, [0], code⟩, mkFalseDecl, pickBoolDecl]⟩
  let target : Program :=
    { entry := { name := entry.toString, params := #[0], isEntry := true, blocks := #[
        { id := 0, stmts := #[.constImm 1 0, .cmp .eq 2 0 1, .constImm 3 0],
          term := .brCmpImm .eq 2 0 1 #[] 2 #[] },
        { id := 1, term := .jmp 3 #[r1] },
        { id := 2, term := .jmp 3 #[r2] },
        { id := 3, params := #[4], term := .brCmpImm .eq 4 0 4 #[] 5 #[] },
        { id := 4, stmts := #[.constImm 10 2], term := .ret 10 },
        { id := 5, stmts := #[.constImm 11 0], term := .ret 11 }] }
      rodata := ByteArray.empty }
  (source, target)

private def nonBitRejectedByABI (entry : Lean.Name) (a b : MonoVar) (r1 r2 : VReg) : Bool :=
  let (source, target) := mkNonBitInline entry a b r1 r2
  match emitRaw entry target source [] with
  | .ok ev =>
    !LowerABIEndToEnd.validateLowerProgramABI ev.monoProg ev.rodata target ev.lowerCert &&
      !LowerABIEndToEnd.validateLowerProgramABICursorScratch ev.monoProg ev.rodata target ev.lowerCert
  | .error _ => false

#guard nonBitRejectedByABI `mixedNonBitRegFirst 0 3 0 3 == true
#guard nonBitRejectedByABI `mixedNonBitBoolFirst 3 0 3 0 == true

end LeanSVM.Compiler.LowerTrace

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTrace.checkedCounter"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTrace.returnInput"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTrace.capturedJoin"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTrace.sharedInline"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTrace.joinInline"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTrace.replay_"

#print axioms LeanSVM.Compiler.LowerTrace.replay_reserved_backEdge
#print axioms LeanSVM.Compiler.LowerTrace.replay_key_fields
#print axioms LeanSVM.Compiler.LowerTrace.replay_flow_fields
