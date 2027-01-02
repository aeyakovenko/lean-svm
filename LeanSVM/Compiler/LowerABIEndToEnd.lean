import LeanSVM.Compiler.LowerABIInline
import LeanSVM.Compiler.LowerTailWrapper
import LeanSVM.Compiler.LowerScalarJoin
import LeanSVM.Compiler.LowerNarrowMask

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
open LeanSVM.Compiler.LowerNarrowMask

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-- Check that every intermediate cursor location in the suffix before a jump avoids pending inline
    resumes. -/
def checkJmpConstABISafe (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match LowerControl.blockAt ctx n n.irLoc.blockId with
  | none => false
  | some blk =>
    (List.range (blk.stmts.size - n.irLoc.stmtIdx + 1)).all fun off =>
      pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + off }

/-- Narrow-fact node checker for stack-slot and join masks and constant-equivalent register jumps. -/
def checkNarrowNodeCert (nf : NarrowFactsCert)
    (ctx : LowerCtx) (n : LowerNode) : Bool :=
  if nf.isEmpty then false else
  match n.rule with
  | .val =>
    let fs := regFactsAtLocNarrow ctx.target nf n.irLoc
    LowerValue.checkReuseWithFacts fs ctx n
  | .scalar =>
    let fs := regFactsAtLocNarrow ctx.target nf n.irLoc
    LowerWidenZeroStep.checkWidenZeroStepWithFacts fs ctx n ||
      ScalarLift.checkFactsWithFactList fs false ctx n ||
      ScalarLift.checkFactsWithFactList fs true ctx n
  | .control =>
    match n.srcCode with
    | .jmp j args =>
      let fs := regFactsAtLocNarrow ctx.target nf n.irLoc
      LowerControl.checkJmpZeroFacts fs ctx n j args ||
        (LowerControl.checkJmpFacts fs ctx n j args &&
          pendingNotAt ctx n.kont.site n.irLoc) ||
        (LowerControl.checkJmpConstFacts fs ctx n j args &&
          checkJmpConstABISafe ctx n)
    | _ => false
  | .inline =>
    let fs := regFactsAtLocNarrow ctx.target nf n.irLoc
    InlineLift.checkJoinedStepReturnFacts fs ctx n
  | _ => false

def checkNarrowNode (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkNarrowNodeCert (computeNarrowFacts ctx.target) ctx n

/-- Complete syntax dispatcher with precomputed register and narrow-mask facts. -/
def validateLowerNodeABICert (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx)
    (n : LowerNode) : Bool :=
  (match n.rule with
  | .val => LowerValue.checkValue ctx n || LowerValue.checkReuseCert rf ctx n
  | .layout => LowerBoolMaterialize.checkBoolCtorMaterialize ctx n ||
      (LowerLayout.checkLayout ctx n || checkLayoutABI ctx n)
  | .scalar => LowerScalar.checkScalar ctx n || LowerScalar.checkScalarFactsCertAll rf ctx n
  | .arith => false
  | .mem => LowerMemory.checkMemory ctx n ||
      LowerStackAlloc.checkStackAllocNodeCert rf ctx n
  | .syscall => LowerEffects.checkSyscall ctx n
  | .rodata => LowerRodata.checkRodataGet ctx n
  | .control => LowerControl.checkControl ctx n
  | .ret => LowerReturn.checkReturn ctx n ||
      LowerReturn.checkReturnFacts (atLoc ctx.target rf n.irLoc) ctx n
  | .zeroFold => LowerFold.checkZeroFold ctx n
  | .inline =>
      (LowerInline.checkInline ctx n || LowerInline.checkTailCall ctx n ||
      InlineLift.checkTailCall ctx n ||
      LowerInline.checkInlineRet ctx n || InlineLift.checkInlineRet ctx n ||
      ScopedInlineLift.checkInlineBody ctx n || ScopedInlineLift.checkInlineLoopEntry ctx n ||
      LowerTailWrapper.checkTailWrapper ctx n || LowerScalarJoin.checkScalarJoinReturn ctx n ||
      LowerPairJoinReturn.checkPairJoinReturn ctx n ||
      LowerStructJoinReturn.checkStructJoinReturn ctx n) ||
      InlineLift.checkBoolJoinedStepReturn ctx n (atLoc ctx.target rf n.irLoc)
  | .helperCall => checkScalarizedOkResume ctx n || checkScalarHelperPrefix ctx n || checkFallibleCall ctx n
  | .helperRet => LowerHelpers.checkHelperReturn ctx n
  | .fallibleRet =>
    checkFallibleReturnWithFacts (atLoc ctx.target rf n.irLoc) ctx n ||
      checkScalarizedOkReturn ctx n (atLoc ctx.target rf n.irLoc)
  | .arithDiamond => LowerArithmetic.checkArithmeticDiamond ctx n) ||
  checkNarrowNodeCert nf ctx n

/-- Complete syntax dispatcher. The ABI composition below checks which lifts are available. -/
def validateLowerNodeABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  validateLowerNodeABICert (computeRegFacts ctx.target) (computeNarrowFacts ctx.target) ctx n

/-- Complete syntax dispatcher using precomputed `ABITables`. -/
def validateLowerNodeABICertWithTbl (tbl : ABITables)
    (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (match n.rule with
  | .val => LowerValue.checkValue ctx n || LowerValue.checkReuseCert rf ctx n
  | .layout => LowerBoolMaterialize.checkBoolCtorMaterialize ctx n ||
      (LowerLayout.checkLayout ctx n || checkLayoutABI ctx n)
  | .scalar => LowerScalar.checkScalar ctx n || LowerScalar.checkScalarFactsCertAll rf ctx n
  | .arith => false
  | .mem => LowerMemory.checkMemory ctx n ||
      LowerStackAlloc.checkStackAllocNodeCert rf ctx n
  | .syscall => LowerEffects.checkSyscall ctx n
  | .rodata => LowerRodata.checkRodataGet ctx n
  | .control => LowerControl.checkControl ctx n
  | .ret => LowerReturn.checkReturn ctx n ||
      LowerReturn.checkReturnFacts (atLoc ctx.target rf n.irLoc) ctx n
  | .zeroFold => LowerFold.checkZeroFold ctx n
  | .inline =>
      (LowerInline.checkInline ctx n || LowerInline.checkTailCall ctx n ||
      InlineLift.checkTailCall ctx n ||
      LowerInline.checkInlineRet ctx n || InlineLift.checkInlineRetWith tbl ctx n ||
      ScopedInlineLift.checkInlineBody ctx n || ScopedInlineLift.checkInlineLoopEntry ctx n ||
      LowerTailWrapper.checkTailWrapper ctx n || LowerScalarJoin.checkScalarJoinReturn ctx n ||
      LowerPairJoinReturn.checkPairJoinReturn ctx n ||
      LowerStructJoinReturn.checkStructJoinReturn ctx n) ||
      InlineLift.checkBoolJoinedStepReturn ctx n (atLoc ctx.target rf n.irLoc)
  | .helperCall => checkScalarizedOkResumeWith tbl ctx n || checkScalarHelperPrefix ctx n ||
      checkFallibleCallWith tbl.modes ctx n
  | .helperRet => LowerHelpers.checkHelperReturn ctx n
  | .fallibleRet =>
    checkFallibleReturnWithFactsMode tbl.modes (atLoc ctx.target rf n.irLoc) ctx n ||
      checkScalarizedOkReturnWith tbl ctx n (atLoc ctx.target rf n.irLoc)
  | .arithDiamond => LowerArithmetic.checkArithmeticDiamond ctx n) ||
  checkNarrowNodeCert nf ctx n

theorem validateLowerNodeABICertWithTbl_build (rf : RegFactsCert) (nf : NarrowFactsCert)
    (ctx : LowerCtx) (n : LowerNode) :
    validateLowerNodeABICertWithTbl (buildABITables ctx)
      rf nf ctx n = validateLowerNodeABICert rf nf ctx n := by
  unfold validateLowerNodeABICertWithTbl validateLowerNodeABICert checkNarrowNodeCert
  have hmodes : (buildABITables ctx).modes = buildModeTable ctx := rfl
  simp only [hmodes, InlineLift.checkInlineRetWith_build,
    checkScalarizedOkResumeWith_build,
    checkFallibleCallWith_buildModeTable,
    checkFallibleReturnWithFactsMode_buildModeTable, checkScalarizedOkReturnWith_build]

/-- The check of one certificate node under ABI frames, by its rule. -/
def checkABICore (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.rule with
  | .val => checkValueABI ctx n
  | .layout => (LowerBoolMaterialize.checkBoolCtorMaterialize ctx n && checkActionABI ctx n) ||
      ((LayoutLift.checkLayoutLocal ctx n && checkActionABI ctx n) ||
      (checkBaseABI ctx n && checkLayoutABI ctx n))
  | .scalar => ScalarLift.check ctx n
  | .mem => MemoryLift.check ctx n
  | .helperCall => checkScalarizedOkResume ctx n || checkSuspendedCall ctx n ||
      checkFallibleCallLift ctx n ||
      (checkBaseABI ctx n && (checkScalarHelperCallABI ctx n || checkFallibleCall ctx n))
  | .helperRet => checkScalarReturnLift ctx n || (checkBaseABI ctx n && checkHelperReturnABI ctx n)
  | .fallibleRet => checkScalarizedOkReturn ctx n || checkFallibleReturnLift ctx n ||
      (checkBaseABI ctx n && checkFallibleReturn ctx n)
  | .ret => checkBaseABI ctx n && LowerReturn.checkReturn ctx n
  | .control => checkControlABI ctx n
  | .zeroFold => OrdinaryLift.Fold.checkZeroFold ctx n
  | .arithDiamond => OrdinaryLift.Arithmetic.checkArithmeticDiamond ctx n
  | .rodata => OrdinaryLift.Rodata.checkRodataGet ctx n
  | .syscall => OrdinaryLift.Effects.check ctx n
  | .inline => InlineLift.checkInline ctx n || InlineLift.checkTailCall ctx n ||
      InlineLift.checkInlineRet ctx n || LowerTailWrapper.checkTailWrapper ctx n ||
      LowerScalarJoin.checkScalarJoinReturn ctx n ||
      LowerPairJoinReturn.checkPairJoinReturn ctx n ||
      LowerStructJoinReturn.checkStructJoinReturn ctx n
  | _ => false

def checkABICoreWith (tbl : ABITables) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.rule with
  | .val => checkValueABI ctx n
  | .layout => (LowerBoolMaterialize.checkBoolCtorMaterialize ctx n &&
        checkActionABI ctx n) ||
      ((LayoutLift.checkLayoutLocal ctx n && checkActionABI ctx n) ||
      (checkBaseABIWith tbl ctx n && checkLayoutABI ctx n))
  | .scalar => ScalarLift.check ctx n
  | .mem => MemoryLift.check ctx n
  | .helperCall => checkScalarizedOkResumeWith tbl ctx n || checkSuspendedCallWith tbl ctx n ||
      checkFallibleCallLiftWith tbl ctx n ||
      (checkBaseABIWith tbl ctx n &&
        (checkScalarHelperCallABIWith tbl ctx n || checkFallibleCallWith tbl.modes ctx n))
  | .helperRet => checkScalarReturnLiftWith tbl ctx n ||
      (checkBaseABIWith tbl ctx n && checkHelperReturnABIWith tbl ctx n)
  | .fallibleRet => checkScalarizedOkReturnWith tbl ctx n ||
      checkFallibleReturnLiftWith tbl ctx n ||
      (checkBaseABIWith tbl ctx n && checkFallibleReturnWith tbl.modes ctx n)
  | .ret => checkBaseABIWith tbl ctx n && LowerReturn.checkReturn ctx n
  | .control => checkControlABI ctx n
  | .zeroFold => OrdinaryLift.Fold.checkZeroFold ctx n
  | .arithDiamond => OrdinaryLift.Arithmetic.checkArithmeticDiamond ctx n
  | .rodata => OrdinaryLift.Rodata.checkRodataGet ctx n
  | .syscall => OrdinaryLift.Effects.check ctx n
  | .inline => InlineLift.checkInline ctx n || InlineLift.checkTailCall ctx n ||
      InlineLift.checkInlineRetWith tbl ctx n || LowerTailWrapper.checkTailWrapper ctx n ||
      LowerScalarJoin.checkScalarJoinReturn ctx n ||
      LowerPairJoinReturn.checkPairJoinReturn ctx n ||
      LowerStructJoinReturn.checkStructJoinReturn ctx n
  | _ => false

theorem checkABICoreWith_build (ctx : LowerCtx) (n : LowerNode) :
    checkABICoreWith (buildABITables ctx) ctx n = checkABICore ctx n := by
  unfold checkABICoreWith checkABICore
  have hmodes : (buildABITables ctx).modes = buildModeTable ctx := rfl
  simp only [hmodes, checkBaseABIWith_build,
    checkScalarizedOkResumeWith_build,
    checkSuspendedCallWith_build, checkFallibleCallLiftWith_build,
    checkScalarHelperCallABIWith_build, checkFallibleCallWith_buildModeTable,
    checkScalarReturnLiftWith_build, checkHelperReturnABIWith_build,
   
    checkScalarizedOkReturnWith_build, checkFallibleReturnLiftWith_build,
    checkFallibleReturnWith_buildModeTable,
    InlineLift.checkInlineRetWith_build]

theorem checkABICore_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true)
    (h : checkABICore ctx n = true) : NodeSimulationABI ctx n := by
  cases hr : n.rule with
  | val => exact checkValueABI_sound ctx n (by simpa [checkABICore, hr] using h)
  | layout =>
    have hl : (LowerBoolMaterialize.checkBoolCtorMaterialize ctx n && checkActionABI ctx n) ||
        ((LayoutLift.checkLayoutLocal ctx n && checkActionABI ctx n) ||
          (checkBaseABI ctx n && checkLayoutABI ctx n)) = true := by
      simpa [checkABICore, hr] using h
    obtain hbool | hl := Bool.or_eq_true_iff.mp hl
    · exact BoolCtorLift.checkBoolCtorMaterialize_sound ctx n (Bool.and_eq_true_iff.mp hbool)
    · obtain hlocal | hctor := Bool.or_eq_true_iff.mp hl
      · exact LayoutLift.sound ctx n (Bool.and_eq_true_iff.mp hlocal)
      · obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hctor
        exact base_simulation hg (scratch_simulation (checkLayoutABI_sound ctx n hc))
  | scalar => exact ScalarLift.check_sound ctx n (by simpa [checkABICore, hr] using h)
  | mem => exact MemoryLift.sound ctx n (by simpa [checkABICore, hr] using h)
  | helperCall =>
    have hc : ((checkScalarizedOkResume ctx n || checkSuspendedCall ctx n) ||
        checkFallibleCallLift ctx n) ||
        (checkBaseABI ctx n && (checkScalarHelperCallABI ctx n || checkFallibleCall ctx n)) = true := by
      simpa [checkABICore, hr] using h
    obtain hlift | hc := Bool.or_eq_true_iff.mp hc
    · obtain h0 | hfl := Bool.or_eq_true_iff.mp hlift
      · obtain hok | hsc := Bool.or_eq_true_iff.mp h0
        · exact checkScalarizedOkResume_sound ctx n hok
        · exact checkSuspendedCall_sound ctx n hsc
      · exact checkFallibleCallLift_sound ctx n hfl
    · obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hc
      apply base_simulation hg
      obtain hs | hf := Bool.or_eq_true_iff.mp hc
      · exact checkScalarHelperCallABI_sound ctx n hs
      · exact scratch_simulation (checkFallibleCall_sound ctx n hf)
  | helperRet =>
    have hc : checkScalarReturnLift ctx n || (checkBaseABI ctx n && checkHelperReturnABI ctx n) = true := by
      simpa [checkABICore, hr] using h
    obtain hnew | hc := Bool.or_eq_true_iff.mp hc
    · exact checkScalarReturnLift_sound ctx n hkind hnew
    · obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hc
      exact base_simulation hg (checkHelperReturnABI_sound ctx n hkind hc)
  | fallibleRet =>
    have hc : (checkScalarizedOkReturn ctx n || checkFallibleReturnLift ctx n) ||
        (checkBaseABI ctx n && checkFallibleReturn ctx n) = true := by
      simpa [checkABICore, hr] using h
    obtain hlift | hc := Bool.or_eq_true_iff.mp hc
    · obtain hok | hfl := Bool.or_eq_true_iff.mp hlift
      · exact checkScalarizedOkReturn_sound ctx n hok
      · exact checkFallibleReturnLift_sound ctx n hfl
    · obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hc
      exact base_simulation hg (scratch_simulation (checkFallibleReturn_sound ctx n hc))
  | ret =>
    have hc : checkBaseABI ctx n && LowerReturn.checkReturn ctx n = true := by
      simpa [checkABICore, hr] using h
    obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hc
    exact base_simulation hg (checkReturnABI_sound ctx n hc)
  | control => exact checkControlABI_sound ctx n (by simpa [checkABICore, hr] using h)
  | zeroFold =>
    exact ordinary_simulation (OrdinaryLift.Fold.checkZeroFold_sound ctx n
      (by simpa [checkABICore, hr] using h))
  | arithDiamond =>
    exact ordinary_simulation (OrdinaryLift.Arithmetic.checkArithmeticDiamond_sound ctx n
      (by simpa [checkABICore, hr] using h))
  | rodata =>
    exact ordinary_simulation (OrdinaryLift.Rodata.checkRodataGet_sound ctx n
      (by simpa [checkABICore, hr] using h))
  | syscall =>
    exact ordinary_simulation (OrdinaryLift.Effects.sound ctx n
      (by simpa [checkABICore, hr] using h))
  | inline =>
    have hc : (((((InlineLift.checkInline ctx n || InlineLift.checkTailCall ctx n) ||
        InlineLift.checkInlineRet ctx n) || LowerTailWrapper.checkTailWrapper ctx n) ||
        LowerScalarJoin.checkScalarJoinReturn ctx n) ||
        LowerPairJoinReturn.checkPairJoinReturn ctx n) ||
        LowerStructJoinReturn.checkStructJoinReturn ctx n = true := by
      simpa [checkABICore, hr] using h
    obtain hprev00 | hstj := Bool.or_eq_true_iff.mp hc
    · obtain hprev0 | hpj := Bool.or_eq_true_iff.mp hprev00
      · obtain hprev | hsj := Bool.or_eq_true_iff.mp hprev0
        · obtain hprev2 | htw := Bool.or_eq_true_iff.mp hprev
          · obtain hentry | hret := Bool.or_eq_true_iff.mp hprev2
            · obtain hi | ht := Bool.or_eq_true_iff.mp hentry
              · exact InlineLift.checkInline_sound ctx n hi
              · exact InlineLift.checkInlineLoopBackEdge_sound ctx n ht
            · exact InlineLift.checkInlineLoopExit_sound ctx n hkind hret
          · exact LowerTailWrapper.checkTailWrapper_sound ctx n htw
        · exact LowerScalarJoin.checkScalarJoinReturn_sound ctx n hsj
      · exact LowerPairJoinReturn.checkPairJoinReturn_sound ctx n hpj
    · exact LowerStructJoinReturn.checkStructJoinReturn_sound ctx n hstj
  | _ => simp [checkABICore, hr] at h

/-- The ABI continuation includes facts about the actual operational stack. -/
abbrev certifiedK := withFacts abiK

/-- Fact-aware entry return soundness for error registers proven non-zero by `RegFacts`. -/
theorem checkReturnABIFacts_sound (ctx : LowerCtx) (n : LowerNode)
    (_hg : checkBaseABI ctx n = true)
    (h : LowerReturn.checkReturnFacts (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ctx n = true) :
    NodeSimulationWith certifiedK (LowerMemory.LoadsOutsidePrivate) ctx n := by
  intro ks x ms ic cs hr _
  obtain ⟨hr, hfacts⟩ := withFacts_rel.mp hr
  have hhere : FactsHold (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ic.st := by
    obtain ⟨_, _, _, _, _, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _⟩ := hr
    exact cursor_atLoc (hfacts ic List.mem_cons_self) hf hb hblk hstmts
  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hblk,
    hm, hh, hsp, hro, hv, hj⟩ := hr
  have hdepth : n.callDepth? = some 0 := by
    have ht := h
    simp only [LowerReturn.checkReturnFacts, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.1.2
  have hkont : n.kont = .direct none := by
    have ht := h
    simp only [LowerReturn.checkReturnFacts, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.1.1.2
  have hzero : ks = [] := List.length_eq_zero_iff.mp (hd 0 hdepth)
  subst ks
  change ABIFramesScoped ctx x _ ic n.irLoc.helperLabel? n.kont k [] cs at hk
  rw [hkont] at hk
  cases hk with
  | base hfr _ _ =>
    have hknil : k = [] := List.length_eq_zero_iff.mp (Frames.length hfr)
    subst k
    have hcs := (LowerHelperABI.abi_empty (ic := ic) hfr).2
    subst cs
    have hp : StateRel ctx n [] x ms ic [] :=
      ⟨code, env, [], mc, hms, hc, hkont ▸ KontRel.nil, hd, hf, hb, hblk,
        hm, hh, hsp, hro, hv, hj⟩
    have hs := LowerReturn.checkReturnFacts_sound _ ctx n h [] x ms ic [] hp hhere
    refine ⟨hs.1, ?_⟩
    intro code' env' k' mc' hstep
    exact False.elim (hs.2 code' env' k' mc' hstep)

/-- The ABI continuation extended with narrow-mask facts. -/
abbrev certifiedNarrowK := withNarrowFacts certifiedK

theorem checkNarrowNode_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkNarrowNode ctx n = true) :
    NodeSimulationWith certifiedNarrowK (LowerMemory.LoadsOutsidePrivate) ctx n := by
  intro ks x ms ic cs hr _
  obtain ⟨hrC, hnf⟩ := withNarrowFacts_rel.mp hr
  obtain ⟨hrA, hrf⟩ := withFacts_rel.mp hrC
  have hrA0 := hrA
  obtain ⟨_, _, _, _, _, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _⟩ := hrA0
  have hhere : FactsHold (regFactsAtLocNarrow ctx.target (computeNarrowFacts ctx.target) n.irLoc)
      ic.st := cursor_regFactsAtLocNarrow (hnf ic List.mem_cons_self) hf hb hblk hstmts
  have liftStep :
      ((∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
          ObsEq x y z) ∧
      (∀ code' env' k' mc', MonoStep ctx.source ctx.rodata ms (.running code' env' k' mc') →
        ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          StateRelWith abiK ctx n' ks' x (.running code' env' k' mc') ic' cs')) →
      (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
          ObsEq x y z) ∧
      (∀ code' env' k' mc', MonoStep ctx.source ctx.rodata ms (.running code' env' k' mc') →
        ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          StateRelWith certifiedNarrowK ctx n' ks' x (.running code' env' k' mc') ic' cs') := by
    intro ⟨ht, hn⟩
    refine ⟨ht, fun code' env' k' mc' hstep => ?_⟩
    obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hn code' env' k' mc' hstep
    exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
      withNarrowFacts_rel.mpr
        ⟨withFacts_rel.mpr ⟨hr', StackSegs_preserves_facts (compute_checked ctx.target) hseg hrf⟩,
         StackSegs_preserves_narrowFacts (computeNarrow_checked ctx.target) hseg hnf⟩⟩
  apply liftStep
  unfold checkNarrowNode checkNarrowNodeCert at h
  split at h
  · contradiction
  dsimp only at h
  cases hrule : n.rule
  all_goals simp only [hrule] at h
  all_goals try contradiction
  · exact LowerValue.reuseWithFacts_step
      (fun hloc hflow hk => by simpa only [abiK, abiScopedK, hloc, hflow.1] using hk)
      h hrA hhere
  · obtain hw | hs := Bool.or_eq_true_iff.mp h
    · obtain hw | hf0 := Bool.or_eq_true_iff.mp hw
      · exact LowerWidenZeroStep.checkWidenZeroStepWithFacts_step
          (fun hloc hkont hk => by simpa only [abiK, abiScopedK, hloc, hkont] using hk)
          hw hrA hhere
      · exact ScalarLift.facts_step_abi hf0 hrA hhere
    · exact ScalarLift.facts_step_abi hs hrA hhere
  · cases hcode : n.srcCode
    all_goals simp only [hcode] at h
    all_goals try contradiction
    next j args =>
      obtain hz | hjc := Bool.or_eq_true_iff.mp h
      · obtain hz0 | hj := Bool.or_eq_true_iff.mp hz
        · exact LowerControl.checkJmpZeroFacts_step
            (fun hloc hflow hk => by simpa only [abiK, abiScopedK, hloc, hflow.1] using hk)
            hcode hz0 hrA hhere
        · obtain ⟨hjmp, hpend⟩ := by
            simpa only [Bool.and_eq_true] using hj
          refine LowerControl.checkJmpFacts_step
            (fun {s x ic k ks cs tb tgt irArgs} hhl hflow hat hfind hstep hk => ?_)
            hcode hjmp hrA hhere
          unfold abiK abiScopedK at hk ⊢
          rw [hhl, hflow.1]
          exact ABIFramesScoped.transport hk (.single_checked hpend hat hstep)
      · obtain ⟨hjmp, hcsafe⟩ := by
          simpa only [Bool.and_eq_true] using hjc
        refine LowerControl.checkJmpConstFacts_step
          (fun {blk idx ic0 d w rest k0} hba hge hlt hget hat hstep hk => ?_)
          (fun hk => hk)
          (fun {blk s x ic0 k0 ks cs tb tgt irArgs} hba hlt hhl hflow hat hfind hstep hk => ?_)
          hcode hjmp hrA hhere
        · unfold checkJmpConstABISafe at hcsafe
          rw [hba] at hcsafe
          have hpendAll := hcsafe
          have hoffMem : idx - n.irLoc.stmtIdx ∈
              List.range (blk.stmts.size - n.irLoc.stmtIdx + 1) := by
            rw [List.mem_range]
            omega
          have hpend : pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := idx } = true := by
            have hp := List.all_eq_true.mp hpendAll _ hoffMem
            have heq : n.irLoc.stmtIdx + (idx - n.irLoc.stmtIdx) = idx := by omega
            simpa only [heq] using hp
          unfold abiK abiScopedK at hk ⊢
          exact ABIFramesScoped.transport hk (.single_checked hpend hat hstep)
        · unfold checkJmpConstABISafe at hcsafe
          rw [hba] at hcsafe
          have hpendAll := hcsafe
          have hoffMem : blk.stmts.size - n.irLoc.stmtIdx ∈
              List.range (blk.stmts.size - n.irLoc.stmtIdx + 1) := by
            rw [List.mem_range]
            omega
          have hpend : pendingNotAt ctx n.kont.site
              { n.irLoc with stmtIdx := blk.stmts.size } = true := by
            have hp := List.all_eq_true.mp hpendAll _ hoffMem
            have heq : n.irLoc.stmtIdx + (blk.stmts.size - n.irLoc.stmtIdx) =
                blk.stmts.size := by omega
            simpa only [heq] using hp
          unfold abiK abiScopedK at hk ⊢
          rw [hhl, hflow.1]
          exact ABIFramesScoped.transport hk (.single_checked hpend hat hstep)
  · exact InlineLift.checkJoinedStepReturnFacts_step h hrA hhere

/-- A return in an inlined tail call of the entry function, with its error value proven non-zero by the
    register facts: the facts version of the return that `checkInlineRet` accepts. -/
def checkUnwindReturnFacts (facts : List RegFact) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .inline && match n.kont with
  | .loop i ds => LowerInline.checkUnwind ctx n ds &&
      LowerReturn.checkReturnFacts facts ctx {n with rule := .ret, kont := .direct i}
  | .direct _ => false

theorem checkUnwindReturnFacts_step (facts : List RegFact) (ctx : LowerCtx) (n : LowerNode)
    (h : checkUnwindReturnFacts facts ctx n = true)
    {ks : List CallFrameRel} {x : Input} {ms : MonoState} {ic : IRCursor} {cs : List IRCursor}
    (hr : StateRelWith abiK ctx n ks x ms ic cs) (hfacts : FactsHold facts ic.st) :
    InlineLift.NodeStep ctx n x ms ic cs := by
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  split at h
  next i ds hm =>
    obtain ⟨hu, h⟩ := Bool.and_eq_true_iff.mp h
    refine InlineLift.unwind_step hm hu hr fun hr => ?_
    have ht := h
    simp only [LowerReturn.checkReturnFacts, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hdepth : n.callDepth? = some 0 := ht.1.1.2
    have hi : i = none := by cases ht.1.1.1.2; rfl
    subst i
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hblk, hm, hh, hsp, hro, hv, hj⟩ := hr
    have hzero : ks = [] := List.length_eq_zero_iff.mp (hd 0 hdepth)
    subst ks
    change ABIFramesScoped ctx x _ ic n.irLoc.helperLabel? (.direct none) k [] cs at hk
    cases hk with
    | base hfr _ _ =>
      have hknil : k = [] := List.length_eq_zero_iff.mp (Frames.length hfr)
      subst k
      have hcs := (LowerHelperABI.abi_empty (ic := ic) hfr).2
      subst cs
      have hp : StateRel ctx {n with rule := .ret, kont := .direct none} [] x ms ic [] :=
        ⟨code, env, [], mc, hms, hc, KontRel.nil, hd, hf, hb, hblk, hm, hh, hsp, hro, hv, hj⟩
      have hs := LowerReturn.checkReturnFacts_sound _ ctx _ h [] x ms ic [] hp hfacts
      refine ⟨hs.1, ?_⟩
      intro code' env' k' mc' hstep
      exact False.elim (hs.2 code' env' k' mc' hstep)
  next => contradiction

def checkABICoreFactsCert (rf : RegFactsCert)
    (nf : NarrowFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  ((checkABICore ctx n || LowerValue.checkReuseCert rf ctx n || ScalarLift.checkFactsCert rf ctx n) ||
  (let fs := atLoc ctx.target rf n.irLoc
   checkScalarizedOkReturn ctx n fs ||
     checkFallibleReturnLiftFacts fs ctx n ||
     InlineLift.checkBoolJoinedStepReturn ctx n fs ||
     (checkBaseABI ctx n && LowerReturn.checkReturnFacts fs ctx n) ||
     checkUnwindReturnFacts fs ctx n ||
     OrdinaryLift.Control.checkTagZeroStepCases fs ctx n)) ||
  checkNarrowNodeCert nf ctx n

def checkABICoreFactsCertWithTbl (tbl : ABITables)
    (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  ((checkABICoreWith tbl ctx n || LowerValue.checkReuseCert rf ctx n ||
      ScalarLift.checkFactsCert rf ctx n) ||
  (let fs := atLoc ctx.target rf n.irLoc
   checkScalarizedOkReturnWith tbl ctx n fs ||
     checkFallibleReturnLiftFactsWith tbl fs ctx n ||
     InlineLift.checkBoolJoinedStepReturn ctx n fs ||
     (checkBaseABIWith tbl ctx n && LowerReturn.checkReturnFacts fs ctx n) ||
     checkUnwindReturnFacts fs ctx n ||
     OrdinaryLift.Control.checkTagZeroStepCases fs ctx n)) ||
  checkNarrowNodeCert nf ctx n

theorem checkABICoreFactsCertWithTbl_build (rf : RegFactsCert)
    (nf : NarrowFactsCert) (ctx : LowerCtx) (n : LowerNode) :
    checkABICoreFactsCertWithTbl (buildABITables ctx) rf nf ctx n =
      checkABICoreFactsCert rf nf ctx n := by
  unfold checkABICoreFactsCertWithTbl checkABICoreFactsCert
  simp only [checkABICoreWith_build,
    checkScalarizedOkReturnWith_build, checkFallibleReturnLiftFactsWith_build,
    checkBaseABIWith_build]

def checkABICoreFacts (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkABICoreFactsCert (computeRegFacts ctx.target) (computeNarrowFacts ctx.target) ctx n

theorem checkABICoreFacts_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true)
    (h : checkABICoreFacts ctx n = true) :
    NodeSimulationWith certifiedNarrowK (LowerMemory.LoadsOutsidePrivate) ctx n := by
  unfold checkABICoreFacts checkABICoreFactsCert at h
  obtain hstd | hnarr := Bool.or_eq_true_iff.mp h
  · apply narrow_lift_simulation (computeNarrow_checked ctx.target)
    obtain hold | hret := Bool.or_eq_true_iff.mp hstd
    · obtain ho | hf := Bool.or_eq_true_iff.mp hold
      · obtain ho | hr := Bool.or_eq_true_iff.mp ho
        · exact lift_simulation (compute_checked ctx.target) (checkABICore_sound ctx n hkind ho)
        · apply reuse_simulation (K := abiK) (fun hloc hflow hk => ?_) hr
          simpa only [abiK, abiScopedK, hloc, hflow.1] using hk
      · exact ScalarLift.checkFacts_sound ctx n hf
    · obtain hret | htag := Bool.or_eq_true_iff.mp hret
      rotate_left
      · intro ks x ms ic cs hr _
        obtain ⟨hr, hfacts⟩ := withFacts_rel.mp hr
        have hhere : FactsHold (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ic.st := by
          obtain ⟨_, _, _, _, _, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _⟩ := hr
          exact cursor_atLoc (hfacts ic List.mem_cons_self) hf hb hblk hstmts
        obtain ⟨ht, hn⟩ := OrdinaryLift.Control.checkTagZeroStepCases_sound htag hr hhere
        refine ⟨ht, fun code env k mc hs => ?_⟩
        obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hn code env k mc hs
        exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
          withFacts_rel.mpr ⟨hr', StackSegs_preserves_facts (compute_checked ctx.target) hseg hfacts⟩⟩
      obtain hret | hun := Bool.or_eq_true_iff.mp hret
      rotate_left
      · intro ks x ms ic cs hr _
        obtain ⟨hr, hfacts⟩ := withFacts_rel.mp hr
        have hhere : FactsHold (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ic.st := by
          obtain ⟨_, _, _, _, _, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _⟩ := hr
          exact cursor_atLoc (hfacts ic List.mem_cons_self) hf hb hblk hstmts
        obtain ⟨ht, hn⟩ := checkUnwindReturnFacts_step _ ctx n hun hr hhere
        refine ⟨ht, fun code env k mc hs => ?_⟩
        obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hn code env k mc hs
        exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
          withFacts_rel.mpr ⟨hr', StackSegs_preserves_facts (compute_checked ctx.target) hseg hfacts⟩⟩
      obtain hret0 | hrf := Bool.or_eq_true_iff.mp hret
      · obtain hret1 | hb := Bool.or_eq_true_iff.mp hret0
        · obtain hs | hfl := Bool.or_eq_true_iff.mp hret1
          · exact checkScalarizedOkReturnFacts_sound ctx n hs
          · exact checkFallibleReturnLiftFacts_sound ctx n hfl
        · exact InlineLift.checkBoolJoinedStepReturnFacts_sound ctx n hb
      · obtain ⟨hg, hr⟩ := Bool.and_eq_true_iff.mp hrf
        exact checkReturnABIFacts_sound ctx n hg hr
  · exact checkNarrowNode_sound ctx n hnarr

end LeanSVM.Compiler.LowerABIEndToEnd
