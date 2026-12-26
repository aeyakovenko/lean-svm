/-
  LeanSVM.Compiler.MachineReplayFast:
  Kernel-reducible list-backed edge/prologue/replay mirrors and `FunctionReplay` /
  `MachineReplay` constructors, building on `LeanSVM.Compiler.MachineReplayFastMirrors`.
-/
import LeanSVM.Compiler.MachineReplayFastMirrors

set_option autoImplicit false

namespace LeanSVM.Compiler.MachineReplayFast

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramBlockRefinement
open LeanSVM.Compiler.ProgramEdgeRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.CertifiedEmission
open LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.MachineReplay

/-! ### Parameters, Prologues, Edge Refinement, and Body PC Mirrors -/

def edgeMoveArrayL (ls : List (VReg × Loc)) (params args : List VReg) : Array (Loc × Loc) :=
  (List.zip params args).toArray.map (fun (p, a) => (getLocL ls p, getLocL ls a))

theorem edgeMoveArray_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (params args : List VReg) :
    edgeMoveArray alloc params args = edgeMoveArrayL ls params args := by
  unfold edgeMoveArray edgeMoveArrayL
  simp only [getLoc_eq_L alloc ls h]

def entryPrologueMoveArrayL (ls : List (VReg × Loc)) (params : List VReg) : Array (Loc × Loc) :=
  (List.zip params argRegList).toArray.map
    (fun (p, r) => (getLocL ls p, .reg r))

theorem entryPrologueMoveArray_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (params : List VReg) :
    entryPrologueMoveArray alloc params = entryPrologueMoveArrayL ls params := by
  unfold entryPrologueMoveArray entryPrologueMoveArrayL
  simp only [getLoc_eq_L alloc ls h]

def prologueCodeL (f : Func) (ls : List (VReg × Loc)) : List Insn :=
  (emitParallelLocMoves (entryPrologueMoveArrayL ls f.params.toList) .r0 .r5 #[]).toList

theorem prologueCode_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) :
    prologueCode fc = prologueCodeL fc.func ls := by
  simp only [prologueCode, prologueCodeL, entryPrologueMoveArray_eq_L fc.alloc ls h]

def checkParametersL (f : Func) (total : Nat) (ls : List (VReg × Loc)) : Bool :=
  let base := alignedBaseStack f.stackAllocBytes
  decide (f.params.size ≤ 7) && listNoDup f.params.toList &&
  pairwiseDisjointLocsL ls f.params.toList &&
  f.params.toList.all (fun v =>
    vregLocValidL base total ls v &&
    match getLocL ls v with
    | .imm _ => false
    | _ => true)

theorem checkParameters_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) :
    checkParameters fc = checkParametersL fc.func fc.alloc.totalStackBytes ls := by
  unfold checkParameters checkParametersL
  simp only [pairwiseDisjointLocs_eq_L fc.alloc ls h, vregLocValid_eq_L _ _ fc.alloc ls h,
    getLoc_eq_L fc.alloc ls h, fcBase, fcTotal]
  rfl

def checkEntryPrologueL (f : Func) (code : Array Insn) (ls : List (VReg × Loc)) : Bool :=
  let pro := prologueCodeL f ls
  f.isEntry && decide (code[0]? = some (.label "entrypoint")) &&
  decide (findLabelIdx code "entrypoint" = some 0) &&
  checkPath code (code.size + 1) 0 pro (1 + pro.length)

theorem checkEntryPrologue_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) :
    checkEntryPrologue fc =
      checkEntryPrologueL fc.func (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls) ls := by
  unfold checkEntryPrologue checkEntryPrologueL
  simp only [generateFuncCodeWithAlloc_eq_L fc.func fc.alloc ls h, prologueCode_eq_L fc ls h]

def checkHelperPrologueL (f : Func) (total : Nat) (code : Array Insn) (ls : List (VReg × Loc)) : Bool :=
  let pro := prologueCodeL f ls
  !f.isEntry && checkParametersL f total ls &&
  decide (code[0]? = some (.label f.labelPrefix)) &&
  decide (findLabelIdx code f.labelPrefix = some 0) &&
  checkPath code (code.size + 1) 0 pro (1 + pro.length)

theorem checkHelperPrologue_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) :
    checkHelperPrologue fc =
      checkHelperPrologueL fc.func fc.alloc.totalStackBytes
        (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls) ls := by
  unfold checkHelperPrologue checkHelperPrologueL
  simp only [generateFuncCodeWithAlloc_eq_L fc.func fc.alloc ls h,
    checkParameters_eq_L fc ls h, prologueCode_eq_L fc ls h]

def bodyPcLWith (find : String → Option Nat) (size : Nat) (f : Func) (ls : List (VReg × Loc))
    (o : Nat) (b : Block) : Nat :=
  if b.id == 0 then o + (1 + (prologueCodeL f ls).length)
  else (find (blockLabel f b.id)).getD size + 1

def bodyPcL (W : Array Insn) (f : Func) (ls : List (VReg × Loc)) (o : Nat) (b : Block) : Nat :=
  bodyPcLWith (findLabelIdx W) W.size f ls o b

theorem bodyPc_eq_L (W : Array Insn) (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (o : Nat) (b : Block) :
    bodyPc W fc o b = bodyPcL W fc.func ls o b := by
  simp only [bodyPc, bodyPcL, bodyPcLWith, prologueCode_eq_L fc ls h]

def edgeCodeL (ls : List (VReg × Loc)) (params args : Array VReg) : List Insn :=
  (emitParallelLocMoves (edgeMoveArrayL ls params.toList args.toList) .r0 .r5 #[]).toList

theorem edgeCode_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (params args : Array VReg) :
    edgeCode fc params args = edgeCodeL ls params args := by
  simp only [edgeCode, edgeCodeL, edgeMoveArray_eq_L fc.alloc ls h]

def operandCodeL (ls : List (VReg × Loc)) : Term → List Insn
  | .br c _ _ _ _ | .brCmpImm _ c _ _ _ _ _ => (loadVRegL ls c .r0 #[]).2.toList
  | .brCmp _ l r _ _ _ _ =>
    (loadVRegL ls r .r5 (loadVRegL ls l .r0 #[]).2).2.toList
  | .ret v =>
    let (vr, code) := loadVRegL ls v .r0 #[]
    (if vr == Reg.r0 then code else code.push (.alu64Reg .mov .r0 vr)).toList
  | .retTagWord t w =>
    (emitSingleLocMove (.reg .r1) (getLocL ls w) .r5
      (emitSingleLocMove (.reg .r0) (getLocL ls t) .r5 #[])).toList
  | _ => []

theorem operandCode_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (t : Term) :
    operandCode alloc t = operandCodeL ls t := by
  cases t
  all_goals simp only [operandCode, operandCodeL, loadVReg_eq_L alloc ls h, getLoc_eq_L alloc ls h]
  all_goals rfl

def targetChecksBoolL (base total : Nat) (inCert outCert : List (BlockId × List VReg))
    (ls : List (VReg × Loc)) (b tb : Block) (args : Array VReg) : Bool :=
  let bOut := lookupLive outCert b.id ++ b.term.usedRegs.toList
  let tIn := lookupLive inCert tb.id ++ tb.params.toList
  decide (tb.params.size = args.size) &&
  listNoDup tb.params.toList &&
  tb.params.toList.all (fun p =>
    vregLocValidL base total ls p &&
    match getLocL ls p with | .imm _ => false | _ => true) &&
  pairwiseDisjointLocsL ls tb.params.toList &&
  tb.params.toList.all (fun p => tIn.all (fun v =>
    tb.params.toList.contains v || !locsConflict (getLocL ls p) (getLocL ls v))) &&
  tIn.all (fun v => tb.params.toList.contains v || bOut.contains v) &&
  args.toList.all (fun a => bOut.contains a && vregLocValidL base total ls a) &&
  (if (tb.params.toList.zip args.toList).any (fun (p, a) =>
      moveUsesMemTmpR5 (getLocL ls p) (getLocL ls a)) then
    bOut.all (fun v => getLocL ls v != .reg .r5) &&
    tb.params.toList.all (fun p => getLocL ls p != .reg .r5)
   else true) &&
  tIn.all (fun v => vregLocValidL base total ls v) &&
  (edgeCodeL ls tb.params args).all moveInsn

theorem targetChecksBool_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (b tb : Block) (args : Array VReg) :
    targetChecksBool fc b tb args =
      targetChecksBoolL (alignedBaseStack fc.func.stackAllocBytes) fc.alloc.totalStackBytes
        fc.inCert fc.outCert ls b tb args := by
  have hBool : ∀ (p q : Bool), decide (p = true ∧ q = true) = (p && q) := by
    intro p q
    cases p
    all_goals cases q
    all_goals rfl
  have hImpFalse : ∀ (v : VReg) (xs : List VReg) (q : Bool),
      decide (v ∉ xs → q = false) = (xs.contains v || !q) := by
    intro v xs q
    cases hc : xs.contains v with
    | true =>
      have hm : v ∈ xs := List.contains_iff_mem.mp hc
      simp [hm]
    | false =>
      have hm : v ∉ xs := fun hmem => by
        rw [List.contains_iff_mem.mpr hmem] at hc
        cases hc
      cases q
      · simp [hm]
      · simp [hm]
  have hImpMem : ∀ (v : VReg) (xs ys : List VReg),
      decide (v ∉ xs → v ∈ ys) = (xs.contains v || ys.contains v) := by
    intro v xs ys
    cases hc : xs.contains v with
    | true =>
      have hm : v ∈ xs := List.contains_iff_mem.mp hc
      simp [hm]
    | false =>
      have hm : v ∉ xs := fun hmem => by
        rw [List.contains_iff_mem.mpr hmem] at hc
        cases hc
      cases hy : ys.contains v with
      | true =>
        have hmy : v ∈ ys := List.contains_iff_mem.mp hy
        simp [hm, hmy]
      | false =>
        have hmy : v ∉ ys := fun hmem => by
          rw [List.contains_iff_mem.mpr hmem] at hy
          cases hy
        simp [hm, hmy]
  have hMemAnd : ∀ (a : VReg) (ys : List VReg) (q : Bool),
      decide (a ∈ ys ∧ q = true) = (ys.contains a && q) := by
    intro a ys q
    cases hy : ys.contains a with
    | true =>
      have hmy : a ∈ ys := List.contains_iff_mem.mp hy
      cases q
      all_goals simp [hmy]
    | false =>
      have hmy : a ∉ ys := fun hmem => by
        rw [List.contains_iff_mem.mpr hmem] at hy
        cases hy
      cases q
      all_goals simp [hmy]
  have hNeR5 : ∀ (l : Loc), decide (l ≠ .reg .r5) = (l != .reg .r5) := by
    intro l
    haveI : LawfulBEq Loc := locLawfulBEq
    cases hb : (l == .reg .r5) with
    | true =>
      have hEq : l = .reg .r5 := eq_of_beq hb
      simp [hEq]
    | false =>
      have hNe : l ≠ .reg .r5 := fun hEq => by
        rw [hEq, beq_self_eq_true] at hb
        cases hb
      simp [hNe, bne, hb]
  unfold targetChecksBool targetChecksBoolL liveAtTerm
  simp only [vregLocValid_eq_L _ _ fc.alloc ls h, getLoc_eq_L fc.alloc ls h,
    pairwiseDisjointLocs_eq_L fc.alloc ls h, edgeCode_eq_L fc ls h,
    hBool, hImpFalse, hImpMem, hMemAnd, hNeR5]
  rfl

def checkTargetLWith (f : Func) (find : String → Option Nat) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc))
    (b : Block) (edge : BlockId × Array VReg) : Bool :=
  match findBlock? f.blocks.toList edge.1 with
  | none => false
  | some tb =>
    targetChecksBoolL (alignedBaseStack f.stackAllocBytes) total inCert outCert ls b tb edge.2 &&
    (find (blockLabel f edge.1)).isSome

def checkTargetL (f : Func) (code : Array Insn) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc))
    (b : Block) (edge : BlockId × Array VReg) : Bool :=
  checkTargetLWith f (findLabelIdx code) total inCert outCert ls b edge

theorem checkTarget_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (b : Block) (edge : BlockId × Array VReg) :
    checkTarget fc b edge =
      checkTargetL fc.func (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls)
        fc.alloc.totalStackBytes fc.inCert fc.outCert ls b edge := by
  unfold checkTarget checkTargetL checkTargetLWith
  cases findBlock? fc.func.blocks.toList edge.1 with
  | none => rfl
  | some tb =>
    dsimp only
    rw [generateFuncCodeWithAlloc_eq_L fc.func fc.alloc ls h]
    have hDec : decide (TargetChecks fc b tb edge.2) = targetChecksBool fc b tb edge.2 := by
      cases ht : targetChecksBool fc b tb edge.2 with
      | true => exact decide_eq_true ((targetChecksBool_iff fc b tb edge.2).mp ht)
      | false =>
        exact decide_eq_false (fun hT => by
          rw [(targetChecksBool_iff fc b tb edge.2).mpr hT] at ht
          cases ht)
    rw [hDec, targetChecksBool_eq_L fc ls h]

def checkDataRefinementLWith (f : Func) (find : String → Option Nat) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc)) (b : Block) : Bool :=
  let live := lookupLive outCert b.id ++ b.term.usedRegs.toList
  live.all (vregLocValidL (alignedBaseStack f.stackAllocBytes) total ls) &&
  b.term.usedRegs.toList.all (fun v => live.contains v) &&
  b.term.edges.all (checkTargetLWith f find total inCert outCert ls b) &&
  (operandCodeL ls b.term).all moveInsn &&
  (match b.term with
   | .brCmp _ _ r _ _ _ _ =>
     if isNonRegLocL ls r then live.all (fun v => getLocL ls v != .reg .r5) else true
   | _ => true)

def checkDataRefinementL (f : Func) (code : Array Insn) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc)) (b : Block) : Bool :=
  checkDataRefinementLWith f (findLabelIdx code) total inCert outCert ls b

theorem checkDataRefinement_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (b : Block) :
    checkDataRefinement fc b =
      checkDataRefinementL fc.func (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls)
        fc.alloc.totalStackBytes fc.inCert fc.outCert ls b := by
  have hTgtFn : checkTarget fc b =
      checkTargetL fc.func (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls)
        fc.alloc.totalStackBytes fc.inCert fc.outCert ls b :=
    funext (checkTarget_eq_L fc ls h b)
  unfold checkDataRefinement checkDataRefinementL liveAtTerm
  simp only [vregLocValid_fn_eq_L _ _ fc.alloc ls h, hTgtFn,
    operandCode_eq_L fc.alloc ls h, isNonRegLoc_eq_L fc.alloc ls h, getLoc_eq_L fc.alloc ls h]
  rfl

def termTestL (ls : List (VReg × Loc)) : Term → Option EdgeTest
  | .br c _ _ _ _ => some (.imm .ne (loadVRegL ls c .r0 #[]).1 0)
  | .brCmp op l r _ _ _ _ => some (.reg op (loadVRegL ls l .r0 #[]).1
      (loadVRegL ls r .r5 (loadVRegL ls l .r0 #[]).2).1)
  | .brCmpImm op l imm _ _ _ _ => some (.imm op (loadVRegL ls l .r0 #[]).1 imm)
  | _ => none

theorem termTest_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (t : Term) :
    termTest alloc t = termTestL ls t := by
  cases t
  all_goals simp only [termTest, termTestL, loadVReg_eq_L alloc ls h]

def markedCodeL (f : Func) (orderedBlocks : Array Block) (ls : List (VReg × Loc)) (b : Block) :
    Array Insn :=
  generateFuncCodeL f
    (orderedBlocks.map (fun blk => if blk.id == b.id then { blk with term := .unreach } else blk))
    ls

theorem markedCode_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (b : Block) :
    markedCode fc b = markedCodeL fc.func fc.alloc.orderedBlocks ls b := by
  unfold markedCode markedCodeL
  exact generateFuncCodeWithAlloc_eq_L fc.func _ ls h

def termPcOfL (f : Func) (orderedBlocks : Array Block) (b : Block) (marked : Array Insn) : Nat :=
  let suffix := orderedBlocks.toList.dropWhile (fun blk => blk.id != b.id)
  let ending := match suffix with
    | _ :: next :: _ => (findLabelIdx marked (blockLabel f next.id)).getD marked.size
    | _ => marked.size
  ending - 2

def termPcL (f : Func) (orderedBlocks : Array Block) (ls : List (VReg × Loc)) (b : Block) : Nat :=
  termPcOfL f orderedBlocks b (markedCodeL f orderedBlocks ls b)

theorem termPc_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (b : Block) :
    termPc fc b = termPcL fc.func fc.alloc.orderedBlocks ls b := by
  unfold termPc termPcOf termPcL termPcOfL
  rw [markedCode_eq_L fc ls h]
  rfl

def checkArmAtLWith (get : Nat → Option Insn) (find : String → Option Nat) (size : Nat)
    (f : Func) (ls : List (VReg × Loc)) (b : Block) (dpc : Nat)
    (arm : Bool × BlockId × Array VReg) : Bool :=
  match findBlock? f.blocks.toList arm.2.1,
      find (blockLabel f arm.2.1) with
  | some tb, some target =>
    match termTestL ls b.term with
    | none => checkPathWith get find (size + 1) dpc (edgeCodeL ls tb.params arm.2.2) target
    | some test => checkChoiceWith get find (size + 1) dpc test arm.1
        (edgeCodeL ls tb.params arm.2.2) target
  | _, _ => false

def checkArmAtL (f : Func) (ls : List (VReg × Loc)) (code : Array Insn) (b : Block) (dpc : Nat)
    (arm : Bool × BlockId × Array VReg) : Bool :=
  checkArmAtLWith (fun pc => code[pc]?) (findLabelIdx code) code.size f ls b dpc arm

theorem checkArmAt_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (code : Array Insn) (b : Block) (dpc : Nat)
    (arm : Bool × BlockId × Array VReg) :
    checkArmAt fc code b dpc arm = checkArmAtL fc.func ls code b dpc arm := by
  unfold checkArmAt checkArmAtL
  simp only [termTest_eq_L fc.alloc ls h, edgeCode_eq_L fc ls h]
  rfl

def emittedChecksAtL (f : Func) (orderedBlocks : Array Block) (ls : List (VReg × Loc))
    (code : Array Insn) (bEquiv noDup : Bool) (b : Block) : Bool :=
  let marked := markedCodeL f orderedBlocks ls b
  let tpc := termPcOfL f orderedBlocks b marked
  let opCode := operandCodeL ls b.term
  let dpc := tpc + opCode.length
  bEquiv &&
  noDup &&
  (findBlock? f.blocks.toList b.id == some b) &&
  checkPath code (code.size + 1) tpc opCode dpc &&
  (termArms b.term).all (checkArmAtL f ls code b dpc) &&
  (match b.term with
   | .ret _ | .retTagWord _ _ => decide (code[dpc]? = some .exit)
   | .unreach => false
   | _ => true) &&
  decide (code.toList.take tpc = marked.toList.take tpc)

theorem emittedChecksAt_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (code : Array Insn) (bEquiv noDup : Bool) (b : Block) :
    decide (EmittedChecksAt fc code bEquiv noDup b) =
      emittedChecksAtL fc.func fc.alloc.orderedBlocks ls code bEquiv noDup b := by
  have hArmFn : ∀ dpc, checkArmAt fc code b dpc = checkArmAtL fc.func ls code b dpc :=
    fun dpc => funext (checkArmAt_eq_L fc ls h code b dpc)
  have hTermPcOf : ∀ m, termPcOf fc b m = termPcOfL fc.func fc.alloc.orderedBlocks b m :=
    fun _ => rfl
  have hIff : EmittedChecksAt fc code bEquiv noDup b ↔
      emittedChecksAtL fc.func fc.alloc.orderedBlocks ls code bEquiv noDup b = true := by
    unfold EmittedChecksAt emittedChecksAtL
    simp only [markedCode_eq_L fc ls h, hTermPcOf, operandCode_eq_L fc.alloc ls h,
      hArmFn, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    exact Iff.rfl
  cases hb : emittedChecksAtL fc.func fc.alloc.orderedBlocks ls code bEquiv noDup b with
  | true => exact decide_eq_true (hIff.mpr hb)
  | false =>
    exact decide_eq_false (fun hE => by
      rw [hIff.mp hE] at hb
      cases hb)

def checkEdgeRefinementL (f : Func) (orderedBlocks : Array Block) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc))
    (code : Array Insn) (bEquiv noDup : Bool) (b : Block) : Bool :=
  checkDataRefinementL f code total inCert outCert ls b &&
  emittedChecksAtL f orderedBlocks ls code bEquiv noDup b

theorem checkEdgeRefinement_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (b : Block) :
    checkEdgeRefinement fc b =
      checkEdgeRefinementL fc.func fc.alloc.orderedBlocks fc.alloc.totalStackBytes
        fc.inCert fc.outCert ls (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls)
        (blocksLookupEquiv fc.func.blocks.toList fc.alloc.orderedBlocks.toList)
        (listNoDup (fc.alloc.orderedBlocks.toList.map (·.id))) b := by
  rw [← checkEdgeRefinementWith_eq fc b]
  unfold checkEdgeRefinementWith checkEdgeRefinementL
  rw [generateFuncCodeWithAlloc_eq_L fc.func fc.alloc ls h]
  rw [checkDataRefinement_eq_L fc ls h, emittedChecksAt_eq_L fc ls h]

/-! ## 4. Fast `FunctionReplay` and `MachineReplay` Constructors -/

/-- The compare counter the emitter holds when it reaches `b`. -/
def guessCounterL (f : Func) (orderedBlocks : Array Block) (ls : List (VReg × Loc)) (b : Block) : Nat :=
  (orderedBlocks.toList.takeWhile (fun blk => blk.id != b.id)).foldl
    (fun c blk => blk.stmts.toList.foldl (fun c s => (emitStmtL f ls s c #[]).2) c) 0

/-- The counters to try: the guess first, so that the search normally ends at once, then all. -/
def counterCandidates (guess codeSize : Nat) : List Nat :=
  [guess].filter (· ≤ codeSize) ++ List.range (codeSize + 1)

theorem le_of_mem_counterCandidates {guess codeSize c : Nat}
    (h : c ∈ counterCandidates guess codeSize) : c ≤ codeSize := by
  rcases List.mem_append.mp h with h | h
  · exact of_decide_eq_true (List.mem_filter.mp h).2
  · exact Nat.lt_succ_iff.mp (List.mem_range.mp h)

/-- Find the comparison counter `c ≤ codeSize` matching block `b`'s emitted slice without `Std.HashMap`. -/
def findBlockCounterL (whole : Array Insn) (f : Func) (orderedBlocks : Array Block)
    (ls : List (VReg × Loc)) (codeSize offset : Nat) (b : Block) : Option Nat :=
  let a := bodyPcL whole f ls offset b
  let tpc := termPcL f orderedBlocks ls b
  (counterCandidates (guessCounterL f orderedBlocks ls b) codeSize).find? fun c =>
    let L := blockCodeL f ls b c
    decide (a + L.length = offset + tpc) &&
    checkPlaced whole L.toArray a &&
    checkLabels whole L.toArray a

/-- Per-block fast checker combining layout counter discovery, statement check, and edge refinement. -/
def checkBlockReplayFast (prog : Program) (whole : Array Insn) (f : Func)
    (orderedBlocks : Array Block) (total : Nat) (inCert outCert : List (BlockId × List VReg))
    (ls : List (VReg × Loc)) (code : Array Insn) (bEquiv noDup : Bool) (offset : Nat)
    (b : Block) : Bool :=
  (findBlockCounterL whole f orderedBlocks ls code.size offset b).isSome &&
  checkBlockWithCallsL prog f orderedBlocks total outCert ls b &&
  checkEdgeRefinementL f orderedBlocks total inCert outCert ls code bEquiv noDup b

/-- Build a `BlockReplay` from `checkBlockReplayFast = true` without reducing `Std.HashMap`. -/
def mkBlockReplayOfFast (prog : Program) (whole : Array Insn) (fc : FuncCert)
    (ls : List (VReg × Loc)) (offset : Nat) (b : Block)
    (hLocs : ∀ v, fc.alloc.locs.get? v = ls.lookup v)
    (hFast : checkBlockReplayFast prog whole fc.func fc.alloc.orderedBlocks
      fc.alloc.totalStackBytes fc.inCert fc.outCert ls
      (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls)
      (blocksLookupEquiv fc.func.blocks.toList fc.alloc.orderedBlocks.toList)
      (listNoDup (fc.alloc.orderedBlocks.toList.map (·.id))) offset b = true) :
    BlockReplay :=
  let code := generateFuncCodeL fc.func fc.alloc.orderedBlocks ls
  have hAnd := Bool.and_eq_true_iff.mp hFast
  have hAnd1 := Bool.and_eq_true_iff.mp hAnd.1
  match hFind : findBlockCounterL whole fc.func fc.alloc.orderedBlocks ls code.size offset b with
  | none =>
    absurd (hFind ▸ hAnd1.1) (by decide)
  | some c =>
    have hMem : c ∈ counterCandidates (guessCounterL fc.func fc.alloc.orderedBlocks ls b) code.size :=
      List.mem_of_find?_eq_some hFind
    have hPred : (decide (bodyPcL whole fc.func ls offset b + (blockCodeL fc.func ls b c).length =
        offset + termPcL fc.func fc.alloc.orderedBlocks ls b) &&
        checkPlaced whole (blockCodeL fc.func ls b c).toArray (bodyPcL whole fc.func ls offset b) &&
        checkLabels whole (blockCodeL fc.func ls b c).toArray (bodyPcL whole fc.func ls offset b)) = true := by
      unfold findBlockCounterL at hFind
      dsimp only at hFind
      exact List.find?_some (p := fun c =>
        decide (bodyPcL whole fc.func ls offset b + (blockCodeL fc.func ls b c).length =
          offset + termPcL fc.func fc.alloc.orderedBlocks ls b) &&
        checkPlaced whole (blockCodeL fc.func ls b c).toArray (bodyPcL whole fc.func ls offset b) &&
        checkLabels whole (blockCodeL fc.func ls b c).toArray (bodyPcL whole fc.func ls offset b)) hFind
    have hP1 := Bool.and_eq_true_iff.mp hPred
    have hP2 := Bool.and_eq_true_iff.mp hP1.1
    { prog := prog,
      layout :=
        { whole := whole,
          fc := fc,
          offset := offset,
          block := b,
          cmpCounter := c,
          hCounterBound := by
            rw [generateFuncCodeWithAlloc_eq_L fc.func fc.alloc ls hLocs]
            exact le_of_mem_counterCandidates hMem,
          hEndPc := by
            rw [bodyPc_eq_L whole fc ls hLocs, blockCode_eq_L fc ls hLocs, termPc_eq_L fc ls hLocs]
            exact of_decide_eq_true hP2.1,
          hPlaced := by
            rw [bodyPc_eq_L whole fc ls hLocs, blockCode_eq_L fc ls hLocs]
            exact hP2.2,
          hLabels := by
            rw [bodyPc_eq_L whole fc ls hLocs, blockCode_eq_L fc ls hLocs]
            exact hP1.2 },
      hStmts := by
        rw [checkBlockWithCalls_eq_L prog fc ls hLocs]
        exact hAnd1.2,
      hEdge := by
        rw [checkEdgeRefinement_eq_L fc ls hLocs]
        exact hAnd.2 }

private theorem mkBlockReplayOfFast_fields (prog : Program) (whole : Array Insn) (fc : FuncCert)
    (ls : List (VReg × Loc)) (offset : Nat) (b : Block)
    (hLocs : ∀ v, fc.alloc.locs.get? v = ls.lookup v)
    (hFast : checkBlockReplayFast prog whole fc.func fc.alloc.orderedBlocks
      fc.alloc.totalStackBytes fc.inCert fc.outCert ls
      (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls)
      (blocksLookupEquiv fc.func.blocks.toList fc.alloc.orderedBlocks.toList)
      (listNoDup (fc.alloc.orderedBlocks.toList.map (·.id))) offset b = true) :
    let br := mkBlockReplayOfFast prog whole fc ls offset b hLocs hFast
    br.prog = prog ∧ br.layout.whole = whole ∧ br.layout.fc = fc ∧
      br.layout.offset = offset ∧ br.layout.block = b := by
  dsimp only [mkBlockReplayOfFast]
  split
  · rename_i hFind
    have hAnd := Bool.and_eq_true_iff.mp hFast
    have hAnd1 := Bool.and_eq_true_iff.mp hAnd.1
    rw [hFind] at hAnd1
    cases hAnd1.1
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Per-function fast checker (pure `List.lookup`, zero `Std.HashMap` / `Std.HashSet`). -/
def checkFunctionReplayFast (prog : Program) (whole : Array Insn)
    (func fcFunc : Func) (orderedBlocks : Array Block) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc))
    (offset : Nat) : Bool :=
  let code := generateFuncCodeL fcFunc orderedBlocks ls
  let bEquiv := blocksLookupEquiv fcFunc.blocks.toList orderedBlocks.toList
  let noDup := listNoDup (orderedBlocks.toList.map (·.id))
  decide (fcFunc.name = func.name) &&
  decide (fcFunc.labelPrefix = func.labelPrefix) &&
  decide (fcFunc.params = func.params) &&
  blocksLookupEquiv fcFunc.blocks.toList func.blocks.toList &&
  decide (fcFunc.stackAllocBytes = func.stackAllocBytes) &&
  validateFuncRefinementFullL prog.helpers.toList func orderedBlocks total ls inCert outCert &&
  decide (generateFuncCodeL func orderedBlocks ls = code) &&
  (if func.isEntry then checkEntryPrologueL fcFunc code ls
   else checkHelperPrologueL fcFunc total code ls) &&
  checkParametersL fcFunc total ls &&
  checkPlaced whole code offset &&
  checkLabels whole code offset &&
  fcFunc.blocks.toList.all (fun b => orderedBlocks.toList.any (fun b' => decide (b = b'))) &&
  orderedBlocks.toList.all
    (checkBlockReplayFast prog whole fcFunc orderedBlocks total inCert outCert ls code bEquiv noDup offset)

private def buildBlockReplaysOfFast (prog : Program) (whole : Array Insn) (fc : FuncCert)
    (ls : List (VReg × Loc)) (offset : Nat)
    (hLocs : ∀ v, fc.alloc.locs.get? v = ls.lookup v) :
    (bs : List Block) →
    (∀ b ∈ bs, checkBlockReplayFast prog whole fc.func fc.alloc.orderedBlocks
      fc.alloc.totalStackBytes fc.inCert fc.outCert ls
      (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls)
      (blocksLookupEquiv fc.func.blocks.toList fc.alloc.orderedBlocks.toList)
      (listNoDup (fc.alloc.orderedBlocks.toList.map (·.id))) offset b = true) →
    List BlockReplay
  | [], _ => []
  | b :: rest, hall =>
    mkBlockReplayOfFast prog whole fc ls offset b hLocs (hall b (List.mem_cons_self ..)) ::
    buildBlockReplaysOfFast prog whole fc ls offset hLocs rest
      (fun b' hb' => hall b' (List.mem_cons_of_mem b hb'))

private theorem buildBlockReplaysOfFast_wf (prog : Program) (whole : Array Insn) (fc : FuncCert)
    (ls : List (VReg × Loc)) (offset : Nat) (hLocs : ∀ v, fc.alloc.locs.get? v = ls.lookup v)
    (bs : List Block) (hall) :
    ∀ br ∈ buildBlockReplaysOfFast prog whole fc ls offset hLocs bs hall,
      br.prog = prog ∧ br.layout.whole = whole ∧ br.layout.fc = fc ∧ br.layout.offset = offset := by
  induction bs with
  | nil =>
    intro br hbr
    cases hbr
  | cons b rest ih =>
    intro br hbr
    rcases List.mem_cons.mp hbr with rfl | hmem
    · have hf := mkBlockReplayOfFast_fields prog whole fc ls offset b hLocs (hall b (List.mem_cons_self ..))
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩
    · exact ih _ br hmem

private theorem buildBlockReplaysOfFast_cover (prog : Program) (whole : Array Insn) (fc : FuncCert)
    (ls : List (VReg × Loc)) (offset : Nat) (hLocs : ∀ v, fc.alloc.locs.get? v = ls.lookup v)
    (bs : List Block) (hall) :
    ∀ b ∈ bs, ∃ br ∈ buildBlockReplaysOfFast prog whole fc ls offset hLocs bs hall,
      br.layout.block = b := by
  induction bs with
  | nil =>
    intro b hb
    cases hb
  | cons b0 rest ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · refine ⟨mkBlockReplayOfFast prog whole fc ls offset b hLocs (hall b (List.mem_cons_self ..)),
        List.mem_cons_self .., ?_⟩
      exact (mkBlockReplayOfFast_fields prog whole fc ls offset b hLocs _).2.2.2.2
    · obtain ⟨br, hbrMem, hbrBlk⟩ := ih _ b hmem
      exact ⟨br, List.mem_cons_of_mem _ hbrMem, hbrBlk⟩

private structure FastFuncParts (prog : Program) (whole : Array Insn)
    (func : Func) (fc : FuncCert) (ls : List (VReg × Loc)) (offset : Nat) : Prop where
  hName : fc.func.name = func.name
  hLabelPrefix : fc.func.labelPrefix = func.labelPrefix
  hParamsEq : fc.func.params = func.params
  hBlocksEquiv : blocksLookupEquiv fc.func.blocks.toList func.blocks.toList = true
  hStack : fc.func.stackAllocBytes = func.stackAllocBytes
  hRefL : validateFuncRefinementFullL prog.helpers.toList func fc.alloc.orderedBlocks
    fc.alloc.totalStackBytes ls fc.inCert fc.outCert = true
  hEmitL : generateFuncCodeL func fc.alloc.orderedBlocks ls =
    generateFuncCodeL fc.func fc.alloc.orderedBlocks ls
  hProlL : (if func.isEntry then checkEntryPrologueL fc.func (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls) ls
    else checkHelperPrologueL fc.func fc.alloc.totalStackBytes
      (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls) ls) = true
  hParamsL : checkParametersL fc.func fc.alloc.totalStackBytes ls = true
  hPlacedL : checkPlaced whole (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls) offset = true
  hLabelsL : checkLabels whole (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls) offset = true
  hInOrdAll : ∀ b ∈ fc.func.blocks.toList, b ∈ fc.alloc.orderedBlocks.toList
  hBlkAll : ∀ b ∈ fc.alloc.orderedBlocks.toList,
    checkBlockReplayFast prog whole fc.func fc.alloc.orderedBlocks fc.alloc.totalStackBytes
      fc.inCert fc.outCert ls (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls)
      (blocksLookupEquiv fc.func.blocks.toList fc.alloc.orderedBlocks.toList)
      (listNoDup (fc.alloc.orderedBlocks.toList.map (·.id))) offset b = true

private theorem checkFunctionReplayFast_parts (prog : Program) (whole : Array Insn)
    (func : Func) (fc : FuncCert) (ls : List (VReg × Loc)) (offset : Nat)
    (hFast : checkFunctionReplayFast prog whole func fc.func fc.alloc.orderedBlocks
      fc.alloc.totalStackBytes fc.inCert fc.outCert ls offset = true) :
    FastFuncParts prog whole func fc ls offset := by
  unfold checkFunctionReplayFast at hFast
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hFast
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := hFast
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, h13⟩
  intro b hb
  obtain ⟨b', hb'Mem, rfl⟩ := h12 b hb
  exact hb'Mem

/-- Construct a `FunctionReplay` directly from `checkFunctionReplayFast = true` (kernel-fast). -/
def mkFunctionReplayOfFast (prog : Program) (whole : Array Insn) (func : Func) (fc : FuncCert)
    (ls : List (VReg × Loc)) (offset : Nat)
    (hLocs : ∀ v, fc.alloc.locs.get? v = ls.lookup v)
    (hFast : checkFunctionReplayFast prog whole func fc.func fc.alloc.orderedBlocks
      fc.alloc.totalStackBytes fc.inCert fc.outCert ls offset = true) :
    FunctionReplay :=
  let p := checkFunctionReplayFast_parts prog whole func fc ls offset hFast
  { prog := prog,
    whole := whole,
    func := func,
    fc := fc,
    offset := offset,
    hName := p.hName,
    hLabelPrefix := p.hLabelPrefix,
    hParamsEq := p.hParamsEq,
    hBlocksEquiv := p.hBlocksEquiv,
    hStack := p.hStack,
    hRefinement := by
      rw [validateFuncRefinementFull_eq_L prog.helpers.toList func fc.alloc ls fc.inCert fc.outCert hLocs]
      exact p.hRefL,
    hEmission := by
      unfold checkEmission
      rw [generateFuncCodeWithAlloc_eq_L func fc.alloc ls hLocs,
        generateFuncCodeWithAlloc_eq_L fc.func fc.alloc ls hLocs]
      exact decide_eq_true p.hEmitL,
    hPrologue := by
      have hP := p.hProlL
      cases he : func.isEntry with
      | true =>
        simp only [he, ↓reduceIte] at hP ⊢
        rw [checkEntryPrologue_eq_L fc ls hLocs]
        exact hP
      | false =>
        simp only [he, Bool.false_eq_true, ↓reduceIte] at hP ⊢
        rw [checkHelperPrologue_eq_L fc ls hLocs]
        exact hP,
    hParameters := by
      rw [checkParameters_eq_L fc ls hLocs]
      exact p.hParamsL,
    hPlaced := by
      rw [generateFuncCodeWithAlloc_eq_L fc.func fc.alloc ls hLocs]
      exact p.hPlacedL,
    hLabels := by
      rw [generateFuncCodeWithAlloc_eq_L fc.func fc.alloc ls hLocs]
      exact p.hLabelsL,
    blockReplays := buildBlockReplaysOfFast prog whole fc ls offset hLocs
      fc.alloc.orderedBlocks.toList p.hBlkAll,
    hBlocksWellFormed := buildBlockReplaysOfFast_wf prog whole fc ls offset hLocs
      fc.alloc.orderedBlocks.toList p.hBlkAll,
    hBlocksCover := fun b hb => by
      have hInOrd : b ∈ fc.alloc.orderedBlocks.toList := by
        rcases List.mem_append.mp hb with h1 | h2
        · exact p.hInOrdAll b h1
        · exact h2
      exact buildBlockReplaysOfFast_cover prog whole fc ls offset hLocs
        fc.alloc.orderedBlocks.toList p.hBlkAll b hInOrd }

/-- Helper-chain step theorem rewriting helper code size via `generateFuncCodeWithAlloc_eq_L`. -/
theorem helperReplayChain_cons_of_L {prog : Program} {whole : Array Insn}
    {hr : FunctionReplay} {rest : List FunctionReplay} {offset : Nat}
    (ls : List (VReg × Loc)) (hLocs : ∀ v, hr.fc.alloc.locs.get? v = ls.lookup v)
    (hProg : hr.prog = prog) (hWhole : hr.whole = whole) (hNotEntry : hr.func.isEntry = false)
    (hOff : hr.offset = offset) (hLbl : findLabelIdx whole hr.func.labelPrefix = some offset)
    (hRest : HelperReplayChain prog whole rest
      (offset + (generateFuncCodeL hr.fc.func hr.fc.alloc.orderedBlocks ls).size)) :
    HelperReplayChain prog whole (hr :: rest) offset := by
  refine ⟨hProg, hWhole, hNotEntry, hOff, hLbl, ?_⟩
  rw [generateFuncCodeWithAlloc_eq_L hr.fc.func hr.fc.alloc ls hLocs]
  exact hRest

/-- Fast `certifiedInsns` equality rewriting every function's emission via `generateFuncCodeL`. -/
theorem certifiedInsns_eq_foldl_L (prog : Program) (entryReplay : FunctionReplay)
    (entryLs : List (VReg × Loc))
    (hEntryLocs : ∀ v, entryReplay.fc.alloc.locs.get? v = entryLs.lookup v)
    (helperReplays : List (FunctionReplay × List (VReg × Loc)))
    (hHelperLocs : ∀ p ∈ helperReplays, ∀ v, p.1.fc.alloc.locs.get? v = p.2.lookup v)
    (hEntryFunc : entryReplay.func = prog.entry)
    (hHelpersFunc : (helperReplays.map (·.1)).map (·.func) = prog.helpers.toList) :
    certifiedInsns prog entryReplay.fc ((helperReplays.map (·.1)).map (·.fc)) =
      helperReplays.foldl
        (fun acc p => acc ++ generateFuncCodeL p.1.fc.func p.1.fc.alloc.orderedBlocks p.2)
        (generateFuncCodeL entryReplay.fc.func entryReplay.fc.alloc.orderedBlocks entryLs) := by
  rw [certifiedInsns_eq_foldl prog entryReplay (helperReplays.map (·.1)) hEntryFunc hHelpersFunc]
  rw [generateFuncCodeWithAlloc_eq_L entryReplay.fc.func entryReplay.fc.alloc entryLs hEntryLocs]
  have hFold : ∀ (ps : List (FunctionReplay × List (VReg × Loc))) (acc : Array Insn),
      (∀ p ∈ ps, ∀ v, p.1.fc.alloc.locs.get? v = p.2.lookup v) →
      (ps.map (·.1)).foldl (fun a hr => a ++ generateFuncCodeWithAlloc hr.fc.func hr.fc.alloc) acc =
      ps.foldl (fun a p => a ++ generateFuncCodeL p.1.fc.func p.1.fc.alloc.orderedBlocks p.2) acc := by
    intro ps
    induction ps with
    | nil =>
      intro acc _
      rfl
    | cons p rest ih =>
      intro acc hp
      simp only [List.map_cons, List.foldl_cons]
      rw [generateFuncCodeWithAlloc_eq_L p.1.fc.func p.1.fc.alloc p.2 (hp p (List.mem_cons_self ..))]
      exact ih _ (fun q hq => hp q (List.mem_cons_of_mem p hq))
  exact hFold helperReplays _ hHelperLocs

/-- HashMap-free reifiable specification of a `FuncCert`, backed by an explicit association list. -/
structure FuncCertSpec where
  func : Func
  locs : List (VReg × Loc)
  orderedBlocks : Array Block
  totalStackBytes : Nat
  spillCount : Nat
  usesScratch : Bool
  inCert : List (BlockId × List VReg)
  outCert : List (BlockId × List VReg)
  deriving Inhabited

/-- Convert a compiled `FuncCert` into a HashMap-free `FuncCertSpec`. -/
def FuncCertSpec.ofFuncCert (fc : FuncCert) : FuncCertSpec :=
  { func := fc.func,
    locs := fc.alloc.locs.toList,
    orderedBlocks := fc.alloc.orderedBlocks,
    totalStackBytes := fc.alloc.totalStackBytes,
    spillCount := fc.alloc.spillCount,
    usesScratch := fc.alloc.usesScratch,
    inCert := fc.inCert,
    outCert := fc.outCert }

/-- Reconstruct the `FuncCert` whose `alloc.locs` is `buildLocMap s.locs`. -/
def FuncCertSpec.toFuncCert (s : FuncCertSpec) : FuncCert :=
  { func := s.func,
    alloc := ⟨buildLocMap s.locs, s.orderedBlocks, s.totalStackBytes, s.spillCount, s.usesScratch⟩,
    inCert := s.inCert,
    outCert := s.outCert }

/-- Exact lookup bridge for `FuncCertSpec.toFuncCert`. -/
theorem FuncCertSpec.locs_get? (s : FuncCertSpec) (v : VReg) :
    s.toFuncCert.alloc.locs.get? v = s.locs.reverse.lookup v :=
  buildLocMap_get? s.locs v

/-- Kernel-reducible fast check for a `FuncCertSpec`. -/
def FuncCertSpec.checkFast (s : FuncCertSpec) (prog : Program) (whole : Array Insn)
    (func : Func) (offset : Nat) : Bool :=
  checkFunctionReplayFast prog whole func s.func s.orderedBlocks s.totalStackBytes
    s.inCert s.outCert s.locs.reverse offset

/-- Construct a `FunctionReplay` from `s.checkFast ... = true` (zero `Std.HashMap` reduction). -/
def FuncCertSpec.toFunctionReplay (s : FuncCertSpec) (prog : Program) (whole : Array Insn)
    (func : Func) (offset : Nat)
    (hFast : s.checkFast prog whole func offset = true) : FunctionReplay :=
  mkFunctionReplayOfFast prog whole func s.toFuncCert s.locs.reverse offset s.locs_get? hFast

/-- Emitted code of `s.toFuncCert` via the list-backed mirror `generateFuncCodeL`. -/
def FuncCertSpec.codeL (s : FuncCertSpec) : Array Insn :=
  generateFuncCodeL s.func s.orderedBlocks s.locs.reverse

theorem FuncCertSpec.code_eq_codeL (s : FuncCertSpec) :
    generateFuncCodeWithAlloc s.toFuncCert.func s.toFuncCert.alloc = s.codeL :=
  generateFuncCodeWithAlloc_eq_L s.func s.toFuncCert.alloc s.locs.reverse s.locs_get?

end LeanSVM.Compiler.MachineReplayFast

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.MachineReplayFast."
