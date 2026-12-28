/-
  LeanSVM.Compiler.MachineReplayFastMirrors:
  Kernel-reducible list-backed mirror of `MachineReplay` checkers, eliminating
  `Std.HashMap` (`AllocResult.locs`, `CodeGen.blkMap`) and `Std.HashSet`
  (`checkNoReachableUnreach`) from kernel reduction (`decide +kernel`).
-/
import LeanSVM.Compiler.MachineReplay
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.MachineReplayFast

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramBlockRefinement
open LeanSVM.Compiler.ProgramEdgeRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.CertifiedEmission
open LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.MachineReplay

/-! ## 1. `Std.HashMap` `foldl insert` ↔ `List.lookup` Bridge -/

/-- Build a `Std.HashMap VReg Loc` from an association list (public mirror of `reifyLocs`). -/
def buildLocMap (ls : List (VReg × Loc)) : Std.HashMap VReg Loc :=
  ls.foldl (fun m (v, l) => m.insert v l) {}

private theorem lookup_append {α β : Type} [BEq α] (l1 l2 : List (α × β)) (k : α) :
    (l1 ++ l2).lookup k = (l1.lookup k).or (l2.lookup k) := by
  induction l1 with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.cons_append, List.lookup]
    cases (k == q.1)
    · exact ih
    · rfl

/-- Generic `foldl insert` lookup lemma: later entries shadow earlier ones, matching
    `ls.reverse.lookup k` followed by fallback to the initial map `m`. -/
theorem foldl_insert_getElem? {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (ls : List (α × β)) (m : Std.HashMap α β) (k : α) :
    (ls.foldl (fun acc (p : α × β) => acc.insert p.1 p.2) m)[k]? =
      (ls.reverse.lookup k).or m[k]? := by
  induction ls generalizing m with
  | nil => simp
  | cons p rest ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, lookup_append, Std.HashMap.getElem?_insert]
    cases rest.reverse.lookup k with
    | some v => rfl
    | none =>
      simp only [Option.none_or, List.lookup]
      cases hpk : (p.1 == k) with
      | true =>
        have hEq : p.1 = k := eq_of_beq hpk
        subst hEq
        simp
      | false =>
        have hNe : (k == p.1) = false := by
          cases hkp : (k == p.1) with
          | false => rfl
          | true =>
            have hEq : k = p.1 := eq_of_beq hkp
            subst hEq
            simp at hpk
        simp [hNe]

/-- Empty-map specialization: `(ls.foldl insert {})[k]? = ls.reverse.lookup k`. -/
theorem foldl_insert_empty_get? {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (ls : List (α × β)) (k : α) :
    (ls.foldl (fun acc (p : α × β) => acc.insert p.1 p.2) ({} : Std.HashMap α β)).get? k =
      ls.reverse.lookup k := by
  rw [Std.HashMap.get?_eq_getElem?, foldl_insert_getElem?]
  have hEmp : ({} : Std.HashMap α β)[k]? = none := Std.HashMap.getElem?_empty
  rw [hEmp]
  cases ls.reverse.lookup k
  · rfl
  · rfl

/-- Exact lookup equation for `buildLocMap`. -/
theorem buildLocMap_get? (ls : List (VReg × Loc)) (v : VReg) :
    (buildLocMap ls).get? v = ls.reverse.lookup v :=
  foldl_insert_empty_get? ls v


/-- Block-map `foldl insert` lookup lemma matching `CodeGen.generateFuncCodeWithAlloc`'s `blkMap`. -/
theorem foldl_insert_blkMap_get? (bs : List Block) (bid : BlockId) :
    (bs.foldl (fun (m : Std.HashMap BlockId Block) b => m.insert b.id b) {}).get? bid =
      (bs.map (fun b => (b.id, b))).reverse.lookup bid := by
  have hFold : ∀ (m : Std.HashMap BlockId Block),
      bs.foldl (fun (acc : Std.HashMap BlockId Block) b => acc.insert b.id b) m =
      (bs.map (fun b => (b.id, b))).foldl (fun acc (p : BlockId × Block) => acc.insert p.1 p.2) m := by
    intro m
    induction bs generalizing m with
    | nil => rfl
    | cons b rest ih =>
      simp only [List.foldl_cons, List.map_cons]
      exact ih _
  rw [hFold, foldl_insert_empty_get?]

/-- Bypass `Std.HashSet` in `checkNoReachableUnreach` whenever a function has no `.unreach` blocks. -/
theorem checkNoReachableUnreach_of_no_unreach (f : Func)
    (h : f.blocks.toList.all (fun blk => match blk.term with | .unreach => false | _ => true) = true) :
    checkNoReachableUnreach f = true := by
  unfold checkNoReachableUnreach
  rw [List.all_eq_true] at h ⊢
  intro blk hmem
  have hb := h blk hmem
  cases ht : blk.term
  all_goals simp only [ht] at hb ⊢
  · cases hb

/-- Check `checkProgramCFG` without `Std.HashSet` when all functions have no `.unreach` blocks. -/
def checkProgramCFGFast (prog : Program) : Bool :=
  let helperLabels := prog.helpers.toList.map (·.labelPrefix)
  let validCallLabel (lbl : String) : Bool := helperLabels.contains lbl
  let calleeHas (lbl : String) (exit : Func → Bool) : Bool :=
    prog.helpers.toList.any fun h => h.labelPrefix == lbl && exit h
  let checkCalls (f : Func) : Bool :=
    f.blocks.toList.all fun blk =>
      blk.stmts.toList.all fun s =>
        match s with
        | .call _ lbl _ => validCallLabel lbl && !calleeHas lbl hasRetTagWord
        | .callTagWord _ _ lbl _ => validCallLabel lbl && !calleeHas lbl hasRet
        | _             => true
  let noUnreach (f : Func) : Bool :=
    f.blocks.toList.all fun blk => match blk.term with | .unreach => false | _ => true
  prog.entry.isEntry &&
  !hasRetTagWord prog.entry &&
  prog.helpers.toList.all (fun h => !h.isEntry) &&
  listNoDup helperLabels &&
  !helperLabels.contains prog.entry.labelPrefix &&
  checkBlocksCFG prog.entry.params prog.entry.blocks.toList &&
  checkBlocksStackBounds (alignedBaseStack prog.entry.stackAllocBytes) prog.entry.blocks.toList &&
  checkCalls prog.entry &&
  (prog.helpers.toList.all fun h =>
    checkBlocksCFG h.params h.blocks.toList &&
    checkBlocksStackBounds (alignedBaseStack h.stackAllocBytes) h.blocks.toList &&
    checkCalls h) &&
  noUnreach prog.entry &&
  prog.helpers.toList.all noUnreach

theorem checkProgramCFG_of_fast (prog : Program) (h : checkProgramCFGFast prog = true) :
    checkProgramCFG prog = true := by
  unfold checkProgramCFGFast at h
  unfold checkProgramCFG
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨⟨h.1.1, checkNoReachableUnreach_of_no_unreach prog.entry (List.all_eq_true.mpr h.1.2)⟩, ?_⟩
  intro hf hmem
  exact checkNoReachableUnreach_of_no_unreach hf (List.all_eq_true.mpr (h.2 hf hmem))

/-! ## 2. List-Backed `CodeGen` Mirror (`generateFuncCodeL`) -/

def getLocL (ls : List (VReg × Loc)) (v : VReg) : Loc :=
  (ls.lookup v).getD (.reg Reg.r0)

theorem getLoc_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (v : VReg) :
    getLoc alloc v = getLocL ls v := by
  simp only [getLoc, getLocL, Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, h]

def getLocG (lk : VReg → Option Loc) (v : VReg) : Loc :=
  (lk v).getD (.reg Reg.r0)

def loadVRegG (lk : VReg → Option Loc) (v : VReg) (scratch : Reg) (out : Array Insn) :
    Reg × Array Insn :=
  match getLocG lk v with
  | .reg r => (r, out)
  | .stack off => (scratch, out.push (.ldx .b8 scratch Reg.r10 off))
  | .imm val => (scratch, emitConst64 scratch val out)

def loadVRegL (ls : List (VReg × Loc)) (v : VReg) (scratch : Reg) (out : Array Insn) :
    Reg × Array Insn :=
  loadVRegG (fun x => ls.lookup x) v scratch out

theorem loadVReg_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (v : VReg) (scratch : Reg) (out : Array Insn) :
    loadVReg alloc v scratch out = loadVRegL ls v scratch out := by
  simp only [loadVReg, loadVRegL, loadVRegG, getLoc_eq_L alloc ls h]
  rfl

def storeVRegG (lk : VReg → Option Loc) (v : VReg) (src : Reg) (out : Array Insn) : Array Insn :=
  match getLocG lk v with
  | .reg r => if r == src then out else out.push (.alu64Reg .mov r src)
  | .stack off => out.push (.stx .b8 Reg.r10 src off)
  | .imm _ => out

def storeVRegL (ls : List (VReg × Loc)) (v : VReg) (src : Reg) (out : Array Insn) : Array Insn :=
  storeVRegG (fun x => ls.lookup x) v src out

theorem storeVReg_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (v : VReg) (src : Reg) (out : Array Insn) :
    storeVReg alloc v src out = storeVRegL ls v src out := by
  simp only [storeVReg, storeVRegL, storeVRegG, getLoc_eq_L alloc ls h]
  rfl

def callArgMovesG (lk : VReg → Option Loc) (args : Array VReg) : Array (Loc × Loc) := Id.run do
  let mut ms : Array (Loc × Loc) := Array.emptyWithCapacity (min args.size 7)
  for i in [0:min args.size 7] do
    ms := ms.push (.reg argRegList.toArray[i]!, getLocG lk args[i]!)
  return ms

def callArgMovesL (ls : List (VReg × Loc)) (args : Array VReg) : Array (Loc × Loc) :=
  callArgMovesG (fun x => ls.lookup x) args

theorem callArgMoves_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (args : Array VReg) :
    callArgMoves alloc args = callArgMovesL ls args := by
  unfold callArgMoves callArgMovesL callArgMovesG
  simp only [getLoc_eq_L alloc ls h]
  rfl


def emitStmtL (f : Func) (ls : List (VReg × Loc)) (stmt : Stmt) (cmpCounter : Nat) (out : Array Insn) :
    Array Insn × Nat :=
  emitStmtWith f (getLocL ls) (loadVRegL ls) (storeVRegL ls) (callArgMovesL ls) stmt cmpCounter out

theorem emitStmt_eq_L (f : Func) (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (stmt : Stmt) (cnt : Nat) (out : Array Insn) :
    emitStmt f alloc stmt cnt out = emitStmtL f ls stmt cnt out := by
  unfold emitStmt emitStmtL
  have hGet : getLoc alloc = getLocL ls := funext (getLoc_eq_L alloc ls h)
  have hLoad : loadVReg alloc = loadVRegL ls :=
    funext fun v => funext fun sc => funext fun o => loadVReg_eq_L alloc ls h v sc o
  have hStore : storeVReg alloc = storeVRegL ls :=
    funext fun v => funext fun sr => funext fun o => storeVReg_eq_L alloc ls h v sr o
  have hCall : callArgMoves alloc = callArgMovesL ls :=
    funext (callArgMoves_eq_L alloc ls h)
  rw [hGet, hLoad, hStore, hCall]

def generateFuncCodeL (f : Func) (blocks : Array Block) (ls : List (VReg × Loc)) : Array Insn :=
  let blkPairs : List (BlockId × Block) := (blocks.toList.map (fun b => (b.id, b))).reverse
  generateFuncCodeWith f blocks (getLocL ls) (loadVRegL ls) (storeVRegL ls) (callArgMovesL ls)
    (fun bid => blkPairs.lookup bid)

private theorem array_forIn_insert_blkMap (blocks : Array Block) :
    (forIn (m := Id) blocks ({} : Std.HashMap BlockId Block) fun b r =>
      ForInStep.yield (r.insert b.id b)) =
    blocks.toList.foldl (fun (m : Std.HashMap BlockId Block) b => m.insert b.id b) {} := by
  rw [← Array.forIn_toList]
  have hGen : ∀ (l : List Block) (m : Std.HashMap BlockId Block),
      (forIn (m := Id) l m fun b r => ForInStep.yield (r.insert b.id b)) =
      l.foldl (fun (acc : Std.HashMap BlockId Block) b => acc.insert b.id b) m := by
    intro l
    induction l with
    | nil =>
      intro m
      rfl
    | cons b rest ih =>
      intro m
      rw [List.forIn_cons, List.foldl_cons]
      exact ih (m.insert b.id b)
  exact hGen blocks.toList {}

theorem generateFuncCodeWithAlloc_eq_L (f : Func) (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) :
    generateFuncCodeWithAlloc f alloc = generateFuncCodeL f alloc.orderedBlocks ls := by
  have hDef : generateFuncCodeWithAlloc f alloc =
      let blkMap := (forIn (m := Id) alloc.orderedBlocks ({} : Std.HashMap BlockId Block)
        fun b r => ForInStep.yield (r.insert b.id b))
      generateFuncCodeWith f alloc.orderedBlocks (getLoc alloc) (loadVReg alloc) (storeVReg alloc)
        (callArgMoves alloc) (fun bid => blkMap.get? bid) := rfl
  rw [hDef, array_forIn_insert_blkMap alloc.orderedBlocks]
  unfold generateFuncCodeL
  have hGet : getLoc alloc = getLocL ls := funext (getLoc_eq_L alloc ls h)
  have hLoad : loadVReg alloc = loadVRegL ls :=
    funext fun v => funext fun sc => funext fun o => loadVReg_eq_L alloc ls h v sc o
  have hStore : storeVReg alloc = storeVRegL ls :=
    funext fun v => funext fun sr => funext fun o => storeVReg_eq_L alloc ls h v sr o
  have hCall : callArgMoves alloc = callArgMovesL ls :=
    funext (callArgMoves_eq_L alloc ls h)
  have hBlk : (fun bid => (alloc.orderedBlocks.toList.foldl
      (fun (m : Std.HashMap BlockId Block) b => m.insert b.id b) {}).get? bid) =
      (fun bid => (alloc.orderedBlocks.toList.map (fun b => (b.id, b))).reverse.lookup bid) :=
    funext (foldl_insert_blkMap_get? alloc.orderedBlocks.toList)
  dsimp only
  rw [hGet, hLoad, hStore, hCall, hBlk]

/-! ## 3. List-Backed Mirrors of Machine Validation Checkers -/

/-! The checks read the location of a register through `lk`: the list, or a tree with the same answers. -/

def vregLocValidG (base total : Nat) (lk : VReg → Option Loc) (v : VReg) : Bool :=
  match lk v with
  | some loc => locWellFormed base total loc
  | none => false

def vregLocValidL (base total : Nat) (ls : List (VReg × Loc)) (v : VReg) : Bool :=
  vregLocValidG base total (fun x => ls.lookup x) v

theorem vregLocValid_eq_L (base total : Nat) (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (v : VReg) :
    vregLocValid base total alloc v = vregLocValidL base total ls v := by
  simp only [vregLocValid, vregLocValidL, vregLocValidG, h]
  rfl

theorem vregLocValid_fn_eq_L (base total : Nat) (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) :
    vregLocValid base total alloc = vregLocValidL base total ls :=
  funext (vregLocValid_eq_L base total alloc ls h)

def stmtDstValidG (base total : Nat) (lk : VReg → Option Loc) (s : Stmt) : Bool :=
  s.defRegs.all fun d =>
    match lk d with
    | none => false
    | some loc =>
      locWellFormed base total loc &&
      match s, loc with
      | .constImm _ val, .imm v => v == val
      | _, .imm _ => false
      | _, _ => true

def stmtDstValidL (base total : Nat) (ls : List (VReg × Loc)) (s : Stmt) : Bool :=
  stmtDstValidG base total (fun x => ls.lookup x) s

theorem stmtDstValid_eq_L (base total : Nat) (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (s : Stmt) :
    stmtDstValid base total alloc s = stmtDstValidL base total ls s := by
  unfold stmtDstValid stmtDstValidL stmtDstValidG
  simp only [h]
  rfl

def isNonRegLocG (lk : VReg → Option Loc) (v : VReg) : Bool :=
  match getLocG lk v with
  | .reg _ => false
  | .stack _ | .imm _ => true

def isNonRegLocL (ls : List (VReg × Loc)) (v : VReg) : Bool :=
  isNonRegLocG (fun x => ls.lookup x) v

theorem isNonRegLoc_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (v : VReg) :
    isNonRegLoc alloc v = isNonRegLocL ls v := by
  simp only [isNonRegLoc, isNonRegLocL, isNonRegLocG, getLoc_eq_L alloc ls h]
  rfl

def stmtUsesScratchR5G (lk : VReg → Option Loc) (s : Stmt) : Bool :=
  match s with
  | .binOp _ _ _ r => isNonRegLocG lk r
  | .cmp _ _ _ r => isNonRegLocG lk r
  | .store _ _ _ v => isNonRegLocG lk v
  | .rodataLoad _ d _ _ _ => isNonRegLocG lk d
  | _ => false

def stmtUsesScratchR5L (ls : List (VReg × Loc)) (s : Stmt) : Bool :=
  stmtUsesScratchR5G (fun x => ls.lookup x) s

theorem stmtUsesScratchR5_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (s : Stmt) :
    stmtUsesScratchR5 alloc s = stmtUsesScratchR5L ls s := by
  cases s
  all_goals simp only [stmtUsesScratchR5, stmtUsesScratchR5L, stmtUsesScratchR5G, isNonRegLoc_eq_L alloc ls h]
  all_goals rfl

def stmtRegSafetyG (lk : VReg → Option Loc) (s : Stmt) (liveAfter : List VReg) : Bool :=
  let r5Ok : Bool :=
    if stmtUsesScratchR5G lk s then
      let operandsOk : Bool :=
        match s with
        | .binOp _ d l _ => getLocG lk l != .reg Reg.r5 && getLocG lk d != .reg Reg.r5
        | .cmp _ d l _ => getLocG lk l != .reg Reg.r5 && getLocG lk d != .reg Reg.r5
        | .store _ b _ _ => getLocG lk b != .reg Reg.r5
        | _ => true
      operandsOk && liveAfter.all (fun u => s.defRegs.contains u || getLocG lk u != .reg Reg.r5)
    else true
  let callOk : Bool :=
    if s.isCallLike then
      liveAfter.all (fun u => s.defRegs.contains u || locPreservedAcrossCall s.callArgCount (getLocG lk u))
    else true
  r5Ok && callOk

def stmtRegSafetyL (ls : List (VReg × Loc)) (s : Stmt) (liveAfter : List VReg) : Bool :=
  stmtRegSafetyG (fun x => ls.lookup x) s liveAfter

theorem stmtRegSafety_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (s : Stmt) (la : List VReg) :
    stmtRegSafety alloc s la = stmtRegSafetyL ls s la := by
  unfold stmtRegSafety stmtRegSafetyL stmtRegSafetyG
  simp only [stmtUsesScratchR5_eq_L alloc ls h, getLoc_eq_L alloc ls h]
  rfl

def pairwiseDisjointLocsG (lk : VReg → Option Loc) : List VReg → Bool
  | [] => true
  | v :: rest =>
    rest.all (fun u => u == v || !locsConflict (getLocG lk v) (getLocG lk u)) &&
    pairwiseDisjointLocsG lk rest

def pairwiseDisjointLocsL (ls : List (VReg × Loc)) (vs : List VReg) : Bool :=
  pairwiseDisjointLocsG (fun x => ls.lookup x) vs

theorem pairwiseDisjointLocs_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (vs : List VReg) :
    pairwiseDisjointLocs alloc vs = pairwiseDisjointLocsL ls vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [pairwiseDisjointLocs, pairwiseDisjointLocsL, pairwiseDisjointLocsG, getLoc_eq_L alloc ls h, ih]
    rfl

def checkStmtsBackwardG (base total : Nat) (lk : VReg → Option Loc)
    (revStmts : List Stmt) (liveAfter : List VReg) : Option (List VReg) :=
  match revStmts with
  | [] => some liveAfter
  | s :: rest =>
    let dstOk := stmtDstValidG base total lk s
    let usesOk := s.usedRegs.toList.all (vregLocValidG base total lk)
    let regOk := stmtRegSafetyG lk s liveAfter
    let interfOk :=
      s.defRegs.all fun d =>
        liveAfter.all (fun u => u == d || !locsConflict (getLocG lk d) (getLocG lk u))
    if dstOk && usesOk && regOk && interfOk then
      let liveBefore :=
        (liveAfter.filter (fun u => !s.defRegs.contains u)) ++
        (s.usedRegs.toList.filter (fun u => !liveAfter.contains u || s.defRegs.contains u))
      checkStmtsBackwardG base total lk rest liveBefore
    else none

def checkStmtsBackwardL (base total : Nat) (ls : List (VReg × Loc))
    (revStmts : List Stmt) (liveAfter : List VReg) : Option (List VReg) :=
  checkStmtsBackwardG base total (fun x => ls.lookup x) revStmts liveAfter

theorem checkStmtsBackward_eq_L (base total : Nat) (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (ss : List Stmt) (la : List VReg) :
    checkStmtsBackward base total alloc ss la = checkStmtsBackwardL base total ls ss la := by
  induction ss generalizing la with
  | nil => rfl
  | cons s rest ih =>
    unfold checkStmtsBackward checkStmtsBackwardL checkStmtsBackwardG
    simp only [stmtDstValid_eq_L base total alloc ls h, vregLocValid_fn_eq_L base total alloc ls h,
      stmtRegSafety_eq_L alloc ls h, getLoc_eq_L alloc ls h, ih]
    rfl

def checkAllocCertG (f : Func) (orderedBlocks : Array Block) (totalStack : Nat)
    (lk : VReg → Option Loc) (lIn lOut : BlockId → List VReg) (find : BlockId → Option Block)
    (mem : List VReg → VReg → Bool) : Bool :=
  let blocks := orderedBlocks.toList
  let baseAligned := alignedBaseStack f.stackAllocBytes
  (baseAligned ≤ totalStack) &&
  (totalStack ≤ 4096) &&
  checkBlocksStackBounds baseAligned blocks &&
  (orderedBlocks[0]?.map (·.id) == some 0) &&
  checkBlocksCFG f.params blocks &&
  (f.params.toList.all fun p =>
    vregLocValidG baseAligned totalStack lk p &&
    match getLocG lk p with | .imm _ => false | _ => true) &&
  pairwiseDisjointLocsG lk f.params.toList &&
  blocks.all fun blk =>
    let bIn := lIn blk.id
    let bOut := lOut blk.id
    let paramsOk :=
      blk.params.toList.all (fun bp =>
        vregLocValidG baseAligned totalStack lk bp &&
        (match getLocG lk bp with | .imm _ => false | _ => true) &&
        bIn.all (fun v => blk.params.contains v || !locsConflict (getLocG lk bp) (getLocG lk v))) &&
      pairwiseDisjointLocsG lk blk.params.toList
    let edgesOk :=
      blk.term.edges.all fun (tgtId, args) =>
        match find tgtId with
        | none => false
        | some tb =>
          let tIn := lIn tgtId
          let passthroughOk := tIn.all (fun v => tb.params.contains v || mem bOut v)
          let argsOk := args.toList.all (fun a => mem bOut a && vregLocValidG baseAligned totalStack lk a)
          let edgeMemTmpOk :=
            let pairs := List.zip tb.params.toList args.toList
            if pairs.any (fun (p, a) => moveUsesMemTmpR5 (getLocG lk p) (getLocG lk a)) then
              bOut.all (fun v => getLocG lk v != .reg Reg.r5) &&
              tb.params.toList.all (fun p => getLocG lk p != .reg Reg.r5)
            else true
          passthroughOk && argsOk && edgeMemTmpOk
    let termUsesOk := blk.term.directUses.all (vregLocValidG baseAligned totalStack lk)
    let termR5Ok :=
      match blk.term with
      | .brCmp _ l r _ _ _ _ =>
        if isNonRegLocG lk r then
          getLocG lk l != .reg Reg.r5 &&
          bOut.all (fun u => getLocG lk u != .reg Reg.r5)
        else true
      | _ => true
    let liveAtTerm := bOut ++ blk.term.directUses.filter (fun u => !mem bOut u)
    let stmtsOk :=
      match checkStmtsBackwardG baseAligned totalStack lk blk.stmts.toList.reverse liveAtTerm with
      | none => false
      | some liveBefore =>
        liveBefore.all fun v =>
          blk.params.contains v || (blk.id == 0 && f.params.contains v) || mem bIn v
    paramsOk && edgesOk && termUsesOk && termR5Ok && stmtsOk

def checkAllocCertL (f : Func) (orderedBlocks : Array Block) (totalStack : Nat)
    (ls : List (VReg × Loc)) (inCert outCert : List (BlockId × List VReg)) : Bool :=
  checkAllocCertG f orderedBlocks totalStack (fun x => ls.lookup x) (lookupLive inCert) (lookupLive outCert)
    (findBlock? orderedBlocks.toList) (fun l v => l.contains v)

theorem checkAllocCert_eq_L (f : Func) (alloc : AllocResult) (ls : List (VReg × Loc))
    (inCert outCert : List (BlockId × List VReg))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) :
    checkAllocCert f alloc inCert outCert =
      checkAllocCertL f alloc.orderedBlocks alloc.totalStackBytes ls inCert outCert := by
  unfold checkAllocCert checkAllocCertWith checkAllocCertL checkAllocCertG
  simp only [vregLocValid_eq_L _ _ alloc ls h, vregLocValid_fn_eq_L _ _ alloc ls h,
    getLoc_eq_L alloc ls h, pairwiseDisjointLocs_eq_L alloc ls h, isNonRegLoc_eq_L alloc ls h,
    checkStmtsBackward_eq_L _ _ alloc ls h]
  rfl

/-- `blocksLookupEquiv` with the two lookups given. -/
def blocksLookupEquivAt (find1 find2 : BlockId → Option Block) (bs1 bs2 : List Block) : Bool :=
  bs1.length == bs2.length &&
  bs1.all (fun b => find2 b.id == some b) &&
  bs2.all (fun b => find1 b.id == some b)

def validateFuncRefinementFullG (helpers : List Func) (f : Func)
    (orderedBlocks : Array Block) (totalStack : Nat) (lk : VReg → Option Loc)
    (lIn lOut : BlockId → List VReg) (findOb findFunc : BlockId → Option Block) (mem : List VReg → VReg → Bool) : Bool :=
  let baseAligned := alignedBaseStack f.stackAllocBytes
  (f.params.size ≤ 7) &&
  checkAllocCertG f orderedBlocks totalStack lk lIn lOut findOb mem &&
  (orderedBlocks[0]?.map (·.id) == some 0) &&
  blocksLookupEquivAt findFunc findOb f.blocks.toList orderedBlocks.toList &&
  (match findOb 0 with
   | some b0 => b0.params.isEmpty && (lIn 0).all (fun v => f.params.contains v)
   | none => false) &&
  orderedBlocks.toList.all fun blk =>
    let bIn := lIn blk.id
    let bOut := lOut blk.id
    bIn.all (vregLocValidG baseAligned totalStack lk) &&
    bOut.all (vregLocValidG baseAligned totalStack lk) &&
    blk.term.edges.all (fun (tgt, _) => tgt != 0) &&
    blk.stmts.toList.all fun s =>
      match s with
      | .syscall _ _ args => args.size ≤ 5
      | .call _ lbl args =>
        args.size ≤ 7 &&
        match findHelper? helpers lbl with
        | some hf => args.size == hf.params.size
        | none => false
      | _ => true

def validateFuncRefinementFullL (helpers : List Func) (f : Func)
    (orderedBlocks : Array Block) (totalStack : Nat) (ls : List (VReg × Loc))
    (inCert outCert : List (BlockId × List VReg)) : Bool :=
  validateFuncRefinementFullG helpers f orderedBlocks totalStack (fun x => ls.lookup x) (lookupLive inCert) (lookupLive outCert)
    (findBlock? orderedBlocks.toList) (findBlock? f.blocks.toList) (fun l v => l.contains v)

theorem validateFuncRefinementFull_eq_L (helpers : List Func) (f : Func) (alloc : AllocResult)
    (ls : List (VReg × Loc)) (inCert outCert : List (BlockId × List VReg))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) :
    validateFuncRefinementFull helpers f alloc inCert outCert =
      validateFuncRefinementFullL helpers f alloc.orderedBlocks alloc.totalStackBytes ls inCert outCert := by
  unfold validateFuncRefinementFull validateFuncRefinementFullWith validateFuncRefinementFullL
    validateFuncRefinementFullG
  simp only [checkAllocCert_eq_L f alloc ls inCert outCert h, vregLocValid_fn_eq_L _ _ alloc ls h]
  rfl

def stmtCodeL (f : Func) (ls : List (VReg × Loc)) (s : Stmt) (c : Nat) : List Insn :=
  (emitStmtL f ls s c #[]).1.toList

theorem stmtCode_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (s : Stmt) (c : Nat) :
    stmtCode fc s c = stmtCodeL fc.func ls s c := by
  simp only [stmtCode, stmtCodeL, emitStmt_eq_L fc.func fc.alloc ls h]

def stmtsCodeL (f : Func) (ls : List (VReg × Loc)) : List Stmt → Nat → List Insn
  | [], _ => []
  | s :: rest, c => stmtCodeL f ls s c ++ stmtsCodeL f ls rest (emitStmtL f ls s c #[]).2

theorem stmtsCode_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (ss : List Stmt) (c : Nat) :
    stmtsCode fc ss c = stmtsCodeL fc.func ls ss c := by
  induction ss generalizing c with
  | nil => rfl
  | cons s rest ih =>
    simp only [stmtsCode, stmtsCodeL, stmtCode_eq_L fc ls h, emitStmt_eq_L fc.func fc.alloc ls h, ih]

def blockCodeL (f : Func) (ls : List (VReg × Loc)) (b : Block) (cnt : Nat) : List Insn :=
  stmtsCodeL f ls b.stmts.toList cnt

theorem blockCode_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (b : Block) (cnt : Nat) :
    blockCode fc b cnt = blockCodeL fc.func ls b cnt :=
  stmtsCode_eq_L fc ls h b.stmts.toList cnt

def stmtGenL (base total : Nat) (ls : List (VReg × Loc)) (s : Stmt) (la : List VReg) : Bool :=
  stmtDstValidL base total ls s &&
  s.usedRegs.toList.all (vregLocValidL base total ls) &&
  stmtRegSafetyL ls s la &&
  la.all (vregLocValidL base total ls) &&
  s.defRegs.all (fun d => la.all (fun u => u == d || !locsConflict (getLocL ls d) (getLocL ls u)))

theorem stmtGen_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (s : Stmt) (la : List VReg) :
    stmtGen fc s la = stmtGenL (fcBase fc) (fcTotal fc) ls s la := by
  unfold stmtGen stmtGenL
  simp only [stmtDstValid_eq_L _ _ fc.alloc ls h, vregLocValid_fn_eq_L _ _ fc.alloc ls h,
    stmtRegSafety_eq_L fc.alloc ls h, getLoc_eq_L fc.alloc ls h]

def stmtKindL (f : Func) (ls : List (VReg × Loc)) (s : Stmt) (la : List VReg) : Bool :=
  match s with
  | .cmp _ _ l r => (liveBeforeStmt s la).contains l && (liveBeforeStmt s la).contains r
  | .syscall .. => false
  | .call .. => false
  | .callTagWord .. => false
  | .rodataLoad .. => (stmtCodeL f ls s 0).all insnTF
  | .binOp op _ _ _ =>
    isStraightIRStmt s && stmtImmWellFormed s && (op.mayTrap || (stmtCodeL f ls s 0).all insnTF)
  | _ => isStraightIRStmt s && stmtImmWellFormed s && (stmtCodeL f ls s 0).all insnTF

theorem stmtKind_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (s : Stmt) (la : List VReg) :
    stmtKind fc s la = stmtKindL fc.func ls s la := by
  cases s
  all_goals simp only [stmtKind, stmtKindL, stmtCode_eq_L fc ls h]

def stmtOkL (f : Func) (total : Nat) (ls : List (VReg × Loc)) (s : Stmt) (la : List VReg) : Bool :=
  stmtGenL (alignedBaseStack f.stackAllocBytes) total ls s la && stmtKindL f ls s la

theorem stmtOk_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (s : Stmt) (la : List VReg) :
    stmtOk fc s la = stmtOkL fc.func fc.alloc.totalStackBytes ls s la := by
  simp only [stmtOk, stmtOkL, stmtGen_eq_L fc ls h, stmtKind_eq_L fc ls h, fcBase, fcTotal]

def liveOkBL (nargs : Nat) (ls : List (VReg × Loc)) (base total : Nat) (liveAfter : List VReg)
    (d? : Option VReg) : Bool :=
  liveAfter.all fun u =>
    vregLocValidL base total ls u && (some u == d? || locPreservedAcrossCall nargs (getLocL ls u))

theorem liveOkB_eq_L (nargs : Nat) (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (base total : Nat) (la : List VReg) (d? : Option VReg) :
    liveOkB nargs alloc base total la d? = liveOkBL nargs ls base total la d? := by
  unfold liveOkB liveOkBL
  simp only [vregLocValid_eq_L base total alloc ls h, getLoc_eq_L alloc ls h]

def tagWordLiveOkBL (nargs : Nat) (ls : List (VReg × Loc)) (base total : Nat)
    (liveAfter : List VReg) (t w : VReg) : Bool :=
  liveAfter.all fun u =>
    vregLocValidL base total ls u &&
      (u == t || u == w || locPreservedAcrossCall nargs (getLocL ls u))

theorem tagWordLiveOkB_eq_L (nargs : Nat) (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (base total : Nat) (la : List VReg) (t w : VReg) :
    tagWordLiveOkB nargs alloc base total la t w = tagWordLiveOkBL nargs ls base total la t w := by
  unfold tagWordLiveOkB tagWordLiveOkBL
  simp only [vregLocValid_eq_L base total alloc ls h, getLoc_eq_L alloc ls h]

def dstOkBL (ls : List (VReg × Loc)) (base total : Nat) (liveAfter : List VReg)
    (d? : Option VReg) : Bool :=
  match d? with
  | none => true
  | some d =>
    vregLocValidL base total ls d &&
    (match getLocL ls d with
     | .imm _ => false
     | _ => true) &&
    liveAfter.all fun u => u == d || !locsConflict (getLocL ls d) (getLocL ls u)

theorem dstOkB_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (base total : Nat) (la : List VReg) (d? : Option VReg) :
    dstOkB alloc base total la d? = dstOkBL ls base total la d? := by
  unfold dstOkB dstOkBL
  cases d?
  · rfl
  · simp only [vregLocValid_eq_L base total alloc ls h, getLoc_eq_L alloc ls h]
    rfl

def checkCallRefinementAtL (p : Program) (base total : Nat) (ls : List (VReg × Loc))
    (liveAfter : List VReg) (s : Stmt) : Bool :=
  match s with
  | .syscall d? sym args =>
    emittedSyscallArity? sym == some args.size && decide (args.size ≤ 5) &&
    args.toList.all (vregLocValidL base total ls) &&
    liveOkBL args.size ls base total liveAfter d? &&
    dstOkBL ls base total liveAfter d?
  | .call d? tgt args =>
    decide (args.size ≤ 7) &&
    (match findHelper? p.helpers.toList tgt with
     | some hf => args.size == hf.params.size
     | none => false) &&
    args.toList.all (vregLocValidL base total ls) &&
    liveOkBL args.size ls base total liveAfter d? &&
    dstOkBL ls base total liveAfter d?
  | .callTagWord t w tgt args =>
    decide (args.size ≤ 7) && decide (t ≠ w) &&
    (match findHelper? p.helpers.toList tgt with
     | some hf => args.size == hf.params.size
     | none => false) &&
    args.toList.all (vregLocValidL base total ls) &&
    tagWordLiveOkBL args.size ls base total liveAfter t w &&
    dstOkBL ls base total liveAfter (some t) &&
    dstOkBL ls base total liveAfter (some w)
  | _ => false

theorem checkCallRefinementAt_eq_L (p : Program) (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (la : List VReg) (s : Stmt) :
    checkCallRefinementAt p fc la s =
      checkCallRefinementAtL p (callBase fc) (callTotal fc) ls la s := by
  cases s
  all_goals simp only [checkCallRefinementAt, checkCallRefinementAtL, checkTagWordCallAt,
    tagWordLiveOkB_eq_L _ fc.alloc ls h,
    vregLocValid_fn_eq_L _ _ fc.alloc ls h, liveOkB_eq_L _ fc.alloc ls h, dstOkB_eq_L fc.alloc ls h]
  all_goals try rfl

def callLiveAftersL (orderedBlocks : Array Block) (outCert : List (BlockId × List VReg))
    (s : Stmt) : List (List VReg) :=
  orderedBlocks.toList.flatMap fun blk =>
    let bOut := lookupLive outCert blk.id
    liveAftersIn s blk.stmts.toList.reverse
      (bOut ++ blk.term.directUses.filter (fun u => !bOut.contains u))

def checkCallRefinementL (p : Program) (base total : Nat) (orderedBlocks : Array Block)
    (outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc)) (s : Stmt) : Bool :=
  let las := callLiveAftersL orderedBlocks outCert s
  !las.isEmpty && las.all (checkCallRefinementAtL p base total ls · s)

theorem checkCallRefinement_eq_L (p : Program) (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (s : Stmt) :
    checkCallRefinement p fc s =
      checkCallRefinementL p (callBase fc) (callTotal fc) fc.alloc.orderedBlocks fc.outCert ls s := by
  unfold checkCallRefinement checkCallRefinementL callLiveAfters callLiveAftersL
  simp only [checkCallRefinementAt_eq_L p fc ls h]

def checkStatementL (p : Program) (f : Func) (orderedBlocks : Array Block) (total : Nat)
    (outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc)) (s : Stmt) (la : List VReg) : Bool :=
  let base := alignedBaseStack f.stackAllocBytes
  if callLike s then
    checkCallRefinementL p base total orderedBlocks outCert ls s &&
    checkCallRefinementAtL p base total ls la s
  else stmtOkL f total ls s la

theorem checkStatement_eq_L (p : Program) (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (s : Stmt) (la : List VReg) :
    checkStatement p fc s la =
      checkStatementL p fc.func fc.alloc.orderedBlocks fc.alloc.totalStackBytes fc.outCert ls s la := by
  unfold checkStatement checkStatementL
  simp only [checkCallRefinement_eq_L p fc ls h, checkCallRefinementAt_eq_L p fc ls h,
    stmtOk_eq_L fc ls h, callBase, callTotal]

def checkBodyWithCallsL (p : Program) (f : Func) (orderedBlocks : Array Block) (total : Nat)
    (outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc)) :
    List Stmt → List VReg → Option (List VReg)
  | [], live => some live
  | s :: rest, live =>
    match checkBodyWithCallsL p f orderedBlocks total outCert ls rest live with
    | none => none
    | some mid =>
      if checkStatementL p f orderedBlocks total outCert ls s mid then
        some (liveBeforeStmt s mid)
      else none

theorem checkBodyWithCalls_eq_L (p : Program) (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (ss : List Stmt) (live : List VReg) :
    checkBodyWithCalls p fc ss live =
      checkBodyWithCallsL p fc.func fc.alloc.orderedBlocks fc.alloc.totalStackBytes fc.outCert ls ss live := by
  induction ss generalizing live with
  | nil => rfl
  | cons s rest ih =>
    unfold checkBodyWithCalls checkBodyWithCallsL
    rw [ih]
    cases checkBodyWithCallsL p fc.func fc.alloc.orderedBlocks fc.alloc.totalStackBytes fc.outCert ls rest live
    · rfl
    · simp only [checkStatement_eq_L p fc ls h]

def checkBlockWithCallsL (p : Program) (f : Func) (orderedBlocks : Array Block) (total : Nat)
    (outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc)) (b : Block) : Bool :=
  let bOut := lookupLive outCert b.id ++
    b.term.directUses.filter (fun u => !(lookupLive outCert b.id).contains u)
  bOut.all (vregLocValidL (alignedBaseStack f.stackAllocBytes) total ls) &&
  (checkBodyWithCallsL p f orderedBlocks total outCert ls b.stmts.toList bOut).isSome

theorem checkBlockWithCalls_eq_L (p : Program) (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (b : Block) :
    checkBlockWithCalls p fc b =
      checkBlockWithCallsL p fc.func fc.alloc.orderedBlocks fc.alloc.totalStackBytes fc.outCert ls b := by
  unfold checkBlockWithCalls checkBlockWithCallsL blockLiveOut
  simp only [vregLocValid_fn_eq_L _ _ fc.alloc ls h, checkBodyWithCalls_eq_L p fc ls h, fcBase, fcTotal]


end LeanSVM.Compiler.MachineReplayFast
