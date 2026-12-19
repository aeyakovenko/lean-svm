/-
  LeanSVM.Compiler.MachineReplayFast:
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

/-- Exact `getD` equation for `buildLocMap`. -/
theorem buildLocMap_getD (ls : List (VReg × Loc)) (v : VReg) (d : Loc) :
    (buildLocMap ls).getD v d = (ls.reverse.lookup v).getD d := by
  rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, buildLocMap_get?]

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
  let checkCalls (f : Func) : Bool :=
    f.blocks.toList.all fun blk =>
      blk.stmts.toList.all fun s =>
        match s with
        | .call _ lbl _ => validCallLabel lbl
        | _             => true
  let noUnreach (f : Func) : Bool :=
    f.blocks.toList.all fun blk => match blk.term with | .unreach => false | _ => true
  prog.entry.isEntry &&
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

def loadVRegL (ls : List (VReg × Loc)) (v : VReg) (scratch : Reg) (out : Array Insn) :
    Reg × Array Insn :=
  match getLocL ls v with
  | .reg r => (r, out)
  | .stack off => (scratch, out.push (.ldx .b8 scratch Reg.r10 off))
  | .imm val => (scratch, emitConst64 scratch val out)

theorem loadVReg_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (v : VReg) (scratch : Reg) (out : Array Insn) :
    loadVReg alloc v scratch out = loadVRegL ls v scratch out := by
  simp only [loadVReg, loadVRegL, getLoc_eq_L alloc ls h]
  rfl

def storeVRegL (ls : List (VReg × Loc)) (v : VReg) (src : Reg) (out : Array Insn) : Array Insn :=
  match getLocL ls v with
  | .reg r => if r == src then out else out.push (.alu64Reg .mov r src)
  | .stack off => out.push (.stx .b8 Reg.r10 src off)
  | .imm _ => out

theorem storeVReg_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (v : VReg) (src : Reg) (out : Array Insn) :
    storeVReg alloc v src out = storeVRegL ls v src out := by
  simp only [storeVReg, storeVRegL, getLoc_eq_L alloc ls h]
  rfl

def callArgMovesL (ls : List (VReg × Loc)) (args : Array VReg) : Array (Loc × Loc) := Id.run do
  let mut ms : Array (Loc × Loc) := Array.emptyWithCapacity (min args.size 5)
  for i in [0:min args.size 5] do
    ms := ms.push (.reg (#[Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5] : Array Reg)[i]!, getLocL ls args[i]!)
  return ms

theorem callArgMoves_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (args : Array VReg) :
    callArgMoves alloc args = callArgMovesL ls args := by
  unfold callArgMoves callArgMovesL
  simp only [getLoc_eq_L alloc ls h]

def emitStmtL (f : Func) (ls : List (VReg × Loc)) (stmt : Stmt) (cmpCounter : Nat) (out : Array Insn) :
    Array Insn × Nat :=
  match stmt with
  | .constImm dst val =>
    match getLocL ls dst with
    | .reg dr => (emitConst64 dr val out, cmpCounter)
    | .stack off =>
      match fitsInt32 val with
      | some i32 => (out.push (.stImm .b8 Reg.r10 off i32), cmpCounter)
      | none =>
        let o1 := emitConst64 Reg.r0 val out
        (o1.push (.stx .b8 Reg.r10 Reg.r0 off), cmpCounter)
    | .imm _ => (out, cmpCounter)
  | .constRodata dst roOff =>
    match getLocL ls dst with
    | .reg dr => (out.push (.lddwRodata dr roOff), cmpCounter)
    | .stack off =>
      (out.push (.lddwRodata Reg.r0 roOff) |>.push (.stx .b8 Reg.r10 Reg.r0 off), cmpCounter)
    | .imm _ => (out, cmpCounter)
  | .mov dst src =>
    match getLocL ls dst with
    | .reg dr =>
      let (sr, o1) := loadVRegL ls src dr out
      (if dr == sr then o1 else o1.push (.alu64Reg .mov dr sr), cmpCounter)
    | _ =>
      let (sr, o1) := loadVRegL ls src Reg.r0 out
      (storeVRegL ls dst sr o1, cmpCounter)
  | .neg64 dst src =>
    match getLocL ls dst with
    | .reg dr =>
      let (sr, o1) := loadVRegL ls src dr out
      let o2 := if dr == sr then o1 else o1.push (.alu64Reg .mov dr sr)
      (o2.push (.neg64 dr), cmpCounter)
    | .stack off =>
      let (sr, o1) := loadVRegL ls src Reg.r0 out
      let o2 := if sr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 sr)
      (o2.push (.neg64 Reg.r0) |>.push (.stx .b8 Reg.r10 Reg.r0 off), cmpCounter)
    | .imm _ => (out, cmpCounter)
  | .binImm op dst lhs imm =>
    let (effOp, effImm) :=
      if op == .sub64 && imm.toInt != -2147483648 then
        (.add64, Int32.ofInt (-imm.toInt))
      else if op == .sub32 then
        (.add32, Int32.ofInt (-imm.toInt))
      else
        (op, op.maskShiftImm imm)
    let emitAlu (d : Reg) (acc : Array Insn) : Array Insn :=
      if op == .sub64 && imm.toInt == -2147483648 then
        (acc.push (.alu64Imm .add d 1073741824)).push (.alu64Imm .add d 1073741824)
      else if effOp.is32 then
        let acc1 := acc.push (.alu32Imm effOp.toAluOp d effImm)
        if effOp.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov d d) else acc1
      else acc.push (.alu64Imm effOp.toAluOp d effImm)
    match getLocL ls dst with
    | .reg dr =>
      let (lr, o1) := loadVRegL ls lhs dr out
      let o2 := if dr == lr then o1 else o1.push (.alu64Reg .mov dr lr)
      (emitAlu dr o2, cmpCounter)
    | .stack off =>
      let (lr, o1) := loadVRegL ls lhs Reg.r0 out
      let o2 := if lr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 lr)
      (emitAlu Reg.r0 o2 |>.push (.stx .b8 Reg.r10 Reg.r0 off), cmpCounter)
    | .imm _ => (out, cmpCounter)
  | .binOp op dst lhs rhs =>
    let lhsScratch : Reg :=
      match getLocL ls dst with
      | .reg dr => if getLocL ls rhs != .reg dr then dr else Reg.r0
      | _ => Reg.r0
    let (lr, o1) := loadVRegL ls lhs lhsScratch out
    let (rr, o2) := loadVRegL ls rhs Reg.r5 o1
    let emitAlu (d s : Reg) (acc : Array Insn) : Array Insn :=
      if op.is32 then
        let acc1 := acc.push (.alu32Reg op.toAluOp d s)
        if op.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov d d) else acc1
      else acc.push (.alu64Reg op.toAluOp d s)
    match getLocL ls dst with
    | .reg dr =>
      if dr == lr then
        (emitAlu dr rr o2, cmpCounter)
      else if dr == rr then
        if op.isCommutative then
          (emitAlu dr lr o2, cmpCounter)
        else
          let o3 := o2.push (.alu64Reg .mov Reg.r0 lr)
          let o4 := emitAlu Reg.r0 rr o3
          (o4.push (.alu64Reg .mov dr Reg.r0), cmpCounter)
      else
        let o3 := o2.push (.alu64Reg .mov dr lr)
        (emitAlu dr rr o3, cmpCounter)
    | .stack off =>
      let o3 := if lr == Reg.r0 then o2 else o2.push (.alu64Reg .mov Reg.r0 lr)
      let o4 := emitAlu Reg.r0 rr o3
      (o4.push (.stx .b8 Reg.r10 Reg.r0 off), cmpCounter)
    | .imm _ => (out, cmpCounter)
  | .cmp op dst lhs rhs =>
    let (lr, o1) := loadVRegL ls lhs Reg.r0 out
    let (rr, o2) := loadVRegL ls rhs Reg.r5 o1
    let doneLbl := s!"{f.labelPrefix}_cmp_{cmpCounter}"
    let targetReg :=
      match getLocL ls dst with
      | .reg dr => if dr != lr && dr != rr then dr else Reg.r0
      | .stack _ | .imm _ => Reg.r0
    let o3 :=
      if targetReg != lr && targetReg != rr then
        o2
          |>.push (.alu64Imm .mov targetReg 1)
          |>.push (.jccReg op.toJmpCond lr rr doneLbl)
          |>.push (.alu64Imm .mov targetReg 0)
          |>.push (.label doneLbl)
      else
        let trueLbl := s!"{f.labelPrefix}_cmpt_{cmpCounter}"
        o2
          |>.push (.jccReg op.toJmpCond lr rr trueLbl)
          |>.push (.alu64Imm .mov targetReg 0)
          |>.push (.ja doneLbl)
          |>.push (.label trueLbl)
          |>.push (.alu64Imm .mov targetReg 1)
          |>.push (.label doneLbl)
    (storeVRegL ls dst targetReg o3, cmpCounter + 1)
  | .load sz dst base off =>
    match getLocL ls dst with
    | .reg dr =>
      let (br, o1) := loadVRegL ls base dr out
      (o1.push (.ldx sz dr br off), cmpCounter)
    | .stack soff =>
      let (br, o1) := loadVRegL ls base Reg.r0 out
      (o1.push (.ldx sz Reg.r0 br off) |>.push (.stx .b8 Reg.r10 Reg.r0 soff), cmpCounter)
    | .imm _ => (out, cmpCounter)
  | .store sz base off val =>
    let (br, o1) := loadVRegL ls base Reg.r0 out
    let (vr, o2) := loadVRegL ls val Reg.r5 o1
    (o2.push (.stx sz br vr off), cmpCounter)
  | .storeImm sz base off imm =>
    let (br, o1) := loadVRegL ls base Reg.r0 out
    (o1.push (.stImm sz br off imm), cmpCounter)
  | .loadStack sz dst off =>
    match getLocL ls dst with
    | .reg dr => (out.push (.ldx sz dr Reg.r10 off), cmpCounter)
    | .stack soff =>
      (out.push (.ldx sz Reg.r0 Reg.r10 off) |>.push (.stx .b8 Reg.r10 Reg.r0 soff), cmpCounter)
    | .imm _ => (out, cmpCounter)
  | .storeStack sz off val =>
    let (vr, o1) := loadVRegL ls val Reg.r0 out
    (o1.push (.stx sz Reg.r10 vr off), cmpCounter)
  | .storeStackImm sz off imm =>
    (out.push (.stImm sz Reg.r10 off imm), cmpCounter)
  | .stackAddr dst stackOff =>
    match getLocL ls dst with
    | .reg dr =>
      (out.push (.alu64Reg .mov dr Reg.r10) |>.push (.alu64Imm .add dr (Int32.ofInt stackOff.toInt)), cmpCounter)
    | .stack soff =>
      (out.push (.alu64Reg .mov Reg.r0 Reg.r10)
        |>.push (.alu64Imm .add Reg.r0 (Int32.ofInt stackOff.toInt))
        |>.push (.stx .b8 Reg.r10 Reg.r0 soff), cmpCounter)
    | .imm _ => (out, cmpCounter)
  | .syscall dst? sym args =>
    let o1 := emitParallelLocMoves (callArgMovesL ls args) Reg.r0 Reg.r5 out
    let o2 := o1.push (.callSyscall sym)
    let o3 :=
      match dst? with
      | some d => storeVRegL ls d Reg.r0 o2
      | none => o2
    (o3, cmpCounter)
  | .call dst? fnLabel args =>
    let o1 := emitParallelLocMoves (callArgMovesL ls args) Reg.r0 Reg.r5 out
    let o2 := o1.push (.callLocal fnLabel)
    let o3 :=
      match dst? with
      | some d => storeVRegL ls d Reg.r0 o2
      | none => o2
    (o3, cmpCounter)
  | .rodataLoad sz dst idx roOff _ =>
    match getLocL ls dst with
    | .reg dr =>
      let (ir, o1) := loadVRegL ls idx dr out
      let o2 := if dr == ir then o1 else o1.push (.alu64Reg .mov dr ir)
      let o3 := (emitRodataScale sz dr o2).push (.lddwRodata Reg.r0 roOff)
      (o3.push (.alu64Reg .add dr Reg.r0) |>.push (.ldx sz dr dr 0), cmpCounter)
    | .stack soff =>
      let (ir, o1) := loadVRegL ls idx Reg.r0 out
      let o2 := if ir == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 ir)
      let o3 := (emitRodataScale sz Reg.r0 o2).push (.lddwRodata Reg.r5 roOff)
      (o3.push (.alu64Reg .add Reg.r0 Reg.r5) |>.push (.ldx sz Reg.r0 Reg.r0 0)
        |>.push (.stx .b8 Reg.r10 Reg.r0 soff), cmpCounter)
    | .imm _ => (out, cmpCounter)

theorem emitStmt_eq_L (f : Func) (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (stmt : Stmt) (cnt : Nat) (out : Array Insn) :
    emitStmt f alloc stmt cnt out = emitStmtL f ls stmt cnt out := by
  cases stmt
  all_goals simp only [emitStmt, emitStmtL, getLoc_eq_L alloc ls h, loadVReg_eq_L alloc ls h,
    storeVReg_eq_L alloc ls h, callArgMoves_eq_L alloc ls h]
  all_goals rfl

def isNoopEdgeL (ls : List (VReg × Loc)) (blkPairs : List (BlockId × Block))
    (target : BlockId) (args : Array VReg) : Bool :=
  match blkPairs.lookup target with
  | none => true
  | some tgtBlk => Id.run do
    let n := min tgtBlk.params.size args.size
    for i in [0:n] do
      if getLocL ls tgtBlk.params[i]! != getLocL ls args[i]! then
        return false
    return true

def emitEdgeMovesL (ls : List (VReg × Loc)) (blkPairs : List (BlockId × Block))
    (target : BlockId) (args : Array VReg) (out : Array Insn) : Array Insn :=
  match blkPairs.lookup target with
  | none => out
  | some tgtBlk =>
    let n := min tgtBlk.params.size args.size
    if n == 0 then out
    else Id.run do
      let mut moves : Array (Loc × Loc) := Array.emptyWithCapacity n
      for i in [0:n] do
        moves := moves.push (getLocL ls tgtBlk.params[i]!, getLocL ls args[i]!)
      return emitParallelLocMoves moves Reg.r0 Reg.r5 out

private def isNoopEdgeOrig (alloc : AllocResult) (blkMap : Std.HashMap BlockId Block)
    (target : BlockId) (args : Array VReg) : Bool :=
  match blkMap.get? target with
  | none => true
  | some tgtBlk => Id.run do
    let n := min tgtBlk.params.size args.size
    for i in [0:n] do
      if getLoc alloc tgtBlk.params[i]! != getLoc alloc args[i]! then
        return false
    return true

private def emitEdgeMovesOrig (alloc : AllocResult) (blkMap : Std.HashMap BlockId Block)
    (target : BlockId) (args : Array VReg) (out : Array Insn) : Array Insn :=
  match blkMap.get? target with
  | none => out
  | some tgtBlk =>
    let n := min tgtBlk.params.size args.size
    if n == 0 then out
    else Id.run do
      let mut moves : Array (Loc × Loc) := Array.emptyWithCapacity n
      for i in [0:n] do
        moves := moves.push (getLoc alloc tgtBlk.params[i]!, getLoc alloc args[i]!)
      return emitParallelLocMoves moves Reg.r0 Reg.r5 out

private def genCodeParam (f : Func) (blocks : Array Block)
    (getL : VReg → Loc)
    (loadV : VReg → Reg → Array Insn → Reg × Array Insn)
    (emitS : Stmt → Nat → Array Insn → Array Insn × Nat)
    (isNoop : BlockId → Array VReg → Bool)
    (emitEdge : BlockId → Array VReg → Array Insn → Array Insn) : Array Insn := Id.run do
  let mut out : Array Insn := #[]
  let mut auxCounter : Nat := 0
  for bi in [0:blocks.size] do
    let blk := blocks[bi]!
    let nextBlkId? : Option BlockId :=
      if bi + 1 < blocks.size then some blocks[bi + 1]!.id else none
    out := out.push (.label (blockLabel f blk.id))
    if blk.id == 0 && !f.params.isEmpty then
      let argRegs := #[Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5]
      let n := min f.params.size 5
      let mut pMoves : Array (Loc × Loc) := Array.emptyWithCapacity n
      for i in [0:n] do
        pMoves := pMoves.push (getL f.params[i]!, .reg argRegs[i]!)
      out := emitParallelLocMoves pMoves Reg.r0 Reg.r5 out
    for stmt in blk.stmts do
      let (o', c') := emitS stmt auxCounter out
      out := o'
      auxCounter := c'
    match blk.term with
    | .ret v =>
      let (vr, o1) := loadV v Reg.r0 out
      let o2 := if vr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 vr)
      out := o2.push .exit
    | .unreach =>
      out := out.push (.alu64Imm .mov Reg.r0 1) |>.push .exit
    | .jmp tgt args =>
      out := emitEdge tgt args out
      if nextBlkId? != some tgt then
        out := out.push (.ja (blockLabel f tgt))
    | .br cond tBlk tArgs eBlk eArgs =>
      let (cr, o1) := loadV cond Reg.r0 out
      let tNoop := isNoop tBlk tArgs
      let eNoop := isNoop eBlk eArgs
      if tNoop && eNoop then
        if nextBlkId? == some tBlk then
          out := o1.push (.jccImm .eq cr 0 (blockLabel f eBlk))
        else if nextBlkId? == some eBlk then
          out := o1.push (.jccImm .ne cr 0 (blockLabel f tBlk))
        else
          out := o1.push (.jccImm .ne cr 0 (blockLabel f tBlk)) |>.push (.ja (blockLabel f eBlk))
      else
        let elseEdge := s!"{f.labelPrefix}_e{auxCounter}"
        auxCounter := auxCounter + 1
        out := o1.push (.jccImm .eq cr 0 elseEdge)
        out := emitEdge tBlk tArgs out
        out := out.push (.ja (blockLabel f tBlk))
        out := out.push (.label elseEdge)
        out := emitEdge eBlk eArgs out
        if nextBlkId? != some eBlk then
          out := out.push (.ja (blockLabel f eBlk))
    | .brCmp op l r tBlk tArgs eBlk eArgs =>
      let (lr, o1) := loadV l Reg.r0 out
      let (rr, o2) := loadV r Reg.r5 o1
      let tNoop := isNoop tBlk tArgs
      let eNoop := isNoop eBlk eArgs
      if tNoop && eNoop then
        if nextBlkId? == some tBlk then
          out := o2.push (.jccReg op.invert.toJmpCond lr rr (blockLabel f eBlk))
        else if nextBlkId? == some eBlk then
          out := o2.push (.jccReg op.toJmpCond lr rr (blockLabel f tBlk))
        else
          out := o2.push (.jccReg op.toJmpCond lr rr (blockLabel f tBlk)) |>.push (.ja (blockLabel f eBlk))
      else if tNoop && nextBlkId? != some tBlk then
        out := o2.push (.jccReg op.toJmpCond lr rr (blockLabel f tBlk))
        out := emitEdge eBlk eArgs out
        if nextBlkId? != some eBlk then
          out := out.push (.ja (blockLabel f eBlk))
      else if eNoop && nextBlkId? != some eBlk then
        out := o2.push (.jccReg op.invert.toJmpCond lr rr (blockLabel f eBlk))
        out := emitEdge tBlk tArgs out
        if nextBlkId? != some tBlk then
          out := out.push (.ja (blockLabel f tBlk))
      else
        let elseEdge := s!"{f.labelPrefix}_e{auxCounter}"
        auxCounter := auxCounter + 1
        out := o2.push (.jccReg op.invert.toJmpCond lr rr elseEdge)
        out := emitEdge tBlk tArgs out
        out := out.push (.ja (blockLabel f tBlk))
        out := out.push (.label elseEdge)
        out := emitEdge eBlk eArgs out
        if nextBlkId? != some eBlk then
          out := out.push (.ja (blockLabel f eBlk))
    | .brCmpImm op l imm tBlk tArgs eBlk eArgs =>
      let (lr, o1) := loadV l Reg.r0 out
      let tNoop := isNoop tBlk tArgs
      let eNoop := isNoop eBlk eArgs
      if tNoop && eNoop then
        if nextBlkId? == some tBlk then
          out := o1.push (.jccImm op.invert.toJmpCond lr imm (blockLabel f eBlk))
        else if nextBlkId? == some eBlk then
          out := o1.push (.jccImm op.toJmpCond lr imm (blockLabel f tBlk))
        else
          out := o1.push (.jccImm op.toJmpCond lr imm (blockLabel f tBlk)) |>.push (.ja (blockLabel f eBlk))
      else if tNoop && nextBlkId? != some tBlk then
        out := o1.push (.jccImm op.toJmpCond lr imm (blockLabel f tBlk))
        out := emitEdge eBlk eArgs out
        if nextBlkId? != some eBlk then
          out := out.push (.ja (blockLabel f eBlk))
      else if eNoop && nextBlkId? != some eBlk then
        out := o1.push (.jccImm op.invert.toJmpCond lr imm (blockLabel f eBlk))
        out := emitEdge tBlk tArgs out
        if nextBlkId? != some tBlk then
          out := out.push (.ja (blockLabel f tBlk))
      else
        let elseEdge := s!"{f.labelPrefix}_e{auxCounter}"
        auxCounter := auxCounter + 1
        out := o1.push (.jccImm op.invert.toJmpCond lr imm elseEdge)
        out := emitEdge tBlk tArgs out
        out := out.push (.ja (blockLabel f tBlk))
        out := out.push (.label elseEdge)
        out := emitEdge eBlk eArgs out
        if nextBlkId? != some eBlk then
          out := out.push (.ja (blockLabel f eBlk))
  return out

def generateFuncCodeL (f : Func) (blocks : Array Block) (ls : List (VReg × Loc)) : Array Insn :=
  let blkPairs : List (BlockId × Block) := (blocks.toList.map (fun b => (b.id, b))).reverse
  genCodeParam f blocks (getLocL ls) (loadVRegL ls) (emitStmtL f ls)
    (isNoopEdgeL ls blkPairs) (emitEdgeMovesL ls blkPairs)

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

private theorem generateFuncCodeWithAlloc_def (f : Func) (alloc : AllocResult) :
    generateFuncCodeWithAlloc f alloc =
      let blkMap := (forIn (m := Id) alloc.orderedBlocks ({} : Std.HashMap BlockId Block)
        fun b r => ForInStep.yield (r.insert b.id b))
      genCodeParam f alloc.orderedBlocks (getLoc alloc) (loadVReg alloc) (emitStmt f alloc)
        (isNoopEdgeOrig alloc blkMap) (emitEdgeMovesOrig alloc blkMap) := rfl

theorem generateFuncCodeWithAlloc_eq_L (f : Func) (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) :
    generateFuncCodeWithAlloc f alloc = generateFuncCodeL f alloc.orderedBlocks ls := by
  rw [generateFuncCodeWithAlloc_def]
  unfold generateFuncCodeL
  rw [array_forIn_insert_blkMap alloc.orderedBlocks]
  have hGetL : getLoc alloc = getLocL ls := funext (getLoc_eq_L alloc ls h)
  have hLoad : loadVReg alloc = loadVRegL ls :=
    funext fun v => funext fun sc => funext fun o => loadVReg_eq_L alloc ls h v sc o
  have hEmit : emitStmt f alloc = emitStmtL f ls :=
    funext fun s => funext fun c => funext fun o => emitStmt_eq_L f alloc ls h s c o
  have hNoop : isNoopEdgeOrig alloc
      (alloc.orderedBlocks.toList.foldl (fun (m : Std.HashMap BlockId Block) b => m.insert b.id b) {}) =
      isNoopEdgeL ls (alloc.orderedBlocks.toList.map (fun b => (b.id, b))).reverse := by
    funext tgt args
    unfold isNoopEdgeOrig isNoopEdgeL
    rw [foldl_insert_blkMap_get?]
    simp only [getLoc_eq_L alloc ls h]
  have hEdge : emitEdgeMovesOrig alloc
      (alloc.orderedBlocks.toList.foldl (fun (m : Std.HashMap BlockId Block) b => m.insert b.id b) {}) =
      emitEdgeMovesL ls (alloc.orderedBlocks.toList.map (fun b => (b.id, b))).reverse := by
    funext tgt args o
    unfold emitEdgeMovesOrig emitEdgeMovesL
    rw [foldl_insert_blkMap_get?]
    simp only [getLoc_eq_L alloc ls h]
  dsimp only
  rw [hGetL, hLoad, hEmit, hNoop, hEdge]

/-! ## 3. List-Backed Mirrors of Machine Validation Checkers -/

def vregLocValidL (base total : Nat) (ls : List (VReg × Loc)) (v : VReg) : Bool :=
  match ls.lookup v with
  | some loc => locWellFormed base total loc
  | none => false

theorem vregLocValid_eq_L (base total : Nat) (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (v : VReg) :
    vregLocValid base total alloc v = vregLocValidL base total ls v := by
  simp only [vregLocValid, vregLocValidL, h]
  rfl

theorem vregLocValid_fn_eq_L (base total : Nat) (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) :
    vregLocValid base total alloc = vregLocValidL base total ls :=
  funext (vregLocValid_eq_L base total alloc ls h)

def stmtDstValidL (base total : Nat) (ls : List (VReg × Loc)) (s : Stmt) : Bool :=
  match s.defReg? with
  | none => true
  | some d =>
    match ls.lookup d with
    | none => false
    | some loc =>
      locWellFormed base total loc &&
      match s, loc with
      | .constImm _ val, .imm v => v == val
      | _, .imm _ => false
      | _, _ => true

theorem stmtDstValid_eq_L (base total : Nat) (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (s : Stmt) :
    stmtDstValid base total alloc s = stmtDstValidL base total ls s := by
  unfold stmtDstValid stmtDstValidL
  cases s.defReg?
  · rfl
  · simp only [h]
    rfl

def isNonRegLocL (ls : List (VReg × Loc)) (v : VReg) : Bool :=
  match getLocL ls v with
  | .reg _ => false
  | .stack _ | .imm _ => true

theorem isNonRegLoc_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (v : VReg) :
    isNonRegLoc alloc v = isNonRegLocL ls v := by
  simp only [isNonRegLoc, isNonRegLocL, getLoc_eq_L alloc ls h]
  rfl

def stmtUsesScratchR5L (ls : List (VReg × Loc)) (s : Stmt) : Bool :=
  match s with
  | .binOp _ _ _ r => isNonRegLocL ls r
  | .cmp _ _ _ r => isNonRegLocL ls r
  | .store _ _ _ v => isNonRegLocL ls v
  | .rodataLoad _ d _ _ _ => isNonRegLocL ls d
  | _ => false

theorem stmtUsesScratchR5_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (s : Stmt) :
    stmtUsesScratchR5 alloc s = stmtUsesScratchR5L ls s := by
  cases s
  all_goals simp only [stmtUsesScratchR5, stmtUsesScratchR5L, isNonRegLoc_eq_L alloc ls h]

def stmtRegSafetyL (ls : List (VReg × Loc)) (s : Stmt) (liveAfter : List VReg) : Bool :=
  let r5Ok : Bool :=
    if stmtUsesScratchR5L ls s then
      let operandsOk : Bool :=
        match s with
        | .binOp _ d l _ => getLocL ls l != .reg Reg.r5 && getLocL ls d != .reg Reg.r5
        | .cmp _ d l _ => getLocL ls l != .reg Reg.r5 && getLocL ls d != .reg Reg.r5
        | .store _ b _ _ => getLocL ls b != .reg Reg.r5
        | _ => true
      operandsOk && liveAfter.all (fun u => some u == s.defReg? || getLocL ls u != .reg Reg.r5)
    else true
  let callOk : Bool :=
    if s.isCallLike then
      liveAfter.all (fun u => some u == s.defReg? || locPreservedAcrossCall (getLocL ls u))
    else true
  r5Ok && callOk

theorem stmtRegSafety_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (s : Stmt) (la : List VReg) :
    stmtRegSafety alloc s la = stmtRegSafetyL ls s la := by
  unfold stmtRegSafety stmtRegSafetyL
  simp only [stmtUsesScratchR5_eq_L alloc ls h, getLoc_eq_L alloc ls h]
  rfl

def pairwiseDisjointLocsL (ls : List (VReg × Loc)) : List VReg → Bool
  | [] => true
  | v :: rest =>
    rest.all (fun u => u == v || !locsConflict (getLocL ls v) (getLocL ls u)) &&
    pairwiseDisjointLocsL ls rest

theorem pairwiseDisjointLocs_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (vs : List VReg) :
    pairwiseDisjointLocs alloc vs = pairwiseDisjointLocsL ls vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [pairwiseDisjointLocs, pairwiseDisjointLocsL, getLoc_eq_L alloc ls h, ih]

def checkStmtsBackwardL (base total : Nat) (ls : List (VReg × Loc))
    (revStmts : List Stmt) (liveAfter : List VReg) : Option (List VReg) :=
  match revStmts with
  | [] => some liveAfter
  | s :: rest =>
    let dstOk := stmtDstValidL base total ls s
    let usesOk := s.usedRegs.toList.all (vregLocValidL base total ls)
    let regOk := stmtRegSafetyL ls s liveAfter
    let interfOk :=
      match s.defReg? with
      | none => true
      | some d =>
        liveAfter.all (fun u => u == d || !locsConflict (getLocL ls d) (getLocL ls u))
    if dstOk && usesOk && regOk && interfOk then
      let liveBefore :=
        (liveAfter.filter (fun u => some u != s.defReg?)) ++
        (s.usedRegs.toList.filter (fun u => !liveAfter.contains u || some u == s.defReg?))
      checkStmtsBackwardL base total ls rest liveBefore
    else none

theorem checkStmtsBackward_eq_L (base total : Nat) (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (ss : List Stmt) (la : List VReg) :
    checkStmtsBackward base total alloc ss la = checkStmtsBackwardL base total ls ss la := by
  induction ss generalizing la with
  | nil => rfl
  | cons s rest ih =>
    unfold checkStmtsBackward checkStmtsBackwardL
    simp only [stmtDstValid_eq_L base total alloc ls h, vregLocValid_fn_eq_L base total alloc ls h,
      stmtRegSafety_eq_L alloc ls h, getLoc_eq_L alloc ls h, ih]
    rfl

def checkAllocCertL (f : Func) (orderedBlocks : Array Block) (totalStack : Nat)
    (ls : List (VReg × Loc)) (inCert outCert : List (BlockId × List VReg)) : Bool :=
  let blocks := orderedBlocks.toList
  let baseAligned := alignedBaseStack f.stackAllocBytes
  (baseAligned ≤ totalStack) &&
  (totalStack ≤ 4096) &&
  checkBlocksStackBounds baseAligned blocks &&
  (orderedBlocks[0]?.map (·.id) == some 0) &&
  checkBlocksCFG f.params blocks &&
  (f.params.toList.all fun p =>
    vregLocValidL baseAligned totalStack ls p &&
    match getLocL ls p with | .imm _ => false | _ => true) &&
  pairwiseDisjointLocsL ls f.params.toList &&
  blocks.all fun blk =>
    let bIn := lookupLive inCert blk.id
    let bOut := lookupLive outCert blk.id
    let paramsOk :=
      blk.params.toList.all (fun bp =>
        vregLocValidL baseAligned totalStack ls bp &&
        (match getLocL ls bp with | .imm _ => false | _ => true) &&
        bIn.all (fun v => blk.params.contains v || !locsConflict (getLocL ls bp) (getLocL ls v))) &&
      pairwiseDisjointLocsL ls blk.params.toList
    let edgesOk :=
      blk.term.edges.all fun (tgtId, args) =>
        match findBlock? blocks tgtId with
        | none => false
        | some tb =>
          let tIn := lookupLive inCert tgtId
          let passthroughOk := tIn.all (fun v => tb.params.contains v || bOut.contains v)
          let argsOk := args.toList.all (fun a => bOut.contains a && vregLocValidL baseAligned totalStack ls a)
          let edgeMemTmpOk :=
            let pairs := List.zip tb.params.toList args.toList
            if pairs.any (fun (p, a) => moveUsesMemTmpR5 (getLocL ls p) (getLocL ls a)) then
              bOut.all (fun v => getLocL ls v != .reg Reg.r5) &&
              tb.params.toList.all (fun p => getLocL ls p != .reg Reg.r5)
            else true
          passthroughOk && argsOk && edgeMemTmpOk
    let termUsesOk := blk.term.directUses.all (vregLocValidL baseAligned totalStack ls)
    let termR5Ok :=
      match blk.term with
      | .brCmp _ l r _ _ _ _ =>
        if isNonRegLocL ls r then
          getLocL ls l != .reg Reg.r5 &&
          bOut.all (fun u => getLocL ls u != .reg Reg.r5)
        else true
      | _ => true
    let liveAtTerm := bOut ++ blk.term.directUses.filter (fun u => !bOut.contains u)
    let stmtsOk :=
      match checkStmtsBackwardL baseAligned totalStack ls blk.stmts.toList.reverse liveAtTerm with
      | none => false
      | some liveBefore =>
        liveBefore.all fun v =>
          blk.params.contains v || (blk.id == 0 && f.params.contains v) || bIn.contains v
    paramsOk && edgesOk && termUsesOk && termR5Ok && stmtsOk

theorem checkAllocCert_eq_L (f : Func) (alloc : AllocResult) (ls : List (VReg × Loc))
    (inCert outCert : List (BlockId × List VReg))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) :
    checkAllocCert f alloc inCert outCert =
      checkAllocCertL f alloc.orderedBlocks alloc.totalStackBytes ls inCert outCert := by
  unfold checkAllocCert checkAllocCertWith checkAllocCertL
  simp only [vregLocValid_eq_L _ _ alloc ls h, vregLocValid_fn_eq_L _ _ alloc ls h,
    getLoc_eq_L alloc ls h, pairwiseDisjointLocs_eq_L alloc ls h, isNonRegLoc_eq_L alloc ls h,
    checkStmtsBackward_eq_L _ _ alloc ls h]
  rfl

def validateFuncRefinementFullL (helpers : List Func) (f : Func)
    (orderedBlocks : Array Block) (totalStack : Nat) (ls : List (VReg × Loc))
    (inCert outCert : List (BlockId × List VReg)) : Bool :=
  let baseAligned := alignedBaseStack f.stackAllocBytes
  (f.params.size ≤ 5) &&
  checkAllocCertL f orderedBlocks totalStack ls inCert outCert &&
  (orderedBlocks[0]?.map (·.id) == some 0) &&
  blocksLookupEquiv f.blocks.toList orderedBlocks.toList &&
  (match findBlock? orderedBlocks.toList 0 with
   | some b0 => b0.params.isEmpty && (lookupLive inCert 0).all (fun v => f.params.contains v)
   | none => false) &&
  orderedBlocks.toList.all fun blk =>
    let bIn := lookupLive inCert blk.id
    let bOut := lookupLive outCert blk.id
    bIn.all (vregLocValidL baseAligned totalStack ls) &&
    bOut.all (vregLocValidL baseAligned totalStack ls) &&
    blk.term.edges.all (fun (tgt, _) => tgt != 0) &&
    blk.stmts.toList.all fun s =>
      match s with
      | .syscall _ _ args => args.size ≤ 5
      | .call _ lbl args =>
        args.size ≤ 5 &&
        match findHelper? helpers lbl with
        | some hf => args.size == hf.params.size
        | none => false
      | _ => true

theorem validateFuncRefinementFull_eq_L (helpers : List Func) (f : Func) (alloc : AllocResult)
    (ls : List (VReg × Loc)) (inCert outCert : List (BlockId × List VReg))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) :
    validateFuncRefinementFull helpers f alloc inCert outCert =
      validateFuncRefinementFullL helpers f alloc.orderedBlocks alloc.totalStackBytes ls inCert outCert := by
  unfold validateFuncRefinementFull validateFuncRefinementFullWith validateFuncRefinementFullL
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
  (match s.defReg? with
   | none => true
   | some d => la.all (fun u => u == d || !locsConflict (getLocL ls d) (getLocL ls u)))

theorem stmtGen_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (s : Stmt) (la : List VReg) :
    stmtGen fc s la = stmtGenL (fcBase fc) (fcTotal fc) ls s la := by
  unfold stmtGen stmtGenL
  simp only [stmtDstValid_eq_L _ _ fc.alloc ls h, vregLocValid_fn_eq_L _ _ fc.alloc ls h,
    stmtRegSafety_eq_L fc.alloc ls h, getLoc_eq_L fc.alloc ls h]
  rfl

def stmtKindL (f : Func) (ls : List (VReg × Loc)) (s : Stmt) (la : List VReg) : Bool :=
  match s with
  | .cmp _ _ l r => (liveBeforeStmt s la).contains l && (liveBeforeStmt s la).contains r
  | .syscall .. => false
  | .call .. => false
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

def liveOkBL (ls : List (VReg × Loc)) (base total : Nat) (liveAfter : List VReg)
    (d? : Option VReg) : Bool :=
  liveAfter.all fun u =>
    vregLocValidL base total ls u && (some u == d? || locPreservedAcrossCall (getLocL ls u))

theorem liveOkB_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (base total : Nat) (la : List VReg) (d? : Option VReg) :
    liveOkB alloc base total la d? = liveOkBL ls base total la d? := by
  unfold liveOkB liveOkBL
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
    liveOkBL ls base total liveAfter d? &&
    dstOkBL ls base total liveAfter d?
  | .call d? tgt args =>
    decide (args.size ≤ 5) &&
    (match findHelper? p.helpers.toList tgt with
     | some hf => args.size == hf.params.size
     | none => false) &&
    args.toList.all (vregLocValidL base total ls) &&
    liveOkBL ls base total liveAfter d? &&
    dstOkBL ls base total liveAfter d?
  | _ => false

theorem checkCallRefinementAt_eq_L (p : Program) (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (la : List VReg) (s : Stmt) :
    checkCallRefinementAt p fc la s =
      checkCallRefinementAtL p (callBase fc) (callTotal fc) ls la s := by
  cases s
  all_goals simp only [checkCallRefinementAt, checkCallRefinementAtL,
    vregLocValid_fn_eq_L _ _ fc.alloc ls h, liveOkB_eq_L fc.alloc ls h, dstOkB_eq_L fc.alloc ls h]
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

/-! ### Parameters, Prologues, Edge Refinement, and Body PC Mirrors -/

def edgeMoveArrayL (ls : List (VReg × Loc)) (params args : List VReg) : Array (Loc × Loc) :=
  (List.zip params args).toArray.map (fun (p, a) => (getLocL ls p, getLocL ls a))

theorem edgeMoveArray_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (params args : List VReg) :
    edgeMoveArray alloc params args = edgeMoveArrayL ls params args := by
  unfold edgeMoveArray edgeMoveArrayL
  simp only [getLoc_eq_L alloc ls h]

def entryPrologueMoveArrayL (ls : List (VReg × Loc)) (params : List VReg) : Array (Loc × Loc) :=
  (List.zip params [Reg.r1, Reg.r2, Reg.r3, Reg.r4, Reg.r5]).toArray.map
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
  decide (f.params.size ≤ 5) && listNoDup f.params.toList &&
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

def bodyPcL (W : Array Insn) (f : Func) (ls : List (VReg × Loc)) (o : Nat) (b : Block) : Nat :=
  if b.id == 0 then o + (1 + (prologueCodeL f ls).length)
  else (findLabelIdx W (blockLabel f b.id)).getD W.size + 1

theorem bodyPc_eq_L (W : Array Insn) (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (o : Nat) (b : Block) :
    bodyPc W fc o b = bodyPcL W fc.func ls o b := by
  simp only [bodyPc, bodyPcL, prologueCode_eq_L fc ls h]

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
  | _ => []

theorem operandCode_eq_L (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) (t : Term) :
    operandCode alloc t = operandCodeL ls t := by
  cases t
  all_goals simp only [operandCode, operandCodeL, loadVReg_eq_L alloc ls h]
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

def checkTargetL (f : Func) (code : Array Insn) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc))
    (b : Block) (edge : BlockId × Array VReg) : Bool :=
  match findBlock? f.blocks.toList edge.1 with
  | none => false
  | some tb =>
    targetChecksBoolL (alignedBaseStack f.stackAllocBytes) total inCert outCert ls b tb edge.2 &&
    (findLabelIdx code (blockLabel f edge.1)).isSome

theorem checkTarget_eq_L (fc : FuncCert) (ls : List (VReg × Loc))
    (h : ∀ v, fc.alloc.locs.get? v = ls.lookup v) (b : Block) (edge : BlockId × Array VReg) :
    checkTarget fc b edge =
      checkTargetL fc.func (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls)
        fc.alloc.totalStackBytes fc.inCert fc.outCert ls b edge := by
  unfold checkTarget checkTargetL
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

def checkDataRefinementL (f : Func) (code : Array Insn) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : List (VReg × Loc)) (b : Block) : Bool :=
  let live := lookupLive outCert b.id ++ b.term.usedRegs.toList
  live.all (vregLocValidL (alignedBaseStack f.stackAllocBytes) total ls) &&
  b.term.usedRegs.toList.all (fun v => live.contains v) &&
  b.term.edges.all (checkTargetL f code total inCert outCert ls b) &&
  (operandCodeL ls b.term).all moveInsn &&
  (match b.term with
   | .brCmp _ _ r _ _ _ _ =>
     if isNonRegLocL ls r then live.all (fun v => getLocL ls v != .reg .r5) else true
   | _ => true)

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

def checkArmAtL (f : Func) (ls : List (VReg × Loc)) (code : Array Insn) (b : Block) (dpc : Nat)
    (arm : Bool × BlockId × Array VReg) : Bool :=
  match findBlock? f.blocks.toList arm.2.1,
      findLabelIdx code (blockLabel f arm.2.1) with
  | some tb, some target =>
    match termTestL ls b.term with
    | none => checkPath code (code.size + 1) dpc (edgeCodeL ls tb.params arm.2.2) target
    | some test => checkChoice code (code.size + 1) dpc test arm.1
        (edgeCodeL ls tb.params arm.2.2) target
  | _, _ => false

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
   | .ret _ => decide (code[dpc]? = some .exit)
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

/-- Find the comparison counter `c ≤ codeSize` matching block `b`'s emitted slice without `Std.HashMap`. -/
def findBlockCounterL (whole : Array Insn) (f : Func) (orderedBlocks : Array Block)
    (ls : List (VReg × Loc)) (codeSize offset : Nat) (b : Block) : Option Nat :=
  let a := bodyPcL whole f ls offset b
  let tpc := termPcL f orderedBlocks ls b
  (List.range (codeSize + 1)).find? fun c =>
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
    have hMem : c ∈ List.range (code.size + 1) := List.mem_of_find?_eq_some hFind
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
            exact Nat.lt_succ_iff.mp (List.mem_range.mp hMem),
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

private theorem checkFunctionReplayFast_parts (prog : Program) (whole : Array Insn)
    (func : Func) (fc : FuncCert) (ls : List (VReg × Loc)) (offset : Nat)
    (hFast : checkFunctionReplayFast prog whole func fc.func fc.alloc.orderedBlocks
      fc.alloc.totalStackBytes fc.inCert fc.outCert ls offset = true) :
    fc.func.name = func.name ∧
    fc.func.labelPrefix = func.labelPrefix ∧
    fc.func.params = func.params ∧
    blocksLookupEquiv fc.func.blocks.toList func.blocks.toList = true ∧
    fc.func.stackAllocBytes = func.stackAllocBytes ∧
    validateFuncRefinementFullL prog.helpers.toList func fc.alloc.orderedBlocks
      fc.alloc.totalStackBytes ls fc.inCert fc.outCert = true ∧
    generateFuncCodeL func fc.alloc.orderedBlocks ls =
      generateFuncCodeL fc.func fc.alloc.orderedBlocks ls ∧
    (if func.isEntry then checkEntryPrologueL fc.func (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls) ls
     else checkHelperPrologueL fc.func fc.alloc.totalStackBytes
       (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls) ls) = true ∧
    checkParametersL fc.func fc.alloc.totalStackBytes ls = true ∧
    checkPlaced whole (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls) offset = true ∧
    checkLabels whole (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls) offset = true ∧
    (∀ b ∈ fc.func.blocks.toList, b ∈ fc.alloc.orderedBlocks.toList) ∧
    (∀ b ∈ fc.alloc.orderedBlocks.toList,
      checkBlockReplayFast prog whole fc.func fc.alloc.orderedBlocks fc.alloc.totalStackBytes
        fc.inCert fc.outCert ls (generateFuncCodeL fc.func fc.alloc.orderedBlocks ls)
        (blocksLookupEquiv fc.func.blocks.toList fc.alloc.orderedBlocks.toList)
        (listNoDup (fc.alloc.orderedBlocks.toList.map (·.id))) offset b = true) := by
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
  { prog := prog,
    whole := whole,
    func := func,
    fc := fc,
    offset := offset,
    hName := (checkFunctionReplayFast_parts prog whole func fc ls offset hFast).1,
    hLabelPrefix := (checkFunctionReplayFast_parts prog whole func fc ls offset hFast).2.1,
    hParamsEq := (checkFunctionReplayFast_parts prog whole func fc ls offset hFast).2.2.1,
    hBlocksEquiv := (checkFunctionReplayFast_parts prog whole func fc ls offset hFast).2.2.2.1,
    hStack := (checkFunctionReplayFast_parts prog whole func fc ls offset hFast).2.2.2.2.1,
    hRefinement := by
      rw [validateFuncRefinementFull_eq_L prog.helpers.toList func fc.alloc ls fc.inCert fc.outCert hLocs]
      exact (checkFunctionReplayFast_parts prog whole func fc ls offset hFast).2.2.2.2.2.1,
    hEmission := by
      unfold checkEmission
      rw [generateFuncCodeWithAlloc_eq_L func fc.alloc ls hLocs,
        generateFuncCodeWithAlloc_eq_L fc.func fc.alloc ls hLocs]
      exact decide_eq_true (checkFunctionReplayFast_parts prog whole func fc ls offset hFast).2.2.2.2.2.2.1,
    hPrologue := by
      have hP := (checkFunctionReplayFast_parts prog whole func fc ls offset hFast).2.2.2.2.2.2.2.1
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
      exact (checkFunctionReplayFast_parts prog whole func fc ls offset hFast).2.2.2.2.2.2.2.2.1,
    hPlaced := by
      rw [generateFuncCodeWithAlloc_eq_L fc.func fc.alloc ls hLocs]
      exact (checkFunctionReplayFast_parts prog whole func fc ls offset hFast).2.2.2.2.2.2.2.2.2.1,
    hLabels := by
      rw [generateFuncCodeWithAlloc_eq_L fc.func fc.alloc ls hLocs]
      exact (checkFunctionReplayFast_parts prog whole func fc ls offset hFast).2.2.2.2.2.2.2.2.2.2.1,
    blockReplays := buildBlockReplaysOfFast prog whole fc ls offset hLocs
      fc.alloc.orderedBlocks.toList
      (checkFunctionReplayFast_parts prog whole func fc ls offset hFast).2.2.2.2.2.2.2.2.2.2.2.2,
    hBlocksWellFormed := buildBlockReplaysOfFast_wf prog whole fc ls offset hLocs
      fc.alloc.orderedBlocks.toList
      (checkFunctionReplayFast_parts prog whole func fc ls offset hFast).2.2.2.2.2.2.2.2.2.2.2.2,
    hBlocksCover := fun b hb => by
      have hInOrd : b ∈ fc.alloc.orderedBlocks.toList := by
        rcases List.mem_append.mp hb with h1 | h2
        · exact (checkFunctionReplayFast_parts prog whole func fc ls offset hFast).2.2.2.2.2.2.2.2.2.2.2.1 b h1
        · exact h2
      exact buildBlockReplaysOfFast_cover prog whole fc ls offset hLocs
        fc.alloc.orderedBlocks.toList
        (checkFunctionReplayFast_parts prog whole func fc ls offset hFast).2.2.2.2.2.2.2.2.2.2.2.2 b hInOrd }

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
