/-
  LeanSVM.Compiler.MachineCheckOnce (`lean-svm#307`): each function's code is generated once.

  `validateMachineProgram` generates a function again for each block, to find its terminator, and for
  each edge, to look up a label. `validateMachineProgramOnce` generates the function once, notes where
  each block's statements end, and gives the code to all checks. The two are equal
  (`validateMachineProgram_eq_once`), so compiled code runs the second one and no statement changes.
-/
import LeanSVM.Compiler.MachineReplayWalk

set_option autoImplicit false

namespace LeanSVM.Compiler.MachineCheckOnce

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs LeanSVM.Compiler.MachineReplayFast
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramEdgeRefinement
open LeanSVM.Compiler.ProgramBlockRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.MachineReplayWalk
open LeanSVM.Compiler.CertifiedEmission

/-! ### One emission, with the place of each terminator -/

/-- For each block the comparison counter at its start and the size of the code at its terminator. -/
abbrev Places := Std.HashMap BlockId (Nat × Nat)

/-- `emitBlocksWith`, noting each block's place. -/
def emitBlocksPlacing (f : Func) (getL : VReg → Loc)
    (loadV : VReg → Reg → Array Insn → Reg × Array Insn)
    (storeV : VReg → Reg → Array Insn → Array Insn)
    (callArgs : Array VReg → Array (Loc × Loc))
    (findBlk : BlockId → Option Block) : List Block → Array Insn × Nat → Places → Array Insn × Places
  | [], state, places => (state.1, places)
  | blk :: rest, state, places =>
    let counter := state.2
    let head := emitHeadWith f getL loadV storeV callArgs blk state
    let stop := head.1.size
    emitBlocksPlacing f getL loadV storeV callArgs findBlk rest
      (emitTermWith f getL loadV findBlk blk.term (rest.head?.map (·.id)) head)
      (places.insert blk.id (counter, stop))

/-- `generateFuncCodeWithAlloc` with the places. -/
def generateFuncCodePlacing (f : Func) (alloc : AllocResult) : Array Insn × Places :=
  let blkMap := alloc.orderedBlocks.toList.foldl
    (fun (m : Std.HashMap BlockId Block) b => m.insert b.id b) {}
  emitBlocksPlacing f (getLoc alloc) (loadVReg alloc) (storeVReg alloc) (callArgMoves alloc)
    (fun bid => blkMap.get? bid) alloc.orderedBlocks.toList (#[], 0) {}

theorem foldl_insert_get? (l : List Block) (m : Std.HashMap BlockId Block) (k : BlockId) :
    (l.foldl (fun (m : Std.HashMap BlockId Block) b => m.insert b.id b) m).get? k =
      (findIn l k).or (m.get? k) := by
  induction l generalizing m with
  | nil => rfl
  | cons b rest ih =>
    rw [List.foldl_cons, ih]
    unfold findIn
    rw [List.map_cons, List.reverse_cons, List.lookup_append, Option.or_assoc]
    congr 1
    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, List.lookup_cons, List.lookup_nil]
    by_cases h : b.id = k
    · simp [h]
    · simp [h, beq_false_of_ne (Ne.symm h)]

/-- The registers' locations as a list, for the lemmas about `generateFuncCodeL`. -/
theorem exists_locs (alloc : AllocResult) :
    ∃ ls : List (VReg × Loc), ∀ v, alloc.locs.get? v = ls.lookup v := by
  have h : ∀ (l : List (VReg × Loc)), ∃ ls : List (VReg × Loc), ∀ v,
      (l.find? (fun p => p.1 == v)).map (·.2) = ls.lookup v := by
    intro l
    refine ⟨l, fun v => ?_⟩
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rw [List.find?_cons, List.lookup_cons]
      by_cases hp : p.1 = v
      · simp [hp]
      · simp only [beq_false_of_ne hp, beq_false_of_ne (Ne.symm hp)]
        exact ih
  obtain ⟨ls, hls⟩ := h alloc.locs.toList
  refine ⟨ls, fun v => ?_⟩
  rw [← hls v, Std.HashMap.get?_eq_getElem?]
  cases hg : alloc.locs[v]? with
  | none =>
    symm
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro p hp hv
    have := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
    rw [eq_of_beq hv, hg] at this
    cases this
  | some loc =>
    have hm := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hg
    cases hf : alloc.locs.toList.find? (fun p => p.1 == v) with
    | none =>
      have := List.find?_eq_none.mp hf _ hm
      simp at this
    | some p =>
      have hp := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some hf)
      have hv := List.find?_some hf
      rw [eq_of_beq hv, hg] at hp
      rw [Option.map_some, hp]

/-- The same over the list of locations. -/
def blocksPlacingL (f : Func) (ls : List (VReg × Loc)) (find : BlockId → Option Block)
    (l : List Block) (s : St) (places : Places) : Array Insn × Places :=
  emitBlocksPlacing f (getLocL ls) (loadVRegL ls) (storeVRegL ls) (callArgMovesL ls) find l s places

theorem generateFuncCodePlacing_eq_L (f : Func) (alloc : AllocResult) (ls : List (VReg × Loc))
    (h : ∀ v, alloc.locs.get? v = ls.lookup v) :
    generateFuncCodePlacing f alloc =
      blocksPlacingL f ls (findIn alloc.orderedBlocks.toList) alloc.orderedBlocks.toList (#[], 0) {} := by
  have hget : getLoc alloc = getLocL ls := funext (getLoc_eq_L alloc ls h)
  have hload : loadVReg alloc = loadVRegL ls :=
    funext fun v => funext fun r => funext fun o => loadVReg_eq_L alloc ls h v r o
  have hstore : storeVReg alloc = storeVRegL ls :=
    funext fun v => funext fun r => funext fun o => storeVReg_eq_L alloc ls h v r o
  have hcall : callArgMoves alloc = callArgMovesL ls := funext (callArgMoves_eq_L alloc ls h)
  have hfind : (fun bid => (alloc.orderedBlocks.toList.foldl
      (fun (m : Std.HashMap BlockId Block) b => m.insert b.id b) {}).get? bid) =
      findIn alloc.orderedBlocks.toList := by
    funext bid
    rw [foldl_insert_get?]
    simp
  unfold generateFuncCodePlacing blocksPlacingL
  dsimp only
  rw [hget, hload, hstore, hcall, hfind]

theorem blocksPlacingL_code (f : Func) (ls : List (VReg × Loc)) (find : BlockId → Option Block)
    (l : List Block) (s : St) (places : Places) :
    (blocksPlacingL f ls find l s places).1 = (blocksL f ls find l s).1 := by
  induction l generalizing s places with
  | nil => rfl
  | cons b rest ih => exact ih _ _

/-- The code is the code of `generateFuncCodeWithAlloc`. -/
theorem generateFuncCodePlacing_code (f : Func) (alloc : AllocResult) :
    (generateFuncCodePlacing f alloc).1 = generateFuncCodeWithAlloc f alloc := by
  obtain ⟨ls, h⟩ := exists_locs alloc
  rw [generateFuncCodePlacing_eq_L f alloc ls h, generateFuncCodeWithAlloc_eq_L f alloc ls h,
    generate_eq, blocksPlacingL_code]

/-- A place noted is where the walk stands at that block's terminator. -/
theorem blocksPlacingL_place (f : Func) (ls : List (VReg × Loc)) (find : BlockId → Option Block)
    (l : List Block) (s : St) (places : Places) (k : BlockId) (v : Nat × Nat)
    (hv : (blocksPlacingL f ls find l s places).2[k]? = some v) :
    places[k]? = some v ∨ ∃ pre b post, l = pre ++ b :: post ∧ b.id = k ∧
      v.2 = (headL f ls b (walkTo f ls find (some b.id) pre s)).1.size := by
  induction l generalizing s places with
  | nil => exact .inl hv
  | cons a rest ih =>
    rcases ih _ _ hv with h | ⟨pre, b, post, hl, hk, hs⟩
    · rw [Std.HashMap.getElem?_insert] at h
      by_cases ha : a.id = k
      · simp only [ha, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact .inr ⟨[], a, rest, rfl, ha, rfl⟩
      · simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte] at h
        exact .inl h
    · refine .inr ⟨a :: pre, b, post, congrArg (a :: ·) hl, hk, ?_⟩
      have hn : rest.head?.map (·.id) = (pre.head?.map (·.id)).or (some b.id) := by
        rw [hl]
        cases pre
        all_goals rfl
      rw [hs, hn]
      rfl

/-! ### What the checks of one function share -/

structure FuncCode where
  code : Array Insn
  labels : Std.HashMap String Nat
  /-- Empty if two blocks have one number or a label occurs twice: `termPc` is then computed. -/
  places : Places
  bEquiv : Bool
  noDup : Bool

def FuncCode.of (fc : FuncCert) : FuncCode :=
  let (code, places) := generateFuncCodePlacing fc.func fc.alloc
  let labels := buildLabelMap code
  let noDup := listNoDupFast (fc.alloc.orderedBlocks.toList.map (·.id))
  { code, labels, noDup
    places := if noDup && checkLabelsWithMap labels code 0 then places else {}
    bEquiv := blocksLookupEquivFast fc.func.blocks.toList fc.alloc.orderedBlocks.toList }

theorem FuncCode.of_code (fc : FuncCert) :
    (FuncCode.of fc).code = generateFuncCodeWithAlloc fc.func fc.alloc :=
  generateFuncCodePlacing_code fc.func fc.alloc

theorem FuncCode.of_labels (fc : FuncCert) :
    (fun name => (FuncCode.of fc).labels[name]?) =
      findLabelIdx (generateFuncCodeWithAlloc fc.func fc.alloc) := by
  funext name
  rw [← FuncCode.of_code]
  exact buildLabelMap_get?_eq_findLabelIdx _ _

theorem FuncCode.of_bEquiv (fc : FuncCert) :
    (FuncCode.of fc).bEquiv =
      blocksLookupEquiv fc.func.blocks.toList fc.alloc.orderedBlocks.toList :=
  blocksLookupEquivFast_eq _ _

theorem FuncCode.of_noDup (fc : FuncCert) :
    (FuncCode.of fc).noDup = listNoDup (fc.alloc.orderedBlocks.toList.map (·.id)) :=
  listNoDupFast_eq _

/-- The place noted for a block is its `termPc`, and the code before it is that of `markedCode`. -/
theorem FuncCode.of_place (fc : FuncCert) (b : Block) (v : Nat × Nat)
    (hv : (FuncCode.of fc).places[b.id]? = some v) :
    termPc fc b = v.2 ∧
      (generateFuncCodeWithAlloc fc.func fc.alloc).toList.take v.2 =
        (markedCode fc b).toList.take v.2 := by
  unfold FuncCode.of at hv
  dsimp only at hv
  split at hv
  rotate_left
  · simp at hv
  rename_i hsure
  rw [Bool.and_eq_true, listNoDupFast_eq, checkLabelsWithMap_eq_checkLabels,
    generateFuncCodePlacing_code] at hsure
  have hu := unique_of_checkLabels _ _ _ hsure.2
  obtain ⟨ls, h⟩ := exists_locs fc.alloc
  rw [generateFuncCodePlacing_eq_L fc.func fc.alloc ls h] at hv
  rcases blocksPlacingL_place _ _ _ _ _ _ _ _ hv with h0 | ⟨pre, a, post, hl, hid, hs⟩
  · simp at h0
  have hap := ids_apart _ pre post a hl hsure.1
  rw [generateFuncCodeWithAlloc_eq_L fc.func fc.alloc ls h] at hu ⊢
  have hat := termPc_at fc.func fc.alloc.orderedBlocks ls pre post a hl hap.1 hap.2 hu
  -- `termPc` and `markedCode` read only the block's number.
  have hmark : markedCode fc b = markedCode fc a := by
    unfold markedCode
    rw [hid]
  have hpc : termPc fc b = termPc fc a := by
    unfold termPc termPcOf
    rw [hmark, hid]
  rw [hmark, hpc, termPc_eq_L fc ls h, markedCode_eq_L fc ls h, hs]
  exact hat

/-! ### The checks of one block -/

/-- `checkTarget` with the label found by `find`. -/
def checkTargetWith (fc : FuncCert) (find : String → Option Nat) (b : Block)
    (edge : BlockId × Array VReg) : Bool :=
  match findBlock? fc.func.blocks.toList edge.1 with
  | none => false
  | some tb => decide (TargetChecks fc b tb edge.2) && (find (blockLabel fc.func edge.1)).isSome

/-- `checkDataRefinement` with the labels found by `find`. -/
def checkDataRefinementWith (fc : FuncCert) (find : String → Option Nat) (b : Block) : Bool :=
  let live := liveAtTerm fc b
  live.all (vregLocValid (alignedBaseStack fc.func.stackAllocBytes) fc.alloc.totalStackBytes fc.alloc) &&
  b.term.usedRegs.toList.all (fun v => live.contains v) &&
  b.term.edges.all (checkTargetWith fc find b) &&
  (operandCode fc.alloc b.term).all moveInsn &&
  (match b.term with
   | .brCmp _ _ r _ _ _ _ =>
     if isNonRegLoc fc.alloc r then live.all (fun v => getLoc fc.alloc v != .reg .r5) else true
   | _ => true)

theorem checkDataRefinementWith_eq (fc : FuncCert) (b : Block) :
    checkDataRefinementWith fc (findLabelIdx (generateFuncCodeWithAlloc fc.func fc.alloc)) b =
      checkDataRefinement fc b := rfl

/-- `checkArmAt` with the labels found by `find`. -/
def checkArmWith (fc : FuncCert) (code : Array Insn) (find : String → Option Nat) (b : Block)
    (dpc : Nat) (arm : Bool × BlockId × Array VReg) : Bool :=
  match findBlock? fc.func.blocks.toList arm.2.1, find (blockLabel fc.func arm.2.1) with
  | some tb, some target =>
    match termTest fc.alloc b.term with
    | none => checkPathWith (fun pc => code[pc]?) find (code.size + 1) dpc
        (edgeCode fc tb.params arm.2.2) target
    | some test => checkChoiceWith (fun pc => code[pc]?) find (code.size + 1) dpc test arm.1
        (edgeCode fc tb.params arm.2.2) target
  | _, _ => false

/-- `EmittedChecksAt` with the terminator at `tpc`. The comparison with the marked code is left out. -/
def emittedChecksFrom (fc : FuncCert) (code : Array Insn) (find : String → Option Nat)
    (bEquiv noDup : Bool) (tpc : Nat) (b : Block) : Bool :=
  let moves := operandCode fc.alloc b.term
  let dpc := tpc + moves.length
  bEquiv && noDup && (findBlock? fc.func.blocks.toList b.id == some b) &&
  checkPathWith (fun pc => code[pc]?) find (code.size + 1) tpc moves dpc &&
  (termArms b.term).all (checkArmWith fc code find b dpc) &&
  (match b.term with
   | .ret _ | .retTagWord _ _ => decide (code[dpc]? = some .exit)
   | .unreach => false
   | _ => true)

theorem emittedChecksFrom_eq (fc : FuncCert) (code : Array Insn) (bEquiv noDup : Bool) (tpc : Nat)
    (b : Block) (hpc : termPc fc b = tpc)
    (hsame : code.toList.take tpc = (markedCode fc b).toList.take tpc) :
    emittedChecksFrom fc code (findLabelIdx code) bEquiv noDup tpc b =
      decide (EmittedChecksAt fc code bEquiv noDup b) := by
  have harm : ∀ dpc, checkArmWith fc code (findLabelIdx code) b dpc = checkArmAt fc code b dpc :=
    fun _ => rfl
  have hpc' : termPcOf fc b (markedCode fc b) = tpc := hpc
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold emittedChecksFrom EmittedChecksAt
  simp only [harm, hpc', hsame, checkPathWith_array, Bool.and_eq_true, and_assoc, and_true]
  exact Iff.rfl

/-- `checkEdgeRefinement` with what the function's checks share. -/
def checkEdgeOnce (fc : FuncCert) (c : FuncCode) (b : Block) : Bool :=
  let find := fun name => c.labels[name]?
  checkDataRefinementWith fc find b &&
  match c.places[b.id]? with
  | some (_, tpc) => emittedChecksFrom fc c.code find c.bEquiv c.noDup tpc b
  | none => decide (EmittedChecksAt fc c.code c.bEquiv c.noDup b)

theorem checkEdgeOnce_eq (fc : FuncCert) (b : Block) :
    checkEdgeOnce fc (FuncCode.of fc) b = checkEdgeRefinement fc b := by
  rw [← checkEdgeRefinementWith_eq]
  unfold checkEdgeOnce checkEdgeRefinementWith
  dsimp only
  rw [FuncCode.of_labels, FuncCode.of_code, FuncCode.of_bEquiv, FuncCode.of_noDup,
    checkDataRefinementWith_eq]
  congr 1
  split
  · next hv =>
    have hp := FuncCode.of_place fc b _ hv
    exact emittedChecksFrom_eq fc _ _ _ _ b hp.1 hp.2
  · rfl

/-- Does a number below `m` pass? `first` is tried before the others. -/
def anyBelow (first : Option Nat) (m : Nat) (p : Nat → Bool) : Bool :=
  (match first with
   | some n => decide (n < m) && p n
   | none => false) || (List.range m).any p

theorem anyBelow_eq (first : Option Nat) (m : Nat) (p : Nat → Bool) :
    anyBelow first m p = (List.range m).any p := by
  unfold anyBelow
  cases first with
  | none => exact Bool.false_or _
  | some n =>
    dsimp only
    cases h : decide (n < m) && p n with
    | false => exact Bool.false_or _
    | true =>
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [Bool.true_or]
      exact (List.any_eq_true.mpr ⟨n, List.mem_range.mpr h.1, h.2⟩).symm

/-- `checkLayoutWithMap`, which tries the counters from zero. Here the one noted comes first. -/
def checkLayoutOnce (W : Array Insn) (lmap : Std.HashMap String Nat) (fc : FuncCert) (c : FuncCode)
    (o : Nat) (b : Block) : Bool :=
  let a := bodyPcWithMap W lmap fc o b
  let place := c.places[b.id]?
  let tpc := match place with
    | some v => v.2
    | none => termPc fc b
  anyBelow (place.map (·.1)) (c.code.size + 1) fun n =>
    let L := blockCode fc b n
    decide (a + L.length = o + tpc) && checkPlaced W L.toArray a && checkLabelsWithMap lmap L.toArray a

theorem checkLayoutOnce_eq (W : Array Insn) (lmap : Std.HashMap String Nat) (fc : FuncCert)
    (o : Nat) (b : Block) :
    checkLayoutOnce W lmap fc (FuncCode.of fc) o b = checkLayoutWithMap W lmap fc o b := by
  unfold checkLayoutOnce checkLayoutWithMap
  dsimp only
  rw [FuncCode.of_code, anyBelow_eq]
  cases hv : (FuncCode.of fc).places[b.id]? with
  | none => rfl
  | some v => rw [(FuncCode.of_place fc b v hv).1]

/-! ### Functions and the program -/

/-- The blocks to check: `bEquiv` says that the emitted blocks are the function's own. -/
def blocksOnce (fc : FuncCert) (c : FuncCode) : List Block :=
  if c.bEquiv then fc.alloc.orderedBlocks.toList
  else fc.func.blocks.toList ++ fc.alloc.orderedBlocks.toList

theorem blocksOnce_all (fc : FuncCert) (p : Block → Bool) :
    (blocksOnce fc (FuncCode.of fc)).all p =
      (fc.func.blocks.toList ++ fc.alloc.orderedBlocks.toList).all p := by
  unfold blocksOnce
  rw [FuncCode.of_bEquiv]
  split
  · next h =>
    have hmem := all_mem_of_blocksLookupEquiv _ _ h
    rw [List.all_append]
    cases hp : fc.alloc.orderedBlocks.toList.all p with
    | false => rw [Bool.and_false]
    | true =>
      rw [Bool.and_true]
      refine (List.all_eq_true.mpr fun b hb => ?_).symm
      obtain ⟨b', hb', he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hmem b hb)
      rw [of_decide_eq_true he]
      exact List.all_eq_true.mp hp b' hb'
  · rfl

def checkFunctionOnce (p : Program) (fc : FuncCert) (c : FuncCode) : Bool :=
  checkParameters fc &&
  (blocksOnce fc c).all (fun b => checkBlockWithCalls p fc b && checkEdgeOnce fc c b)

theorem checkFunctionOnce_eq (p : Program) (fc : FuncCert) :
    checkFunctionOnce p fc (FuncCode.of fc) = checkFunction p fc := by
  simp only [checkFunctionOnce, checkFunction, blocksOnce_all, checkEdgeOnce_eq]

def checkFunctionLayoutOnce (W : Array Insn) (lmap : Std.HashMap String Nat) (fc : FuncCert)
    (c : FuncCode) (o : Nat) : Bool :=
  (blocksOnce fc c).all (checkLayoutOnce W lmap fc c o)

theorem checkFunctionLayoutOnce_eq (W : Array Insn) (lmap : Std.HashMap String Nat) (fc : FuncCert)
    (o : Nat) :
    checkFunctionLayoutOnce W lmap fc (FuncCode.of fc) o = checkFunctionLayoutWithMap W lmap fc o := by
  rw [checkFunctionLayoutOnce, blocksOnce_all, funext (checkLayoutOnce_eq W lmap fc o)]
  rfl

/-- `checkEntryPrologue` over the code and its labels. -/
def checkEntryPrologueWith (fc : FuncCert) (c : FuncCode) : Bool :=
  let find := fun name => c.labels[name]?
  let moves := prologueCode fc
  fc.func.isEntry && decide (c.code[0]? = some (.label "entrypoint")) &&
  decide (find "entrypoint" = some 0) &&
  checkPathWith (fun pc => c.code[pc]?) find (c.code.size + 1) 0 moves (1 + moves.length)

theorem checkEntryPrologueWith_eq (fc : FuncCert) :
    checkEntryPrologueWith fc (FuncCode.of fc) = checkEntryPrologue fc := by
  unfold checkEntryPrologueWith
  rw [FuncCode.of_labels, FuncCode.of_code]
  rfl

/-- `checkHelperPrologue` over the code and its labels. -/
def checkHelperPrologueWith (fc : FuncCert) (c : FuncCode) : Bool :=
  let find := fun name => c.labels[name]?
  let moves := prologueCode fc
  !fc.func.isEntry && checkParameters fc &&
  decide (c.code[0]? = some (.label fc.func.labelPrefix)) &&
  decide (find fc.func.labelPrefix = some 0) &&
  checkPathWith (fun pc => c.code[pc]?) find (c.code.size + 1) 0 moves (1 + moves.length)

theorem checkHelperPrologueWith_eq (fc : FuncCert) :
    checkHelperPrologueWith fc (FuncCode.of fc) = checkHelperPrologue fc := by
  unfold checkHelperPrologueWith
  rw [FuncCode.of_labels, FuncCode.of_code]
  rfl

/-- `checkProgramHelpersWithMap`. Each helper comes with the code of the program's own function. -/
def checkProgramHelpersOnce (p : Program) (whole : Array Insn) (lmap : Std.HashMap String Nat) :
    List ((FuncCert × Func) × Array Insn) → Nat → Bool
  | [], _ => true
  | ((fc, f), own) :: rest, offset =>
    let c := FuncCode.of fc
    decide (own = c.code) && checkHelperPrologueWith fc c && checkFunctionOnce p fc c &&
    checkPlaced whole c.code offset && checkLabelsWithMap lmap c.code offset &&
    decide (lmap[f.labelPrefix]? = some offset) &&
    checkFunctionLayoutOnce whole lmap fc c offset &&
    checkProgramHelpersOnce p whole lmap rest (offset + c.code.size)

theorem checkProgramHelpersOnce_eq (p : Program) (whole : Array Insn)
    (lmap : Std.HashMap String Nat) (pairs : List (FuncCert × Func)) (offset : Nat) :
    checkProgramHelpersOnce p whole lmap
        (pairs.map fun x => (x, generateFuncCodeWithAlloc x.2 x.1.alloc)) offset =
      checkProgramHelpersWithMap p whole lmap pairs offset := by
  induction pairs generalizing offset with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, checkProgramHelpersOnce, checkProgramHelpersWithMap, checkEmission,
      checkHelperPrologueWith_eq, checkFunctionOnce_eq, checkFunctionLayoutOnce_eq, FuncCode.of_code, ih]

/-- `validateMachineProgram`, generating the program's functions and the certificate's once each. -/
def validateMachineProgramOnce (p : Program) (ec : FuncCert) (hs : List FuncCert) : Bool :=
  let own := generateFuncCodeWithAlloc p.entry ec.alloc
  let helpers := (List.zip hs p.helpers.toList).map fun x =>
    (x, generateFuncCodeWithAlloc x.2 x.1.alloc)
  let whole := helpers.foldl (fun acc x => acc ++ x.2) own
  let lmap := buildLabelMap whole
  let c := FuncCode.of ec
  validateProgramRefinement p ec hs && decide (own = c.code) &&
  checkEntryPrologueWith ec c && checkFunctionOnce p ec c &&
  checkPlaced whole c.code 0 && checkLabelsWithMap lmap c.code 0 &&
  (checkFunctionLayoutOnce whole lmap ec c 0 &&
    checkProgramHelpersOnce p whole lmap helpers c.code.size)

@[csimp] theorem validateMachineProgram_eq_once :
    validateMachineProgram = validateMachineProgramOnce := by
  funext p ec hs
  have hw : ((List.zip hs p.helpers.toList).map fun x =>
      (x, generateFuncCodeWithAlloc x.2 x.1.alloc)).foldl (fun acc x => acc ++ x.2)
        (generateFuncCodeWithAlloc p.entry ec.alloc) = certifiedInsns p ec hs := by
    rw [List.foldl_map]
    rfl
  simp only [validateMachineProgram, validateMachineProgramOnce, hw, checkEmission,
    checkEntryPrologueWith_eq, checkFunctionOnce_eq, checkFunctionLayoutOnce_eq,
    checkProgramHelpersOnce_eq, FuncCode.of_code]

end LeanSVM.Compiler.MachineCheckOnce

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.MachineCheckOnce."
