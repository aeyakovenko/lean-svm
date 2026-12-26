import LeanSVM.Compiler.ProgramEndToEnd
import LeanSVM.Verify.Hygiene

/-!
Scalable per-block and per-function machine validation replay (`LeanSVM.Compiler.MachineReplay`).

Decomposes `ProgramEndToEnd.validateMachineProgram` into per-block layout witnesses
(`BlockLayoutWitness`), per-block replays (`BlockReplay`), per-function replays
(`FunctionReplay`), and whole-program composition (`MachineReplay`). Each block supplies
its comparison counter directly to avoid kernel-side search in `checkLayout`, and entry
plus helper replays compose algebraically without monolithic whole-program unfolding.
-/

namespace LeanSVM.Compiler.MachineReplay

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramBlockRefinement
open LeanSVM.Compiler.ProgramEdgeRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.CertifiedEmission
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramEndToEnd

/-! ### Per-Block Layout Witness (`BlockLayoutWitness`) and Block Replay (`BlockReplay`) -/

/-- Per-block layout witness supplying the emitter's comparison counter `cmpCounter`
    directly, avoiding kernel-side search over `List.range` in `checkLayout`. -/
structure BlockLayoutWitness where
  whole : Array Insn
  fc : FuncCert
  offset : Nat
  block : Block
  cmpCounter : Nat
  hCounterBound : cmpCounter ≤ (generateFuncCodeWithAlloc fc.func fc.alloc).size
  hEndPc : bodyPc whole fc offset block + (blockCode fc block cmpCounter).length = offset + termPc fc block
  hPlaced : checkPlaced whole (blockCode fc block cmpCounter).toArray (bodyPc whole fc offset block) = true
  hLabels : checkLabels whole (blockCode fc block cmpCounter).toArray (bodyPc whole fc offset block) = true

/-- A `BlockLayoutWitness` directly proves `ProgramEndToEnd.checkLayout = true` by
    exhibiting membership of `cmpCounter` in the search range. -/
theorem BlockLayoutWitness.checkLayout (w : BlockLayoutWitness) :
    ProgramEndToEnd.checkLayout w.whole w.fc w.offset w.block = true := by
  unfold ProgramEndToEnd.checkLayout
  apply List.any_eq_true.mpr
  refine ⟨w.cmpCounter, List.mem_range.mpr (Nat.lt_succ_of_le w.hCounterBound), ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨w.hEndPc, w.hPlaced⟩, w.hLabels⟩

/-- A `BlockLayoutWitness` directly certifies `Placed` for the block's statement slice. -/
theorem BlockLayoutWitness.placed (w : BlockLayoutWitness) :
    Placed w.whole (bodyPc w.whole w.fc w.offset w.block) (blockCode w.fc w.block w.cmpCounter) := by
  simpa using checkPlaced_sound _ _ _ w.hPlaced w.hLabels

/-- Per-block replay bundling layout placement with statement and edge validation. -/
structure BlockReplay where
  prog : Program
  layout : BlockLayoutWitness
  hStmts : checkBlockWithCalls prog layout.fc layout.block = true
  hEdge : checkEdgeRefinement layout.fc layout.block = true

/-! ### Per-Function Replay (`FunctionReplay`) -/

/-- Per-function replay witness decomposing `checkFunction`, `checkFunctionLayout`,
    placement, labels, prologue, emission agreement, and IR refinement for one function. -/
structure FunctionReplay where
  prog : Program
  whole : Array Insn
  func : Func
  fc : FuncCert
  offset : Nat
  hName : fc.func.name = func.name
  hLabelPrefix : fc.func.labelPrefix = func.labelPrefix
  hParamsEq : fc.func.params = func.params
  hBlocksEquiv : blocksLookupEquiv fc.func.blocks.toList func.blocks.toList = true
  hStack : fc.func.stackAllocBytes = func.stackAllocBytes
  hRefinement : validateFuncRefinementFull prog.helpers.toList func fc.alloc fc.inCert fc.outCert = true
  hEmission : checkEmission func fc = true
  hPrologue : if func.isEntry then checkEntryPrologue fc = true else checkHelperPrologue fc = true
  hParameters : checkParameters fc = true
  hPlaced : checkPlaced whole (generateFuncCodeWithAlloc fc.func fc.alloc) offset = true
  hLabels : checkLabels whole (generateFuncCodeWithAlloc fc.func fc.alloc) offset = true
  blockReplays : List BlockReplay
  hBlocksWellFormed : ∀ br ∈ blockReplays,
    br.prog = prog ∧ br.layout.whole = whole ∧ br.layout.fc = fc ∧ br.layout.offset = offset
  hBlocksCover : ∀ b ∈ fc.func.blocks.toList ++ fc.alloc.orderedBlocks.toList,
    ∃ br ∈ blockReplays, br.layout.block = b

/-- Per-function validation holds algebraically from the per-block witnesses. -/
theorem FunctionReplay.checkFunction (r : FunctionReplay) :
    ProgramEndToEnd.checkFunction r.prog r.fc = true := by
  unfold ProgramEndToEnd.checkFunction
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨r.hParameters, ?_⟩
  intro b hb
  obtain ⟨br, hbrMem, hbrBlock⟩ := r.hBlocksCover b hb
  obtain ⟨hbrProg, _, hbrFc, _⟩ := r.hBlocksWellFormed br hbrMem
  subst hbrBlock
  rw [← hbrProg, ← hbrFc]
  exact ⟨br.hStmts, br.hEdge⟩

/-- Per-function block-layout validation holds from the per-block counter witnesses. -/
theorem FunctionReplay.checkFunctionLayout (r : FunctionReplay) :
    ProgramEndToEnd.checkFunctionLayout r.whole r.fc r.offset = true := by
  unfold ProgramEndToEnd.checkFunctionLayout
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨br, hbrMem, hbrBlock⟩ := r.hBlocksCover b hb
  obtain ⟨_, hbrWhole, hbrFc, hbrOff⟩ := r.hBlocksWellFormed br hbrMem
  subst hbrBlock
  rw [← hbrWhole, ← hbrFc, ← hbrOff]
  exact br.layout.checkLayout

/-- `checkEmission` certifies exact emitted-code equality between `func` and `fc.func`. -/
theorem FunctionReplay.emission_eq (r : FunctionReplay) :
    generateFuncCodeWithAlloc r.func r.fc.alloc = generateFuncCodeWithAlloc r.fc.func r.fc.alloc :=
  of_decide_eq_true r.hEmission

/-- A `FunctionReplay` certifies `Placed` for the function's entire emitted code. -/
theorem FunctionReplay.placed (r : FunctionReplay) :
    Placed r.whole r.offset (generateFuncCodeWithAlloc r.fc.func r.fc.alloc).toList :=
  checkPlaced_sound _ _ _ r.hPlaced r.hLabels

/-! ### Helper-Chain Composition Lemmas -/

/-- Sequential offset-chaining invariant for a list of helper `FunctionReplay`s. -/
def HelperReplayChain (prog : Program) (whole : Array Insn) : List FunctionReplay → Nat → Prop
  | [], _ => True
  | hr :: rest, offset =>
      hr.prog = prog ∧ hr.whole = whole ∧ hr.func.isEntry = false ∧ hr.offset = offset ∧
      findLabelIdx whole hr.func.labelPrefix = some offset ∧
      HelperReplayChain prog whole rest (offset + (generateFuncCodeWithAlloc hr.fc.func hr.fc.alloc).size)

private theorem helpers_not_entry_of_chain (prog : Program) (whole : Array Insn)
    (hrs : List FunctionReplay) (offset : Nat) (hChain : HelperReplayChain prog whole hrs offset) :
    (hrs.map (·.func)).all (!·.isEntry) = true := by
  induction hrs generalizing offset with
  | nil => rfl
  | cons hr rest ih =>
    rcases hChain with ⟨_, _, hNotEntry, _, _, hRest⟩
    simp only [List.map_cons, List.all_cons, hNotEntry, Bool.not_false, Bool.true_and]
    exact ih _ hRest

private theorem helpers_meta_of_replays (hrs : List FunctionReplay) :
    (List.zip (hrs.map (·.fc)) (hrs.map (·.func))).all (fun (hc, hf) =>
      hc.func.name == hf.name && hc.func.labelPrefix == hf.labelPrefix &&
      hc.func.params == hf.params && blocksLookupEquiv hc.func.blocks.toList hf.blocks.toList &&
      hc.func.stackAllocBytes == hf.stackAllocBytes) = true := by
  induction hrs with
  | nil => rfl
  | cons hr rest ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨hr.hName, hr.hLabelPrefix⟩, hr.hParamsEq⟩, hr.hBlocksEquiv⟩, hr.hStack⟩, ih⟩

private theorem helpers_refinement_of_chain (prog : Program) (whole : Array Insn)
    (hrs : List FunctionReplay) (offset : Nat) (hChain : HelperReplayChain prog whole hrs offset) :
    (List.zip (hrs.map (·.fc)) (hrs.map (·.func))).all (fun (hc, hf) =>
      validateFuncRefinementFull prog.helpers.toList hf hc.alloc hc.inCert hc.outCert) = true := by
  induction hrs generalizing offset with
  | nil => rfl
  | cons hr rest ih =>
    rcases hChain with ⟨hProg, _, _, _, _, hRest⟩
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨hProg ▸ hr.hRefinement, ih _ hRest⟩

private theorem checkProgramHelpers_of_chain (prog : Program) (whole : Array Insn)
    (hrs : List FunctionReplay) (offset : Nat) (hChain : HelperReplayChain prog whole hrs offset) :
    checkProgramHelpers prog whole (List.zip (hrs.map (·.fc)) (hrs.map (·.func))) offset = true := by
  induction hrs generalizing offset with
  | nil => rfl
  | cons hr rest ih =>
    rcases hChain with ⟨hProg, hWhole, hNotEntry, hOff, hLbl, hRest⟩
    simp only [List.map_cons, List.zip_cons_cons, checkProgramHelpers, Bool.and_eq_true, decide_eq_true_eq]
    have hPro : checkHelperPrologue hr.fc = true := by
      have hp := hr.hPrologue
      simp only [hNotEntry, Bool.false_eq_true, ↓reduceIte] at hp
      exact hp
    refine ⟨⟨⟨⟨⟨⟨⟨hr.hEmission, hPro⟩, hProg ▸ hr.checkFunction⟩, hOff ▸ hWhole ▸ hr.hPlaced⟩,
      hOff ▸ hWhole ▸ hr.hLabels⟩, hLbl⟩, hOff ▸ hWhole ▸ hr.checkFunctionLayout⟩, ih _ hRest⟩

private theorem helpers_whole_of_chain (prog : Program) (whole : Array Insn)
    (hrs : List FunctionReplay) (offset : Nat) (hChain : HelperReplayChain prog whole hrs offset)
    (hr : FunctionReplay) (hMem : hr ∈ hrs) : hr.whole = whole := by
  induction hrs generalizing offset with
  | nil => cases hMem
  | cons h rest ih =>
    rcases hChain with ⟨_, hWhole, _, _, _, hRest⟩
    rcases List.mem_cons.mp hMem with rfl | hInRest
    · exact hWhole
    · exact ih _ hRest hInRest

private theorem foldl_emission_eq (hrs : List FunctionReplay) (acc : Array Insn) :
    (List.zip (hrs.map (·.fc)) (hrs.map (·.func))).foldl
      (fun a (hc, hf) => a ++ generateFuncCodeWithAlloc hf hc.alloc) acc =
    hrs.foldl (fun a hr => a ++ generateFuncCodeWithAlloc hr.fc.func hr.fc.alloc) acc := by
  induction hrs generalizing acc with
  | nil => rfl
  | cons hr rest ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
    rw [hr.emission_eq]
    exact ih _

/-! ### Whole-Program Machine Replay (`MachineReplay`) -/

/-- Whole-program machine replay composing an entry `FunctionReplay` and chained helper
    `FunctionReplay`s into `validateMachineProgram = true` without monolithic unfolding. -/
structure MachineReplay where
  prog : Program
  whole : Array Insn
  entryReplay : FunctionReplay
  helperReplays : List FunctionReplay
  hProgramCFG : checkProgramCFG prog = true
  hEntryIsEntry : prog.entry.isEntry = true
  hEntryProg : entryReplay.prog = prog
  hEntryWhole : entryReplay.whole = whole
  hEntryFunc : entryReplay.func = prog.entry
  hEntryOffset : entryReplay.offset = 0
  hHelpersFunc : helperReplays.map (·.func) = prog.helpers.toList
  hHelpersChain : HelperReplayChain prog whole helperReplays
    (generateFuncCodeWithAlloc entryReplay.fc.func entryReplay.fc.alloc).size
  hWhole : whole = certifiedInsns prog entryReplay.fc (helperReplays.map (·.fc))

/-- Composing entry and helper replays algebraically certifies `validateProgramRefinement`. -/
theorem MachineReplay.validateProgramRefinement (r : MachineReplay) :
    ProgramRefinement.validateProgramRefinement r.prog r.entryReplay.fc
      (r.helperReplays.map (·.fc)) = true := by
  unfold ProgramRefinement.validateProgramRefinement
  simp only [Bool.and_eq_true, beq_iff_eq]
  have hHelperLen : (r.helperReplays.map (·.fc)).length = r.prog.helpers.size := by
    have h1 := congrArg List.length r.hHelpersFunc
    simpa only [List.length_map, Array.length_toList] using h1
  have hNotEntry : r.prog.helpers.toList.all (!·.isEntry) = true := by
    rw [← r.hHelpersFunc]
    exact helpers_not_entry_of_chain r.prog r.whole r.helperReplays _ r.hHelpersChain
  have hMeta :
      (List.zip (r.helperReplays.map (·.fc)) r.prog.helpers.toList).all (fun (hc, hf) =>
        hc.func.name == hf.name && hc.func.labelPrefix == hf.labelPrefix &&
        hc.func.params == hf.params && blocksLookupEquiv hc.func.blocks.toList hf.blocks.toList &&
        hc.func.stackAllocBytes == hf.stackAllocBytes) = true := by
    rw [← r.hHelpersFunc]
    exact helpers_meta_of_replays r.helperReplays
  have hEntryRef : validateFuncRefinementFull r.prog.helpers.toList r.prog.entry
      r.entryReplay.fc.alloc r.entryReplay.fc.inCert r.entryReplay.fc.outCert = true := by
    rw [← r.hEntryFunc, ← r.hEntryProg]
    exact r.entryReplay.hRefinement
  have hHelpersRef := helpers_refinement_of_chain r.prog r.whole r.helperReplays _ r.hHelpersChain
  rw [r.hHelpersFunc] at hHelpersRef
  refine ⟨⟨⟨⟨⟨⟨⟨r.hEntryIsEntry, hNotEntry⟩, r.hProgramCFG⟩,
    ⟨⟨⟨r.hEntryFunc ▸ r.entryReplay.hName, r.hEntryFunc ▸ r.entryReplay.hParamsEq⟩,
      r.hEntryFunc ▸ r.entryReplay.hBlocksEquiv⟩, r.hEntryFunc ▸ r.entryReplay.hStack⟩⟩,
    hHelperLen⟩, hMeta⟩, hEntryRef⟩, hHelpersRef⟩

/-- Composes entry and helper `FunctionReplay`s into
    `ProgramEndToEnd.validateMachineProgram = true` without unfolding all functions
    in one monolithic kernel reduction. -/
theorem MachineReplay.validateMachineProgram (r : MachineReplay) :
    ProgramEndToEnd.validateMachineProgram r.prog r.entryReplay.fc
      (r.helperReplays.map (·.fc)) = true := by
  rw [ProgramEndToEnd.validateMachineProgram_eq]
  simp only [Bool.and_eq_true]
  have hEntryPro : checkEntryPrologue r.entryReplay.fc = true := by
    have hp := r.entryReplay.hPrologue
    rw [r.hEntryFunc, r.hEntryIsEntry] at hp
    simpa only [↓reduceIte] using hp
  have hHelpers :
      checkProgramHelpers r.prog r.whole
        (List.zip (r.helperReplays.map (·.fc)) r.prog.helpers.toList)
        (generateFuncCodeWithAlloc r.entryReplay.fc.func r.entryReplay.fc.alloc).size = true := by
    rw [← r.hHelpersFunc]
    exact checkProgramHelpers_of_chain r.prog r.whole r.helperReplays _ r.hHelpersChain
  rw [← r.hWhole]
  exact ⟨⟨⟨⟨⟨⟨r.validateProgramRefinement, r.hEntryFunc ▸ r.entryReplay.hEmission⟩, hEntryPro⟩,
    r.hEntryProg ▸ r.entryReplay.checkFunction⟩,
    r.hEntryOffset ▸ r.hEntryWhole ▸ r.entryReplay.hPlaced⟩,
    r.hEntryOffset ▸ r.hEntryWhole ▸ r.entryReplay.hLabels⟩,
    ⟨r.hEntryOffset ▸ r.hEntryWhole ▸ r.entryReplay.checkFunctionLayout, hHelpers⟩⟩

/-- Global label uniqueness across all replayed functions (entry and helpers): any two
    occurrences of the same label resolve to the exact same global PC in `r.whole`. -/
theorem MachineReplay.labelsUnique (r : MachineReplay)
    (f1 f2 : FunctionReplay)
    (hf1 : f1 ∈ r.entryReplay :: r.helperReplays) (hf2 : f2 ∈ r.entryReplay :: r.helperReplays)
    (i1 i2 : Nat) (name : String)
    (h1 : (generateFuncCodeWithAlloc f1.fc.func f1.fc.alloc)[i1]? = some (.label name))
    (h2 : (generateFuncCodeWithAlloc f2.fc.func f2.fc.alloc)[i2]? = some (.label name)) :
    f1.offset + i1 = f2.offset + i2 := by
  have hWholeEq : ∀ f ∈ r.entryReplay :: r.helperReplays, f.whole = r.whole := fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact r.hEntryWhole
    · exact helpers_whole_of_chain r.prog r.whole r.helperReplays _ r.hHelpersChain f hm
  have hl1 := checkLabels_sound r.whole _ f1.offset (hWholeEq f1 hf1 ▸ f1.hLabels) i1 name h1
  have hl2 := checkLabels_sound r.whole _ f2.offset (hWholeEq f2 hf2 ▸ f2.hLabels) i2 name h2
  exact Option.some.inj (hl1.symm.trans hl2)

/-- Standalone pre-construction emission equality: `certifiedInsns` equals the sequential
    concatenation of each replayed function's certificate-emitted code, without requiring a
    pre-built `MachineReplay` (allowing downstream drivers to discharge `MachineReplay.hWhole`). -/
theorem certifiedInsns_eq_foldl (prog : Program) (entryReplay : FunctionReplay)
    (helperReplays : List FunctionReplay)
    (hEntryFunc : entryReplay.func = prog.entry)
    (hHelpersFunc : helperReplays.map (·.func) = prog.helpers.toList) :
    certifiedInsns prog entryReplay.fc (helperReplays.map (·.fc)) =
      helperReplays.foldl
        (fun acc hr => acc ++ generateFuncCodeWithAlloc hr.fc.func hr.fc.alloc)
        (generateFuncCodeWithAlloc entryReplay.fc.func entryReplay.fc.alloc) := by
  unfold certifiedInsns
  rw [← hHelpersFunc, ← hEntryFunc, entryReplay.emission_eq]
  exact foldl_emission_eq helperReplays _

/-- Certified emission equality: `certifiedInsns` equals the sequential concatenation
    of each replayed function's certificate-emitted code. -/
theorem MachineReplay.emission_eq (r : MachineReplay) :
    certifiedInsns r.prog r.entryReplay.fc (r.helperReplays.map (·.fc)) =
      r.helperReplays.foldl
        (fun acc hr => acc ++ generateFuncCodeWithAlloc hr.fc.func hr.fc.alloc)
        (generateFuncCodeWithAlloc r.entryReplay.fc.func r.entryReplay.fc.alloc) :=
  certifiedInsns_eq_foldl r.prog r.entryReplay r.helperReplays r.hEntryFunc r.hHelpersFunc

/-- End-to-end operational soundness lifted directly from `MachineReplay` to
    `ProgramEndToEnd.validateMachineProgram_sound`. -/
theorem MachineReplay.sound (r : MachineReplay) (x : Input) (y : Output)
    (ha : MachineAdmissible r.prog r.entryReplay.fc (r.helperReplays.map (·.fc)) x)
    (hi : IRHalts r.prog x y) :
    ∃ z, MachineHalts r.whole r.prog.rodata x z ∧ ObsEq x y z := by
  rw [r.hWhole]
  apply validateMachineProgram_sound
  · exact r.validateMachineProgram
  · exact ha
  · exact hi

/-! ### Concrete Multi-Function Kernel-Checked Replay Witness -/

private def demoCallReplay : BlockReplay :=
  ⟨demoProgram,
    ⟨demoInsns, demoEntryCert, 0, demoCall, 0, Nat.zero_le _, by cbv, by cbv, by cbv⟩,
    by cbv, demo_branch_checked⟩

private def demoYesReplay : BlockReplay :=
  ⟨demoProgram,
    ⟨demoInsns, demoEntryCert, 0, demoYes, 0, Nat.zero_le _, by cbv, by cbv, by cbv⟩,
    by cbv, by cbv⟩

private def demoNoReplay : BlockReplay :=
  ⟨demoProgram,
    ⟨demoInsns, demoEntryCert, 0, demoNo, 0, Nat.zero_le _, by cbv, by cbv, by cbv⟩,
    by cbv, by cbv⟩

private def demoHelperBlockReplay : BlockReplay :=
  ⟨demoProgram,
    ⟨demoInsns, demoHelperCert, 11, demoHelperBlock, 0, Nat.zero_le _, by cbv, by cbv, by cbv⟩,
    by cbv, by cbv⟩

/-- Concrete per-function replay for `demoEntry` (3 blocks, helper call and branch). -/
def demoEntryReplay : FunctionReplay :=
  { prog := demoProgram, whole := demoInsns, func := demoEntry, fc := demoEntryCert, offset := 0,
    hName := rfl, hLabelPrefix := rfl, hParamsEq := rfl, hBlocksEquiv := (by cbv), hStack := rfl,
    hRefinement := (by cbv), hEmission := (by cbv), hPrologue := (by cbv),
    hParameters := (by cbv), hPlaced := (by cbv), hLabels := (by cbv),
    blockReplays := [demoCallReplay, demoYesReplay, demoNoReplay],
    hBlocksWellFormed := by
      intro br hbr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
      rcases hbr with rfl | rfl | rfl
      all_goals exact ⟨rfl, rfl, rfl, rfl⟩,
    hBlocksCover := by
      intro b hb
      change b ∈ [demoCall, demoYes, demoNo] ++ [demoCall, demoYes, demoNo] at hb
      simp only [List.mem_append, or_self, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨demoCallReplay, List.mem_cons_self .., rfl⟩
      · exact ⟨demoYesReplay, by simp, rfl⟩
      · exact ⟨demoNoReplay, by simp, rfl⟩ }

/-- Concrete per-function replay for `demoHelper` (spilling helper at offset 11). -/
def demoHelperReplay : FunctionReplay :=
  { prog := demoProgram, whole := demoInsns, func := demoHelper, fc := demoHelperCert, offset := 11,
    hName := rfl, hLabelPrefix := rfl, hParamsEq := rfl, hBlocksEquiv := (by cbv), hStack := rfl,
    hRefinement := (by cbv), hEmission := (by cbv), hPrologue := (by cbv),
    hParameters := (by cbv), hPlaced := (by cbv), hLabels := (by cbv),
    blockReplays := [demoHelperBlockReplay],
    hBlocksWellFormed := by
      intro br hbr
      simp only [List.mem_singleton] at hbr
      subst hbr
      exact ⟨rfl, rfl, rfl, rfl⟩,
    hBlocksCover := by
      intro b hb
      change b ∈ [demoHelperBlock] ++ [demoHelperBlock] at hb
      simp only [List.mem_append, or_self, List.mem_singleton] at hb
      subst hb
      exact ⟨demoHelperBlockReplay, List.mem_cons_self .., rfl⟩ }

/-- Assembled multi-function `MachineReplay` for `demoProgram`. -/
def demoMachineReplay : MachineReplay :=
  { prog := demoProgram, whole := demoInsns, entryReplay := demoEntryReplay,
    helperReplays := [demoHelperReplay], hProgramCFG := (by cbv), hEntryIsEntry := rfl,
    hEntryProg := rfl, hEntryWhole := rfl, hEntryFunc := rfl, hEntryOffset := rfl,
    hHelpersFunc := rfl, hHelpersChain := ⟨rfl, rfl, rfl, (by cbv), (by cbv), trivial⟩,
    hWhole := demo_emission.symm }

/-- Kernel-checked whole-program validation composed from per-block and per-function witnesses. -/
theorem demo_replay_validateMachineProgram :
    ProgramEndToEnd.validateMachineProgram demoProgram demoEntryCert [demoHelperCert] = true :=
  demoMachineReplay.validateMachineProgram

/-- Concrete emission equality instantiated from `MachineReplay.emission_eq`. -/
theorem demo_replay_emission_eq :
    certifiedInsns demoProgram demoEntryCert [demoHelperCert] =
      generateFuncCodeWithAlloc demoEntry demoEntryCert.alloc ++
        generateFuncCodeWithAlloc demoHelper demoHelperCert.alloc :=
  demoMachineReplay.emission_eq

/-- Concrete operational soundness lifted through `MachineReplay.sound`. -/
theorem demo_replay_sound :
    ∃ z, MachineHalts demoInsns demoProgram.rodata demoInput z ∧ ObsEq demoInput demoOutput z :=
  demoMachineReplay.sound demoInput demoOutput demo_admissible demo_ir_halts

/-! ### Negative Kernel Checks (Corrupted Placement, Register Mapping, and Label) -/

/-- Corrupted register mapping: maps entry vreg 0 to reserved scratch register `r0`. -/
def demoCorruptRegCert : FuncCert :=
  { demoEntryCert with
    alloc := { demoEntryCert.alloc with
      locs := (({} : Std.HashMap VReg Loc).insert 0 (.reg .r0)).insert 1 (.reg .r7) } }

/-- Negative check: corrupted placement is rejected by `checkLayout`. -/
theorem negative_corrupted_placement_rejected :
    ProgramEndToEnd.checkLayout demoCorruptPlacement demoHelperCert 11 demoHelperBlock ≠ true := by
  decide +kernel

/-- Negative check: corrupted register mapping is rejected by `validateMachineProgram`. -/
theorem negative_corrupted_regmap_rejected :
    ProgramEndToEnd.validateMachineProgram demoProgram demoCorruptRegCert [demoHelperCert] ≠ true := by
  cbv

/-- Negative check: duplicate label collision is rejected by `checkLabels`. -/
theorem negative_corrupted_label_rejected :
    checkLabels demoLabelCollision (generateFuncCodeWithAlloc demoHelper demoHelperCert.alloc) 11 ≠ true := by
  decide +kernel

/-- Negative checks: `decide` / `cbv` cannot certify corrupted placement, register mapping, or label. -/
example : True := by
  fail_if_success
    (have _ : ProgramEndToEnd.checkLayout demoCorruptPlacement demoHelperCert 11 demoHelperBlock = true := by
      decide +kernel)
  fail_if_success
    (have _ : ProgramEndToEnd.validateMachineProgram demoProgram demoCorruptRegCert [demoHelperCert] = true := by
      cbv)
  fail_if_success
    (have _ : checkLabels demoLabelCollision
      (generateFuncCodeWithAlloc demoHelper demoHelperCert.alloc) 11 = true := by decide +kernel)
  trivial

end LeanSVM.Compiler.MachineReplay

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.MachineReplay."
