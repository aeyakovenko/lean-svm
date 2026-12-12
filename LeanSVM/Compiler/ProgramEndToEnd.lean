import LeanSVM.Compiler.CertifiedEmission
import LeanSVM.Compiler.ProgramBlockRefinement
import LeanSVM.Compiler.ProgramEdgeRefinement
import LeanSVM.Compiler.ProgramCallRefinement
import LeanSVM.Compiler.LowerIRBridge
import LeanSVM.Verify.Hygiene

/-!
Composition checks for Step 28. The statement walk uses the same backwards liveness
transfer as the allocation checker. Calls are checked both at their current occurrence
and at all occurrences recorded by the certificate. Helper prologues use the parameter
ABI moves without imposing the entrypoint label or the entry-function flag.

The static package certifies exact body placement and liveness. Whole-array operational
bridges preserve suspended caller spills. Fuel induction simulates mixed statements,
recursive calls, and CFG edges up to a fetched exit, which the caller or entrypoint executes.
The final theorem observes the exact certified instruction array.
-/

namespace LeanSVM.Compiler.ProgramEndToEnd

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramBlockRefinement
open LeanSVM.Compiler.ProgramEdgeRefinement
open LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.CertifiedEmission
open LeanSVM.Compiler.LowerObservation

/-- Statements handled by the call simulation rather than `evalIRStmt`. -/
def callLike : Stmt → Bool
  | .call .. => true
  | .syscall .. => true
  | _ => false

/-- Check the live-after set at this occurrence as well as certificate-wide occurrences. -/
def checkStatement (p : Program) (fc : FuncCert) (s : Stmt) (live : List VReg) : Bool :=
  if callLike s then
    checkCallRefinement p fc s && checkCallRefinementAt p fc live s
  else stmtOk fc s live

/-- Backwards statement walk, including calls, with an explicit computed live-in set. -/
def checkBodyWithCalls (p : Program) (fc : FuncCert) :
    List Stmt → List VReg → Option (List VReg)
  | [], live => some live
  | s :: rest, live =>
    match checkBodyWithCalls p fc rest live with
    | none => none
    | some mid =>
      if checkStatement p fc s mid then some (liveBeforeStmt s mid) else none

/-- The statement checker accepts ordinary blocks through the Step 25 interface. -/
def checkBlockWithCalls (p : Program) (fc : FuncCert) (b : Block) : Bool :=
  (blockLiveOut fc b).all (vregLocValid (fcBase fc) (fcTotal fc) fc.alloc) &&
    (checkBodyWithCalls p fc b.stmts.toList (blockLiveOut fc b)).isSome

/-- Each successful cons check exposes the exact live-after set of the head. -/
theorem checkBodyWithCalls_cons (p : Program) (fc : FuncCert) (s : Stmt)
    (rest : List Stmt) (out before : List VReg)
    (h : checkBodyWithCalls p fc (s :: rest) out = some before) :
    ∃ mid, checkBodyWithCalls p fc rest out = some mid ∧
      checkStatement p fc s mid = true ∧ before = liveBeforeStmt s mid := by
  cases hr : checkBodyWithCalls p fc rest out with
  | none => simp [checkBodyWithCalls, hr] at h
  | some mid =>
    by_cases hs : checkStatement p fc s mid = true
    · simp only [checkBodyWithCalls, hr, hs, ↓reduceIte, Option.some.injEq] at h
      exact ⟨mid, rfl, hs, h.symm⟩
    · simp [checkBodyWithCalls, hr, hs] at h

/-- Call checks expose the public Step 27 simulation, including this occurrence. -/
theorem checked_call (p : Program) (fc : FuncCert) (s : Stmt) (live : List VReg)
    (hc : callLike s = true) (h : checkStatement p fc s live = true) :
    CallSimulation p fc s ∧ CallSimulationAt p fc live s := by
  simp only [checkStatement, hc, ↓reduceIte, Bool.and_eq_true] at h
  exact ⟨checkCallRefinement_sound p fc s h.1, checkCallRefinementAt_sound p fc live s h.2⟩

/-- Ordinary checks expose the public Step 25 per-statement checker. -/
theorem checked_plain (p : Program) (fc : FuncCert) (s : Stmt) (live : List VReg)
    (hc : callLike s = false) (h : checkStatement p fc s live = true) :
    stmtOk fc s live = true := by
  simpa only [checkStatement, hc, Bool.false_eq_true, ↓reduceIte] using h

/-- With no calls, the new backwards walk is exactly the existing block check. -/
theorem checkBodyWithCalls_plain (p : Program) (fc : FuncCert) (ss : List Stmt)
    (live : List VReg) (hn : ∀ s ∈ ss, callLike s = false) :
    checkBodyWithCalls p fc ss live = checkBody fc ss live := by
  induction ss generalizing live with
  | nil => rfl
  | cons s rest ih =>
    have hs := hn s (List.mem_cons_self ..)
    have hr := ih live (fun t ht => hn t (List.mem_cons_of_mem s ht))
    simp only [checkBodyWithCalls, checkBody, hr]
    cases checkBody fc rest live
    · rfl
    · simp only [checkStatement, hs, Bool.false_eq_true, ↓reduceIte]

/-- Ordinary blocks retain the complete Step 25 operational simulation. -/
theorem checkBlockWithCalls_plain_sound (p : Program) (fc : FuncCert) (b : Block)
    (hn : ∀ s ∈ b.stmts.toList, callLike s = false)
    (h : checkBlockWithCalls p fc b = true) : BlockSimulation fc b := by
  apply checkBlockRefinement_sound
  simpa only [checkBlockWithCalls, checkBlockRefinement,
    checkBodyWithCalls_plain p fc b.stmts.toList (blockLiveOut fc b) hn] using h

/-- A proof-relevant record of the checker results at every statement occurrence.
    This records static checks only, without assuming machine execution. -/
inductive CheckedStatements (p : Program) (fc : FuncCert) :
    List Stmt → List VReg → List VReg → Prop
  | nil (live) : CheckedStatements p fc [] live live
  | cons (s rest out mid)
      (tail : CheckedStatements p fc rest out mid)
      (head : checkStatement p fc s mid = true) :
      CheckedStatements p fc (s :: rest) out (liveBeforeStmt s mid)

/-- The executable walk supplies all per-occurrence checks. -/
theorem checkBodyWithCalls_sound (p : Program) (fc : FuncCert) (ss : List Stmt)
    (out before : List VReg) (h : checkBodyWithCalls p fc ss out = some before) :
    CheckedStatements p fc ss out before := by
  induction ss generalizing before with
  | nil =>
    simp only [checkBodyWithCalls, Option.some.injEq] at h
    subst before
    exact .nil out
  | cons s rest ih =>
    obtain ⟨mid, hr, hs, hb⟩ := checkBodyWithCalls_cons p fc s rest out before h
    subst before
    exact .cons s rest out mid (ih mid hr) hs

/-- Successful block checking produces a backwards chain ending at its live-out set. -/
theorem checkBlockWithCalls_checked (p : Program) (fc : FuncCert) (b : Block)
    (h : checkBlockWithCalls p fc b = true) :
    ∃ before, CheckedStatements p fc b.stmts.toList (blockLiveOut fc b) before := by
  have hh := (Bool.and_eq_true_iff.mp h).2
  obtain ⟨before, hb⟩ := Option.isSome_iff_exists.mp hh
  exact ⟨before, checkBodyWithCalls_sound p fc _ _ _ hb⟩

/-- ABI parameter validity shared by entry and helper functions. -/
def checkParameters (fc : FuncCert) : Bool :=
  decide (fc.func.params.size ≤ 5) && listNoDup fc.func.params.toList &&
  pairwiseDisjointLocs fc.alloc fc.func.params.toList &&
  fc.func.params.toList.all (fun v =>
    vregLocValid (fcBase fc) (fcTotal fc) fc.alloc v &&
    match getLoc fc.alloc v with
    | .imm _ => false
    | _ => true)

/-- Parameter checks provide the hypotheses of the parallel ABI move theorem. -/
theorem checkParameters_sound (fc : FuncCert) (h : checkParameters fc = true) :
    fc.func.params.toList.length ≤ 5 ∧ listNoDup fc.func.params.toList = true ∧
    pairwiseDisjointLocs fc.alloc fc.func.params.toList = true ∧
    ∀ p ∈ fc.func.params.toList,
      vregLocValid (fcBase fc) (fcTotal fc) fc.alloc p = true ∧
      ∀ v, getLoc fc.alloc p ≠ .imm v := by
  simp only [checkParameters, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨by simpa using h.1.1.1, h.1.1.2, h.1.2, ?_⟩
  intro p hp
  obtain ⟨hv, hn⟩ := h.2 p hp
  refine ⟨hv, ?_⟩
  intro v he
  rw [he] at hn
  contradiction

/-- Helpers start at their own label and execute the same incoming ABI parameter moves. -/
def checkHelperPrologue (fc : FuncCert) : Bool :=
  let code := generateFuncCodeWithAlloc fc.func fc.alloc
  !fc.func.isEntry && checkParameters fc &&
  decide (code[0]? = some (.label fc.func.labelPrefix)) &&
  decide (findLabelIdx code fc.func.labelPrefix = some 0) &&
  checkPath code (code.size + 1) 0 (prologueCode fc) (1 + (prologueCode fc).length)

theorem checkHelperPrologue_parameters (fc : FuncCert) (h : checkHelperPrologue fc = true) :
    checkParameters fc = true := by
  simp only [checkHelperPrologue, Bool.and_eq_true] at h
  exact h.1.1.1.2

/-- A helper prologue really executes in its generated array and preserves control context. -/
theorem helperPrologue_runs (fc : FuncCert) (h : checkHelperPrologue fc = true)
    (s : MachineState) (hp : s.pc = 0) (hs : s.status = .running) :
    ∃ n z, runEdge fc n s = z ∧ z.pc = 1 + (prologueCode fc).length ∧
      z.status = .running ∧
      dataState z = execStraight (prologueCode fc) (dataState s) ∧
      z.frames = s.frames ∧ z.host = s.host := by
  have hh := (Bool.and_eq_true_iff.mp h).2
  exact checkPath_sound _ _ _ _ _ hh s hp hs

/-- Helpers refine incoming parameters without an entry-function premise. -/
theorem helperPrologue_refines (fc : FuncCert) (h : checkHelperPrologue fc = true)
    (outer : UInt64 → Prop) (live : List VReg) (irst : IRState) (s : MachineState)
    (hp : s.pc = 0) (hs : s.status = .running)
    (hSub : ∀ v ∈ live, v ∈ fc.func.params.toList)
    (hMem : MemAgreeOutside (fun a => outer a ∨
      inFrameSpill irst.stackPtr (fcBase fc) (fcTotal fc) a) irst.mem s.mem)
    (hSp : irst.stackPtr = s.regs .r10) (hRo : irst.rodataBase = s.rodataBase)
    (hArgs : ∀ i (hi : i < fc.func.params.toList.length),
      irst.vregs fc.func.params.toList[i] = s.regs ([Reg.r1, .r2, .r3, .r4, .r5][i]'(by
        have hLen := (checkParameters_sound fc (checkHelperPrologue_parameters fc h)).1
        simp only [List.length_cons, List.length_nil] at *
        omega))) :
    ∃ n z, runEdge fc n s = z ∧ z.pc = 1 + (prologueCode fc).length ∧
      z.status = .running ∧ z.frames = s.frames ∧ z.host = s.host ∧
      Refines fc outer live irst (dataState z) := by
  obtain ⟨n, z, hn, hz, hst, hd, hf, hh⟩ := helperPrologue_runs fc h s hp hs
  obtain ⟨hLen, hND, hDisj, hValid⟩ :=
    checkParameters_sound fc (checkHelperPrologue_parameters fc h)
  refine ⟨n, z, hn, hz, hst, hf, hh, ?_⟩
  rw [hd]
  exact emitParallelLocMoves_refines_entryPrologue fc.alloc (fcBase fc) (fcTotal fc)
    outer fc.func.params.toList live irst (dataState s) hLen hND hValid hDisj hSub hMem hSp hRo hArgs

/-- All instructions of a local function are present at an explicit whole-program offset. -/
def checkPlaced (whole localCode : Array Insn) (offset : Nat) : Bool :=
  (List.range localCode.size).all fun i => decide (whole[offset + i]? = localCode[i]?)

/-- First label resolution must agree with the local function after relocation.
    This rejects collisions between helper names, block labels and comparison labels. -/
def checkLabels (whole localCode : Array Insn) (offset : Nat) : Bool :=
  (List.range localCode.size).all fun i =>
    match localCode[i]? with
    | some (.label name) => decide (findLabelIdx whole name = some (offset + i))
    | _ => true

/-- Every local label resolves to its actual globally placed PC. -/
theorem checkLabels_sound (whole localCode : Array Insn) (offset : Nat)
    (h : checkLabels whole localCode offset = true) (i : Nat) (name : String)
    (hi : localCode[i]? = some (.label name)) :
    findLabelIdx whole name = some (offset + i) := by
  have hb : i < localCode.size := (Array.getElem?_eq_some_iff.mp hi).1
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr hb)
  simpa only [hi, decide_eq_true_eq] using hh

/-- Indexed fetch and label facts construct the recursive placement relation. -/
theorem placed_of_fetch (whole : Array Insn) (code : List Insn) (pc : Nat)
    (hf : ∀ i (_hi : i < code.length), whole[pc + i]? = code[i]?)
    (hl : ∀ i (_hi : i < code.length) name,
      code[i]? = some (.label name) → findLabelIdx whole name = some (pc + i)) :
    Placed whole pc code := by
  induction code generalizing pc with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Nat.add_zero, List.getElem?_cons_zero] using hf 0 (by simp)
    · intro name hn
      simpa using hl 0 (by simp) name (by simpa using hn)
    · apply ih (pc + 1)
      · intro i hi
        simpa only [List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          hf (i + 1) (by simpa using hi)
      · intro i hi name hn
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          hl (i + 1) (by simpa using hi) name hn

/-- Fetches and first-label resolution together imply Step 25 placement. -/
theorem checkPlaced_sound (whole localCode : Array Insn) (offset : Nat)
    (h : checkPlaced whole localCode offset = true)
    (hl : checkLabels whole localCode offset = true) :
    Placed whole offset localCode.toList := by
  apply placed_of_fetch
  · intro i hi
    have hb : i < localCode.size := by simpa using hi
    have he := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hb))
    simpa only [Array.getElem?_toList] using he
  · intro i hi name hn
    apply checkLabels_sound whole localCode offset hl i name
    simpa only [Array.getElem?_toList] using hn

/-- Transfer a checked path into an array with corresponding fetches and label resolution. -/
theorem checkPath_relocate (localCode whole : Array Insn) (offset : Nat)
    (hf : ∀ pc i, localCode[pc]? = some i → whole[offset + pc]? = some i)
    (hl : ∀ name pc, findLabelIdx localCode name = some pc →
      findLabelIdx whole name = some (offset + pc))
    (fuel pc : Nat) (moves : List Insn) (target : Nat)
    (h : checkPath localCode fuel pc moves target = true) :
    checkPath whole fuel (offset + pc) moves (offset + target) = true := by
  induction fuel generalizing pc moves with
  | zero => simp [checkPath] at h
  | succ fuel ih =>
    simp only [checkPath] at h ⊢
    have ht : (offset + pc == offset + target) = (pc == target) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Nat.add_left_cancel_iff]
    rw [ht]
    split at h
    · rename_i he
      simp only [he, ↓reduceIte]
    · rename_i he
      rw [ite_eq_right he]
      cases hi : localCode[pc]? with
      | none => simp [hi] at h
      | some i =>
        rw [hf pc i hi]
        cases i with
        | label name =>
          simp only [hi] at h
          change checkPath whole fuel (offset + pc + 1) moves (offset + target) = true
          simpa only [Nat.add_assoc] using ih (pc + 1) moves h
        | ja name =>
          simp only [hi] at h
          cases hj : findLabelIdx localCode name with
          | none => simp [hj] at h
          | some dst =>
            rw [hj] at h
            change (match findLabelIdx whole name with
              | some dst => checkPath whole fuel dst moves (offset + target)
              | none => false) = true
            rw [hl name dst hj]
            exact ih dst moves h
        | _ =>
          all_goals
            cases moves with
            | nil => simp [hi] at h
            | cons j rest =>
              simp only [hi, Bool.and_eq_true] at h
              simp only [Bool.and_eq_true]
              refine ⟨h.1, ?_⟩
              simpa only [Nat.add_assoc] using ih (pc + 1) rest h.2

/-- Selected conditional destinations relocate with both jump polarities. -/
theorem choiceDest_relocate (localCode whole : Array Insn) (offset : Nat)
    (hl : ∀ name pc, findLabelIdx localCode name = some pc →
      findLabelIdx whole name = some (offset + pc))
    (pc : Nat) (name : String) (choice : Bool) (dst : Nat)
    (h : choiceDest localCode pc name choice = some dst) :
    choiceDest whole (offset + pc) name choice = some (offset + dst) := by
  cases choice with
  | false =>
    simp only [choiceDest, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
    omega
  | true => exact hl name dst h

/-- Both polarities of Step 26's checked conditional paths transfer to the whole array. -/
theorem checkChoice_relocate (localCode whole : Array Insn) (offset : Nat)
    (hf : ∀ pc i, localCode[pc]? = some i → whole[offset + pc]? = some i)
    (hl : ∀ name pc, findLabelIdx localCode name = some pc →
      findLabelIdx whole name = some (offset + pc))
    (fuel pc : Nat) (test : EdgeTest) (choice : Bool) (moves : List Insn) (target : Nat)
    (h : checkChoice localCode fuel pc test choice moves target = true) :
    checkChoice whole fuel (offset + pc) test choice moves (offset + target) = true := by
  unfold checkChoice at h ⊢
  cases hi : localCode[pc]? with
  | none => simp [hi] at h
  | some i =>
    rw [hf pc i hi]
    simp only [hi] at h
    dsimp only at h ⊢
    generalize he : (if i = test.insn (branchLabel i) then some choice
      else if i = test.neg.insn (branchLabel i) then some (!choice) else none) = polarity at h ⊢
    cases polarity with
    | none => contradiction
    | some taken =>
      dsimp only at h ⊢
      cases hd : choiceDest localCode pc (branchLabel i) taken with
      | none => simp [hd] at h
      | some dst =>
        simp only [hd] at h
        rw [choiceDest_relocate localCode whole offset hl pc (branchLabel i) taken dst hd]
        exact checkPath_relocate localCode whole offset hf hl fuel dst moves target h

/-- A successful local label lookup identifies the actual label instruction. -/
theorem findLabelList_fetch (code : List Insn) (name : String) (pc : Nat)
    (h : findLabelList name code = some pc) : code[pc]? = some (.label name) := by
  induction code generalizing pc with
  | nil => simp [findLabelList] at h
  | cons i rest ih =>
    cases i with
    | label label =>
      by_cases he : label = name
      · subst label
        simp only [findLabelList, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst pc
        rfl
      · simp only [findLabelList, beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ↓reduceIte] at h
        cases hr : findLabelList name rest with
        | none => simp [hr] at h
        | some n =>
          simp only [hr, Option.map_some, Option.some.injEq] at h
          subst pc
          simpa only [List.getElem?_cons_succ] using ih n hr
    | _ =>
      all_goals
        simp only [findLabelList] at h
        cases hr : findLabelList name rest with
        | none => simp [hr] at h
        | some n =>
          simp only [hr, Option.map_some, Option.some.injEq] at h
          subst pc
          simpa only [List.getElem?_cons_succ] using ih n hr

/-- Placement checks relocate all paths accepted by Step 26. -/
theorem checkPlaced_path (whole localCode : Array Insn) (offset : Nat)
    (hp : checkPlaced whole localCode offset = true)
    (hl : checkLabels whole localCode offset = true)
    (fuel pc : Nat) (moves : List Insn) (target : Nat)
    (h : checkPath localCode fuel pc moves target = true) :
    checkPath whole fuel (offset + pc) moves (offset + target) = true := by
  apply checkPath_relocate localCode whole offset _ _ fuel pc moves target h
  · intro pc i hi
    have hb : pc < localCode.size := (Array.getElem?_eq_some_iff.mp hi).1
    have hh := List.all_eq_true.mp hp pc (List.mem_range.mpr hb)
    exact (of_decide_eq_true hh).trans hi
  · intro name pc hi
    apply checkLabels_sound whole localCode offset hl pc name
    simpa only [Array.getElem?_toList] using findLabelList_fetch localCode.toList name pc hi

/-- First statement PC, after the entry prologue or a non-entry block label. -/
def bodyPc (W : Array Insn) (fc : FuncCert) (o : Nat) (b : Block) : Nat :=
  if b.id == 0 then o + (1 + (prologueCode fc).length)
  else (findLabelIdx W (blockLabel fc.func b.id)).getD W.size + 1

/-- Certify the exact statement slice, including the emitter's comparison counter. -/
def checkLayout (W : Array Insn) (fc : FuncCert) (o : Nat) (b : Block) : Bool :=
  (List.range ((generateFuncCodeWithAlloc fc.func fc.alloc).size + 1)).any fun c =>
    let L := blockCode fc b c
    let a := bodyPc W fc o b
    decide (a + L.length = o + termPc fc b) &&
      checkPlaced W L.toArray a && checkLabels W L.toArray a

theorem checkLayout_sound (W : Array Insn) (fc : FuncCert) (o : Nat) (b : Block)
    (h : checkLayout W fc o b = true) :
    ∃ c, Placed W (bodyPc W fc o b) (blockCode fc b c) ∧
      bodyPc W fc o b + (blockCode fc b c).length = o + termPc fc b := by
  obtain ⟨c, _, hh⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  exact ⟨c, by simpa using checkPlaced_sound _ _ _ hh.1.2 hh.2, hh.1.1⟩

/-- Check source blocks as well as the exact emission order. -/
def checkFunctionLayout (W : Array Insn) (fc : FuncCert) (o : Nat) : Bool :=
  (fc.func.blocks.toList ++ fc.alloc.orderedBlocks.toList).all (checkLayout W fc o)

/-- Compare the actual emitted arrays, so certificate flags and prefixes cannot drift. -/
def checkEmission (f : Func) (fc : FuncCert) : Bool :=
  decide (generateFuncCodeWithAlloc f fc.alloc = generateFuncCodeWithAlloc fc.func fc.alloc)

/-- Check every block in both the source lookup table and the emission order. -/
def checkFunction (p : Program) (fc : FuncCert) : Bool :=
  checkParameters fc &&
  (fc.func.blocks.toList ++ fc.alloc.orderedBlocks.toList).all (fun b =>
    checkBlockWithCalls p fc b && checkEdgeRefinement fc b)

/-- Program-aware helper placement walk: helper bodies resolve calls against the full program. -/
def checkProgramHelpers (p : Program) (whole : Array Insn) :
    List (FuncCert × Func) → Nat → Bool
  | [], _ => true
  | (fc, f) :: rest, offset =>
    let code := generateFuncCodeWithAlloc fc.func fc.alloc
    checkEmission f fc && checkHelperPrologue fc && checkFunction p fc &&
    checkPlaced whole code offset && checkLabels whole code offset &&
    decide (findLabelIdx whole f.labelPrefix = some offset) &&
    checkFunctionLayout whole fc offset &&
    checkProgramHelpers p whole rest (offset + code.size)

/-- Whole-program static validation, including exact certified emission and label resolution. -/
def validateMachineProgram (p : Program) (ec : FuncCert) (hs : List FuncCert) : Bool :=
  let whole := certifiedInsns p ec hs
  let entryCode := generateFuncCodeWithAlloc ec.func ec.alloc
  validateProgramRefinement p ec hs && checkEmission p.entry ec &&
  checkEntryPrologue ec && checkFunction p ec &&
  checkPlaced whole entryCode 0 && checkLabels whole entryCode 0 &&
  (checkFunctionLayout whole ec 0 &&
    checkProgramHelpers p whole (List.zip hs p.helpers.toList) entryCode.size)

/-- Validator acceptance retains all previously established program checks. -/
theorem validateMachineProgram_refinement (p : Program) (ec : FuncCert) (hs : List FuncCert)
    (h : validateMachineProgram p ec hs = true) : validateProgramRefinement p ec hs = true := by
  simp only [validateMachineProgram, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1

/-- Entry validation uses the entry-specific checker only. -/
theorem validateMachineProgram_entry (p : Program) (ec : FuncCert) (hs : List FuncCert)
    (h : validateMachineProgram p ec hs = true) : checkEntryPrologue ec = true := by
  simp only [validateMachineProgram, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-- Entry code is checked at PC zero in the exact instruction array shipped by certification. -/
theorem validateMachineProgram_placed (p : Program) (ec : FuncCert) (hs : List FuncCert)
    (h : validateMachineProgram p ec hs = true) :
    Placed (certifiedInsns p ec hs) 0 (generateFuncCodeWithAlloc ec.func ec.alloc).toList := by
  simp only [validateMachineProgram, Bool.and_eq_true] at h
  exact checkPlaced_sound _ _ _ h.1.1.2 h.1.2

/-- Every source or emitted entry block has both statement and terminator checks. -/
theorem validateMachineProgram_block (p : Program) (ec : FuncCert) (hs : List FuncCert)
    (h : validateMachineProgram p ec hs = true) (b : Block)
    (hb : b ∈ ec.func.blocks.toList ++ ec.alloc.orderedBlocks.toList) :
    checkBlockWithCalls p ec b = true ∧ EdgeSimulation ec b := by
  simp only [validateMachineProgram, Bool.and_eq_true] at h
  have hf := (Bool.and_eq_true_iff.mp h.1.1.1.2).2
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hf b hb)
  exact ⟨hh.1, checkEdgeRefinement_sound ec b hh.2⟩

/-- The operational machine reads rodata through mirrored memory, so its pool argument
    does not change any transition. -/
theorem machineRun_rodata (insns : Array Insn) (ro ro' : ByteArray) (fuel : Nat)
    (s : MachineState) : machineRun insns ro fuel s = machineRun insns ro' fuel s := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    exact congrArg (fun z => match machineStep? insns ro z with
      | some next => next
      | none => z) ih

/-- Entry marshaling refines the input in the actual certified whole-program array. -/
theorem entryPrologue_refines_whole (p : Program) (ec : FuncCert) (hs : List FuncCert)
    (h : validateMachineProgram p ec hs = true)
    (outer : UInt64 → Prop) (live : List VReg) (ir : IRState) (s : MachineState)
    (hp : s.pc = 0) (hRun : s.status = .running)
    (hSub : ∀ v ∈ live, v ∈ ec.func.params.toList)
    (hMem : MemAgreeOutside (fun a => outer a ∨
      inFrameSpill ir.stackPtr (fcBase ec) (fcTotal ec) a) ir.mem s.mem)
    (hSp : ir.stackPtr = s.regs .r10) (hRo : ir.rodataBase = s.rodataBase)
    (hArgs : ∀ i (hi : i < ec.func.params.toList.length),
      ir.vregs ec.func.params.toList[i] = s.regs ([Reg.r1, .r2, .r3, .r4, .r5][i]'(by
        have hh := h
        simp only [validateMachineProgram, Bool.and_eq_true] at hh
        have hl := (checkParameters_sound ec
          (Bool.and_eq_true_iff.mp hh.1.1.1.2).1).1
        simp only [List.length_cons, List.length_nil] at *
        omega))) :
    ∃ n z, machineRun (certifiedInsns p ec hs) p.rodata n s = z ∧
      z.pc = 1 + (prologueCode ec).length ∧ z.status = .running ∧
      z.frames = s.frames ∧ z.host = s.host ∧ Refines ec outer live ir (dataState z) := by
  have hc := validateMachineProgram_entry p ec hs h
  have hh := h
  simp only [validateMachineProgram, Bool.and_eq_true] at hh
  have hparams := (Bool.and_eq_true_iff.mp hh.1.1.1.2).1
  obtain ⟨hLen, hND, hDisj, hValid⟩ := checkParameters_sound ec hparams
  have hpath := (Bool.and_eq_true_iff.mp hc).2
  have ht := checkPlaced_path _ _ 0 hh.1.1.2 hh.1.2 _ _ _ _ hpath
  obtain ⟨n, z, hn, hz, hst, hd, hf, hhost⟩ :=
    checkPath_sound _ _ _ _ _ ht s hp hRun
  refine ⟨n, z, ?_, by simpa only [Nat.zero_add] using hz, hst, hf, hhost, ?_⟩
  · rw [machineRun_rodata _ p.rodata ByteArray.empty]
    exact hn
  · rw [hd]
    exact emitParallelLocMoves_refines_entryPrologue ec.alloc (fcBase ec) (fcTotal ec)
      outer ec.func.params.toList live ir (dataState s) hLen hND hValid hDisj hSub hMem hSp hRo hArgs

/-- Live variables required at a source block's statement entry. -/
def need (fc : FuncCert) (b : Block) : List VReg :=
  if b.id == 0 then fc.func.params.toList
  else lookupLive fc.inCert b.id ++ b.params.toList

/-- Both backwards checkers use the same transfer, independently of their guards. -/
theorem backward_transfer (base total : Nat) (alloc : AllocResult)
    (ss : List Stmt) (out before : List VReg)
    (h : checkStmtsBackward base total alloc ss out = some before) :
    before = ss.foldl (fun live s => liveBeforeStmt s live) out := by
  induction ss generalizing out with
  | nil => exact (Option.some.inj h).symm
  | cons s rest ih =>
    let guard := stmtDstValid base total alloc s &&
      s.usedRegs.toList.all (vregLocValid base total alloc) &&
      stmtRegSafety alloc s out &&
      match s.defReg? with
      | none => true
      | some d => out.all (fun u => u == d || !locsConflict (getLoc alloc d) (getLoc alloc u))
    change (if guard then checkStmtsBackward base total alloc rest (liveBeforeStmt s out)
      else none) = some before at h
    cases hg : guard with
    | false => simp [hg] at h
    | true => exact ih _ (by simpa only [hg, ↓reduceIte] using h)

/-- The proof-relevant statement walk identifies its live-in exactly. -/
theorem CheckedStatements.transfer {p : Program} {fc : FuncCert}
    {ss : List Stmt} {out before : List VReg}
    (h : CheckedStatements p fc ss out before) :
    before = ss.foldr liveBeforeStmt out := by
  induction h with
  | nil => rfl
  | cons s rest out mid tail head ih =>
    exact congrArg (liveBeforeStmt s) ih

/-- Recover block lookup equality without imposing an extra ordering condition. -/
theorem lookup_equiv {as bs : List Block} (h : blocksLookupEquiv as bs = true) (bid : BlockId) :
    findBlock? as bid = findBlock? bs bid := by
  simp only [blocksLookupEquiv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  cases ha : findBlock? as bid with
  | some a =>
    have hm := List.mem_of_find?_eq_some ha
    have hi := eq_of_beq (List.find?_some (p := fun b : Block => b.id == bid) ha)
    exact (hi ▸ h.1.2 a hm).symm
  | none =>
    cases hb : findBlock? bs bid with
    | none => rfl
    | some b =>
      have hm := List.mem_of_find?_eq_some hb
      have hi := eq_of_beq (List.find?_some (p := fun b : Block => b.id == bid) hb)
      have he := hi ▸ h.2 b hm
      rw [ha] at he
      contradiction

/-- Every terminator use is a direct operand or belongs to an outgoing argument list. -/
theorem term_use (t : Term) (v : VReg) (h : v ∈ t.usedRegs.toList) :
    v ∈ t.directUses ∨ ∃ bid args, (bid, args) ∈ t.edges ∧ v ∈ args.toList := by
  cases t
  all_goals simp only [Term.usedRegs, Term.directUses, Term.edges, Array.toList_append,
    List.toList_toArray, List.mem_append, List.mem_cons] at h ⊢
  all_goals grind

/-- Edge arguments are already certified live-out by the allocation checker. -/
theorem alloc_term_live (fc : FuncCert) (b : Block)
    (h : checkAllocCert fc.func fc.alloc fc.inCert fc.outCert = true)
    (hb : b ∈ fc.alloc.orderedBlocks.toList) :
    liveAtTerm fc b ⊆ blockLiveOut fc b := by
  simp only [checkAllocCert, Bool.and_eq_true, List.all_eq_true] at h
  have he := (h.2 b hb).1.1.1.2
  intro v hv
  simp only [liveAtTerm, List.mem_append] at hv
  rcases hv with hv | hv
  · exact List.mem_append_left _ hv
  · rcases term_use b.term v hv with hd | ⟨bid, args, ha, hm⟩
    · by_cases ho : v ∈ lookupLive fc.outCert b.id
      · exact List.mem_append_left _ ho
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hd, by simpa using ho⟩)
    · have hh := he (bid, args) ha
      cases ht : findBlock? fc.alloc.orderedBlocks.toList bid with
      | none => simp [ht] at hh
      | some tb =>
        simp only [ht, Bool.and_eq_true, List.all_eq_true] at hh
        exact List.mem_append_left _ (List.contains_iff_mem.mp (hh.1.2 v hm).1)

/-- The fixed-point inclusion applies to the exact computed live-in, including calls. -/
theorem alloc_before (fc : FuncCert) (b : Block) (p : Program) (before : List VReg)
    (h : checkAllocCert fc.func fc.alloc fc.inCert fc.outCert = true)
    (hb : b ∈ fc.alloc.orderedBlocks.toList)
    (hc : CheckedStatements p fc b.stmts.toList (blockLiveOut fc b) before) :
    ∀ v ∈ before, v ∈ b.params.toList ∨
      (b.id = 0 ∧ v ∈ fc.func.params.toList) ∨ v ∈ lookupLive fc.inCert b.id := by
  simp only [checkAllocCert, Bool.and_eq_true, List.all_eq_true] at h
  have hs := (h.2 b hb).2
  cases he : checkStmtsBackward (fcBase fc) (fcTotal fc) fc.alloc b.stmts.toList.reverse
      (blockLiveOut fc b) with
  | none => simp only [fcBase, fcTotal, blockLiveOut] at he
            rw [he] at hs
            contradiction
  | some live =>
    have he' := he
    simp only [fcBase, fcTotal, blockLiveOut] at he'
    rw [he'] at hs
    have ht := backward_transfer _ _ _ _ _ _ he
    rw [List.foldl_reverse] at ht
    have hsame : live = before := ht.trans hc.transfer.symm
    intro v hv
    have hh := List.all_eq_true.mp hs v (hsame.symm ▸ hv)
    simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Array.contains_iff_mem,
      List.contains_iff_mem, Array.mem_toList_iff, or_assoc] using hh

/-- Static facts needed by the operational induction, with no execution assumptions. -/
structure Ready (p : Program) (W : Array Insn) (f : Func) (fc : FuncCert) (o : Nat) : Prop where
  params : fc.func.params = f.params
  source : ∀ bid, findBlock? f.blocks.toList bid = findBlock? fc.func.blocks.toList bid
  ordered : ∀ bid, findBlock? fc.func.blocks.toList bid = findBlock? fc.alloc.orderedBlocks.toList bid
  placed : checkPlaced W (generateFuncCodeWithAlloc fc.func fc.alloc) o = true
  labels : checkLabels W (generateFuncCodeWithAlloc fc.func fc.alloc) o = true
  prologue : if f.isEntry then checkEntryPrologue fc = true else checkHelperPrologue fc = true
  blocks : ∀ b ∈ fc.func.blocks.toList, ∃ c L,
    Placed W (bodyPc W fc o b) (blockCode fc b c) ∧
    bodyPc W fc o b + (blockCode fc b c).length = o + termPc fc b ∧
    CheckedStatements p fc b.stmts.toList (blockLiveOut fc b) L ∧
    L ⊆ need fc b ∧ liveAtTerm fc b ⊆ blockLiveOut fc b ∧ EdgeSimulation fc b ∧
    (∀ t a, (t, a) ∈ b.term.edges → t ≠ 0)

/-- Assemble the static package from the independent executable checkers. -/
theorem ready_of_checks (p : Program) (W : Array Insn) (f : Func) (fc : FuncCert) (o : Nat)
    (hparams : fc.func.params = f.params) (hstack : fc.func.stackAllocBytes = f.stackAllocBytes)
    (hequiv : blocksLookupEquiv fc.func.blocks.toList f.blocks.toList = true)
    (hfull : validateFuncRefinementFull p.helpers.toList f fc.alloc fc.inCert fc.outCert = true)
    (hp : checkPlaced W (generateFuncCodeWithAlloc fc.func fc.alloc) o = true)
    (hl : checkLabels W (generateFuncCodeWithAlloc fc.func fc.alloc) o = true)
    (hpro : if f.isEntry then checkEntryPrologue fc = true else checkHelperPrologue fc = true)
    (hfun : checkFunction p fc = true) (hlayout : checkFunctionLayout W fc o = true) :
    Ready p W f fc o := by
  simp only [validateFuncRefinementFull, Bool.and_eq_true] at hfull
  have halloc : checkAllocCert fc.func fc.alloc fc.inCert fc.outCert = true := by
    simpa only [checkAllocCert, hparams, hstack] using hfull.1.1.1.1.2
  have hsource := lookup_equiv hequiv
  have horder := lookup_equiv hfull.1.1.2
  have hcertorder : ∀ bid,
      findBlock? fc.func.blocks.toList bid = findBlock? fc.alloc.orderedBlocks.toList bid :=
    fun bid => (hsource bid).trans (horder bid)
  refine ⟨hparams, fun bid => (hsource bid).symm, hcertorder, hp, hl, hpro, ?_⟩
  intro b hb
  have hfind : findBlock? fc.func.blocks.toList b.id = some b := by
    have he := hequiv
    simp only [blocksLookupEquiv, Bool.and_eq_true, List.all_eq_true] at he
    have hf1 : findBlock? f.blocks.toList b.id = some b := eq_of_beq (he.1.2 b hb)
    rw [← hsource] at hf1
    exact hf1
  have hbo : b ∈ fc.alloc.orderedBlocks.toList :=
    List.mem_of_find?_eq_some (hcertorder b.id ▸ hfind)
  have hbf := List.mem_append_left fc.alloc.orderedBlocks.toList hb
  obtain ⟨c, hc, hpc⟩ := checkLayout_sound W fc o b (List.all_eq_true.mp hlayout b hbf)
  have checks := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hfun).2 b hbf)
  obtain ⟨L, hL⟩ := checkBlockWithCalls_checked p fc b checks.1
  refine ⟨c, L, hc, hpc, hL, ?_, alloc_term_live fc b halloc hbo,
    checkEdgeRefinement_sound fc b checks.2, ?_⟩
  · intro v hv
    have hfixed := alloc_before fc b p L halloc hbo hL v hv
    by_cases hz : b.id = 0
    · have hentry := hfull.1.2
      have he : findBlock? fc.alloc.orderedBlocks.toList 0 = some b := by
        simpa only [hz] using (hcertorder b.id).symm.trans hfind
      rw [he] at hentry
      obtain ⟨hempty, hin⟩ := Bool.and_eq_true_iff.mp hentry
      have hbp : b.params.toList = [] := by simpa using hempty
      simp only [need, hz, beq_self_eq_true, ↓reduceIte]
      rcases hfixed with hv | ⟨_, hv⟩ | hv
      · simp [hbp] at hv
      · exact hv
      · have hi := List.all_eq_true.mp hin v (by simpa only [hz] using hv)
        simpa only [← hparams, Array.contains_iff_mem, Array.mem_toList_iff] using hi
    · simp only [need, beq_eq_false_iff_ne.mpr hz, Bool.false_eq_true, ↓reduceIte]
      rcases hfixed with hv | ⟨he, _⟩ | hv
      · exact List.mem_append_right _ hv
      · exact False.elim (hz he)
      · exact List.mem_append_left _ hv
  · intro t a ha
    have hblock := List.all_eq_true.mp hfull.2 b hbo
    have hh := List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hblock).1).2 (t, a) ha
    simpa using hh

/-- Entry acceptance supplies the complete static package at offset zero. -/
theorem ready_entry (p : Program) (ec : FuncCert) (hs : List FuncCert)
    (hv : validateMachineProgram p ec hs = true) :
    Ready p (certifiedInsns p ec hs) p.entry ec 0 := by
  have hr := validateMachineProgram_refinement p ec hs hv
  simp only [validateProgramRefinement, Bool.and_eq_true] at hr
  have he := hr.1.1.1.1.2
  simp only [beq_iff_eq] at he
  have hi := hr.1.1.1.1.1.1.1
  have hp := validateMachineProgram_entry p ec hs hv
  simp only [validateMachineProgram, Bool.and_eq_true] at hv
  apply ready_of_checks p _ p.entry ec 0 he.1.1.2 he.2 he.1.2 hr.1.2
    hv.1.1.2 hv.1.2 _ hv.1.1.1.2 hv.2.1
  simpa only [hi, ↓reduceIte] using hp

/-- Extract a helper's offset by walking the checked, ordered placement list. -/
theorem helper_offset (p : Program) (W : Array Insn) (pairs : List (FuncCert × Func))
    (start : Nat) (hc : FuncCert) (hf : Func)
    (h : checkProgramHelpers p W pairs start = true) (hm : (hc, hf) ∈ pairs) :
    ∃ o, checkPlaced W (generateFuncCodeWithAlloc hc.func hc.alloc) o = true ∧
      checkLabels W (generateFuncCodeWithAlloc hc.func hc.alloc) o = true ∧
      checkHelperPrologue hc = true ∧ checkFunction p hc = true ∧
      checkFunctionLayout W hc o = true ∧ findLabelIdx W hf.labelPrefix = some o := by
  induction pairs generalizing start with
  | nil => contradiction
  | cons pair rest ih =>
    rcases pair with ⟨fc, f⟩
    simp only [checkProgramHelpers, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact ⟨start, h.1.1.1.1.2, h.1.1.1.2, h.1.1.1.1.1.1.2,
        h.1.1.1.1.1.2, h.1.2, h.1.1.2⟩
    · exact ih _ h.2 hm

/-- Helper lookup and the certificate zip agree, including the label-prefix ABI. -/
theorem ready_helper (p : Program) (ec : FuncCert) (hs : List FuncCert) (name : String) (hf : Func)
    (hv : validateMachineProgram p ec hs = true)
    (hh : findHelper? p.helpers.toList name = some hf) :
    ∃ hc ∈ hs, ∃ o, hc.func.name = hf.name ∧
      findLabelIdx (certifiedInsns p ec hs) name = some o ∧
      Ready p (certifiedInsns p ec hs) hf hc o := by
  have hr := validateMachineProgram_refinement p ec hs hv
  simp only [validateProgramRefinement, Bool.and_eq_true] at hr
  have hlen : p.helpers.toList.length ≤ hs.length := by
    have he := eq_of_beq hr.1.1.1.2
    simp only [Array.length_toList, he, Nat.le_refl]
  have hm : hf ∈ p.helpers.toList := by
    exact List.mem_of_find?_eq_some hh
  have hname : hf.labelPrefix = name := eq_of_beq (List.find?_some (p := fun f : Func => f.labelPrefix == name) hh)
  rw [← List.map_snd_zip hlen] at hm
  obtain ⟨⟨hc, f⟩, hpair, he⟩ := List.mem_map.mp hm
  dsimp only at he
  subst f
  have hhc : hc ∈ hs := List.of_mem_zip hpair |>.1
  have he := List.all_eq_true.mp hr.1.1.2 (hc, hf) hpair
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  have hfull := List.all_eq_true.mp hr.2 (hc, hf) hpair
  have hi := List.all_eq_true.mp hr.1.1.1.1.1.1.2 hf (List.mem_of_find?_eq_some hh)
  have hi' : hf.isEntry = false := by simpa only [Bool.not_eq_true'] using hi
  have hp := hv
  simp only [validateMachineProgram, Bool.and_eq_true] at hp
  obtain ⟨o, hplaced, hlabels, hpro, hfun, hlayout, hlabel⟩ :=
    helper_offset p _ _ _ hc hf hp.2.2 hpair
  refine ⟨hc, hhc, o, he.1.1.1.1, hname ▸ hlabel, ?_⟩
  apply ready_of_checks p _ hf hc o he.1.1.2 he.2 he.1.2 hfull
    hplaced hlabels _ hfun hlayout
  simpa only [hi', Bool.false_eq_true, ↓reduceIte] using hpro


/-- The frame geometry required at a particular invocation. The saved frames contain only
    spill regions, rather than any assertion about the result of machine execution. -/
def FrameAdmissible (x : Input) (fc : FuncCert) (depth : Nat)
    (saved : List (UInt64 × Nat × Nat)) (sp : UInt64) : Prop :=
  sp = x.initStackSp + 4096 * UInt64.ofNat depth ∧
  depth < maxCallDepth ∧
  4096 ≤ x.initStackSp.toNat ∧
  x.initStackSp.toNat + 4096 * depth < 2 ^ 64 ∧
  (∀ a, inFrameSpill sp (fcBase fc) (fcTotal fc) a → x.privateRegion a) ∧
  ∀ frame ∈ saved, ∀ a, inFrameSpill sp (fcBase fc) (fcTotal fc) a →
    ¬ inFrameSpill frame.1 frame.2.1 frame.2.2 a

/-- Host calls must tolerate arbitrary differences in private memory. In particular this
    includes host metadata, whose equality does not follow from a byte-memory frame alone. -/
def SyscallAdmissible (x : Input) (ir : IRState) (env : Host) (sym : String)
    (args : Array VReg) : Prop :=
  ∀ (mem : UInt64 → UInt8) (rv : UInt64) (mem' : UInt64 → UInt8) (env' : Host),
    MemAgreeOutside x.privateRegion ir.mem mem →
    SpillFrame x.privateRegion x.privateRegion
      (fun m => solanaSyscallSem.call sym (evalCallArgs ir args) m env)
      ir.mem mem rv mem' env'

/-- Memory premises along the actual statement evaluator. The callback concerns only the
    callee's IR-side safety. Neither this predicate nor the callback mentions machine runs. -/
def StatementsAdmissible (p : Program) (hs : List FuncCert) (x : Input) (fuel : Nat)
    (calleeSafe : Func → FuncCert → IRState → Host → Prop) :
    List Stmt → IRState → Host → Prop
  | [], _, _ => True
  | s :: rest, ir, env =>
    match s with
    | .syscall d sym args =>
      SyscallAdmissible x ir env sym args ∧
      ∀ rv mem' env', solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env =
        some (rv, mem', env') →
        StatementsAdmissible p hs x fuel calleeSafe rest (retState ir d rv mem') env'
    | .call d name args =>
      ∀ hf, findHelper? p.helpers.toList name = some hf → args.size = hf.params.size →
        (∀ hc ∈ hs, hc.func.name = hf.name →
          calleeSafe hf hc
            (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
              ir.rodataBase ir.rodataBytes) env) ∧
        (∀ rv mem' env', evalIRProgBlocks p solanaSyscallSem hf fuel 0
          (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
            ir.rodataBase ir.rodataBytes) env = .halted rv mem' env' →
          StatementsAdmissible p hs x fuel calleeSafe rest (retState ir d rv mem') env')
    | _ =>
      stmtMemDisjointFromSpills x.privateRegion ir s ∧
      ∀ ir', evalIRStmt s ir = some ir' →
        StatementsAdmissible p hs x fuel calleeSafe rest ir' env

/-- Fuel-indexed runtime premises. Only visited successors and invoked helpers are checked.
    The recursion follows the IR evaluator, including its strictly smaller fuel at calls.
    Saved spill regions enforce separation between every pair of simultaneously active frames. -/
def BlocksAdmissible (p : Program) (hs : List FuncCert) (x : Input) :
    Nat → Func → FuncCert → Nat → List (UInt64 × Nat × Nat) → BlockId → IRState → Host → Prop
  | 0, _, _, _, _, _, _, _ => True
  | fuel + 1, f, fc, depth, saved, bid, ir, env =>
    FrameAdmissible x fc depth saved ir.stackPtr ∧
    ∀ b, findBlock? f.blocks.toList bid = some b →
      StatementsAdmissible p hs x fuel
        (fun hf hc st md => BlocksAdmissible p hs x fuel hf hc (depth + 1)
          ((ir.stackPtr, fcBase fc, fcTotal fc) :: saved) 0 st md)
        b.stmts.toList ir env ∧
      ∀ ir' env', evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel
        b.stmts.toList ir env = some (ir', env') →
        ∀ tgt args, evalIRTerm b.term ir' = .jump tgt args →
          ∀ tb, findBlock? f.blocks.toList tgt = some tb → args.size = tb.params.size →
            BlocksAdmissible p hs x fuel f fc depth saved tgt
              (LowerProofs.bindBlockParams tb.params args ir') env'

/-- Runtime and memory assumptions for whole-program simulation. All executions mentioned
    here are IR executions used to identify the accesses and active frames being checked.
    There is no machine-execution witness, refinement conclusion, or halting assumption. -/
def MachineAdmissible (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) : Prop :=
  RodataMirror x.initMem x.rodataBase p.rodata ∧
  ∀ fuel, BlocksAdmissible p hs x fuel p.entry ec 0 [] 0
    (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) x.hostState

/-- An accepted ordinary statement supplies its operational simulation in the whole array. -/
theorem checked_plain_sim (p : Program) (fc : FuncCert) (s : Stmt) (live : List VReg)
    (hc : callLike s = false) (h : checkStatement p fc s live = true)
    (cnt : Nat) (insns : Array Insn) (ro : ByteArray) (pc : Nat) (sp : UInt64)
    (priv : UInt64 → Prop) (ir ir' : IRState) (ms : MachineState)
    (hp : Placed insns pc (stmtCode fc s cnt)) (hm : ms.pc = pc)
    (hr : BlockStateRel fc (liveBeforeStmt s live) sp priv ir ms)
    (he : evalIRStmt s ir = some ir')
    (hs : stmtMemDisjointFromSpills
      (fun a => priv a ∨ inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a) ir s) :
    StmtResult fc live sp priv ir' insns ro ms (pc + (stmtCode fc s cnt).length) := by
  exact stmt_sim fc s live (checked_plain p fc s live hc h) cnt insns ro pc sp priv ir ir' ms
    hp hm hr he hs

/-- Spill frames belonging to suspended callers. -/
abbrev Saved := List (UInt64 × Nat × Nat)

/-- Preserve every private byte in every suspended spill frame. -/
def Keeps (x : Input) (S : Saved) (s z : MachineState) : Prop :=
  ∀ fr ∈ S, ∀ a, x.privateRegion a →
    inFrameSpill fr.1 fr.2.1 fr.2.2 a → z.mem a = s.mem a

/-- A running machine poised at a fetched exit, before popping its caller. -/
def PreExit (W : Array Insn) (ro : ByteArray) (x : Input) (S : Saved)
    (s : MachineState) (y : Output) : Prop :=
  ∃ z, RunsTo W ro s z ∧ z.status = .running ∧ W[z.pc]? = some .exit ∧
    z.frames = s.frames ∧ z.regs .r0 = y.retCode ∧ z.host = y.finalHost ∧
    z.rodataBase = s.rodataBase ∧ MemAgreeOutside x.privateRegion y.finalMem z.mem ∧
    Keeps x S s z

theorem Keeps.refl (x : Input) (S : Saved) (s : MachineState) : Keeps x S s s :=
  fun _ _ _ _ _ => rfl

theorem Keeps.trans {x : Input} {S : Saved} {s t z : MachineState}
    (hst : Keeps x S s t) (htz : Keeps x S t z) : Keeps x S s z :=
  fun fr hf a hp ha => (htz fr hf a hp ha).trans (hst fr hf a hp ha)

/-- Writes confined to the active frame cannot change suspended spill slots. -/
theorem keeps_of_frame (x : Input) (fc : FuncCert) (d : Nat) (S : Saved) (sp : UInt64)
    (s z : MachineState) (ha : FrameAdmissible x fc d S sp)
    (hm : MemAgreeOutside (inFrameSpill sp (fcBase fc) (fcTotal fc)) z.mem s.mem) :
    Keeps x S s z := by
  intro fr hf a hp hs
  exact hm a (fun hc => ha.2.2.2.2.2 fr hf a hc hs)

/-- Lift a safe list execution only when each instruction is fetched from the whole array. -/
theorem runsTo_runInsns (W : Array Insn) (ro : ByteArray) (L : List Insn) (s : MachineState)
    (hp : Placed W s.pc L) (hr : s.status = .running)
    (hs : ∀ i ∈ L, SafeInsn i = true) : RunsTo W ro s (runInsns W s L) := by
  induction L generalizing s with
  | nil => exact RunsTo.refl W ro s
  | cons i rest ih =>
    have hi := hs i (List.mem_cons_self ..)
    have he := stepAt_safe W s i hi
    have hrun : RunsTo W ro s (stepAt W s i) :=
      ⟨1, machineRun_stepTo W ro 0 s s i rfl hr hp.1⟩
    apply hrun.trans
    apply ih (stepAt W s i)
    · simpa only [he] using hp.2.2
    · rw [he]
    · exact fun j hj => hs j (List.mem_cons_of_mem i hj)

/-- Narrow a syscall's private-memory frame to the current spill region. -/
theorem syscall_frame_narrow (P F : UInt64 → Prop)
    (run : Mem → Option (UInt64 × Mem × Host)) (m n : Mem) (v : UInt64) (m' : Mem) (h : Host)
    (hsub : ∀ a, F a → P a) (hf : SpillFrame P P run m n v m' h) :
    SpillFrame (fun a => P a ∨ F a) F run m n v m' h := by
  refine ⟨hf.1, ?_⟩
  intro hi mem2 hm
  obtain ⟨ha, hk⟩ := hf.2 hi mem2 hm
  exact ⟨ha.mono (fun _ hp => Or.inl hp), fun a ha => hk a (hsub a ha)⟩

/-- Execute the fetched top-level exit and expose its observed output. -/
theorem preExit_halts (W : Array Insn) (ro : ByteArray) (x : Input) (y : Output)
    (hm : RodataMirror x.initMem x.rodataBase ro)
    (h : PreExit W ro x [] (initState x) y) :
    ∃ z, MachineHalts W ro x z ∧ ObsEq x y z := by
  obtain ⟨s, ⟨n, hn⟩, hr, hf, hframes, hret, hhost, _, hmem, _⟩ := h
  let z : Output := ⟨s.regs .r0, s.mem, s.host⟩
  refine ⟨z, ?_, hret.symm, hhost.symm, hmem⟩
  refine ⟨initState x, stepAt W s .exit, ⟨rfl, hm⟩,
    ⟨n + 1, machineRun_stepTo W ro n _ _ _ hn hr hf⟩, ?_⟩
  simp only [initState] at hframes
  simp only [MachineOutputRel, stepAt, hframes, z]
  trivial

/-- Ordinary IR operations cannot observe replacement of disjoint private memory. -/
theorem plain_shadow (P : UInt64 → Prop) (ir ir' : IRState) (m : Mem) (s : Stmt)
    (h : evalIRStmt s ir = some ir') (hm : MemAgreeOutside P ir.mem m)
    (hs : stmtMemDisjointFromSpills P ir s) :
    ∃ m', evalIRStmt s (ir.setMem m) = some (ir'.setMem m') ∧
      MemAgreeOutside P ir'.mem m' ∧ (∀ a, P a → m' a = m a) ∧
      stmtMemDisjointFromSpills P (ir.setMem m) s := by
  have loads (addr : UInt64) (sz : MemSize)
      (haddr : ∀ k < memSizeNat sz, ¬ P (addr + UInt64.ofNat k)) :
      loadBytes ir.mem addr sz = loadBytes m addr sz :=
    loadBytes_eq_of_mem_agree _ _ _ _ (fun k hk => hm _ (haddr k hk))
  cases s
  all_goals simp only [evalIRStmt] at h
  all_goals (repeat' split at h)
  all_goals (try cases h)
  all_goals first
    | exact ⟨m, rfl, hm, fun _ _ => rfl, hs⟩
    | skip
  case load sz d b off =>
    refine ⟨m, ?_, hm, fun _ _ => rfl, hs⟩
    simp only [evalIRStmt, IRState.setMem, IRState.setVReg]
    rw [loads _ sz hs]
  case loadStack sz d off =>
    refine ⟨m, ?_, hm, fun _ _ => rfl, hs⟩
    simp only [evalIRStmt, IRState.setMem, IRState.setVReg]
    rw [loads _ sz hs]
  case store sz b off v =>
    have hh := storeBytes_user_preserves_agree ir.mem m _ sz (ir.vregs v) hm hs
    exact ⟨_, rfl, hh.1, hh.2, hs⟩
  case storeImm sz b off imm =>
    have hh := storeBytes_user_preserves_agree ir.mem m _ sz (signExt32 imm) hm hs
    exact ⟨_, rfl, hh.1, hh.2, hs⟩
  case storeStack sz off v =>
    have hh := storeBytes_user_preserves_agree ir.mem m _ sz (ir.vregs v) hm hs
    exact ⟨_, rfl, hh.1, hh.2, hs⟩
  case storeStackImm sz off imm =>
    have hh := storeBytes_user_preserves_agree ir.mem m _ sz (signExt32 imm) hm hs
    exact ⟨_, rfl, hh.1, hh.2, hs⟩
  case rodataLoad sz d idx off n =>
    refine ⟨m, rfl, hm, fun _ _ => rfl, hs.1, ?_⟩
    exact (loads _ sz hs.1).symm.trans hs.2
  all_goals
    refine ⟨m, ?_, hm, fun _ _ => rfl, hs⟩
    simp_all [evalIRStmt, IRState.setMem, IRState.setVReg]

/-- Storing a call result only writes a valid slot of the active spill frame. -/
theorem retStore_frame (W : Array Insn) (fc : FuncCert) (live : List VReg) (d : Option VReg)
    (s : MachineState) (h : dstOkB fc.alloc (fcBase fc) (fcTotal fc) live d = true) :
    MemAgreeOutside (inFrameSpill (s.regs .r10) (fcBase fc) (fcTotal fc))
      (runInsns W s (retStore fc.alloc d)).mem s.mem := by
  cases d with
  | none => exact fun _ _ => rfl
  | some v =>
    obtain ⟨hv, _, _⟩ := dstOkB_sound _ _ _ _ _ h v rfl
    have hl := (vregLocValid_sound _ _ _ _ hv).1
    cases he : getLoc fc.alloc v with
    | imm n =>
      simp only [retStore, storeVReg, he]
      exact fun _ _ => rfl
    | reg r =>
      simp only [retStore, storeVReg, he]
      split
      · exact fun _ _ => rfl
      · exact fun _ _ => rfl
    | stack off =>
      simp only [retStore, storeVReg, he]
      rw [he] at hl
      have hb := (locWellFormed_sound _ _).2.1 off hl
      exact storeBytes_spill_preserves_outside s.mem (s.regs .r10) _ _ off (s.regs .r0) hb.2.1 hb.1


/-- Memory disjointness remains valid when the hidden region is narrowed. -/
theorem stmt_disjoint_mono (P Q : UInt64 → Prop) (ir : IRState) (s : Stmt)
    (hsub : ∀ a, Q a → P a) (hs : stmtMemDisjointFromSpills P ir s) :
    stmtMemDisjointFromSpills Q ir s := by
  cases s
  all_goals first
    | exact trivial
    | exact fun k hk hq => hs k hk (hsub _ hq)
    | exact ⟨fun k hk hq => hs.1 k hk (hsub _ hq), hs.2⟩

/-- Successful ordinary statements preserve the IR rodata base. -/
theorem evalIRStmt_rodata (s : Stmt) (ir ir' : IRState) (h : evalIRStmt s ir = some ir') :
    ir'.rodataBase = ir.rodataBase := by
  cases s
  all_goals simp only [evalIRStmt] at h
  all_goals (repeat' split at h)
  all_goals (try cases h)
  all_goals rfl

/-- Whole-array ordinary-statement simulation also preserves suspended spill memory. -/
theorem plain_sim_keeps (p : Program) (fc : FuncCert) (x : Input) (d : Nat) (S : Saved)
    (s : Stmt) (live : List VReg) (cnt : Nat) (W : Array Insn) (ro : ByteArray)
    (ir ir' : IRState) (ms : MachineState)
    (hc : callLike s = false) (hcheck : checkStatement p fc s live = true)
    (hp : Placed W ms.pc (stmtCode fc s cnt))
    (hr : BlockStateRel fc (liveBeforeStmt s live) ir.stackPtr x.privateRegion ir ms)
    (he : evalIRStmt s ir = some ir') (hs : stmtMemDisjointFromSpills x.privateRegion ir s)
    (ha : FrameAdmissible x fc d S ir.stackPtr) :
    ∃ z, RunsTo W ro ms z ∧ z.pc = ms.pc + (stmtCode fc s cnt).length ∧
      BlockStateRel fc live ir'.stackPtr x.privateRegion ir' z ∧
      z.frames = ms.frames ∧ z.host = ms.host ∧ z.rodataBase = ms.rodataBase ∧ Keeps x S ms z := by
  obtain ⟨m', hshadow, hagree, hkeep, hsafe⟩ := plain_shadow _ ir ir' ms.mem s he hr.2.2.2.2.1 hs
  let F := inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc)
  have hrel : BlockStateRel fc (liveBeforeStmt s live) ir.stackPtr F (ir.setMem ms.mem) ms :=
    ⟨rfl, hr.2.1, fun _ h => h, hr.2.2.2.1, fun _ _ => rfl, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2⟩
  have hsafe' := stmt_disjoint_mono x.privateRegion (fun a => F a ∨ F a) (ir.setMem ms.mem) s
    (fun a h => h.elim (hr.2.2.1 a) (hr.2.2.1 a)) hsafe
  obtain ⟨z, hz, hpc, hpost, hframes, hhost⟩ :=
    checked_plain_sim p fc s live hc hcheck cnt W ro ms.pc ir.stackPtr F
      (ir.setMem ms.mem) (ir'.setMem m') ms hp rfl hrel hshadow hsafe'
  have hsp := evalIRStmt_sp s ir ir' he
  refine ⟨z, hz, hpc, ?_, hframes, hhost, ?_, ?_⟩
  · exact ⟨rfl, hpost.2.1.trans hsp.symm, hsp ▸ hr.2.2.1, hpost.2.2.2.1,
      hagree.trans (hpost.2.2.2.2.1.mono hr.2.2.1), hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2⟩
  · exact hpost.2.2.2.2.2.1.trans ((evalIRStmt_rodata s ir ir' he).trans hr.2.2.2.2.2.1.symm)
  · intro fr hf a hp hs
    have hn : ¬ F a := fun h => ha.2.2.2.2.2 fr hf a h hs
    exact (hpost.2.2.2.2.1 a hn).symm.trans (hkeep a hp)


/-- Translate local PCs while using the actual whole-program caller stack. -/
def rebase (o : Nat) (fs : List CallFrame) (s : MachineState) : MachineState :=
  { s with pc := o + s.pc, frames := fs }

/-- A step cannot enter the maximum-depth boundary from below. -/
theorem step_depth (C : Array Insn) (s : MachineState) (i : Insn)
    (h : s.frames.length ≤ ProgramMachine.maxCallDepth) :
    (stepAt C s i).frames.length ≤ ProgramMachine.maxCallDepth ∧
      ((stepAt C s i).frames.length = ProgramMachine.maxCallDepth →
        s.frames.length = ProgramMachine.maxCallDepth) := by
  cases i
  all_goals first | exact ⟨h, id⟩ | skip
  case ja name =>
    simp only [stepAt, jumpTo]
    cases findLabelIdx C name
    all_goals exact ⟨h, id⟩
  case jccReg cond d r name =>
    simp only [stepAt]
    split
    · simp only [jumpTo]
      cases findLabelIdx C name
      all_goals exact ⟨h, id⟩
    · exact ⟨h, id⟩
  case jccImm cond d imm name =>
    simp only [stepAt]
    split
    · simp only [jumpTo]
      cases findLabelIdx C name
      all_goals exact ⟨h, id⟩
    · exact ⟨h, id⟩
  case callLocal name =>
    simp only [stepAt]
    split
    · exact ⟨h, id⟩
    · rename_i hg
      cases findLabelIdx C name
      · exact ⟨h, id⟩
      · simp only [pushFrame, List.length_cons]
        omega
  case callSyscall name =>
    simp only [stepAt, callSyscall]
    split
    all_goals exact ⟨h, id⟩
  case exit =>
    simp only [stepAt]
    cases hf : s.frames with
    | nil => simpa only [hf, List.length_nil] using And.intro h (fun he => he)
    | cons fr rest =>
      simp only [popFrame]
      simp only [hf, List.length_cons] at h
      constructor
      · omega
      · omega
  all_goals
    simp only [stepAt, applyStraight]
    split
    all_goals exact ⟨h, id⟩

/-- At the synthetic depth boundary a successful step cannot call or return. -/
theorem rebase_step (C W : Array Insn) (o : Nat) (fs : List CallFrame)
    (hl : ∀ name pc, findLabelIdx C name = some pc → findLabelIdx W name = some (o + pc))
    (s : MachineState) (i : Insn) (hd : s.frames.length = ProgramMachine.maxCallDepth)
    (hr : (stepAt C s i).status = .running)
    (he : (stepAt C s i).frames.length = ProgramMachine.maxCallDepth) :
    stepAt W (rebase o fs s) i = rebase o fs (stepAt C s i) := by
  have jump (name : String) (hrj : (jumpTo C s name).status = .running) :
      jumpTo W (rebase o fs s) name = rebase o fs (jumpTo C s name) := by
    cases hj : findLabelIdx C name with
    | none => simp only [jumpTo, hj] at hrj
              contradiction
    | some pc => simp only [jumpTo, hj, hl name pc hj, rebase]
  cases i
  case ja name => exact jump name hr
  case jccReg cond d r name =>
    cases hc : evalJmpCond cond (s.regs d) (s.regs r) with
    | false => simp only [stepAt, rebase, hc, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]
    | true =>
      have hj := jump name (by simpa only [stepAt, hc, ↓reduceIte] using hr)
      simpa only [stepAt, rebase, hc, ↓reduceIte] using hj
  case jccImm cond d imm name =>
    cases hc : evalJmpCond cond (s.regs d) (signExt32 imm) with
    | false => simp only [stepAt, rebase, hc, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]
    | true =>
      have hj := jump name (by simpa only [stepAt, hc, ↓reduceIte] using hr)
      simpa only [stepAt, rebase, hc, ↓reduceIte] using hj
  case callLocal name =>
    have hg : s.frames.length + 1 ≥ ProgramMachine.maxCallDepth := by omega
    simp only [stepAt, hg, ↓reduceIte] at hr
    contradiction
  case exit =>
    cases hf : s.frames with
    | nil => simp only [hf, List.length_nil, ProgramMachine.maxCallDepth] at hd
             contradiction
    | cons fr rest =>
      simp only [stepAt, hf, popFrame] at he
      simp only [hf, List.length_cons] at hd
      omega
  case callSyscall name =>
    simp only [stepAt, callSyscall, rebase]
    split
    · rfl
    · simp only [Nat.add_assoc]
  all_goals
    simp only [stepAt, applyStraight, rebase]
    split
    · rfl
    · simp only [Nat.add_assoc]

/-- Relocate a successful local run that starts and ends at the synthetic depth boundary. -/
theorem rebase_run (C W : Array Insn) (o : Nat) (fs : List CallFrame) (ro : ByteArray)
    (hf : ∀ pc i, C[pc]? = some i → W[o + pc]? = some i)
    (hl : ∀ name pc, findLabelIdx C name = some pc → findLabelIdx W name = some (o + pc))
    (s : MachineState) (h0 : s.frames.length = ProgramMachine.maxCallDepth)
    (n : Nat) (z : MachineState) (he : machineRun C ByteArray.empty n s = z)
    (hr : z.status = .running) :
    z.frames.length ≤ ProgramMachine.maxCallDepth ∧
      (z.frames.length = ProgramMachine.maxCallDepth →
        machineRun W ro n (rebase o fs s) = rebase o fs z) := by
  induction n generalizing z with
  | zero =>
    cases he
    exact ⟨Nat.le_of_eq h0, fun _ => rfl⟩
  | succ n ih =>
    let t := machineRun C ByteArray.empty n s
    change (match machineStep? C ByteArray.empty t with
      | some next => next
      | none => t) = z at he
    have htr : t.status = .running := by
      apply Classical.byContradiction
      intro hn
      have hnone := machineStep?_not_running C ByteArray.empty t hn
      have hz : t = z := by simpa only [hnone] using he
      exact hn (hz ▸ hr)
    obtain ⟨htd, htm⟩ := ih t rfl htr
    by_cases hpc : t.pc < C.size
    · simp only [machineStep?, htr, hpc, ↓reduceDIte] at he
      have hfetch : C[t.pc]? = some C[t.pc] := Array.getElem?_eq_getElem hpc
      have hsrun : (stepAt C t C[t.pc]).status = .running := he.symm ▸ hr
      obtain ⟨hzd, hback⟩ := step_depth C t C[t.pc] htd
      refine ⟨he ▸ hzd, ?_⟩
      intro hz
      have hfinal : (stepAt C t C[t.pc]).frames.length = ProgramMachine.maxCallDepth := he.symm ▸ hz
      have htmax := hback hfinal
      have hwhole := machineRun_stepTo W ro n (rebase o fs s) (rebase o fs t) C[t.pc]
        (htm htmax) htr (hf t.pc C[t.pc] hfetch)
      rw [rebase_step C W o fs hl t C[t.pc] htmax hsrun hfinal, he] at hwhole
      exact hwhole
    · simp only [machineStep?, htr, hpc, ↓reduceDIte] at he
      have hz : z.status = .trapped := he ▸ rfl
      rw [hr] at hz
      contradiction


/-- Indexed fetches supplied by the whole-function placement check. -/
theorem Ready.fetch {p : Program} {W : Array Insn} {f : Func} {fc : FuncCert} {o : Nat}
    (h : Ready p W f fc o) (pc : Nat) (i : Insn)
    (hi : (generateFuncCodeWithAlloc fc.func fc.alloc)[pc]? = some i) : W[o + pc]? = some i := by
  have hb := (Array.getElem?_eq_some_iff.mp hi).1
  have he := List.all_eq_true.mp h.placed pc (List.mem_range.mpr hb)
  exact (of_decide_eq_true he).trans hi

/-- Global first-label resolution agrees with the corresponding local lookup. -/
theorem Ready.label {p : Program} {W : Array Insn} {f : Func} {fc : FuncCert} {o : Nat}
    (h : Ready p W f fc o) (name : String) (pc : Nat)
    (hi : findLabelIdx (generateFuncCodeWithAlloc fc.func fc.alloc) name = some pc) :
    findLabelIdx W name = some (o + pc) := by
  apply checkLabels_sound _ _ _ h.labels pc name
  simpa only [Array.getElem?_toList] using findLabelList_fetch _ name pc hi

/-- Synthetic full stack used exclusively inside a function-local edge simulation. -/
def fullFrames : List CallFrame :=
  List.replicate ProgramMachine.maxCallDepth ⟨0, 0, 0, 0, 0, 0⟩

/-- Relocating a localized state recovers the real machine and its actual frames. -/
theorem rebase_local (o pc : Nat) (s : MachineState) (hp : s.pc = o + pc) :
    rebase o s.frames {s with pc := pc, frames := fullFrames} = s := by
  cases s
  simp only [rebase, MachineState.mk.injEq] at hp ⊢
  exact ⟨hp.symm, by trivial⟩

/-- Changing memory commutes with simultaneous IR parameter binding. -/
theorem bindParallelVals_setMem (ir : IRState) (bs : List (VReg × UInt64)) (m : Mem) :
    bindParallelVals (ir.setMem m) bs = (bindParallelVals ir bs).setMem m := by
  induction bs generalizing ir with
  | nil => rfl
  | cons b rest ih =>
    change bindParallelVals ((ir.setVReg b.1 b.2).setMem m) rest = _
    exact ih _

theorem bindBlockParams_setMem (ps args : Array VReg) (ir : IRState) (m : Mem) :
    bindBlockParams ps args (ir.setMem m) = (bindBlockParams ps args ir).setMem m :=
  bindParallelVals_setMem ir _ m

theorem evalIRTerm_setMem (t : Term) (ir : IRState) (m : Mem) :
    evalIRTerm t (ir.setMem m) = evalIRTerm t ir := by
  cases t
  all_goals rfl

/-- A relocated edge preserves saved spills by simulating on shadow IR memory. -/
theorem edge_jump (p : Program) (W : Array Insn) (ro : ByteArray) (f : Func) (fc : FuncCert)
    (o d : Nat) (x : Input) (S : Saved) (b : Block) (ir : IRState) (s : MachineState)
    (ready : Ready p W f fc o) (edge : EdgeSimulation fc b)
    (hp : s.pc = o + termPc fc b)
    (hr : BlockStateRel fc (liveAtTerm fc b) ir.stackPtr x.privateRegion ir s)
    (ha : FrameAdmissible x fc d S ir.stackPtr) (tgt : BlockId) (args : Array VReg)
    (ht : evalIRTerm b.term ir = .jump tgt args) (hne : tgt ≠ 0) :
    ∃ tb z, findBlock? f.blocks.toList tgt = some tb ∧ RunsTo W ro s z ∧
      z.pc = bodyPc W fc o tb ∧
      BlockStateRel fc (need fc tb) (bindBlockParams tb.params args ir).stackPtr
        x.privateRegion (bindBlockParams tb.params args ir) z ∧
      z.frames = s.frames ∧ z.host = s.host ∧ z.rodataBase = s.rodataBase ∧ Keeps x S s z := by
  let loc : MachineState := {s with pc := termPc fc b, frames := fullFrames}
  have hrel : Refines fc (fun _ => False) (liveAtTerm fc b) (ir.setMem s.mem) (dataState loc) :=
    ⟨fun _ _ => rfl, hr.2.1.symm, hr.2.2.2.2.2.1.symm, hr.2.2.2.1⟩
  obtain ⟨tb, target, n, z, htb, hlabel, hrun, hpc, hst, hframes, hhost, hpost⟩ :=
    (edge (ir.setMem s.mem) loc (fun _ => False) hr.2.2.2.2.2.2 rfl hrel).1 tgt args
      (by simpa only [evalIRTerm_setMem] using ht)
  rw [bindBlockParams_setMem] at hpost
  have hdepth : loc.frames.length = ProgramMachine.maxCallDepth := List.length_replicate
  have hwhole := (rebase_run _ W o s.frames ro ready.fetch ready.label loc hdepth n z hrun hst).2
    (hframes ▸ hdepth)
  rw [rebase_local o (termPc fc b) s hp] at hwhole
  have hfetch := ready.fetch target (.label (blockLabel fc.func tgt))
    (by simpa only [Array.getElem?_toList] using findLabelList_fetch _ _ _ hlabel)
  let w := rebase o s.frames z
  have hwpc : w.pc = o + target := congrArg (o + ·) hpc
  have hwfetch : W[w.pc]? = some (.label (blockLabel fc.func tgt)) := hwpc ▸ hfetch
  have hrun' : RunsTo W ro s w := ⟨n, hwhole⟩
  have hsteps := hrun'.label _ w.pc rfl hst hwfetch
  have htbid : tb.id = tgt := eq_of_beq (List.find?_some (p := fun b : Block => b.id == tgt) htb)
  have hsp : (bindBlockParams tb.params args ir).stackPtr = ir.stackPtr := by
    simp only [LowerProofs.bindBlockParams, bindParallelVals_stackPtr]
  have hro : (bindBlockParams tb.params args ir).rodataBase = ir.rodataBase := by
    simp only [LowerProofs.bindBlockParams, bindParallelVals_rodata]
  have hmem : MemAgreeOutside (inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc)) s.mem z.mem := by
    simpa only [IRState.setMem_mem, IRState.setMem_stackPtr, LowerProofs.bindBlockParams,
      bindParallelVals_mem, bindParallelVals_stackPtr, false_or, fcBase, fcTotal, dataState] using hpost.mem_agree
  refine ⟨tb, {w with pc := w.pc + 1}, (ready.source tgt).trans htb, hsteps, ?_, ?_, rfl,
    hhost, hpost.rodata_eq.symm.trans hro |>.trans hr.2.2.2.2.2.1.symm, ?_⟩
  · simp only [bodyPc, htbid, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte,
      ready.label _ _ hlabel, Option.getD_some, hwpc]
  · refine ⟨rfl, hpost.sp_eq.symm, ?_, ?_, ?_, hpost.rodata_eq.symm, hst⟩
    · exact hsp ▸ hr.2.2.1
    · simpa only [need, htbid, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true,
        ↓reduceIte, IRState.setMem_vregs, ProgramBlockRefinement.toMach, dataState, w, rebase] using hpost.live_eq
    · change MemAgreeOutside x.privateRegion (bindBlockParams tb.params args ir).mem z.mem
      simp only [LowerProofs.bindBlockParams, bindParallelVals_mem]
      exact hr.2.2.2.2.1.trans (hmem.mono hr.2.2.1)
  · exact keeps_of_frame x fc d S ir.stackPtr s _ ha hmem.symm

/-- Every machine instruction preserves the rodata base. -/
theorem stepAt_base (C : Array Insn) (s : MachineState) (i : Insn) :
    (stepAt C s i).rodataBase = s.rodataBase := by
  cases i
  all_goals first | rfl | skip
  all_goals simp only [stepAt, jumpTo, callSyscall, applyStraight]
  all_goals (repeat' split)
  all_goals rfl

theorem runsTo_base {W : Array Insn} {ro : ByteArray} {s z : MachineState}
    (h : RunsTo W ro s z) : z.rodataBase = s.rodataBase := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [machineRun_succ]
    generalize machineRun W ro n s = t at ih ⊢
    unfold machineStep?
    cases t.status with
    | halted => exact ih
    | trapped => exact ih
    | running =>
      by_cases hp : t.pc < W.size
      · simp only [hp, ↓reduceDIte]
        exact (stepAt_base W t _).trans ih
      · simpa only [hp, ↓reduceDIte] using ih

/-- The pre-exit prefix of a return relocates without popping a real caller. -/
theorem edge_return (p : Program) (W : Array Insn) (ro : ByteArray) (f : Func) (fc : FuncCert)
    (o : Nat) (x : Input) (S : Saved) (b : Block) (ir : IRState) (s : MachineState)
    (ready : Ready p W f fc o) (edge : EdgeSimulation fc b)
    (hp : s.pc = o + termPc fc b)
    (hr : BlockStateRel fc (liveAtTerm fc b) ir.stackPtr x.privateRegion ir s)
    (v : VReg) (ht : b.term = .ret v) :
    PreExit W ro x S s ⟨ir.vregs v, ir.mem, s.host⟩ := by
  let loc : MachineState := {s with pc := termPc fc b, frames := fullFrames}
  obtain ⟨n, pre, z, hrun, hst, hfetch, hframes, hhost, hret, _, hstep, _, hmem, _⟩ :=
    (edge ir loc x.privateRegion hr.2.2.2.2.2.2 rfl hr.toRef).2 v ht
  have hdepth : loc.frames.length = ProgramMachine.maxCallDepth := List.length_replicate
  have hwhole := (rebase_run _ W o s.frames ro ready.fetch ready.label loc hdepth n pre hrun hst).2
    (hframes ▸ hdepth)
  rw [rebase_local o (termPc fc b) s hp] at hwhole
  have hpmem : pre.mem = s.mem := by
    rw [hstep] at hmem
    cases hf : pre.frames
    all_goals simpa only [stepAt, hf, popFrame] using hmem
  have hrun' : RunsTo W ro s (rebase o s.frames pre) := ⟨n, hwhole⟩
  refine ⟨rebase o s.frames pre, hrun', hst, ready.fetch pre.pc .exit hfetch, rfl, hret,
    hhost, runsTo_base hrun', ?_, ?_⟩
  · simpa only [rebase, hpmem] using hr.2.2.2.2.1
  · intro fr hf a hp hs
    exact congrFun hpmem a


/-- Syscall argument moves, fetched host instruction, and return store compose with a spill frame. -/
theorem syscall_sim_keeps (p : Program) (fc : FuncCert) (x : Input) (depth : Nat) (S : Saved)
    (d : Option VReg) (sym : String) (args : Array VReg) (live : List VReg) (cnt : Nat)
    (W : Array Insn) (ro : ByteArray) (ir : IRState) (s : MachineState)
    (rv : UInt64) (mem' : Mem) (env' : Host)
    (hcheck : checkStatement p fc (.syscall d sym args) live = true)
    (hp : Placed W s.pc (stmtCode fc (.syscall d sym args) cnt))
    (hr : BlockStateRel fc (liveBeforeStmt (.syscall d sym args) live) ir.stackPtr x.privateRegion ir s)
    (he : solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem s.host = some (rv, mem', env'))
    (hs : SyscallAdmissible x ir s.host sym args)
    (ha : FrameAdmissible x fc depth S ir.stackPtr) :
    ∃ z, RunsTo W ro s z ∧ z.pc = s.pc + (stmtCode fc (.syscall d sym args) cnt).length ∧
      BlockStateRel fc live (retState ir d rv mem').stackPtr x.privateRegion (retState ir d rv mem') z ∧
      z.frames = s.frames ∧ z.host = env' ∧ z.rodataBase = s.rodataBase ∧ Keeps x S s z := by
  have hsim : SyscallSim fc live d sym args := (checked_call p fc _ live rfl hcheck).2
  have hat : checkCallRefinementAt p fc live (.syscall d sym args) = true :=
    (Bool.and_eq_true_iff.mp hcheck).2
  simp only [checkCallRefinementAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hat
  have hphase := argMoves_phase fc.alloc (fcBase fc) (fcTotal fc) x.privateRegion
    _ args W s ir hr.2.2.2.2.2.2 hr.toRef hat.1.1.1.2
    (fun a hm => ⟨ProgramCallRefinement.used_mem_liveBefore _ live a hm, hat.1.1.2 a hm⟩)
  have hframe := hs s.mem rv mem' env' hr.2.2.2.2.1
  have hframen := syscall_frame_narrow _ _ _ _ _ _ _ _ hr.2.2.1 hframe
  have hpost := hsim.2 W s x.privateRegion ir rv mem' env' hr.2.2.2.2.2.2 hr.toRef he hframen
  let a := runInsns W s (argMoves fc.alloc args)
  obtain ⟨mem2, hmem2⟩ := hframe.1 he
  have hcall : solanaSyscallSem.call sym (a.regs .r1, a.regs .r2, a.regs .r3,
      a.regs .r4, a.regs .r5) a.mem a.host = some (rv, mem2, env') := by
    rw [solanaSyscallSem_depends_only_on_arity sym args.size hsim.1 _ _
      (argsAgree_of_moves ir args a hphase.1)]
    rw [hphase.2.1, hphase.2.2.2.2.1]
    exact hmem2
  have hcode : stmtCode fc (.syscall d sym args) cnt =
      argMoves fc.alloc args ++ [.callSyscall sym] ++ retStore fc.alloc d :=
    emitStmt_syscall_toList _ _ _ _ _ _
  rw [hcode, Placed_append, Placed_append] at hp
  have hrun1 := runsTo_runInsns W ro _ s hp.1.1 hr.2.2.2.2.2.2 (argMoves_safe _ _)
  have hpc1 := hphase.2.2.2.2.2.2.2
  have hrun2 : RunsTo W ro a (stepAt W a (.callSyscall sym)) :=
    ⟨1, machineRun_stepTo W ro 0 a a _ rfl hphase.2.2.2.2.2.2.1 (hpc1 ▸ hp.1.2.1)⟩
  have hcallpc : (stepAt W a (.callSyscall sym)).pc = s.pc + (argMoves fc.alloc args).length + 1 := by
    simpa only [stepAt, callSyscall, hcall] using congrArg (· + 1) hpc1
  have hrun3 := runsTo_runInsns W ro (retStore fc.alloc d) (stepAt W a (.callSyscall sym))
    (by simpa only [List.length_append, List.length_singleton, hcallpc, Nat.add_assoc] using hp.2)
    (by simpa only [stepAt, callSyscall, hcall] using hphase.2.2.2.2.2.2.1) (retStore_safe _ _)
  let z := runInsns W (stepAt W a (.callSyscall sym)) (retStore fc.alloc d)
  have hrun : RunsTo W ro s z := hrun1.trans (hrun2.trans hrun3)
  have hzpc := (runInsns_safe W _ (retStore_safe fc.alloc d) (stepAt W a (.callSyscall sym))
    (by simpa only [stepAt, callSyscall, hcall] using hphase.2.2.2.2.2.2.1)).2.2.2.2
  refine ⟨z, hrun, ?_, ?_, hpost.2.2.2, hpost.2.1, runsTo_base hrun, ?_⟩
  · rw [hzpc, hcallpc, hcode]
    simp only [List.length_append, List.length_singleton]
    omega
  · apply BlockStateRel.ofRef hpost.1 rfl _ hpost.2.2.1
    cases d
    all_goals exact hr.2.2.1
  · have hmstore := retStore_frame W fc live d (stepAt W a (.callSyscall sym)) hat.2
    have hcs : (stepAt W a (.callSyscall sym)).regs .r10 = ir.stackPtr := by
      simp only [stepAt, callSyscall, hcall]
      exact (hphase.2.2.2.1 .r10 (by simp)).trans hr.2.1
    rw [hcs] at hmstore
    intro fr hf addr hp hsaved
    have hn := fun hc => ha.2.2.2.2.2 fr hf addr hc hsaved
    have hhostkeep := (hframe.2 he mem2 hmem2).2 addr hp
    have hsstore := hmstore addr hn
    apply hsstore.trans
    simpa only [stepAt, callSyscall, hcall] using hhostkeep


/-- Helper ABI moves run in the whole array and preserve all suspended spill frames. -/
theorem helper_prologue_whole (p : Program) (W : Array Insn) (ro : ByteArray) (f : Func)
    (fc : FuncCert) (o depth : Nat) (x : Input) (S : Saved) (ir : IRState) (s : MachineState)
    (ready : Ready p W f fc o) (hc : checkHelperPrologue fc = true)
    (hp : s.pc = o) (hr : s.status = .running)
    (hm : MemAgreeOutside x.privateRegion ir.mem s.mem)
    (hsp : ir.stackPtr = s.regs .r10) (hro : ir.rodataBase = s.rodataBase)
    (ha : FrameAdmissible x fc depth S ir.stackPtr)
    (hargs : ∀ i (hi : i < fc.func.params.toList.length),
      ir.vregs fc.func.params.toList[i] = s.regs (argRegList[i]'(by
        have hh := (checkParameters_sound fc (checkHelperPrologue_parameters fc hc)).1
        simp only [argRegList, List.length_cons, List.length_nil] at *
        omega))) :
    ∃ z, RunsTo W ro s z ∧ z.pc = o + (1 + (prologueCode fc).length) ∧
      BlockStateRel fc fc.func.params.toList ir.stackPtr x.privateRegion ir z ∧
      z.frames = s.frames ∧ z.host = s.host ∧ Keeps x S s z := by
  have hpath := (Bool.and_eq_true_iff.mp hc).2
  have hwhole := checkPath_relocate _ W o ready.fetch ready.label _ _ _ _ hpath
  obtain ⟨n, z, hn, hz, hst, hdata, hframes, hhost⟩ :=
    checkPath_sound _ _ _ _ _ hwhole s (by simpa only [Nat.add_zero] using hp) hr
  obtain ⟨hlen, hnd, hdisj, hvalid⟩ :=
    checkParameters_sound fc (checkHelperPrologue_parameters fc hc)
  have href := emitParallelLocMoves_refines_entryPrologue fc.alloc (fcBase fc) (fcTotal fc)
    (fun _ => False) fc.func.params.toList fc.func.params.toList (ir.setMem s.mem) (dataState s)
    hlen hnd hvalid hdisj (fun _ h => h) (fun _ _ => rfl) hsp hro hargs
  change Refines fc (fun _ => False) fc.func.params.toList (ir.setMem s.mem)
    (execStraight (prologueCode fc) (dataState s)) at href
  rw [← hdata] at href
  have hframe : MemAgreeOutside (inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc)) s.mem z.mem := by
    simpa only [IRState.setMem_mem, IRState.setMem_stackPtr, false_or, dataState, fcBase, fcTotal] using href.mem_agree
  refine ⟨z, ⟨n, ?_⟩, hz, ?_, hframes, hhost, keeps_of_frame x fc depth S ir.stackPtr s z ha hframe.symm⟩
  · rw [machineRun_rodata W ro ByteArray.empty]
    exact hn
  · exact ⟨rfl, href.sp_eq.symm, ha.2.2.2.2.1, href.live_eq,
      hm.trans (hframe.mono ha.2.2.2.2.1), href.rodata_eq.symm, hst⟩

/-- The generalized induction property, quantified over functions and suspended callers. -/
def BlocksSim (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) (k : Nat) : Prop :=
  let W := certifiedInsns p ec hs
  ∀ (f : Func) (fc : FuncCert) (o depth : Nat) (S : Saved) (bid : BlockId) (b : Block)
    (ir : IRState) (s : MachineState) (y : Output),
    Ready p W f fc o → findBlock? f.blocks.toList bid = some b →
    s.pc = bodyPc W fc o b → s.frames.length = depth →
    BlockStateRel fc (need fc b) ir.stackPtr x.privateRegion ir s →
    BlocksAdmissible p hs x k f fc depth S bid ir s.host →
    evalIRProgBlocks p solanaSyscallSem f k bid ir s.host = .halted y.retCode y.finalMem y.finalHost →
    PreExit W p.rodata x S s y

/-- Successful evaluation always has positive block fuel. -/
theorem halted_fuel_pos (p : Program) (f : Func) (fuel : Nat) (bid : BlockId) (ir : IRState)
    (env : Host) (y : Output)
    (h : evalIRProgBlocks p solanaSyscallSem f fuel bid ir env = .halted y.retCode y.finalMem y.finalHost) :
    fuel ≠ 0 := by
  intro he
  subst fuel
  simp only [evalIRProgBlocks] at h
  cases h


/-- Prefix composition retains the pre-exit frame and suspended-memory invariants. -/
theorem preExit_prepend (W : Array Insn) (ro : ByteArray) (x : Input) (S : Saved)
    (s t : MachineState) (y : Output) (hr : RunsTo W ro s t)
    (hf : t.frames = s.frames) (hk : Keeps x S s t) (he : PreExit W ro x S t y) :
    PreExit W ro x S s y := by
  obtain ⟨z, hz, hs, hg, hframes, hv, hh, hb, hm, hkeep⟩ := he
  exact ⟨z, hr.trans hz, hs, hg, hframes.trans hf, hv, hh,
    hb.trans (runsTo_base hr), hm, Keeps.trans hk hkeep⟩

/-- Equal-length argument binding supplies each incoming parameter value. -/
theorem initFunc_params (f : Func) (vals : List UInt64) (mem : Mem) (sp rb : UInt64) (ro : ByteArray)
    (hlen : f.params.toList.length = vals.length) (hnd : listNoDup f.params.toList = true)
    (i : Nat) (hi : i < f.params.toList.length) :
    (initFuncIRState f vals mem sp rb ro).vregs f.params.toList[i] = vals[i]'(by omega) :=
  bindParallelVals_vregs_mem_nodup _ _ _ hlen hnd i hi

/-- Successful evaluation identifies its first source block. -/
theorem halted_block (p : Program) (f : Func) (fuel : Nat) (bid : BlockId) (ir : IRState)
    (env : Host) (y : Output)
    (h : evalIRProgBlocks p solanaSyscallSem f fuel bid ir env = .halted y.retCode y.finalMem y.finalHost) :
    ∃ b, findBlock? f.blocks.toList bid = some b := by
  cases fuel with
  | zero => simp [evalIRProgBlocks] at h
  | succ fuel =>
    cases hb : findBlock? f.blocks.toList bid with
    | none => simp [evalIRProgBlocks, hb] at h
    | some b => exact ⟨b, rfl⟩

/-- Program validation marks every helper as non-entry. -/
theorem helper_not_entry (p : Program) (ec : FuncCert) (hs : List FuncCert)
    (hv : validateMachineProgram p ec hs = true) (name : String) (hf : Func)
    (hh : findHelper? p.helpers.toList name = some hf) : hf.isEntry = false := by
  have hr := validateMachineProgram_refinement p ec hs hv
  simp only [validateProgramRefinement, Bool.and_eq_true] at hr
  have hi := List.all_eq_true.mp hr.1.1.1.1.1.1.2 hf (List.mem_of_find?_eq_some hh)
  simpa only [Bool.not_eq_true'] using hi

/-- A local call uses the smaller-fuel block theorem before executing the callee's exit. -/
theorem local_sim_keeps (p : Program) (ec : FuncCert) (hs : List FuncCert) (fc : FuncCert)
    (x : Input) (fuel depth : Nat) (S : Saved) (d : Option VReg) (name : String)
    (args : Array VReg) (live : List VReg) (cnt : Nat) (ir : IRState) (s : MachineState)
    (hf : Func) (rv : UInt64) (mem' : Mem) (env' : Host)
    (hv : validateMachineProgram p ec hs = true) (ih : BlocksSim p ec hs x fuel)
    (hcheck : checkStatement p fc (.call d name args) live = true)
    (hp : Placed (certifiedInsns p ec hs) s.pc (stmtCode fc (.call d name args) cnt))
    (hr : BlockStateRel fc (liveBeforeStmt (.call d name args) live) ir.stackPtr x.privateRegion ir s)
    (hd : s.frames.length = depth) (ha : FrameAdmissible x fc depth S ir.stackPtr)
    (hh : findHelper? p.helpers.toList name = some hf) (harity : args.size = hf.params.size)
    (hsafe : ∀ hc ∈ hs, hc.func.name = hf.name →
      BlocksAdmissible p hs x fuel hf hc (depth + 1) ((ir.stackPtr, fcBase fc, fcTotal fc) :: S) 0
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) s.host)
    (he : evalIRProgBlocks p solanaSyscallSem hf fuel 0
      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) s.host = .halted rv mem' env') :
    ∃ z, RunsTo (certifiedInsns p ec hs) p.rodata s z ∧
      z.pc = s.pc + (stmtCode fc (.call d name args) cnt).length ∧
      BlockStateRel fc live (retState ir d rv mem').stackPtr x.privateRegion (retState ir d rv mem') z ∧
      z.frames = s.frames ∧ z.host = env' ∧ z.rodataBase = s.rodataBase ∧ Keeps x S s z := by
  let W := certifiedInsns p ec hs
  let ci := initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
    ir.rodataBase ir.rodataBytes
  let saved := (ir.stackPtr, fcBase fc, fcTotal fc) :: S
  obtain ⟨hc, hcmem, o, hcname, hlabel, ready⟩ := ready_helper p ec hs name hf hv hh
  have hcSafe := hsafe hc hcmem hcname
  have hpos := halted_fuel_pos p hf fuel 0 ci s.host ⟨rv, mem', env'⟩ he
  have hca : FrameAdmissible x hc (depth + 1) saved ci.stackPtr := by
    cases fuel with
    | zero => exact False.elim (hpos rfl)
    | succ fuel => exact hcSafe.1
  have hdepth : s.frames.length + 1 < ProgramMachine.maxCallDepth := hd ▸ hca.2.1
  have hsim : LocalCallSim p fc live d name args := (checked_call p fc _ live rfl hcheck).2
  have hat : checkCallRefinementAt p fc live (.call d name args) = true :=
    (Bool.and_eq_true_iff.mp hcheck).2
  simp only [checkCallRefinementAt, Bool.and_eq_true, List.all_eq_true] at hat
  have hphase := argMoves_phase fc.alloc (fcBase fc) (fcTotal fc) x.privateRegion
    _ args W s ir hr.2.2.2.2.2.2 hr.toRef hsim.2.1
    (fun a hm => ⟨ProgramCallRefinement.used_mem_liveBefore _ live a hm, hat.1.1.2 a hm⟩)
  have hpush := hsim.2.2 W s x.privateRegion (fun _ => False) ir hf rv mem' env' fuel o
    hr.2.2.2.2.2.2 hdepth hlabel hh hr.toRef he
  let c := stepAt W (runInsns W s (argMoves fc.alloc args)) (.callLocal name)
  obtain ⟨hcpc, hcst, hcsp, hcm, hch, hcro, hcf, hcargs⟩ := hpush.1
  change c.pc = o at hcpc
  change c.status = .running at hcst
  change c.regs .r10 = ir.stackPtr + 4096 at hcsp
  change c.mem = s.mem at hcm
  change c.host = s.host at hch
  change c.rodataBase = s.rodataBase at hcro
  change c.frames = pushedFrame s (s.pc + (argMoves fc.alloc args).length + 1) :: s.frames at hcf
  have harglen := hsim.2.1
  have hpro : checkHelperPrologue hc = true := by
    simpa only [helper_not_entry p ec hs hv name hf hh, Bool.false_eq_true, ↓reduceIte] using ready.prologue
  have hnd := (checkParameters_sound hc (checkHelperPrologue_parameters hc hpro)).2.1
  have hcarg : ∀ i (hi : i < hc.func.params.toList.length),
      ci.vregs hc.func.params.toList[i] = c.regs (argRegList[i]'(by
        have hl := (checkParameters_sound hc (checkHelperPrologue_parameters hc hpro)).1
        simp only [argRegList, List.length_cons, List.length_nil] at *
        omega)) := by
    intro i hi
    have hlen : hf.params.toList.length = (args.toList.map ir.vregs).length := by
      simp only [List.length_map, Array.length_toList, harity]
    have hi' : i < hf.params.toList.length := by simpa only [ready.params] using hi
    have hval := initFunc_params hf _ ir.mem (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes
      hlen (ready.params ▸ hnd) i hi'
    have hiargs : i < args.size := by simpa only [Array.length_toList, ← harity] using hi'
    have habi := hcargs i hiargs (argRegList[i]'(by
      simp only [argRegList, List.length_cons, List.length_nil]
      omega)) (List.getElem?_eq_getElem (by
        simp only [argRegList, List.length_cons, List.length_nil]
        omega))
    simp only [List.getElem_map, Array.getElem_toList] at hval
    simpa only [ready.params, ci, c, Array.getElem_toList] using hval.trans habi.symm
  have hcimem : ci.mem = ir.mem := by simp only [ci, initFuncIRState, bindParallelVals_mem]
  have hcisp : ci.stackPtr = ir.stackPtr + 4096 := by
    simp only [ci, initFuncIRState, bindParallelVals_stackPtr]
  have hciro : ci.rodataBase = ir.rodataBase := by
    simp only [ci, initFuncIRState, bindParallelVals_rodata]
  obtain ⟨body, hbodyrun, hbodypc, hbodyrel, hbodyframes, hbodyhost, hbodykeep⟩ :=
    helper_prologue_whole p W p.rodata hf hc o (depth + 1) x saved ci c ready hpro hcpc hcst
      (by simpa only [hcimem, hcm] using hr.2.2.2.2.1)
      (hcisp.trans hcsp.symm) (hciro.trans (hr.2.2.2.2.2.1.symm.trans hcro.symm)) hca hcarg
  obtain ⟨b0, hb0⟩ := halted_block p hf fuel 0 ci s.host ⟨rv, mem', env'⟩ he
  have hb0id : b0.id = 0 := eq_of_beq (List.find?_some (p := fun b : Block => b.id == 0) hb0)
  have hbodydepth : body.frames.length = depth + 1 := by
    rw [hbodyframes, hcf, List.length_cons, hd]
  have hpre := ih hf hc o (depth + 1) saved 0 b0 ci body ⟨rv, mem', env'⟩ ready hb0
    (by simpa only [bodyPc, hb0id, beq_self_eq_true, ↓reduceIte] using hbodypc) hbodydepth
    (by simpa only [need, hb0id, beq_self_eq_true, ↓reduceIte] using hbodyrel)
    (by simpa only [hbodyhost, hch] using hcSafe) (by simpa only [hbodyhost, hch] using he)
  have hcal := preExit_prepend W p.rodata x saved c body ⟨rv, mem', env'⟩
    hbodyrun hbodyframes hbodykeep hpre
  obtain ⟨pre, ⟨n, hn⟩, hprest, hprefetch, hpref, hpreret, hprehost, hprero, hpremem, hprekeep⟩ := hcal
  have hspill : ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → pre.mem a = s.mem a := by
    intro a ha
    exact (hprekeep _ (List.mem_cons_self ..) a (hr.2.2.1 a ha) ha).trans (congrFun hcm a)
  have hpost := hpush.2 n (hn.symm ▸ hprest) (hn.symm ▸ hprefetch) (hn.symm ▸ hpref)
    (hn.symm ▸ hpreret) (hn.symm ▸ hprehost) (hn.symm ▸ hprero.trans hcro)
    (hn.symm ▸ hpremem.mono (fun a hp => Or.inl (Or.inl hp))) (hn.symm ▸ hspill)
  rw [hn] at hpost
  let z := runInsns W (stepAt W pre .exit) (retStore fc.alloc d)
  have hcode : stmtCode fc (.call d name args) cnt =
      argMoves fc.alloc args ++ [.callLocal name] ++ retStore fc.alloc d := emitStmt_call_toList _ _ _ _ _ _
  rw [hcode, Placed_append, Placed_append] at hp
  have hrun1 := runsTo_runInsns W p.rodata _ s hp.1.1 hr.2.2.2.2.2.2 (argMoves_safe _ _)
  have hpc1 := hphase.2.2.2.2.2.2.2
  have hrun2 : RunsTo W p.rodata (runInsns W s (argMoves fc.alloc args)) c :=
    ⟨1, machineRun_stepTo W p.rodata 0 _ _ _ rfl hphase.2.2.2.2.2.2.1 (hpc1 ▸ hp.1.2.1)⟩
  have hexit : RunsTo W p.rodata c (stepAt W pre .exit) :=
    ⟨n + 1, machineRun_stepTo W p.rodata n c pre .exit hn hprest hprefetch⟩
  have hexitpc : (stepAt W pre .exit).pc = s.pc + (argMoves fc.alloc args).length + 1 := by
    simp only [stepAt, hpref, hcf, popFrame, pushedFrame]
  have hexitsp : (stepAt W pre .exit).regs .r10 = ir.stackPtr := by
    simpa (config := {decide := true}) [stepAt, hpref, hcf, popFrame, pushedFrame] using hr.2.1
  have hexitst : (stepAt W pre .exit).status = .running := by
    simpa only [stepAt, hpref, hcf, popFrame] using hprest
  have hrun3 := runsTo_runInsns W p.rodata _ (stepAt W pre .exit)
    (by simpa only [hexitpc, List.length_append, List.length_singleton, Nat.add_assoc] using hp.2)
    hexitst (retStore_safe _ _)
  have hrun : RunsTo W p.rodata s z := hrun1.trans (hrun2.trans (hexit.trans hrun3))
  have hzpc := (runInsns_safe W _ (retStore_safe fc.alloc d) (stepAt W pre .exit) hexitst).2.2.2.2
  refine ⟨z, hrun, ?_, ?_, hpost.2.1, hpost.2.2.1, runsTo_base hrun, ?_⟩
  · rw [hzpc, hexitpc, hcode]
    simp only [List.length_append, List.length_singleton]
    omega
  · apply BlockStateRel.ofRef _ rfl _ hpost.2.2.2
    · simpa only [or_false, callBase, callTotal, fcBase, fcTotal,
        ProgramCallRefinement.toMach, ProgramBlockRefinement.toMach] using hpost.1
    · cases d
      all_goals exact hr.2.2.1
  · have hmstore := retStore_frame W fc live d (stepAt W pre .exit) hat.2
    rw [hexitsp] at hmstore
    intro fr hfmem a hpriv hsave
    have hm := hmstore a (fun h => ha.2.2.2.2.2 fr hfmem a h hsave)
    have hkeep := hprekeep fr (List.mem_cons_of_mem _ hfmem) a hpriv hsave
    have hexitmem : (stepAt W pre .exit).mem = pre.mem := by
      simp only [stepAt, hpref, hcf, popFrame]
    exact hm.trans ((congrFun hexitmem a).trans (hkeep.trans (congrFun hcm a)))


/-- Expose the ordinary-statement branch without unfolding calls in the tail. -/
theorem statements_plain (p : Program) (hs : List FuncCert) (x : Input) (fuel : Nat)
    (safe : Func → FuncCert → IRState → Host → Prop) (s : Stmt) (rest : List Stmt)
    (ir : IRState) (env : Host) (hc : callLike s = false) :
    StatementsAdmissible p hs x fuel safe (s :: rest) ir env ↔
      stmtMemDisjointFromSpills x.privateRegion ir s ∧
        ∀ ir', evalIRStmt s ir = some ir' → StatementsAdmissible p hs x fuel safe rest ir' env := by
  cases s
  all_goals first | exact Iff.rfl | simp [callLike] at hc

/-- Mixed statement induction uses the checked live-after set at every occurrence. -/
theorem mixed_sim (p : Program) (ec : FuncCert) (hs : List FuncCert) (fc : FuncCert) (x : Input)
    (fuel depth : Nat) (S : Saved) (sp : UInt64)
    (hv : validateMachineProgram p ec hs = true) (ih : BlocksSim p ec hs x fuel)
    (ss : List Stmt) (out before : List VReg) (checked : CheckedStatements p fc ss out before)
    (cnt : Nat) (ir ir' : IRState) (env' : Host) (s : MachineState)
    (hp : Placed (certifiedInsns p ec hs) s.pc (stmtsCode fc ss cnt))
    (hr : BlockStateRel fc before sp x.privateRegion ir s) (hd : s.frames.length = depth)
    (ha : FrameAdmissible x fc depth S sp)
    (had : StatementsAdmissible p hs x fuel
      (fun hf hc st env => BlocksAdmissible p hs x fuel hf hc (depth + 1)
        ((sp, fcBase fc, fcTotal fc) :: S) 0 st env) ss ir s.host)
    (he : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss ir s.host = some (ir', env')) :
    ∃ z, RunsTo (certifiedInsns p ec hs) p.rodata s z ∧
      z.pc = s.pc + (stmtsCode fc ss cnt).length ∧
      BlockStateRel fc out sp x.privateRegion ir' z ∧ z.frames = s.frames ∧
      z.host = env' ∧ z.rodataBase = s.rodataBase ∧ Keeps x S s z := by
  induction checked generalizing cnt ir ir' env' s with
  | nil live =>
    simp only [evalIRProgStmts_nil, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨s, RunsTo.refl _ _ _, by simp [stmtsCode], hr, rfl, rfl, rfl, Keeps.refl x S s⟩
  | cons stmt rest out mid tail head tailIH =>
    simp only [stmtsCode] at hp
    rw [Placed_append] at hp
    have finish (ir1 : IRState) (env1 : Host) (z : MachineState)
        (hRun : RunsTo (certifiedInsns p ec hs) p.rodata s z)
        (hpc : z.pc = s.pc + (stmtCode fc stmt cnt).length)
        (hrel : BlockStateRel fc mid sp x.privateRegion ir1 z)
        (hframes : z.frames = s.frames) (hhost : z.host = env1) (hkeep : Keeps x S s z)
        (had1 : StatementsAdmissible p hs x fuel
          (fun hf hc st env => BlocksAdmissible p hs x fuel hf hc (depth + 1)
            ((sp, fcBase fc, fcTotal fc) :: S) 0 st env) rest ir1 env1)
        (he1 : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel rest ir1 env1 =
          some (ir', env')) :
        ∃ w, RunsTo (certifiedInsns p ec hs) p.rodata s w ∧
          w.pc = s.pc + (stmtsCode fc (stmt :: rest) cnt).length ∧
          BlockStateRel fc out sp x.privateRegion ir' w ∧ w.frames = s.frames ∧
          w.host = env' ∧ w.rodataBase = s.rodataBase ∧ Keeps x S s w := by
      obtain ⟨w, hRun2, hpc2, hrel2, hframes2, hhost2, _, hkeep2⟩ :=
        tailIH (emitStmt fc.func fc.alloc stmt cnt #[]).2 ir1 ir' env' z
          (by simpa only [hpc] using hp.2) hrel (hframes ▸ hd)
          (by simpa only [hhost] using had1) (by simpa only [hhost] using he1)
      have hRunAll := hRun.trans hRun2
      refine ⟨w, hRunAll, ?_, hrel2, hframes2.trans hframes, hhost2, runsTo_base hRunAll,
        Keeps.trans hkeep hkeep2⟩
      rw [hpc2, hpc]
      simp only [stmtsCode, List.length_append]
      omega
    by_cases hc : callLike stmt = false
    · have hplain : LowerIRBridge.isPlainStmt stmt = true := by
        cases stmt
        all_goals first | rfl | simp [callLike] at hc
      rw [LowerIRBridge.stmts_plain_eq p fuel stmt rest ir s.host hplain] at he
      obtain ⟨hsafe, htail⟩ := (statements_plain p hs x fuel _ stmt rest ir s.host hc).mp had
      cases hstmt : evalIRStmt stmt ir with
      | none => simp only [hstmt] at he
                contradiction
      | some ir1 =>
        simp only [hstmt] at he
        have hsp := (evalIRStmt_sp stmt ir ir1 hstmt).trans hr.1
        obtain ⟨z, hz, hpc, hrel, hframes, hhost, _, hkeep⟩ :=
          plain_sim_keeps p fc x depth S stmt mid cnt _ p.rodata ir ir1 s hc head hp.1
            (hr.1.symm ▸ hr) hstmt hsafe (hr.1.symm ▸ ha)
        exact finish ir1 s.host z hz hpc (hsp ▸ hrel) hframes hhost hkeep (htail ir1 hstmt) he
    · cases stmt
      all_goals first | exact False.elim (hc rfl) | skip
      case syscall d sym args =>
        cases hcall : solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem s.host with
        | none => simp [evalIRProgStmts_cons_eq, hcall] at he
        | some result =>
          obtain ⟨rv, mem, env⟩ := result
          simp only [evalIRProgStmts_cons_eq, hcall] at he
          obtain ⟨z, hz, hpc, hrel, hframes, hhost, _, hkeep⟩ :=
            syscall_sim_keeps p fc x depth S d sym args mid cnt _ p.rodata ir s rv mem env
              head hp.1 (hr.1.symm ▸ hr) hcall had.1 (hr.1.symm ▸ ha)
          have hsp : (retState ir d rv mem).stackPtr = sp := by
            cases d
            all_goals exact hr.1
          exact finish _ env z hz hpc (hsp ▸ hrel) hframes hhost hkeep (had.2 rv mem env hcall) he
      case call d name args =>
        have hsim : LocalCallSim p fc mid d name args := (checked_call p fc _ mid rfl head).2
        obtain ⟨hf, hh, harity⟩ := hsim.1
        simp only [evalIRProgStmts_cons_eq, hh, harity, beq_self_eq_true, ↓reduceIte] at he
        cases hcall : evalIRProgBlocks p solanaSyscallSem hf fuel 0
            (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
              ir.rodataBase ir.rodataBytes) s.host with
        | stuck => simp only [hcall] at he
                   contradiction
        | halted rv mem env =>
          simp only [hcall] at he
          have hsafe := had hf hh harity
          obtain ⟨z, hz, hpc, hrel, hframes, hhost, _, hkeep⟩ :=
            local_sim_keeps p ec hs fc x fuel depth S d name args mid cnt ir s hf rv mem env hv ih
              head hp.1 (hr.1.symm ▸ hr) hd (hr.1.symm ▸ ha) hh harity
              (by simpa only [hr.1] using hsafe.1) hcall
          have hsp : (retState ir d rv mem).stackPtr = sp := by
            cases d
            all_goals exact hr.1
          exact finish _ env z hz hpc (hsp ▸ hrel) hframes hhost hkeep (hsafe.2 rv mem env hcall) he


/-- Restrict register agreement to a smaller live set. -/
theorem blockRel_mono (fc : FuncCert) (live small : List VReg) (sp : UInt64)
    (priv : UInt64 → Prop) (ir : IRState) (s : MachineState)
    (h : BlockStateRel fc live sp priv ir s) (hsub : small ⊆ live) :
    BlockStateRel fc small sp priv ir s :=
  ⟨h.1, h.2.1, h.2.2.1, fun v hv => h.2.2.2.1 v (hsub hv),
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Successful IR jumps select an actual source edge. -/
theorem term_jump_edge (t : Term) (ir : IRState) (tgt : BlockId) (args : Array VReg)
    (h : evalIRTerm t ir = .jump tgt args) : (tgt, args) ∈ t.edges := by
  cases t
  all_goals simp only [evalIRTerm] at h
  all_goals (repeat' split at h)
  all_goals (try cases h)
  all_goals simp [Term.edges]

/-- A successful return identifies its source operand. -/
theorem term_ret_operand (t : Term) (ir : IRState) (rv : UInt64)
    (h : evalIRTerm t ir = .ret rv) : ∃ v, t = .ret v ∧ ir.vregs v = rv := by
  cases t
  all_goals simp only [evalIRTerm] at h
  all_goals (repeat' split at h)
  all_goals (try cases h)
  exact ⟨_, rfl, rfl⟩

/-- General fuel induction ends before the fetched exit and preserves every suspended caller. -/
theorem blocks_sim (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input)
    (hv : validateMachineProgram p ec hs = true) (k : Nat) : BlocksSim p ec hs x k := by
  induction k with
  | zero =>
    intro f fc o depth S bid b ir s y ready hb hp hd hr ha he
    simp [evalIRProgBlocks] at he
  | succ k ih =>
    intro f fc o depth S bid b ir s y ready hb hp hd hr ha he
    have hbcert : findBlock? fc.func.blocks.toList bid = some b := (ready.source bid).symm.trans hb
    have hbmem := List.mem_of_find?_eq_some hbcert
    obtain ⟨c, L, hplaced, hlen, hchecked, hsub, hterm, hedge, hnozero⟩ := ready.blocks b hbmem
    have hbody := ha.2 b hb
    cases hstmts : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem k b.stmts.toList ir s.host with
    | none => simp [evalIRProgBlocks, hb, hstmts] at he
    | some result =>
      obtain ⟨ir', env'⟩ := result
      have hrunstmts := mixed_sim p ec hs fc x k depth S ir.stackPtr hv ih
        b.stmts.toList (blockLiveOut fc b) L hchecked c ir ir' env' s
        (by simpa only [hp, blockCode] using hplaced)
        (blockRel_mono fc _ L _ _ ir s hr hsub) hd ha.1 hbody.1 hstmts
      obtain ⟨body, hrun, hpc, hrel, hframes, hhost, _, hkeep⟩ := hrunstmts
      have htermpc : body.pc = o + termPc fc b := hpc.trans (by simpa only [hp, blockCode] using hlen)
      have hrelterm : BlockStateRel fc (liveAtTerm fc b) ir'.stackPtr x.privateRegion ir' body :=
        hrel.1.symm ▸ blockRel_mono fc _ _ _ _ ir' body hrel hterm
      simp only [evalIRProgBlocks, hb, hstmts] at he
      cases ht : evalIRTerm b.term ir' with
      | trap => simp only [ht] at he
                contradiction
      | ret rv =>
        simp only [ht, IRProgOutcome.halted.injEq] at he
        obtain ⟨v, hvterm, hvval⟩ := term_ret_operand b.term ir' rv ht
        have hy : y = ⟨ir'.vregs v, ir'.mem, body.host⟩ := by
          cases y
          simp only [Output.mk.injEq] at he ⊢
          exact ⟨he.1.symm.trans hvval.symm, he.2.1.symm, he.2.2.symm.trans hhost.symm⟩
        rw [hy]
        exact preExit_prepend _ p.rodata x S s body _ hrun hframes hkeep
          (edge_return p _ p.rodata f fc o x S b ir' body ready hedge htermpc hrelterm v hvterm)
      | jump tgt args =>
        simp only [ht] at he
        cases htarget : findBlock? f.blocks.toList tgt with
        | none => simp only [htarget] at he
                  contradiction
        | some tb =>
          rw [htarget] at he
          by_cases harity : args.size = tb.params.size
          · simp only [harity, beq_self_eq_true, ↓reduceIte] at he
            have hne := hnozero tgt args (term_jump_edge b.term ir' tgt args ht)
            obtain ⟨tb', next, htb', hrunedge, hpcnext, hrelnext, hfnext, hhnext, _, hknext⟩ :=
              edge_jump p _ p.rodata f fc o depth x S b ir' body ready hedge htermpc hrelterm
                (hrel.1.symm ▸ ha.1) tgt args ht hne
            have hsame : tb' = tb := Option.some.inj (htb'.symm.trans htarget)
            subst tb'
            have hnext := ih f fc o depth S tgt tb (bindBlockParams tb.params args ir') next y ready
              htarget hpcnext (by rw [hfnext, hframes, hd]) hrelnext
              (by simpa only [hhnext, hhost] using hbody.2 ir' env' hstmts tgt args ht tb htarget harity)
              (by simpa only [hhnext, hhost] using he)
            exact preExit_prepend _ p.rodata x S s next y (hrun.trans hrunedge)
              (hfnext.trans hframes) (Keeps.trans hkeep hknext) hnext
          · simp [harity] at he


/-- Initial ABI registers contain the input pointer followed by four zeroes. -/
theorem init_argReg (x : Input) (i : Nat) (hi : i < 5) :
    (initState x).regs (argRegList[i]'(by simpa only [argRegList, List.length_cons,
      List.length_nil] using hi)) = if i = 0 then x.ptr else 0 := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | n + 5 => omega

/-- Truncated entry argument binding leaves later, distinct parameters zero. -/
theorem entry_param (f : Func) (x : Input) (ro : ByteArray)
    (hnd : listNoDup f.params.toList = true) (i : Nat) (hi : i < f.params.toList.length) :
    (initFuncIRState f [x.ptr] x.initMem x.initStackSp x.rodataBase ro).vregs f.params.toList[i] =
      if i = 0 then x.ptr else 0 := by
  unfold initFuncIRState
  generalize f.params.toList = ps at hnd hi ⊢
  cases ps with
  | nil => simp only [List.length_nil] at hi
           omega
  | cons p rest =>
    obtain ⟨hnot, _⟩ := Bool.and_eq_true_iff.mp hnd
    cases i with
    | zero => simp [bindParallelVals, IRState.setVReg]
    | succ j =>
      have hj : j < rest.length := by
        simp only [List.length_cons] at hi
        omega
      have hne : rest[j] ≠ p := by
        intro he
        have hm : p ∈ rest := he ▸ List.getElem_mem hj
        have hc := List.contains_iff_mem.mpr hm
        rw [hc] at hnot
        contradiction
      simp only [List.zip_cons_cons, List.zip_nil_right, bindParallelVals,
        List.getElem_cons_succ, IRState.setVReg, beq_eq_false_iff_ne.mpr hne,
        Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero]

/-- Entry parameter agreement covers every accepted arity from zero to five. -/
theorem entry_args (f : Func) (x : Input) (ro : ByteArray)
    (hlen : f.params.toList.length ≤ 5) (hnd : listNoDup f.params.toList = true)
    (i : Nat) (hi : i < f.params.toList.length) :
    (initFuncIRState f [x.ptr] x.initMem x.initStackSp x.rodataBase ro).vregs f.params.toList[i] =
      (initState x).regs (argRegList[i]'(by
        simp only [argRegList, List.length_cons, List.length_nil]
        omega)) := by
  exact (entry_param f x ro hnd i hi).trans (init_argReg x i (by omega)).symm



def demoCall : Block :=
  { id := 0, stmts := #[.call (some 0) "fn_0_" #[]], term := .br 0 1 #[] 2 #[] }
def demoYes : Block := { id := 1, term := .ret 0 }
def demoNo : Block := { id := 2, stmts := #[.constImm 1 0], term := .ret 1 }
def demoHelperBlock : Block := { id := 0, stmts := #[.constImm 0 42], term := .ret 0 }
def demoEntry : Func :=
  { name := "entry", params := #[], blocks := #[demoCall, demoYes, demoNo], nextVReg := 2 }
def demoHelper : Func :=
  { name := "answer", labelPrefix := "fn_0_", isEntry := false, params := #[],
    blocks := #[demoHelperBlock], nextVReg := 1 }
def demoProgram : Program := { entry := demoEntry, helpers := #[demoHelper], rodata := ByteArray.empty }
def demoEntryCert : FuncCert :=
  { func := demoEntry,
    alloc :=
      { locs := (({} : Std.HashMap VReg Loc).insert 0 (.reg .r6)).insert 1 (.reg .r7),
        orderedBlocks := demoEntry.blocks, totalStackBytes := 0, spillCount := 0, usesScratch := false },
    inCert := [(0, []), (1, [0]), (2, [])], outCert := [(0, [0]), (1, []), (2, [])] }
def demoHelperCert : FuncCert :=
  { func := demoHelper,
    alloc :=
      { locs := ({} : Std.HashMap VReg Loc).insert 0 (.stack (-8)),
        orderedBlocks := demoHelper.blocks, totalStackBytes := 8, spillCount := 1, usesScratch := false },
    inCert := [(0, [])], outCert := [(0, [])] }

/-- Empty edge-argument lists emit no moves. -/
theorem demo_edge_empty : edgeCode demoEntryCert #[] #[] = [] := by cbv

/-- The taken successor keeps the helper result live. -/
theorem demo_target_yes : TargetChecks demoEntryCert demoCall demoYes #[] := by
  simp only [TargetChecks, show demoYes.params = #[] from rfl]
  rw [demo_edge_empty]
  simp [demoEntryCert, demoEntry, demoCall, demoYes, lookupLive, liveAtTerm]
  all_goals cbv

/-- The other successor defines its own return value. -/
theorem demo_target_no : TargetChecks demoEntryCert demoCall demoNo #[] := by
  simp only [TargetChecks, show demoNo.params = #[] from rfl]
  rw [demo_edge_empty]
  simp [demoEntryCert, demoEntry, demoCall, demoNo, lookupLive, liveAtTerm]
  all_goals cbv

/-- Both arms pass the actual generated branch-layout check. -/
theorem demo_branch_checked : checkEdgeRefinement demoEntryCert demoCall = true := by
  have ht : checkTarget demoEntryCert demoCall (1, #[]) = true := by
    change (decide (TargetChecks demoEntryCert demoCall demoYes #[]) && _) = true
    rw [decide_eq_true demo_target_yes]
    cbv
  have he : checkTarget demoEntryCert demoCall (2, #[]) = true := by
    change (decide (TargetChecks demoEntryCert demoCall demoNo #[]) && _) = true
    rw [decide_eq_true demo_target_no]
    cbv
  apply Bool.and_eq_true_iff.mpr
  constructor
  · change (_ && _ && (checkTarget demoEntryCert demoCall (1, #[]) &&
      (checkTarget demoEntryCert demoCall (2, #[]) && true)) && _ && _) = true
    rw [ht, he]
    cbv
  · cbv

/-- Every entry block, including the helper call, passes the composition checker. -/
theorem demo_entry_checked : checkFunction demoProgram demoEntryCert = true := by
  have hb : demoEntryCert.func.blocks.toList ++ demoEntryCert.alloc.orderedBlocks.toList =
      [demoCall, demoYes, demoNo, demoCall, demoYes, demoNo] := rfl
  simp only [checkFunction, hb, List.all_cons, List.all_nil, demo_branch_checked]
  cbv

/-- Non-vacuity of the static validator: a spilling helper followed by an entry branch. -/
theorem demo_accepted : validateMachineProgram demoProgram demoEntryCert [demoHelperCert] = true := by
  simp only [validateMachineProgram, demo_entry_checked]
  cbv

/-- Corrupting the spill allocation makes the whole-program validator reject. -/
def demoCorruptCert : FuncCert :=
  { demoHelperCert with alloc := { demoHelperCert.alloc with totalStackBytes := 0 } }

theorem demo_corrupt_rejected :
    validateMachineProgram demoProgram demoEntryCert [demoCorruptCert] = false := by
  cbv

/-- The observation hides exactly the helper's spill frame. -/
def demoInput : Input :=
  { LowerObservation.witnessInput with
    privateRegion := inFrameSpill (LowerObservation.witnessInput.initStackSp + 4096) 0 8 }

/-- IR execution leaves user memory and host metadata unchanged. -/
def demoOutput : Output :=
  { retCode := 42, finalMem := demoInput.initMem, finalHost := demoInput.hostState }

/-- The machine differs only by writing the helper's private spill slot. -/
def demoMachineOutput : Output :=
  { retCode := 42,
    finalMem := storeBytes demoInput.initMem
      ((demoInput.initStackSp + 4096) + signExt16 (-8)) .b8 42,
    finalHost := demoInput.hostState }

/-- Concrete helper-call and branch execution in the actual IR evaluator. -/
theorem demo_ir_halts : IRHalts demoProgram demoInput demoOutput := by
  refine ⟨4, ?_⟩
  simp [IRHaltsWithFuel, evalIRProg, evalIRProgBlocks, demoProgram, demoEntry, demoHelper,
    demoCall, demoYes, demoNo, demoHelperBlock, findBlock?, findHelper?,
    evalIRProgStmts_cons_eq, evalIRProgStmts_nil, initFuncIRState, bindParallelVals,
    evalIRStmt, evalIRTerm, IRState.setVReg, IRState.setMem, LowerProofs.bindBlockParams, demoOutput]

/-- Concrete execution of the exact certified whole-program array, including spill and return. -/
def demoInsns : Array Insn := #[
  .label "entrypoint", .callLocal "fn_0_", .alu64Reg .mov .r6 .r0,
  .jccImm .eq .r6 0 "bb2", .label "bb1", .alu64Reg .mov .r0 .r6, .exit,
  .label "bb2", .alu64Imm .mov .r7 0, .alu64Reg .mov .r0 .r7, .exit,
  .label "fn_0_", .stImm .b8 .r10 (-8) 42, .ldx .b8 .r0 .r10 (-8), .exit]

theorem demo_emission :
    certifiedInsns demoProgram demoEntryCert [demoHelperCert] = demoInsns := by cbv

/-- Changing a helper instruction preserves labels but corrupts its certified placement. -/
def demoCorruptPlacement : Array Insn := demoInsns.set! 12 (.stImm .b8 .r10 (-8) 0)

theorem demo_placement_corrupt_rejected :
    checkPlaced demoCorruptPlacement (generateFuncCodeWithAlloc demoHelper demoHelperCert.alloc) 11 = false ∧
    checkLabels demoCorruptPlacement (generateFuncCodeWithAlloc demoHelper demoHelperCert.alloc) 11 = true ∧
    checkProgramHelpers demoProgram demoCorruptPlacement [(demoHelperCert, demoHelper)] 11 = false := by
  decide +kernel

/-- An earlier duplicate helper label preserves its bytes but redirects first-label resolution. -/
def demoLabelCollision : Array Insn := demoInsns.set! 0 (.label "fn_0_")

theorem demo_label_collision_rejected :
    checkPlaced demoLabelCollision (generateFuncCodeWithAlloc demoHelper demoHelperCert.alloc) 11 = true ∧
    checkLabels demoLabelCollision (generateFuncCodeWithAlloc demoHelper demoHelperCert.alloc) 11 = false ∧
    checkProgramHelpers demoProgram demoLabelCollision [(demoHelperCert, demoHelper)] 11 = false := by
  decide +kernel

/-- The helper has spilled and reloaded its result and is about to return. -/
def demoCalleeExit : MachineState :=
  let c := pushFrame (initState demoInput) 2 11
  { c with
    pc := 14
    mem := demoMachineOutput.finalMem
    regs := fun r => if r == Reg.r0 then 42 else c.regs r }

theorem demo_prefix_run :
    machineRun demoInsns demoProgram.rodata 5 (initState demoInput) = demoCalleeExit := by
  cbv

/-- Execute the displayed certified instruction array. -/
theorem demo_machine_halts :
    MachineHalts (certifiedInsns demoProgram demoEntryCert [demoHelperCert])
      demoProgram.rodata demoInput demoMachineOutput := by
  rw [demo_emission]
  let s := machineRun demoInsns demoProgram.rodata 11 (initState demoInput)
  refine ⟨initState demoInput, s, ⟨rfl, ?_⟩, ⟨11, rfl⟩, ?_⟩
  · intro i hi
    simp [demoProgram] at hi
  · have he : s = machineRun demoInsns demoProgram.rodata 6 demoCalleeExit := by
      change machineRun demoInsns demoProgram.rodata (5 + 6) (initState demoInput) = _
      rw [machineRun_add, demo_prefix_run]
    rw [he]
    cbv
    constructor
    · rfl
    · trivial

/-- The concrete spill is invisible at the observation boundary. -/
theorem demo_observations : ObsEq demoInput demoOutput demoMachineOutput := by
  refine ⟨rfl, rfl, ?_⟩
  exact (storeBytes_spill_preserves_outside demoInput.initMem (demoInput.initStackSp + 4096)
    0 8 (-8) 42 (by decide) (by decide)).symm

/-- A direct operational regression, independent of the general composition proof. -/
theorem demo_end_to_end :
    validateMachineProgram demoProgram demoEntryCert [demoHelperCert] = true ∧
    IRHalts demoProgram demoInput demoOutput ∧
    MachineHalts (certifiedInsns demoProgram demoEntryCert [demoHelperCert])
      demoProgram.rodata demoInput demoMachineOutput ∧
    ObsEq demoInput demoOutput demoMachineOutput :=
  ⟨demo_accepted, demo_ir_halts, demo_machine_halts, demo_observations⟩

/-- A frame with no spill bytes is empty, independently of its address. -/
theorem empty_spill (sp a : UInt64) : ¬ inFrameSpill sp 0 0 a := by
  rintro ⟨off, k, hlo, hhi, hk, ha⟩
  omega

/-- The entry frame uses no private bytes. -/
theorem demo_entry_frame : FrameAdmissible demoInput demoEntryCert 0 [] demoInput.initStackSp := by
  refine ⟨by simp, by decide, by decide, by decide, ?_, by simp⟩
  intro a ha
  exact False.elim (empty_spill _ a ha)

/-- The helper's spill bytes are private and cannot overlap the empty caller spill frame. -/
theorem demo_helper_frame :
    FrameAdmissible demoInput demoHelperCert 1 [(demoInput.initStackSp, 0, 0)]
      (demoInput.initStackSp + 4096) := by
  refine ⟨by simp, by decide, by decide, by decide, fun _ ha => ha, ?_⟩
  intro frame hf a ha
  simp only [List.mem_singleton] at hf
  subst frame
  exact empty_spill _ a

/-- Every fuel level satisfies the helper's runtime premises. -/
theorem demo_helper_admissible (fuel : Nat) (ir : IRState) (env : Host)
    (hsp : ir.stackPtr = demoInput.initStackSp + 4096) :
    BlocksAdmissible demoProgram [demoHelperCert] demoInput fuel demoHelper demoHelperCert 1
      [(demoInput.initStackSp, 0, 0)] 0 ir env := by
  cases fuel with
  | zero => trivial
  | succ fuel =>
    refine ⟨hsp ▸ demo_helper_frame, ?_⟩
    intro b hb
    have he : b = demoHelperBlock := by
      simpa [demoHelper, demoHelperBlock, findBlock?] using hb.symm
    subst b
    constructor
    · change True ∧ _
      exact ⟨trivial, fun _ _ => trivial⟩
    · intro ir' env' he tgt args ht
      simp [demoHelperBlock, evalIRTerm] at ht

/-- Successful helper evaluation returns 42 without touching memory or host state. -/
theorem demo_helper_result (fuel : Nat) (ir : IRState) (env : Host)
    (rv : UInt64) (mem : UInt64 → UInt8) (env' : Host)
    (h : evalIRProgBlocks demoProgram solanaSyscallSem demoHelper fuel 0 ir env =
      .halted rv mem env') : rv = 42 ∧ mem = ir.mem ∧ env' = env := by
  cases fuel with
  | zero => simp [evalIRProgBlocks] at h
  | succ fuel =>
    simpa [evalIRProgBlocks, demoHelper, demoHelperBlock, findBlock?,
      evalIRProgStmts_cons_eq, evalIRProgStmts_nil, evalIRStmt, evalIRTerm, IRState.setVReg] using h.symm

/-- The return block adds no memory or call-depth requirements. -/
theorem demo_yes_admissible (fuel : Nat) (ir : IRState) (env : Host)
    (hsp : ir.stackPtr = demoInput.initStackSp) :
    BlocksAdmissible demoProgram [demoHelperCert] demoInput fuel demoProgram.entry demoEntryCert
      0 [] 1 ir env := by
  cases fuel with
  | zero => trivial
  | succ fuel =>
    refine ⟨hsp ▸ demo_entry_frame, ?_⟩
    intro b hb
    have he : b = demoYes := by
      simpa [demoProgram, demoEntry, demoCall, demoYes, demoNo, findBlock?] using hb.symm
    subst b
    refine ⟨trivial, ?_⟩
    intro ir' env' he tgt args ht
    simp [demoYes, evalIRTerm] at ht

/-- Runtime admissibility is witnessed by the spilling helper and taken branch. -/
theorem demo_admissible : MachineAdmissible demoProgram demoEntryCert [demoHelperCert] demoInput := by
  constructor
  · intro i hi
    simp [demoProgram] at hi
  · intro fuel
    cases fuel with
    | zero => trivial
    | succ fuel =>
      refine ⟨demo_entry_frame, ?_⟩
      intro b hb
      have he : b = demoCall := by
        simpa [demoProgram, demoEntry, findBlock?, demoCall, demoYes, demoNo] using hb.symm
      subst b
      constructor
      · intro hf hh ha
        have he : hf = demoHelper := by
          simpa [demoProgram, findHelper?, demoHelper] using hh.symm
        subst hf
        constructor
        · intro hc hcMem hcName
          simp only [List.mem_singleton] at hcMem
          subst hc
          exact demo_helper_admissible fuel _ _ rfl
        · intro rv mem env' hh
          trivial
      · intro ir' env' he tgt args ht tb hb ha
        change evalIRProgBlocks.evalIRProgStmts demoProgram solanaSyscallSem fuel
          [Stmt.call (some 0) "fn_0_" #[]] _ _ = some (ir', env') at he
        simp only [evalIRProgStmts_cons_eq] at he
        simp only [show findHelper? demoProgram.helpers.toList "fn_0_" = some demoHelper from rfl,
          show (#[] : Array VReg).size = demoHelper.params.size from rfl, beq_self_eq_true,
          ↓reduceIte] at he
        split at he
        · contradiction
        · rename_i rv mem env hcall
          obtain ⟨rfl, rfl, rfl⟩ := demo_helper_result fuel _ _ rv mem env hcall
          simp only [evalIRProgStmts_nil, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simp only [demoCall, evalIRTerm, IRState.setVReg, beq_self_eq_true, ↓reduceIte] at ht
          simp only [bne, show ((42 : UInt64) == 0) = false from rfl, Bool.not_false,
            ↓reduceIte, IRTermResult.jump.injEq] at ht
          obtain ⟨rfl, rfl⟩ := ht
          have hb' : tb = demoYes := by
            simpa [demoProgram, demoEntry, demoCall, demoYes, demoNo, findBlock?] using hb.symm
          subst tb
          apply demo_yes_admissible
          rfl

/-- Accepted certified emission simulates every admissible successful whole-program IR run. -/
theorem validateMachineProgram_sound
    (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) (y : Output)
    (hv : validateMachineProgram p ec hs = true) (ha : MachineAdmissible p ec hs x)
    (hi : IRHalts p x y) :
    ∃ z, MachineHalts (certifiedInsns p ec hs) p.rodata x z ∧ ObsEq x y z := by
  obtain ⟨fuel, hi⟩ := hi
  let ir := initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata
  change evalIRProgBlocks p solanaSyscallSem p.entry fuel 0 ir x.hostState =
    .halted y.retCode y.finalMem y.finalHost at hi
  have ready := ready_entry p ec hs hv
  obtain ⟨b, hb⟩ := halted_block p p.entry fuel 0 ir x.hostState y hi
  have hbid : b.id = 0 := eq_of_beq (List.find?_some (p := fun b : Block => b.id == 0) hb)
  have had := ha.2 fuel
  have hframe : FrameAdmissible x ec 0 [] ir.stackPtr := by
    cases fuel with
    | zero => exact False.elim (halted_fuel_pos p p.entry 0 0 ir x.hostState y hi rfl)
    | succ fuel => exact had.1
  have hparams : checkParameters ec = true := by
    have hc := hv
    simp only [validateMachineProgram, Bool.and_eq_true] at hc
    exact (Bool.and_eq_true_iff.mp hc.1.1.1.2).1
  have hps := checkParameters_sound ec hparams
  have hargs : ∀ i (hi : i < ec.func.params.toList.length),
      ir.vregs ec.func.params.toList[i] = (initState x).regs (argRegList[i]'(by
        have hl := hps.1
        simp only [argRegList, List.length_cons, List.length_nil] at *
        omega)) := by
    intro i hi
    simpa only [ready.params] using entry_args p.entry x p.rodata
      (ready.params ▸ hps.1) (ready.params ▸ hps.2.1) i (by simpa only [ready.params] using hi)
  have hmem : ir.mem = x.initMem := by simp only [ir, initFuncIRState, bindParallelVals_mem]
  have hsp : ir.stackPtr = x.initStackSp := by simp only [ir, initFuncIRState, bindParallelVals_stackPtr]
  have hro : ir.rodataBase = x.rodataBase := by simp only [ir, initFuncIRState, bindParallelVals_rodata]
  obtain ⟨n, body, hn, hpc, hst, hframes, hhost, href⟩ :=
    entryPrologue_refines_whole p ec hs hv x.privateRegion ec.func.params.toList ir (initState x)
      rfl rfl (fun _ h => h) (fun a _ => congrFun hmem a) hsp hro hargs
  have hrel : BlockStateRel ec (need ec b) ir.stackPtr x.privateRegion ir body := by
    simp only [need, hbid, beq_self_eq_true, ↓reduceIte]
    exact BlockStateRel.ofRef href rfl hframe.2.2.2.2.1 hst
  have hpre := blocks_sim p ec hs x hv fuel p.entry ec 0 0 [] 0 b ir body y ready hb
    (by simpa only [bodyPc, hbid, beq_self_eq_true, ↓reduceIte, Nat.zero_add] using hpc)
    (by rw [hframes]
        rfl) hrel
    (by simpa only [hhost, initState] using had) (by simpa only [hhost, initState] using hi)
  apply preExit_halts _ p.rodata x y ha.1
  exact preExit_prepend _ p.rodata x [] (initState x) body y ⟨n, hn⟩ hframes (by simp [Keeps]) hpre

/-- The general theorem specializes to the spilling-helper and branch regression. -/
theorem demo_validateMachineProgram_sound :
    ∃ z, MachineHalts
      (certifiedInsns demoProgram demoEntryCert [demoHelperCert])
      demoProgram.rodata demoInput z ∧ ObsEq demoInput demoOutput z :=
  validateMachineProgram_sound _ _ _ _ _ demo_accepted demo_admissible demo_ir_halts

end LeanSVM.Compiler.ProgramEndToEnd

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ProgramEndToEnd."
