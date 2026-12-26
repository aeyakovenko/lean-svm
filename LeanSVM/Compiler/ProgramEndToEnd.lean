import LeanSVM.Compiler.CertifyBase
import LeanSVM.Compiler.ProgramBlockRefinement
import LeanSVM.Compiler.ProgramEdgeRefinement
import LeanSVM.Compiler.ProgramCallRefinement
import LeanSVM.Compiler.LowerIRBridge
import LeanSVM.Verify.Hygiene

/-!
Composition checks of whole programs. The statement walk uses the same backwards liveness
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
  | .callTagWord .. => true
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

/-- The statement checker accepts ordinary blocks through the statement-checker interface. -/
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

/-- Call checks expose the public call simulation, including this occurrence. -/
theorem checked_call (p : Program) (fc : FuncCert) (s : Stmt) (live : List VReg)
    (hc : callLike s = true) (h : checkStatement p fc s live = true) :
    CallSimulation p fc s ∧ CallSimulationAt p fc live s := by
  simp only [checkStatement, hc, ↓reduceIte, Bool.and_eq_true] at h
  exact ⟨checkCallRefinement_sound p fc s h.1, checkCallRefinementAt_sound p fc live s h.2⟩

/-- Ordinary checks expose the public per-statement checker. -/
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

/-- Ordinary blocks retain the whole operational simulation of the statement checker. -/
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
  decide (fc.func.params.size ≤ 7) && listNoDup fc.func.params.toList &&
  pairwiseDisjointLocs fc.alloc fc.func.params.toList &&
  fc.func.params.toList.all (fun v =>
    vregLocValid (fcBase fc) (fcTotal fc) fc.alloc v &&
    match getLoc fc.alloc v with
    | .imm _ => false
    | _ => true)

/-- Parameter checks provide the hypotheses of the parallel ABI move theorem. -/
theorem checkParameters_sound (fc : FuncCert) (h : checkParameters fc = true) :
    fc.func.params.toList.length ≤ 7 ∧ listNoDup fc.func.params.toList = true ∧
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
      irst.vregs fc.func.params.toList[i] = s.regs (argRegList[i]'(by
        have hLen := (checkParameters_sound fc (checkHelperPrologue_parameters fc h)).1
        simp only [argRegList, List.length_cons, List.length_nil] at *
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

/-- All instructions of a local function are present at an explicit whole-program offset.
    `checkPlacedWith` reads both arrays through `get`: see `LeanSVM.Compiler.CodeTree`. -/
def checkPlacedWith (getW getL : Nat → Option Insn) (size offset : Nat) : Bool :=
  (List.range size).all fun i => decide (getW (offset + i) = getL i)

def checkPlaced (whole localCode : Array Insn) (offset : Nat) : Bool :=
  checkPlacedWith (fun i => whole[i]?) (fun i => localCode[i]?) localCode.size offset

/-- First label resolution must agree with the local function after relocation.
    This rejects collisions between helper names, block labels and comparison labels. -/
def checkLabelsWith (findW : String → Option Nat) (getL : Nat → Option Insn)
    (size offset : Nat) : Bool :=
  (List.range size).all fun i =>
    match getL i with
    | some (.label name) => decide (findW name = some (offset + i))
    | _ => true

def checkLabels (whole localCode : Array Insn) (offset : Nat) : Bool :=
  checkLabelsWith (findLabelIdx whole) (fun i => localCode[i]?) localCode.size offset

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

/-- Fetches and first-label resolution together imply the statement checker's placement. -/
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
  | zero => simp [checkPath, checkPathWith] at h
  | succ fuel ih =>
    simp only [checkPath, checkPathWith] at h ih ⊢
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
          change checkPathWith _ _ fuel (offset + pc + 1) moves (offset + target) = true
          simpa only [Nat.add_assoc] using ih (pc + 1) moves h
        | ja name =>
          simp only [hi] at h
          cases hj : findLabelIdx localCode name with
          | none => simp [hj] at h
          | some dst =>
            rw [hj] at h
            change (match findLabelIdx whole name with
              | some dst => checkPathWith (fun pc => whole[pc]?) (findLabelIdx whole) fuel dst moves
                  (offset + target)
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
    simp only [choiceDest, choiceDestWith, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
    omega
  | true => exact hl name dst h

/-- Both polarities of the checked conditional paths transfer to the whole array. -/
theorem checkChoice_relocate (localCode whole : Array Insn) (offset : Nat)
    (hf : ∀ pc i, localCode[pc]? = some i → whole[offset + pc]? = some i)
    (hl : ∀ name pc, findLabelIdx localCode name = some pc →
      findLabelIdx whole name = some (offset + pc))
    (fuel pc : Nat) (test : EdgeTest) (choice : Bool) (moves : List Insn) (target : Nat)
    (h : checkChoice localCode fuel pc test choice moves target = true) :
    checkChoice whole fuel (offset + pc) test choice moves (offset + target) = true := by
  unfold checkChoice checkChoiceWith at h ⊢
  simp only [checkPathWith_array] at h ⊢
  rw [show choiceDestWith (findLabelIdx localCode) = choiceDest localCode from rfl] at h
  rw [show choiceDestWith (findLabelIdx whole) = choiceDest whole from rfl]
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

/-- Placement checks relocate all paths accepted by the path checker. -/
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

/-- Fast `checkFunction` short-circuiting on the first block's data refinement before
    computing per-function generated code and O(N) HashMap/HashSet structural checks. -/
def checkFunctionFast (p : Program) (fc : FuncCert) : Bool :=
  if !checkParameters fc then false
  else
    match fc.func.blocks.toList ++ fc.alloc.orderedBlocks.toList with
    | [] => true
    | b0 :: rest =>
      if !(checkBlockWithCalls p fc b0 && checkDataRefinement fc b0) then false
      else
        let code := generateFuncCodeWithAlloc fc.func fc.alloc
        let bEquiv := blocksLookupEquivFast fc.func.blocks.toList fc.alloc.orderedBlocks.toList
        let noDup := listNoDupFast (fc.alloc.orderedBlocks.toList.map (·.id))
        decide (EmittedChecksAt fc code bEquiv noDup b0) &&
        rest.all (fun b =>
          checkBlockWithCalls p fc b && checkEdgeRefinementWith fc code bEquiv noDup b)

@[csimp] theorem checkFunction_eq_fast : checkFunction = checkFunctionFast := by
  funext p fc
  unfold checkFunction checkFunctionFast
  cases hp : checkParameters fc
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    cases hAll : fc.func.blocks.toList ++ fc.alloc.orderedBlocks.toList with
    | nil => rfl
    | cons b0 rest =>
      dsimp only
      simp only [List.all_cons]
      by_cases hFirst : (checkBlockWithCalls p fc b0 && checkDataRefinement fc b0) = true
      · simp only [hFirst, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.and_eq_true] at hFirst
        rw [blocksLookupEquivFast_eq, listNoDupFast_eq]
        have hHead : (checkBlockWithCalls p fc b0 && checkEdgeRefinement fc b0) =
            decide (EmittedChecksAt fc (generateFuncCodeWithAlloc fc.func fc.alloc)
              (blocksLookupEquiv fc.func.blocks.toList fc.alloc.orderedBlocks.toList)
              (listNoDup (fc.alloc.orderedBlocks.toList.map (·.id))) b0) := by
          rw [← checkEdgeRefinementWith_eq fc b0]
          unfold checkEdgeRefinementWith
          simp only [hFirst.1, hFirst.2, Bool.true_and]
        rw [hHead]
        simp only [checkEdgeRefinementWith_eq]
      · simp only [hFirst, Bool.not_false, ↓reduceIte]
        have hF : (checkBlockWithCalls p fc b0 && checkEdgeRefinement fc b0) = false := by
          unfold checkEdgeRefinement
          cases h1 : checkBlockWithCalls p fc b0
          · simp
          · cases h2 : checkDataRefinement fc b0
            · simp
            · simp_all
        rw [hF, Bool.false_and]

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

/-- Insert the first occurrence of a label name at index `i`, keeping earlier entries. -/
def insertLabelFirst (insns : Array Insn) (m : Std.HashMap String Nat) (i : Nat) :
    Std.HashMap String Nat :=
  match insns[i]? with
  | some (.label name) => if m.contains name then m else m.insert name i
  | _ => m

/-- HashMap-backed label index recording the first index of each label name. -/
def buildLabelMap (insns : Array Insn) : Std.HashMap String Nat :=
  (List.range insns.size).foldl (fun m i => insertLabelFirst insns m i) {}

/-- Inserting a key preserves membership of every already-present key. -/
theorem contains_insert (m : Std.HashMap String Nat) (k a : String) (v : Nat) :
    (m.insert k v).contains a = (k == a || m.contains a) := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.getElem?_insert]
  cases h : (k == a)
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    exact (Std.HashMap.contains_eq_isSome_getElem?).symm
  · simp only [↓reduceIte, Bool.true_or]
    rfl

/-- A map that already holds the first index of `lbl` below `n` is never changed. -/
theorem insertLabelFirst_contains (insns : Array Insn) (m : Std.HashMap String Nat)
    (i : Nat) (name : String) (h : m.contains name = true) :
    (insertLabelFirst insns m i).contains name = true := by
  simp only [insertLabelFirst]
  cases insns[i]? with
  | none => exact h
  | some x =>
    cases x with
    | label nm =>
      by_cases hc : m.contains nm = true
      · simp only [hc, ↓reduceIte]
        exact h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rw [contains_insert]
        simp only [h, Bool.or_true]
    | _ => exact h

/-- Inserting a label name at a fresh key records exactly that index. -/
theorem insertLabelFirst_get?_self (insns : Array Insn) (m : Std.HashMap String Nat)
    (i : Nat) (name : String) (h : insns[i]? = some (.label name))
    (hc : m.contains name = false) :
    (insertLabelFirst insns m i)[name]? = some i := by
  simp only [insertLabelFirst, h, hc, Bool.false_eq_true, ↓reduceIte]
  exact Std.HashMap.getElem?_insert_self ..

/-- Inserting at an index that does not define `other` leaves `other` untouched. -/
theorem insertLabelFirst_get?_other (insns : Array Insn) (m : Std.HashMap String Nat)
    (i : Nat) (other : String) (hne : insns[i]? ≠ some (.label other)) :
    (insertLabelFirst insns m i)[other]? = m[other]? := by
  simp only [insertLabelFirst]
  cases hk : insns[i]? with
  | none => rfl
  | some x =>
    cases x with
    | label nm =>
      by_cases hc : m.contains nm = true
      · simp only [hc, ↓reduceIte]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rw [Std.HashMap.getElem?_insert]
        by_cases hbe : (nm == other) = true
        · simp only [hbe, ↓reduceIte]
          have hnm : nm = other := beq_iff_eq.mp hbe
          subst hnm
          exact absurd hk hne
        · simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    | _ => rfl

/-- A label already recorded in the map keeps its index through any insertion. -/
theorem insertLabelFirst_get?_pres (insns : Array Insn) (m : Std.HashMap String Nat)
    (i : Nat) (lbl : String) (j : Nat) (h : m[lbl]? = some j) :
    (insertLabelFirst insns m i)[lbl]? = some j := by
  have hc : m.contains lbl = true := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, h]
    rfl
  simp only [insertLabelFirst]
  cases insns[i]? with
  | none => exact h
  | some x =>
    cases x with
    | label nm =>
      by_cases hnm : nm = lbl
      · subst hnm
        simp only [hc, ↓reduceIte]
        exact h
      · by_cases hc2 : m.contains nm = true
        · simp only [hc2, ↓reduceIte]
          exact h
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
          rw [Std.HashMap.getElem?_insert]
          simp only [beq_eq_false_iff_ne.mpr hnm, Bool.false_eq_true, ↓reduceIte]
          exact h
    | _ => exact h

/-- An absent label is recorded exactly when the current instruction defines it. -/
theorem insertLabelFirst_get?_none (insns : Array Insn) (m : Std.HashMap String Nat)
    (i : Nat) (lbl : String) (h : m[lbl]? = none) :
    (insertLabelFirst insns m i)[lbl]? =
      if insns[i]? = some (.label lbl) then some i else none := by
  have hc : m.contains lbl = false := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, h]
    rfl
  simp only [insertLabelFirst]
  cases hk : insns[i]? with
  | none => exact h
  | some x =>
    cases x with
    | label nm =>
      by_cases hnm : nm = lbl
      · subst hnm
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact Std.HashMap.getElem?_insert_self ..
      · simp only [Option.some.injEq, Insn.label.injEq, hnm, ↓reduceIte]
        by_cases hc2 : m.contains nm = true
        · simp only [hc2, ↓reduceIte]
          exact h
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
          rw [Std.HashMap.getElem?_insert]
          simp only [beq_eq_false_iff_ne.mpr hnm, Bool.false_eq_true, ↓reduceIte]
          exact h
    | _ => exact h

/-- Folding the label insertions over `List.range n` yields the first index below `n`. -/
theorem foldl_insertLabelFirst_get? (insns : Array Insn) (lbl : String) (n : Nat)
    (m : Std.HashMap String Nat) (hfresh : m.contains lbl = false) :
    ((List.range n).foldl (fun m i => insertLabelFirst insns m i) m)[lbl]? =
      (List.range n).find? (fun i => decide (insns[i]? = some (.label lbl))) := by
  induction n generalizing m with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, List.find?_nil]
    rw [Std.HashMap.contains_eq_isSome_getElem?] at hfresh
    cases hget : m[lbl]? with
    | none => rfl
    | some _ =>
      rw [hget] at hfresh
      cases hfresh
  | succ k ih =>
    have hrange : List.range (k + 1) = List.range k ++ [k] := List.range_succ
    rw [hrange, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hfind : (List.range k ++ [k]).find? (fun i => decide (insns[i]? = some (.label lbl))) =
        match (List.range k).find? (fun i => decide (insns[i]? = some (.label lbl))) with
        | some j => some j
        | none => if insns[k]? = some (.label lbl) then some k else none := by
      rw [List.find?_append]
      cases (List.range k).find? (fun i => decide (insns[i]? = some (.label lbl))) with
      | some j => rfl
      | none =>
        simp only [List.find?_cons, List.find?_nil]
        by_cases hk : insns[k]? = some (.label lbl)
        · simp [hk]
        · simp [hk]
    rw [hfind]
    cases hprev : (List.range k).find? (fun i => decide (insns[i]? = some (.label lbl))) with
    | some j =>
      have hres := ih m hfresh
      rw [hprev] at hres
      exact insertLabelFirst_get?_pres insns _ k lbl j hres
    | none =>
      have hres := ih m hfresh
      rw [hprev] at hres
      exact insertLabelFirst_get?_none insns _ k lbl hres

/-- A lookup in the label map agrees with the first-index label search. -/
theorem buildLabelMap_get?_eq_findLabelIdx (insns : Array Insn) (lbl : String) :
    (buildLabelMap insns)[lbl]? = findLabelIdx insns lbl := by
  have hfresh : (∅ : Std.HashMap String Nat).contains lbl = false := by
    simp only [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.getElem?_empty]
    rfl
  have h := foldl_insertLabelFirst_get? insns lbl insns.size ∅ hfresh
  have hfind : (List.range insns.size).find? (fun i => decide (insns[i]? = some (.label lbl))) =
      findLabelIdx insns lbl := by
    have hgen : ∀ (l : List Insn),
        (List.range l.length).find? (fun i => decide (l[i]? = some (.label lbl))) =
          findLabelList lbl l := by
      intro l
      induction l with
      | nil => simp [findLabelList]
      | cons x xs ih =>
        have hlen : xs.length + 1 = (x :: xs).length := rfl
        rw [← hlen, List.range_succ_eq_map]
        simp only [List.find?_cons]
        have hmap : ((List.range xs.length).map (· + 1)).find?
            (fun i => decide ((x :: xs)[i]? = some (.label lbl))) =
            ((List.range xs.length).find?
              (fun i => decide (xs[i]? = some (.label lbl)))).map (· + 1) := by
          rw [List.find?_map]
          rfl
        cases x with
        | label n =>
          by_cases hnl : n = lbl
          · subst hnl
            simp [findLabelList]
          · simp only [List.getElem?_cons_zero, Option.some.injEq, Insn.label.injEq,
              decide_eq_false hnl]
            rw [hmap, ih]
            simp [findLabelList, hnl]
        | _ =>
          rw [hmap, ih]
          simp [findLabelList]
    unfold findLabelIdx
    simpa only [Array.length_toList, Array.getElem?_toList] using hgen insns.toList
  unfold buildLabelMap
  exact h.trans hfind

/-- HashMap-backed label check agreeing with `checkLabels` when given `buildLabelMap whole`. -/
def checkLabelsWithMap (lmap : Std.HashMap String Nat) (localCode : Array Insn) (offset : Nat) :
    Bool :=
  (List.range localCode.size).all fun i =>
    match localCode[i]? with
    | some (.label name) => decide (lmap[name]? = some (offset + i))
    | _ => true

/-- Looking up labels via `buildLabelMap` matches linear-scan `checkLabels` byte-for-byte. -/
theorem checkLabelsWithMap_eq_checkLabels (whole localCode : Array Insn) (offset : Nat) :
    checkLabelsWithMap (buildLabelMap whole) localCode offset =
      checkLabels whole localCode offset := by
  simp only [checkLabelsWithMap, checkLabels, checkLabelsWith, buildLabelMap_get?_eq_findLabelIdx]

/-- HashMap-backed first statement PC, agreeing with `bodyPc` when given `buildLabelMap W`. -/
def bodyPcWithMap (W : Array Insn) (lmap : Std.HashMap String Nat) (fc : FuncCert) (o : Nat)
    (b : Block) : Nat :=
  if b.id == 0 then o + (1 + (prologueCode fc).length)
  else (lmap[blockLabel fc.func b.id]?).getD W.size + 1

/-- `bodyPcWithMap` with `buildLabelMap W` agrees with `bodyPc`. -/
theorem bodyPcWithMap_eq_bodyPc (W : Array Insn) (fc : FuncCert) (o : Nat) (b : Block) :
    bodyPcWithMap W (buildLabelMap W) fc o b = bodyPc W fc o b := by
  simp only [bodyPcWithMap, bodyPc, buildLabelMap_get?_eq_findLabelIdx]

/-- HashMap-backed statement slice check, agreeing with `checkLayout`. -/
def checkLayoutWithMap (W : Array Insn) (lmap : Std.HashMap String Nat) (fc : FuncCert) (o : Nat)
    (b : Block) : Bool :=
  (List.range ((generateFuncCodeWithAlloc fc.func fc.alloc).size + 1)).any fun c =>
    let L := blockCode fc b c
    let a := bodyPcWithMap W lmap fc o b
    decide (a + L.length = o + termPc fc b) &&
      checkPlaced W L.toArray a && checkLabelsWithMap lmap L.toArray a

/-- `checkLayoutWithMap` with `buildLabelMap W` agrees with `checkLayout`. -/
theorem checkLayoutWithMap_eq_checkLayout (W : Array Insn) (fc : FuncCert) (o : Nat) (b : Block) :
    checkLayoutWithMap W (buildLabelMap W) fc o b = checkLayout W fc o b := by
  simp only [checkLayoutWithMap, checkLayout, bodyPcWithMap_eq_bodyPc,
    checkLabelsWithMap_eq_checkLabels]

/-- HashMap-backed function layout check, agreeing with `checkFunctionLayout`. -/
def checkFunctionLayoutWithMap (W : Array Insn) (lmap : Std.HashMap String Nat) (fc : FuncCert)
    (o : Nat) : Bool :=
  (fc.func.blocks.toList ++ fc.alloc.orderedBlocks.toList).all (checkLayoutWithMap W lmap fc o)

/-- `checkFunctionLayoutWithMap` with `buildLabelMap W` agrees with `checkFunctionLayout`. -/
theorem checkFunctionLayoutWithMap_eq_checkFunctionLayout (W : Array Insn) (fc : FuncCert)
    (o : Nat) :
    checkFunctionLayoutWithMap W (buildLabelMap W) fc o = checkFunctionLayout W fc o := by
  unfold checkFunctionLayoutWithMap checkFunctionLayout
  congr 1
  funext b
  exact checkLayoutWithMap_eq_checkLayout W fc o b

/-- HashMap-backed helper placement walk, agreeing with `checkProgramHelpers`. -/
def checkProgramHelpersWithMap (p : Program) (whole : Array Insn) (lmap : Std.HashMap String Nat) :
    List (FuncCert × Func) → Nat → Bool
  | [], _ => true
  | (fc, f) :: rest, offset =>
    let code := generateFuncCodeWithAlloc fc.func fc.alloc
    checkEmission f fc && checkHelperPrologue fc && checkFunction p fc &&
    checkPlaced whole code offset && checkLabelsWithMap lmap code offset &&
    decide (lmap[f.labelPrefix]? = some offset) &&
    checkFunctionLayoutWithMap whole lmap fc offset &&
    checkProgramHelpersWithMap p whole lmap rest (offset + code.size)

/-- `checkProgramHelpersWithMap` with `buildLabelMap whole` agrees with `checkProgramHelpers`. -/
theorem checkProgramHelpersWithMap_eq_checkProgramHelpers (p : Program) (whole : Array Insn)
    (pairs : List (FuncCert × Func)) (offset : Nat) :
    checkProgramHelpersWithMap p whole (buildLabelMap whole) pairs offset =
      checkProgramHelpers p whole pairs offset := by
  induction pairs generalizing offset with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨fc, f⟩
    simp only [checkProgramHelpersWithMap, checkProgramHelpers,
      checkLabelsWithMap_eq_checkLabels, buildLabelMap_get?_eq_findLabelIdx,
      checkFunctionLayoutWithMap_eq_checkFunctionLayout, ih]

/-- Whole-program static validation, including exact certified emission and label resolution. -/
def validateMachineProgram (p : Program) (ec : FuncCert) (hs : List FuncCert) : Bool :=
  let whole := certifiedInsns p ec hs
  let lmap := buildLabelMap whole
  let entryCode := generateFuncCodeWithAlloc ec.func ec.alloc
  validateProgramRefinement p ec hs && checkEmission p.entry ec &&
  checkEntryPrologue ec && checkFunction p ec &&
  checkPlaced whole entryCode 0 && checkLabelsWithMap lmap entryCode 0 &&
  (checkFunctionLayoutWithMap whole lmap ec 0 &&
    checkProgramHelpersWithMap p whole lmap (List.zip hs p.helpers.toList) entryCode.size)

/-- `validateMachineProgram` is extensionally equal to the linear-scan specification. -/
theorem validateMachineProgram_eq (p : Program) (ec : FuncCert) (hs : List FuncCert) :
    validateMachineProgram p ec hs =
      (let whole := certifiedInsns p ec hs
       let entryCode := generateFuncCodeWithAlloc ec.func ec.alloc
       validateProgramRefinement p ec hs && checkEmission p.entry ec &&
       checkEntryPrologue ec && checkFunction p ec &&
       checkPlaced whole entryCode 0 && checkLabels whole entryCode 0 &&
       (checkFunctionLayout whole ec 0 &&
         checkProgramHelpers p whole (List.zip hs p.helpers.toList) entryCode.size)) := by
  simp only [validateMachineProgram, checkLabelsWithMap_eq_checkLabels,
    checkFunctionLayoutWithMap_eq_checkFunctionLayout,
    checkProgramHelpersWithMap_eq_checkProgramHelpers]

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
  simp only [validateMachineProgram_eq, Bool.and_eq_true] at h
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
      ir.vregs ec.func.params.toList[i] = s.regs (argRegList[i]'(by
        have hh := h
        simp only [validateMachineProgram, Bool.and_eq_true] at hh
        have hl := (checkParameters_sound ec
          (Bool.and_eq_true_iff.mp hh.1.1.1.2).1).1
        simp only [argRegList, List.length_cons, List.length_nil] at *
        omega))) :
    ∃ n z, machineRun (certifiedInsns p ec hs) p.rodata n s = z ∧
      z.pc = 1 + (prologueCode ec).length ∧ z.status = .running ∧
      z.frames = s.frames ∧ z.host = s.host ∧ Refines ec outer live ir (dataState z) := by
  have hc := validateMachineProgram_entry p ec hs h
  have hh := h
  simp only [validateMachineProgram_eq, Bool.and_eq_true] at hh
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
      s.defRegs.all fun d => out.all (fun u => u == d || !locsConflict (getLoc alloc d) (getLoc alloc u))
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
  simp only [checkAllocCert, checkAllocCertWith, Bool.and_eq_true, List.all_eq_true] at h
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
  simp only [checkAllocCert, checkAllocCertWith, Bool.and_eq_true, List.all_eq_true] at h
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
  simp only [validateFuncRefinementFull, validateFuncRefinementFullWith, Bool.and_eq_true] at hfull
  have halloc : checkAllocCert fc.func fc.alloc fc.inCert fc.outCert = true := by
    simpa only [checkAllocCert, checkAllocCertWith, hparams, hstack] using hfull.1.1.1.1.2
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
  simp only [validateMachineProgram_eq, Bool.and_eq_true] at hv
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
  simp only [validateMachineProgram_eq, Bool.and_eq_true] at hp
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

/-- Live write-protected stack spill slots: the active frame and all suspended callers. -/
def ActiveAndSaved (fc : FuncCert) (sp : UInt64) (S : List (UInt64 × Nat × Nat))
    (a : UInt64) : Prop :=
  inFrameSpill sp (fcBase fc) (fcTotal fc) a ∨
  ∃ fr ∈ S, inFrameSpill fr.1 fr.2.1 fr.2.2 a

/-- Spill slots that deeper callees (`d' > d`) may dirty inside `x.privateRegion`. -/
def LaterSpills (x : Input) (hs : List FuncCert) (d : Nat) (a : UInt64) : Prop :=
  x.privateRegion a ∧ ∃ d' hc, d < d' ∧ d' < maxCallDepth ∧ hc ∈ hs ∧
    inFrameSpill (x.initStackSp + 4096 * UInt64.ofNat d') (fcBase hc) (fcTotal hc) a

/-- Deeper frame spills at depth `d1` remain deeper than any smaller depth `d0 ≤ d1`. -/
theorem LaterSpills_mono {x : Input} {hs : List FuncCert} {d0 d1 : Nat} (hle : d0 ≤ d1)
    {a : UInt64} (h : LaterSpills x hs d1 a) : LaterSpills x hs d0 a :=
  ⟨h.1, match h.2 with | ⟨d', hc, hd, hm, hmem, hsp⟩ => ⟨d', hc, Nat.lt_of_le_of_lt hle hd, hm, hmem, hsp⟩⟩

/-- Operational dirty-byte statement transformer parameterized by the recursive block transformer. -/
def evalIRStmtsDirtyWith
    (evalBlock : Program → List FuncCert → Input → Func → Nat → BlockId → IRState → Host →
      (UInt64 → Prop) → (UInt64 → Prop))
    (p : Program) (hs : List FuncCert) (x : Input) (fuel depth : Nat) :
    List Stmt → IRState → Host → (UInt64 → Prop) → Option ((UInt64 → Prop) × IRState × Host)
  | [], irst, env, D => some (D, irst, env)
  | s :: rest, irst, env, D =>
    match s with
    | .syscall dst sym args =>
      match solanaSyscallSem.call sym (evalCallArgs irst args) irst.mem env with
      | none => none
      | some (rv, mem', env') =>
        evalIRStmtsDirtyWith evalBlock p hs x fuel depth rest (retState irst dst rv mem') env'
          (stmtNextDirty D irst (.syscall dst sym args))
    | .call dst name args =>
      match findHelper? p.helpers.toList name with
      | none => none
      | some hf =>
        if args.size == hf.params.size then
          let ci := initFuncIRState hf (args.toList.map irst.vregs) irst.mem
            (irst.stackPtr + 4096) irst.rodataBase irst.rodataBytes
          match evalIRProgBlocks p solanaSyscallSem hf fuel 0 ci env with
          | .stuck => none
          | .haltedTagWord .. => none
          | .halted rv mem' env' =>
            let Dcal := evalBlock p hs x hf (depth + 1) 0 ci env (fun a => D a ∨ LaterSpills x hs depth a)
            evalIRStmtsDirtyWith evalBlock p hs x fuel depth rest (retState irst dst rv mem') env' Dcal
        else none
    | .callTagWord t w name args =>
      match findHelper? p.helpers.toList name with
      | none => none
      | some hf =>
        if args.size == hf.params.size then
          let ci := initFuncIRState hf (args.toList.map irst.vregs) irst.mem
            (irst.stackPtr + 4096) irst.rodataBase irst.rodataBytes
          match evalIRProgBlocks p solanaSyscallSem hf fuel 0 ci env with
          | .stuck => none
          | .halted .. => none
          | .haltedTagWord a b mem' env' =>
            let Dcal := evalBlock p hs x hf (depth + 1) 0 ci env (fun a => D a ∨ LaterSpills x hs depth a)
            evalIRStmtsDirtyWith evalBlock p hs x fuel depth rest (((irst.setMem mem').setVReg t a).setVReg w b) env' Dcal
        else none
    | _ =>
      match evalIRStmt s irst with
      | none => none
      | some irst' =>
        evalIRStmtsDirtyWith evalBlock p hs x fuel depth rest irst' env (stmtNextDirty D irst s)

/-- Operational dirty-byte transformer tracking stores, memory-writing syscalls, and helper calls
    along deterministic `evalIRProgBlocks` execution. -/
def evalIRBlocksDirty (p : Program) (hs : List FuncCert) (x : Input) (f : Func) :
    Nat → Nat → BlockId → IRState → Host → (UInt64 → Prop) → (UInt64 → Prop)
  | 0, _, _, _, _, D => D
  | fuel + 1, depth, bid, irst, env, D =>
    match findBlock? f.blocks.toList bid with
    | none => D
    | some blk =>
      match evalIRStmtsDirtyWith (fun p hs x hf d => evalIRBlocksDirty p hs x hf fuel d)
          p hs x fuel depth blk.stmts.toList irst env D with
      | none => D
      | some (D1, irst1, env1) =>
        match evalIRTerm blk.term irst1 with
        | .ret _ | .retTagWord _ _ | .trap => D1
        | .jump tgt args =>
          match findBlock? f.blocks.toList tgt with
          | none => D1
          | some tb =>
            if args.size == tb.params.size then
              evalIRBlocksDirty p hs x f fuel depth tgt
                (LowerProofs.bindBlockParams tb.params args irst1) env1 D1
            else D1

private theorem evalIRStmtsDirtyWith_sub {evalBlock : Program → List FuncCert → Input → Func → Nat →
      BlockId → IRState → Host → (UInt64 → Prop) → (UInt64 → Prop)}
    {p hs x fuel depth ss irst env D D' irst' env'}
    (hB : ∀ f bid ir e D0 a, evalBlock p hs x f (depth + 1) bid ir e D0 a →
      D0 a ∨ LaterSpills x hs (depth + 1) a)
    (h : evalIRStmtsDirtyWith evalBlock p hs x fuel depth ss irst env D = some (D', irst', env')) :
    ∀ {a : UInt64}, D' a → D a ∨ LaterSpills x hs depth a := by
  induction ss generalizing irst env D with
  | nil =>
    cases h
    exact fun ha => Or.inl ha
  | cons s rest ih =>
    intro a ha
    cases s with
    | syscall dst sym args =>
      dsimp only [evalIRStmtsDirtyWith] at h
      cases hSys : solanaSyscallSem.call sym (evalCallArgs irst args) irst.mem env with
      | none => simp [hSys] at h
      | some res =>
        simp only [hSys] at h
        exact (ih h ha).imp (stmtNextDirty_sub D irst (.syscall dst sym args)) id
    | call dst name args =>
      dsimp only [evalIRStmtsDirtyWith] at h
      cases hFind : findHelper? p.helpers.toList name with
      | none => simp [hFind] at h
      | some hf =>
        simp only [hFind] at h
        by_cases hSz : args.size = hf.params.size
        · simp only [hSz, beq_self_eq_true, ↓reduceIte] at h
          cases hCall : evalIRProgBlocks p solanaSyscallSem hf fuel 0
              (initFuncIRState hf (args.toList.map irst.vregs) irst.mem (irst.stackPtr + 4096)
                irst.rodataBase irst.rodataBytes) env with
          | stuck => simp [hCall] at h
          | haltedTagWord a' b' mem' env' => simp [hCall] at h
          | halted rv mem' env' =>
            simp only [hCall] at h
            rcases ih h ha with hDcal | hLat
            · rcases hB _ _ _ _ _ _ hDcal with hIn | hLat'
              · exact hIn
              · exact Or.inr (LaterSpills_mono (Nat.le_succ depth) hLat')
            · exact Or.inr hLat
        · simp [hSz] at h
    | callTagWord t w name args =>
      dsimp only [evalIRStmtsDirtyWith] at h
      cases hFind : findHelper? p.helpers.toList name with
      | none => simp [hFind] at h
      | some hf =>
        simp only [hFind] at h
        by_cases hSz : args.size = hf.params.size
        · simp only [hSz, beq_self_eq_true, ↓reduceIte] at h
          cases hCall : evalIRProgBlocks p solanaSyscallSem hf fuel 0
              (initFuncIRState hf (args.toList.map irst.vregs) irst.mem (irst.stackPtr + 4096)
                irst.rodataBase irst.rodataBytes) env with
          | stuck => simp [hCall] at h
          | halted rv mem' env' => simp [hCall] at h
          | haltedTagWord a' b' mem' env' =>
            simp only [hCall] at h
            rcases ih h ha with hDcal | hLat
            · rcases hB _ _ _ _ _ _ hDcal with hIn | hLat'
              · exact hIn
              · exact Or.inr (LaterSpills_mono (Nat.le_succ depth) hLat')
            · exact Or.inr hLat
        · simp [hSz] at h
    | _ =>
      dsimp only [evalIRStmtsDirtyWith] at h
      split at h
      · contradiction
      · exact (ih h ha).imp (stmtNextDirty_sub D irst _) id

theorem evalIRBlocksDirty_sub {p hs x f fuel depth bid irst env D a}
    (h : evalIRBlocksDirty p hs x f fuel depth bid irst env D a) : D a ∨ LaterSpills x hs depth a := by
  induction fuel generalizing f depth bid irst env D a with
  | zero => exact Or.inl h
  | succ fuel ih =>
    dsimp only [evalIRBlocksDirty] at h
    cases hBlk : findBlock? f.blocks.toList bid with
    | none =>
      simp only [hBlk] at h
      exact Or.inl h
    | some blk =>
      simp only [hBlk] at h
      cases hStmts : evalIRStmtsDirtyWith (fun p hs x hf d => evalIRBlocksDirty p hs x hf fuel d)
          p hs x fuel depth blk.stmts.toList irst env D with
      | none =>
        simp only [hStmts] at h
        exact Or.inl h
      | some res =>
        rcases res with ⟨D1, irst1, env1⟩
        simp only [hStmts] at h
        have hSub1 : ∀ b, D1 b → D b ∨ LaterSpills x hs depth b := fun _ hb =>
          evalIRStmtsDirtyWith_sub (fun _ _ _ _ _ _ hB => ih hB) hStmts hb
        cases hT : evalIRTerm blk.term irst1 with
        | ret _ =>
          simp only [hT] at h
          exact hSub1 a h
        | trap =>
          simp only [hT] at h
          exact hSub1 a h
        | retTagWord _ _ =>
          simp only [hT] at h
          exact hSub1 a h
        | jump tgt args =>
          simp only [hT] at h
          cases hTgt : findBlock? f.blocks.toList tgt with
          | none =>
            simp only [hTgt] at h
            exact hSub1 a h
          | some tb =>
            simp only [hTgt] at h
            by_cases hSz : args.size = tb.params.size
            · simp only [hSz, beq_self_eq_true, ↓reduceIte] at h
              rcases ih h with hD1 | hLat
              · exact hSub1 a hD1
              · exact Or.inr hLat
            · simp only [hSz, beq_iff_eq, ↓reduceIte] at h
              exact hSub1 a h

/-- Relates `evalIRStmtsDirtyWith` to the raw program-level statement evaluator. -/
theorem evalIRStmtsDirtyWith_eq_prog
    {eb : Program → List FuncCert → Input → Func → Nat → BlockId → IRState → Host →
      (UInt64 → Prop) → (UInt64 → Prop)}
    {p hs x fuel depth ss irst env D} :
    (evalIRStmtsDirtyWith eb p hs x fuel depth ss irst env D).map Prod.snd =
      evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss irst env := by
  induction ss generalizing irst env D with
  | nil => simp [evalIRStmtsDirtyWith, evalIRProgStmts_nil]
  | cons s rest ih =>
    rw [evalIRProgStmts_cons_eq]
    cases s with
    | syscall dst sym args =>
      dsimp only [evalIRStmtsDirtyWith]
      cases solanaSyscallSem.call sym (evalCallArgs irst args) irst.mem env with
      | none => rfl
      | some res =>
        cases dst
        all_goals exact ih
    | call dst name args =>
      dsimp only [evalIRStmtsDirtyWith]
      cases findHelper? p.helpers.toList name with
      | none => rfl
      | some hf =>
        by_cases hSz : args.size = hf.params.size
        · simp only [hSz, beq_self_eq_true, ↓reduceIte]
          cases evalIRProgBlocks p solanaSyscallSem hf fuel 0
              (initFuncIRState hf (args.toList.map irst.vregs) irst.mem (irst.stackPtr + 4096)
                irst.rodataBase irst.rodataBytes) env with
          | stuck => rfl
          | haltedTagWord a' b' mem' env' => rfl
          | halted rv mem' env' =>
            cases dst
            all_goals exact ih
        · simp [hSz]
    | callTagWord t w name args =>
      dsimp only [evalIRStmtsDirtyWith]
      cases findHelper? p.helpers.toList name with
      | none => rfl
      | some hf =>
        by_cases hSz : args.size = hf.params.size
        · simp only [hSz, beq_self_eq_true, ↓reduceIte]
          cases evalIRProgBlocks p solanaSyscallSem hf fuel 0
              (initFuncIRState hf (args.toList.map irst.vregs) irst.mem (irst.stackPtr + 4096)
                irst.rodataBase irst.rodataBytes) env with
          | stuck => rfl
          | halted rv mem' env' => rfl
          | haltedTagWord a' b' mem' env' => exact ih
        · simp [hSz]
    | _ =>
      dsimp only [evalIRStmtsDirtyWith]
      cases evalIRStmt _ irst with
      | none => rfl
      | some irst1 => exact ih

theorem evalIRStmtsDirty_of_eval {p hs x fuel depth ss irst env D irst' env'}
    (h : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss irst env = some (irst', env')) :
    ∃ D', evalIRStmtsDirtyWith (fun p hs x hf d => evalIRBlocksDirty p hs x hf fuel d)
      p hs x fuel depth ss irst env D = some (D', irst', env') := by
  have hMap := evalIRStmtsDirtyWith_eq_prog
    (eb := fun p hs x hf d => evalIRBlocksDirty p hs x hf fuel d)
    (p := p) (hs := hs) (x := x) (fuel := fuel) (depth := depth) (ss := ss)
    (irst := irst) (env := env) (D := D)
  rw [h] at hMap
  cases hSt : evalIRStmtsDirtyWith (fun p hs x hf d => evalIRBlocksDirty p hs x hf fuel d)
      p hs x fuel depth ss irst env D with
  | none => simp [hSt] at hMap
  | some res =>
    rcases res with ⟨D', irst1, env1⟩
    simp only [hSt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
    exact ⟨D', hMap.1 ▸ hMap.2 ▸ rfl⟩

private theorem stmtNextDirty_or (D E : UInt64 → Prop) (ir : IRState) (s : Stmt) {a : UInt64}
    (h : stmtNextDirty (fun b => D b ∨ E b) ir s a) : stmtNextDirty D ir s a ∨ E a := by
  by_cases hSt : stmtIsStore s = true
  · simp only [stmtNextDirty, hSt, ↓reduceIte] at h ⊢
    exact h.1.imp (fun hd => ⟨hd, h.2⟩) id
  · simp only [stmtNextDirty, Bool.eq_false_iff.mpr hSt, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases s with
    | syscall _ _ _ => exact h.1.imp (fun hd => ⟨hd, h.2⟩) id
    | _ => exact h

theorem evalIRStmtsDirtyWith_or
    {eb1 eb2 : Program → List FuncCert → Input → Func → Nat → BlockId → IRState → Host →
      (UInt64 → Prop) → (UInt64 → Prop)}
    {p : Program} {hs : List FuncCert} {x : Input} {fuel depth : Nat} {E : UInt64 → Prop}
    (hB : ∀ f d bid ir e (D1 D2 : UInt64 → Prop), (∀ a, D1 a → D2 a ∨ E a) →
      ∀ a, eb1 p hs x f d bid ir e D1 a → eb2 p hs x f d bid ir e D2 a ∨ E a)
    {ss irst env D1 D2 D1' irst1' env1' D2' irst2' env2'}
    (hSub : ∀ a, D1 a → D2 a ∨ E a)
    (h1 : evalIRStmtsDirtyWith eb1 p hs x fuel depth ss irst env D1 = some (D1', irst1', env1'))
    (h2 : evalIRStmtsDirtyWith eb2 p hs x fuel depth ss irst env D2 = some (D2', irst2', env2')) :
    irst1' = irst2' ∧ env1' = env2' ∧ ∀ a, D1' a → D2' a ∨ E a := by
  induction ss generalizing irst env D1 D2 with
  | nil =>
    cases h1
    cases h2
    exact ⟨rfl, rfl, hSub⟩
  | cons s rest ih =>
    cases s with
    | syscall dst sym args =>
      dsimp only [evalIRStmtsDirtyWith] at h1 h2
      cases hSys : solanaSyscallSem.call sym (evalCallArgs irst args) irst.mem env with
      | none => simp [hSys] at h1
      | some res =>
        simp only [hSys] at h1 h2
        exact ih (fun _ ha => stmtNextDirty_or _ _ _ _ (stmtNextDirty_mono hSub _ _ ha)) h1 h2
    | call dst name args =>
      dsimp only [evalIRStmtsDirtyWith] at h1 h2
      cases hFind : findHelper? p.helpers.toList name with
      | none => simp [hFind] at h1
      | some hf =>
        simp only [hFind] at h1 h2
        by_cases hSz : args.size = hf.params.size
        · simp only [hSz, beq_self_eq_true, ↓reduceIte] at h1 h2
          cases hCall : evalIRProgBlocks p solanaSyscallSem hf fuel 0
              (initFuncIRState hf (args.toList.map irst.vregs) irst.mem (irst.stackPtr + 4096)
                irst.rodataBase irst.rodataBytes) env with
          | stuck => simp [hCall] at h1
          | haltedTagWord a' b' mem' env' => simp [hCall] at h1
          | halted rv mem' env' =>
            simp only [hCall] at h1 h2
            exact ih (fun a ha => hB hf (depth + 1) 0 _ env _ _
              (fun b hb => by
                rcases hb with hb | hL
                · exact (hSub b hb).imp Or.inl id
                · exact Or.inl (Or.inr hL)) a ha) h1 h2
        · simp [hSz] at h1
    | callTagWord t w name args =>
      dsimp only [evalIRStmtsDirtyWith] at h1 h2
      cases hFind : findHelper? p.helpers.toList name with
      | none => simp [hFind] at h1
      | some hf =>
        simp only [hFind] at h1 h2
        by_cases hSz : args.size = hf.params.size
        · simp only [hSz, beq_self_eq_true, ↓reduceIte] at h1 h2
          cases hCall : evalIRProgBlocks p solanaSyscallSem hf fuel 0
              (initFuncIRState hf (args.toList.map irst.vregs) irst.mem (irst.stackPtr + 4096)
                irst.rodataBase irst.rodataBytes) env with
          | stuck => simp [hCall] at h1
          | halted rv mem' env' => simp [hCall] at h1
          | haltedTagWord a' b' mem' env' =>
            simp only [hCall] at h1 h2
            exact ih (fun a ha => hB hf (depth + 1) 0 _ env _ _
              (fun b hb => by
                rcases hb with hb | hL
                · exact (hSub b hb).imp Or.inl id
                · exact Or.inl (Or.inr hL)) a ha) h1 h2
        · simp [hSz] at h1
    | _ =>
      dsimp only [evalIRStmtsDirtyWith] at h1 h2
      split at h1
      · contradiction
      · rename_i irst1 hEv
        simp only [hEv] at h2
        exact ih (fun _ ha => stmtNextDirty_or _ _ _ _ (stmtNextDirty_mono hSub _ _ ha)) h1 h2

private theorem evalIRBlocksDirty_or_gen {p hs x fuel} {E : UInt64 → Prop} :
    ∀ {f depth bid irst env} {D1 D2 : UInt64 → Prop}, (∀ b, D1 b → D2 b ∨ E b) →
      ∀ b, evalIRBlocksDirty p hs x f fuel depth bid irst env D1 b →
        evalIRBlocksDirty p hs x f fuel depth bid irst env D2 b ∨ E b := by
  induction fuel with
  | zero => exact fun hSub b hb => hSub b hb
  | succ fuel ih =>
    intro f depth bid irst env D1 D2 hSub b hb
    dsimp only [evalIRBlocksDirty] at hb ⊢
    cases hBlk : findBlock? f.blocks.toList bid with
    | none =>
      simp only [hBlk] at hb ⊢
      exact hSub b hb
    | some blk =>
      simp only [hBlk] at hb ⊢
      cases hStmts1 : evalIRStmtsDirtyWith (fun p hs x hf d => evalIRBlocksDirty p hs x hf fuel d)
          p hs x fuel depth blk.stmts.toList irst env D1 with
      | none =>
        have hStmts2 : evalIRStmtsDirtyWith (fun p hs x hf d => evalIRBlocksDirty p hs x hf fuel d)
            p hs x fuel depth blk.stmts.toList irst env D2 = none := by
          have hE1 := evalIRStmtsDirtyWith_eq_prog
            (eb := fun p hs x hf d => evalIRBlocksDirty p hs x hf fuel d)
            (p := p) (hs := hs) (x := x) (fuel := fuel) (depth := depth)
            (ss := blk.stmts.toList) (irst := irst) (env := env) (D := D1)
          have hE2 := evalIRStmtsDirtyWith_eq_prog
            (eb := fun p hs x hf d => evalIRBlocksDirty p hs x hf fuel d)
            (p := p) (hs := hs) (x := x) (fuel := fuel) (depth := depth)
            (ss := blk.stmts.toList) (irst := irst) (env := env) (D := D2)
          rw [hStmts1] at hE1
          cases h2 : evalIRStmtsDirtyWith (fun p hs x hf d => evalIRBlocksDirty p hs x hf fuel d)
              p hs x fuel depth blk.stmts.toList irst env D2 with
          | none => rfl
          | some _ =>
            simp only [h2, Option.map_some] at hE2
            rw [← hE2] at hE1
            cases hE1
        simp only [hStmts1] at hb
        simp only [hStmts2]
        exact hSub b hb
      | some res1 =>
        rcases res1 with ⟨D1', irst1, env1⟩
        have hProg : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel blk.stmts.toList irst env =
            some (irst1, env1) := by
          rw [← evalIRStmtsDirtyWith_eq_prog
            (eb := fun p hs x hf d => evalIRBlocksDirty p hs x hf fuel d) (D := D1), hStmts1]
          rfl
        obtain ⟨D2', hStmts2⟩ := evalIRStmtsDirty_of_eval (p := p) (hs := hs) (x := x)
          (depth := depth) (D := D2) hProg
        obtain ⟨_, _, hSub'⟩ := evalIRStmtsDirtyWith_or (E := E)
          (p := p) (hs := hs) (x := x) (fuel := fuel) (depth := depth)
          (fun _ _ _ _ _ _ _ hs0 _ hx0 => ih hs0 _ hx0) hSub hStmts1 hStmts2
        simp only [hStmts1] at hb
        simp only [hStmts2]
        cases hT : evalIRTerm blk.term irst1 with
        | ret _ =>
          simp only [hT] at hb ⊢
          exact hSub' b hb
        | trap =>
          simp only [hT] at hb ⊢
          exact hSub' b hb
        | retTagWord _ _ =>
          simp only [hT] at hb ⊢
          exact hSub' b hb
        | jump tgt args =>
          simp only [hT] at hb ⊢
          cases hTgt : findBlock? f.blocks.toList tgt with
          | none =>
            simp only [hTgt] at hb ⊢
            exact hSub' b hb
          | some tb =>
            simp only [hTgt] at hb ⊢
            by_cases hSz : args.size = tb.params.size
            · simp only [hSz, beq_self_eq_true, ↓reduceIte] at hb ⊢
              exact ih hSub' b hb
            · simp only [hSz, beq_iff_eq, ↓reduceIte] at hb ⊢
              exact hSub' b hb

theorem evalIRBlocksDirty_mono {p hs x f fuel depth bid irst env} {D1 D2 : UInt64 → Prop}
    (hSub : ∀ a, D1 a → D2 a) {a : UInt64}
    (h : evalIRBlocksDirty p hs x f fuel depth bid irst env D1 a) :
    evalIRBlocksDirty p hs x f fuel depth bid irst env D2 a :=
  (evalIRBlocksDirty_or_gen (E := fun _ => False) (fun b hb => Or.inl (hSub b hb)) a h).elim id False.elim

theorem evalIRBlocksDirty_or {p hs x f fuel depth bid irst env} {D E : UInt64 → Prop} {a : UInt64}
    (h : evalIRBlocksDirty p hs x f fuel depth bid irst env (fun b => D b ∨ E b) a) :
    evalIRBlocksDirty p hs x f fuel depth bid irst env D a ∨ E a :=
  evalIRBlocksDirty_or_gen (fun _ hb => hb) a h

/-- The bytes of `stackCell`, the word after the stack region (lean-svm#173), in a program that uses it. -/
def cellOf (p : Program) (a : UInt64) : Prop :=
  p.allocates = true ∧ stackCell.toNat ≤ a.toNat ∧ a.toNat < stackCell.toNat + 8

/-- What a statement must stay away from. Stores: the live spills, `Active`. Other statements: the dirty bytes, `D`.
Both also the cell, which only `alloc` reads and writes; `alloc` needs the cell clean, and that is all. -/
def accessAvoid (cell Active D : UInt64 → Prop) (s : Stmt) : UInt64 → Prop :=
  match s with
  | .alloc .. => D
  | _ => fun a => (if stmtIsStore s then Active a else D a) ∨ cell a

def stmtAccessSafe (cell Active D : UInt64 → Prop) (ir : IRState) (s : Stmt) : Prop :=
  stmtMemDisjointFromSpills (accessAvoid cell Active D s) ir s

private theorem avoid_mono {S T : UInt64 → Prop} (h : ∀ a, S a → T a) {ir : IRState} {s : Stmt}
    (hs : stmtMemDisjointFromSpills T ir s) : stmtMemDisjointFromSpills S ir s := by
  cases s
  all_goals first
    | trivial
    | exact fun k hk hS => hs k hk (h _ hS)
    | exact ⟨fun k hk hS => hs.1 k hk (h _ hS), hs.2⟩

theorem stmtAccessSafe.mono {cell A A' D D' : UInt64 → Prop} (hA : ∀ a, A' a → A a) (hD : ∀ a, D' a → D a)
    {ir : IRState} {s : Stmt} (hs : stmtAccessSafe cell A D ir s) : stmtAccessSafe cell A' D' ir s := by
  refine avoid_mono (fun a ha => ?_) hs
  have key : (if stmtIsStore s then A' a else D' a) → (if stmtIsStore s then A a else D a) := by
    split
    · exact hA a
    · exact hD a
  cases s
  all_goals first
    | exact hD a ha
    | exact Or.imp key id ha

theorem stmtAccessSafe.store {cell A D : UInt64 → Prop} {ir : IRState} {s : Stmt} (hs : stmtAccessSafe cell A D ir s)
    (hSt : stmtIsStore s = true) : stmtMemDisjointFromSpills A ir s := by
  refine avoid_mono (fun a ha => ?_) hs
  cases s
  all_goals first
    | (cases hSt; done)
    | exact Or.inl (by simpa only [hSt, ↓reduceIte] using ha)

theorem stmtAccessSafe.other {cell A D : UInt64 → Prop} {ir : IRState} {s : Stmt} (hs : stmtAccessSafe cell A D ir s)
    (hSt : stmtIsStore s = false) : stmtMemDisjointFromSpills D ir s := by
  refine avoid_mono (fun a ha => ?_) hs
  unfold accessAvoid
  split
  · exact ha
  · exact Or.inl (by simpa only [hSt, Bool.false_eq_true, ↓reduceIte] using ha)

/-- A program without `alloc` has no cell to keep away from. -/
theorem stmtAccessSafe.of_noCell {cell A D : UInt64 → Prop} {ir : IRState} {s : Stmt} (h : ∀ a, ¬ cell a)
    (hs : stmtMemDisjointFromSpills (if stmtIsStore s then A else D) ir s) : stmtAccessSafe cell A D ir s := by
  refine avoid_mono (fun a ha => ?_) hs
  cases s
  all_goals first
    | exact ha
    | exact ha.resolve_right (h a)

/-- A statement that is admissible, neither `alloc` nor a call, leaves the cell as it was. -/
theorem stmtAccessSafe.cell_kept {cell A D : UInt64 → Prop} {ir ir' : IRState} {s : Stmt}
    (hs : stmtAccessSafe cell A D ir s) (hna : s.isAlloc = false) (hc : callLike s = false)
    (he : evalIRStmt s ir = some ir') : ∀ a, cell a → ir'.mem a = ir.mem a := by
  intro a ha
  have away : ∀ x : UInt64, ¬ accessAvoid cell A D s x → x ≠ a := fun x hx h => by
    refine hx ?_
    unfold accessAvoid
    split
    · cases hna
    · exact Or.inr (h ▸ ha)
  cases s
  case alloc => cases hna
  case call => cases hc
  case syscall => cases hc
  case store | storeImm | storeStack | storeStackImm =>
    simp only [evalIRStmt, Option.some.injEq] at he
    rw [← he]
    exact storeBytes_outside _ _ _ _ _ fun j hj => away _ (hs j hj)
  all_goals
    simp only [evalIRStmt] at he
    repeat' split at he
    all_goals
      cases he
      try rfl

/-- Host calls tolerate differences inside `D`, may clear dirty bytes down to `D'`,
    and must leave `Active` unmodified. -/
def SyscallAdmissible (cell Active D D' : UInt64 → Prop) (ir : IRState) (env : Host)
    (sym : String) (args : Array VReg) : Prop :=
  (∀ a, D' a → D a) ∧
  (∀ a, Active a → D' a) ∧
  (∀ (mem : UInt64 → UInt8) (rv : UInt64) (mem' : UInt64 → UInt8) (env' : Host),
    MemAgreeOutside D ir.mem mem →
    SpillFrame D' (fun a => Active a ∨ cell a)
      (fun m => solanaSyscallSem.call sym (evalCallArgs ir args) m env)
      ir.mem mem rv mem' env') ∧
  -- A refused call stays refused on the machine's memory.
  (∀ mem : UInt64 → UInt8, MemAgreeOutside D ir.mem mem →
    solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = none →
    solanaSyscallSem.call sym (evalCallArgs ir args) mem env = none)

/-- So does an admissible host call. -/
theorem SyscallAdmissible.cell_kept {cell Active D D' : UInt64 → Prop} {ir : IRState} {env env' : Host}
    {sym : String} {args : Array VReg} {rv : UInt64} {mem' : UInt64 → UInt8}
    (hs : SyscallAdmissible cell Active D D' ir env sym args)
    (he : solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = some (rv, mem', env')) :
    ∀ a, cell a → mem' a = ir.mem a :=
  fun a ha => (((hs.2.2.1 ir.mem rv mem' env' fun _ _ => rfl).2 he) mem' he).2 a (Or.inr ha)

/-- Memory premises along the actual statement evaluator with continuation `cont`. -/
def StatementsAdmissible (p : Program) (hs : List FuncCert) (x : Input) (fuel : Nat)
    (fc : FuncCert) (depth : Nat) (S : List (UInt64 × Nat × Nat))
    (calleeSafe : Func → FuncCert → (UInt64 → Prop) → (UInt64 → Prop) → IRState → Host → Prop)
    (cont : (UInt64 → Prop) → IRState → Host → Prop) :
    (UInt64 → Prop) → List Stmt → IRState → Host → Prop
  | D, [], ir, env => cont D ir env
  | D, s :: rest, ir, env =>
    match s with
    | .syscall d sym args =>
      ∃ D' : UInt64 → Prop,
        SyscallAdmissible (cellOf p) (ActiveAndSaved fc ir.stackPtr S) D D' ir env sym args ∧
        ∀ rv mem' env', solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env =
          some (rv, mem', env') →
          StatementsAdmissible p hs x fuel fc depth S calleeSafe cont D' rest
            (retState ir d rv mem') env'
    | .call d name args =>
      ∃ D' : UInt64 → Prop,
        (∀ a, ActiveAndSaved fc ir.stackPtr S a → D' a) ∧
        (∀ a, D' a → x.privateRegion a) ∧
        (∀ a, D' a → D a ∨ LaterSpills x hs depth a) ∧
        ∀ hf, findHelper? p.helpers.toList name = some hf → args.size = hf.params.size →
          (∀ hc ∈ hs, hc.func.name = hf.name →
            calleeSafe hf hc D'
              (fun a => D a ∨ inFrameSpill (ir.stackPtr + 4096) (fcBase hc) (fcTotal hc) a)
              (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
                ir.rodataBase ir.rodataBytes) env) ∧
          (∀ rv mem' env', evalIRProgBlocks p solanaSyscallSem hf fuel 0
            (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
              ir.rodataBase ir.rodataBytes) env = .halted rv mem' env' →
            StatementsAdmissible p hs x fuel fc depth S calleeSafe cont D' rest
              (retState ir d rv mem') env')
    | .callTagWord t w name args =>
      ∃ D' : UInt64 → Prop,
        (∀ a, ActiveAndSaved fc ir.stackPtr S a → D' a) ∧
        (∀ a, D' a → x.privateRegion a) ∧
        (∀ a, D' a → D a ∨ LaterSpills x hs depth a) ∧
        ∀ hf, findHelper? p.helpers.toList name = some hf → args.size = hf.params.size →
          (∀ hc ∈ hs, hc.func.name = hf.name →
            calleeSafe hf hc D'
              (fun a => D a ∨ inFrameSpill (ir.stackPtr + 4096) (fcBase hc) (fcTotal hc) a)
              (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
                ir.rodataBase ir.rodataBytes) env) ∧
          (∀ a b mem' env', evalIRProgBlocks p solanaSyscallSem hf fuel 0
            (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
              ir.rodataBase ir.rodataBytes) env = .haltedTagWord a b mem' env' →
            StatementsAdmissible p hs x fuel fc depth S calleeSafe cont D' rest
              (((ir.setMem mem').setVReg t a).setVReg w b) env')
    | _ =>
      stmtAccessSafe (cellOf p) (ActiveAndSaved fc ir.stackPtr S) D ir s ∧
      ∀ ir', evalIRStmt s ir = some ir' →
        StatementsAdmissible p hs x fuel fc depth S calleeSafe cont
          (stmtNextDirty D ir s) rest ir' env

/-- Fuel-indexed runtime premises. Only visited successors and invoked helpers are checked.
    Tracks dirty bytes `D` while keeping `ActiveAndSaved ⊆ D ⊆ x.privateRegion` and `D' ⊆ retD` at `.ret`. -/
def BlocksAdmissible (p : Program) (hs : List FuncCert) (x : Input) :
    Nat → Func → FuncCert → Nat → List (UInt64 × Nat × Nat) → (UInt64 → Prop) → (UInt64 → Prop) →
      BlockId → IRState → Host → Prop
  | 0, _, _, _, _, _, _, _, _, _ => True
  | fuel + 1, f, fc, depth, saved, retD, D, bid, ir, env =>
    FrameAdmissible x fc depth saved ir.stackPtr ∧
    (∀ a, ActiveAndSaved fc ir.stackPtr saved a → D a) ∧
    (∀ a, D a → x.privateRegion a) ∧
    ∀ b, findBlock? f.blocks.toList bid = some b →
      StatementsAdmissible p hs x fuel fc depth saved
        (fun hf hc retCal Dcal st md => BlocksAdmissible p hs x fuel hf hc (depth + 1)
          ((ir.stackPtr, fcBase fc, fcTotal fc) :: saved) retCal Dcal 0 st md)
        (fun D' ir' env' =>
          (∀ rv, evalIRTerm b.term ir' = .ret rv ∨ (∃ w, evalIRTerm b.term ir' = .retTagWord rv w) →
            ∀ a, D' a → retD a) ∧
          ∀ tgt args, evalIRTerm b.term ir' = .jump tgt args →
            ∀ tb, findBlock? f.blocks.toList tgt = some tb → args.size = tb.params.size →
              BlocksAdmissible p hs x fuel f fc depth saved retD D' tgt
                (LowerProofs.bindBlockParams tb.params args ir') env')
        D b.stmts.toList ir env

/-- Runtime and memory assumptions for whole-program simulation. All executions mentioned
    here are IR executions used to identify the accesses and active frames being checked.
    There is no machine-execution witness, refinement conclusion, or halting assumption. -/
def MachineAdmissible (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) : Prop :=
  RodataMirror x.initMem x.rodataBase p.rodata ∧
  ∀ fuel, BlocksAdmissible p hs x fuel p.entry ec 0 [] x.privateRegion
    (ActiveAndSaved ec x.initStackSp []) 0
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
    (D : UInt64 → Prop) (s : MachineState) (y : Output) (word? : Option UInt64) : Prop :=
  ∃ z, RunsTo W ro s z ∧ z.status = .running ∧ W[z.pc]? = some .exit ∧
    z.frames = s.frames ∧ z.regs .r0 = y.retCode ∧ z.host = y.finalHost ∧
    z.rodataBase = s.rodataBase ∧ MemAgreeOutside D y.finalMem z.mem ∧
    Keeps x S s z ∧ (∀ w, word? = some w → z.regs .r1 = w)

/-- How a function ends: `r0` is `y.retCode`, and `word?` is the second result word of a
`retTagWord`. -/
def outcomeOf (word? : Option UInt64) (y : Output) : IRProgOutcome Host :=
  match word? with
  | none => .halted y.retCode y.finalMem y.finalHost
  | some w => .haltedTagWord y.retCode w y.finalMem y.finalHost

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

/-- Execute the fetched top-level exit and expose its observed output. -/
theorem preExit_halts (W : Array Insn) (ro : ByteArray) (x : Input) (D : UInt64 → Prop) (y : Output)
    (hm : RodataMirror x.initMem x.rodataBase ro)
    (hSub : ∀ a, D a → x.privateRegion a)
    (word? : Option UInt64) (h : PreExit W ro x [] D (initState x) y word?) :
    ∃ z, MachineHalts W ro x z ∧ ObsEq x y z := by
  obtain ⟨s, ⟨n, hn⟩, hr, hf, hframes, hret, hhost, _, hmem, _, _⟩ := h
  let z : Output := ⟨s.regs .r0, s.mem, s.host⟩
  refine ⟨z, ?_, hret.symm, hhost.symm, hmem.mono hSub⟩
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
  case alloc d size =>
    have hCell : ∀ k < memSizeNat .b8, ¬ P (stackCell + UInt64.ofNat k) := hs
    simp only [evalIRStmt, Option.some.injEq] at h
    subst h
    have hL := loads stackCell .b8 hCell
    refine ⟨storeBytes m stackCell .b8 (evalBinImm .add64 (loadBytes ir.mem stackCell .b8) size), ?_,
      (storeBytes_user_preserves_agree ir.mem m stackCell .b8 _ hm hCell).1,
      fun a ha => storeBytes_eq_outside m stackCell .b8 _ a (fun k hk he => hCell k hk (he ▸ ha)), hs⟩
    simp only [evalIRStmt, IRState.setMem, IRState.setVReg, ← hL]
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

private theorem writeByte_eq_self_or (f1 f2 : Mem) (p a : UInt64) (b : UInt8)
    (h : a = p ∨ f1 a = f2 a) : writeByte f1 p b a = writeByte f2 p b a := by
  unfold writeByte
  split
  · rfl
  · rename_i hne
    exact h.elim (fun he => absurd he (by simp_all)) id

/-- Storing the same bytes on IR and machine makes both agree on all written bytes. -/
theorem storeBytes_eq_of_written_or_eq (m1 m2 : Mem) (addr : UInt64) (sz : MemSize)
    (val a : UInt64) (h : (∃ k < memSizeNat sz, a = addr + UInt64.ofNat k) ∨ m1 a = m2 a) :
    storeBytes m1 addr sz val a = storeBytes m2 addr sz val a := by
  have w1 : ∀ {f1 f2 : Mem} {p : UInt64} {b : UInt8},
      f1 a = f2 a → writeByte f1 p b a = writeByte f2 p b a := fun hf =>
    writeByte_eq_self_or _ _ _ a _ (Or.inr hf)
  have w0 : ∀ {f1 f2 : Mem} {p : UInt64} {b : UInt8},
      a = p → writeByte f1 p b a = writeByte f2 p b a := fun ha =>
    writeByte_eq_self_or _ _ _ a _ (Or.inl ha)
  rcases h with ⟨k, hk, rfl⟩ | hEq
  · cases sz
    all_goals simp only [memSizeNat] at hk
    · have : k = 0 := by omega
      subst this
      exact w0 (by simp)
    · have hk2 : k = 0 ∨ k = 1 := by omega
      rcases hk2 with rfl | rfl
      · exact w1 (w0 (by simp))
      · exact w0 rfl
    · have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk4 with rfl | rfl | rfl | rfl
      · exact w1 (w1 (w1 (w0 (by simp))))
      · exact w1 (w1 (w0 rfl))
      · exact w1 (w0 rfl)
      · exact w0 rfl
    · have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact w1 (w1 (w1 (w1 (w1 (w1 (w1 (w0 (by simp))))))))
      · exact w1 (w1 (w1 (w1 (w1 (w1 (w0 rfl))))))
      · exact w1 (w1 (w1 (w1 (w1 (w0 rfl)))))
      · exact w1 (w1 (w1 (w1 (w0 rfl))))
      · exact w1 (w1 (w1 (w0 rfl)))
      · exact w1 (w1 (w0 rfl))
      · exact w1 (w0 rfl)
      · exact w0 rfl
  · cases sz
    · exact w1 hEq
    · exact w1 (w1 hEq)
    · exact w1 (w1 (w1 (w1 hEq)))
    · exact w1 (w1 (w1 (w1 (w1 (w1 (w1 (w1 hEq)))))))

private theorem storeBytes_shadow (Active D : UInt64 → Prop) (m1 m2 : Mem)
    (addr : UInt64) (sz : MemSize) (val : UInt64)
    (hm : MemAgreeOutside D m1 m2)
    (hs : ∀ k < memSizeNat sz, ¬ Active (addr + UInt64.ofNat k)) :
    MemAgreeOutside
        (fun a => D a ∧ ¬ (∃ k < memSizeNat sz, a = addr + UInt64.ofNat k))
        (storeBytes m1 addr sz val) (storeBytes m2 addr sz val) ∧
      (∀ a, Active a → storeBytes m2 addr sz val a = m2 a) := by
  refine ⟨fun a hna => ?_, fun a ha => ?_⟩
  · apply storeBytes_eq_of_written_or_eq
    by_cases hw : ∃ k < memSizeNat sz, a = addr + UInt64.ofNat k
    · exact Or.inl hw
    · exact Or.inr (hm a (fun hd => hna ⟨hd, hw⟩))
  · apply storeBytes_eq_outside
    intro k hk he
    subst he
    exact hs k hk ha

/-- Memory disjointness remains valid when the hidden region is narrowed. -/
theorem stmt_disjoint_mono (P Q : UInt64 → Prop) (ir : IRState) (s : Stmt)
    (hsub : ∀ a, Q a → P a) (hs : stmtMemDisjointFromSpills P ir s) :
    stmtMemDisjointFromSpills Q ir s := by
  cases s
  all_goals first
    | exact trivial
    | exact fun k hk hq => hs k hk (hsub _ hq)
    | exact ⟨fun k hk hq => hs.1 k hk (hsub _ hq), hs.2⟩

/-- Shadow simulation for stores, clearing the stored bytes from `D` while preserving `Active`. -/
private theorem stmt_shadow_dirty (Active D : UInt64 → Prop) (ir ir' : IRState) (m : Mem) (s : Stmt)
    (hc : callLike s = false) (h : evalIRStmt s ir = some ir') (hm : MemAgreeOutside D ir.mem m)
    {cell : UInt64 → Prop} (hs : stmtAccessSafe cell Active D ir s) (hAct : ∀ a, Active a → D a) :
    ∃ m', evalIRStmt s (ir.setMem m) = some (ir'.setMem m') ∧
      MemAgreeOutside (stmtNextDirty D ir s) ir'.mem m' ∧ (∀ a, Active a → m' a = m a) ∧
      (∀ a, Active a → stmtNextDirty D ir s a) ∧ stmtMemDisjointFromSpills Active (ir.setMem m) s := by
  by_cases hSt : stmtIsStore s = true
  · have hSafe : stmtMemDisjointFromSpills Active ir s := by
      exact hs.store hSt
    have hCleared : ∀ a, Active a → ¬ stmtCleared ir s a := by
      intro a ha hc'
      cases s
      all_goals simp only [stmtIsStore] at hSt
      all_goals try cases hSt
      all_goals obtain ⟨k, hk, he⟩ := hc'
      all_goals exact (he ▸ hSafe k hk) ha
    have hNext : ∀ a, Active a → stmtNextDirty D ir s a := by
      intro a ha
      simpa only [stmtNextDirty, hSt, ↓reduceIte] using And.intro (hAct a ha) (hCleared a ha)
    cases s with
    | store sz b off v =>
      simp only [evalIRStmt, Option.some.injEq] at h
      subst h
      have hh := storeBytes_shadow Active D ir.mem m _ sz (ir.vregs v) hm hSafe
      exact ⟨_, rfl, by simpa only [stmtNextDirty, stmtCleared, stmtIsStore, ↓reduceIte, IRState.setMem] using hh.1,
        hh.2, hNext, hSafe⟩
    | storeImm sz b off imm =>
      simp only [evalIRStmt, Option.some.injEq] at h
      subst h
      have hh := storeBytes_shadow Active D ir.mem m _ sz (signExt32 imm) hm hSafe
      exact ⟨_, rfl, by simpa only [stmtNextDirty, stmtCleared, stmtIsStore, ↓reduceIte, IRState.setMem] using hh.1,
        hh.2, hNext, hSafe⟩
    | storeStack sz off v =>
      simp only [evalIRStmt, Option.some.injEq] at h
      subst h
      have hh := storeBytes_shadow Active D ir.mem m _ sz (ir.vregs v) hm hSafe
      exact ⟨_, rfl, by simpa only [stmtNextDirty, stmtCleared, stmtIsStore, ↓reduceIte, IRState.setMem] using hh.1,
        hh.2, hNext, hSafe⟩
    | storeStackImm sz off imm =>
      simp only [evalIRStmt, Option.some.injEq] at h
      subst h
      have hh := storeBytes_shadow Active D ir.mem m _ sz (signExt32 imm) hm hSafe
      exact ⟨_, rfl, by simpa only [stmtNextDirty, stmtCleared, stmtIsStore, ↓reduceIte, IRState.setMem] using hh.1,
        hh.2, hNext, hSafe⟩
    | _ => simp only [stmtIsStore] at hSt
           cases hSt
  · have hF : stmtIsStore s = false := Bool.eq_false_iff.mpr hSt
    have hSafeD : stmtMemDisjointFromSpills D ir s := by
      exact hs.other hF
    obtain ⟨m', he, hAg, hKeep, hSafeSh⟩ := plain_shadow D ir ir' m s h hm hSafeD
    have hNext : stmtNextDirty D ir s = D := by
      cases s
      all_goals simp_all [stmtNextDirty, callLike]
    rw [hNext]
    exact ⟨m', he, hAg, fun a ha => hKeep a (hAct a ha), hAct, stmt_disjoint_mono D Active _ s hAct hSafeSh⟩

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

/-- The stores of the two result words write to the caller's spill frame only. -/
theorem tagWordStore_frame (W : Array Insn) (fc : FuncCert) (live : List VReg) (t w : VReg)
    (s : MachineState) (ht : dstOkB fc.alloc (fcBase fc) (fcTotal fc) live (some t) = true)
    (hw : dstOkB fc.alloc (fcBase fc) (fcTotal fc) live (some w) = true) :
    MemAgreeOutside (inFrameSpill (s.regs .r10) (fcBase fc) (fcTotal fc))
      (runInsns W s (tagWordStore fc.alloc t w)).mem s.mem := by
  have one : ∀ (v : VReg) (src : Reg) (s : MachineState),
      dstOkB fc.alloc (fcBase fc) (fcTotal fc) live (some v) = true →
      MemAgreeOutside (inFrameSpill (s.regs .r10) (fcBase fc) (fcTotal fc))
        (runInsns W s (storeVReg fc.alloc v src #[]).toList).mem s.mem ∧
      (runInsns W s (storeVReg fc.alloc v src #[]).toList).regs .r10 = s.regs .r10 := by
    intro v src s h
    obtain ⟨hv, _, _⟩ := dstOkB_sound _ _ _ _ _ h v rfl
    have hl := (vregLocValid_sound _ _ _ _ hv).1
    cases he : getLoc fc.alloc v with
    | imm n =>
      simp only [storeVReg, he]
      exact ⟨fun _ _ => rfl, rfl⟩
    | reg r =>
      have h10 : r ≠ .r10 := fun hr => by
        rw [he, hr] at hl
        exact absurd hl (by simp only [locWellFormed]; decide)
      simp only [storeVReg, he]
      split
      · exact ⟨fun _ _ => rfl, rfl⟩
      · refine ⟨fun _ _ => rfl, ?_⟩
        show (if Reg.r10 == r then _ else s.regs .r10) = s.regs .r10
        rw [ite_eq_right (by simp [Ne.symm h10])]
    | stack off =>
      simp only [storeVReg, he]
      rw [he] at hl
      have hb := (locWellFormed_sound _ _).2.1 off hl
      exact ⟨storeBytes_spill_preserves_outside s.mem (s.regs .r10) _ _ off (s.regs src) hb.2.1 hb.1, rfl⟩
  have two : ∀ (v1 v2 : VReg) (src1 src2 : Reg),
      dstOkB fc.alloc (fcBase fc) (fcTotal fc) live (some v1) = true →
      dstOkB fc.alloc (fcBase fc) (fcTotal fc) live (some v2) = true →
      MemAgreeOutside (inFrameSpill (s.regs .r10) (fcBase fc) (fcTotal fc))
        (runInsns W s ((storeVReg fc.alloc v1 src1 #[]).toList ++
          (storeVReg fc.alloc v2 src2 #[]).toList)).mem s.mem := by
    intro v1 v2 src1 src2 h1 h2
    have a := one v1 src1 s h1
    have b := one v2 src2 (runInsns W s (storeVReg fc.alloc v1 src1 #[]).toList) h2
    have happ : ∀ (l1 l2 : List SBPF.Insn) (m : MachineState),
        runInsns W m (l1 ++ l2) = runInsns W (runInsns W m l1) l2 := by
      intro l1
      induction l1 with
      | nil => exact fun _ _ => rfl
      | cons i rest ih => exact fun l2 m => ih l2 (stepAt W m i)
    rw [happ]
    intro x hx
    exact (b.1 x (by rw [a.2]; exact hx)).trans (a.1 x hx)
  unfold tagWordStore
  split
  · exact two w t _ _ hw ht
  · exact two t w _ _ ht hw

/-- Successful ordinary statements preserve the IR rodata base. -/
theorem evalIRStmt_rodata (s : Stmt) (ir ir' : IRState) (h : evalIRStmt s ir = some ir') :
    ir'.rodataBase = ir.rodataBase := by
  cases s
  all_goals simp only [evalIRStmt] at h
  all_goals (repeat' split at h)
  all_goals (try cases h)
  all_goals rfl

/-- Whole-array ordinary-statement simulation clears stored dirty bytes and preserves suspended callers. -/
theorem plain_sim_keeps (p : Program) (fc : FuncCert) (x : Input) (d : Nat) (S : Saved)
    (D : UInt64 → Prop) (s : Stmt) (live : List VReg) (cnt : Nat) (W : Array Insn) (ro : ByteArray)
    (ir ir' : IRState) (ms : MachineState)
    (hc : callLike s = false) (hcheck : checkStatement p fc s live = true)
    (hp : Placed W ms.pc (stmtCode fc s cnt))
    (hr : BlockStateRel fc (liveBeforeStmt s live) ir.stackPtr D ir ms)
    (he : evalIRStmt s ir = some ir')
    {cell : UInt64 → Prop} (hs : stmtAccessSafe cell (ActiveAndSaved fc ir.stackPtr S) D ir s)
    (hAct : ∀ a, ActiveAndSaved fc ir.stackPtr S a → D a)
    (ha : FrameAdmissible x fc d S ir.stackPtr) :
    ∃ z, RunsTo W ro ms z ∧ z.pc = ms.pc + (stmtCode fc s cnt).length ∧
      BlockStateRel fc live ir'.stackPtr (stmtNextDirty D ir s) ir' z ∧
      z.frames = ms.frames ∧ z.host = ms.host ∧ z.rodataBase = ms.rodataBase ∧ Keeps x S ms z := by
  obtain ⟨m', hshadow, hagree, hkeep, hAct', hsafe⟩ :=
    stmt_shadow_dirty (ActiveAndSaved fc ir.stackPtr S) D ir ir' ms.mem s hc he hr.2.2.2.2.1 hs hAct
  let F := inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc)
  have hrel : BlockStateRel fc (liveBeforeStmt s live) ir.stackPtr F (ir.setMem ms.mem) ms :=
    ⟨rfl, hr.2.1, fun _ h => h, hr.2.2.2.1, fun _ _ => rfl, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2⟩
  have hsafe' := stmt_disjoint_mono (ActiveAndSaved fc ir.stackPtr S) (fun a => F a ∨ F a)
    (ir.setMem ms.mem) s (fun _ h => h.elim Or.inl Or.inl) hsafe
  obtain ⟨z, hz, hpc, hpost, hframes, hhost⟩ :=
    checked_plain_sim p fc s live hc hcheck cnt W ro ms.pc ir.stackPtr F
      (ir.setMem ms.mem) (ir'.setMem m') ms hp rfl hrel hshadow hsafe'
  have hsp := evalIRStmt_sp s ir ir' he
  have hFNext : ∀ a, inFrameSpill ir'.stackPtr (fcBase fc) (fcTotal fc) a → stmtNextDirty D ir s a :=
    fun a hF' => hAct' a (Or.inl (hsp ▸ hF'))
  refine ⟨z, hz, hpc, ?_, hframes, hhost, ?_, ?_⟩
  · exact ⟨rfl, hpost.2.1.trans hsp.symm, hFNext, hpost.2.2.2.1,
      hagree.trans (hpost.2.2.2.2.1.mono (fun a hF => hFNext a (hsp ▸ hF))),
      hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2⟩
  · exact hpost.2.2.2.2.2.1.trans ((evalIRStmt_rodata s ir ir' he).trans hr.2.2.2.2.2.1.symm)
  · intro fr hf a _ hsaved
    have hn : ¬ F a := fun h => ha.2.2.2.2.2 fr hf a h hsaved
    exact (hpost.2.2.2.2.1 a hn).symm.trans (hkeep a (Or.inr ⟨fr, hf, hsaved⟩))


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
    (o d : Nat) (x : Input) (S : Saved) (D : UInt64 → Prop) (b : Block) (ir : IRState)
    (s : MachineState) (ready : Ready p W f fc o) (edge : EdgeSimulation fc b)
    (hp : s.pc = o + termPc fc b)
    (hr : BlockStateRel fc (liveAtTerm fc b) ir.stackPtr D ir s)
    (hSub : ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → D a)
    (ha : FrameAdmissible x fc d S ir.stackPtr) (tgt : BlockId) (args : Array VReg)
    (ht : evalIRTerm b.term ir = .jump tgt args) (hne : tgt ≠ 0) :
    ∃ tb z, findBlock? f.blocks.toList tgt = some tb ∧ RunsTo W ro s z ∧
      z.pc = bodyPc W fc o tb ∧
      BlockStateRel fc (need fc tb) (bindBlockParams tb.params args ir).stackPtr
        D (bindBlockParams tb.params args ir) z ∧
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
    · exact hsp ▸ hSub
    · simpa only [need, htbid, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true,
        ↓reduceIte, IRState.setMem_vregs, ProgramBlockRefinement.toMach, dataState, w, rebase] using hpost.live_eq
    · change MemAgreeOutside D (bindBlockParams tb.params args ir).mem z.mem
      simp only [LowerProofs.bindBlockParams, bindParallelVals_mem]
      exact hr.2.2.2.2.1.trans (hmem.mono hSub)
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
    (o : Nat) (x : Input) (S : Saved) (D : UInt64 → Prop) (b : Block) (ir : IRState)
    (s : MachineState) (ready : Ready p W f fc o) (edge : EdgeSimulation fc b)
    (hp : s.pc = o + termPc fc b)
    (hr : BlockStateRel fc (liveAtTerm fc b) ir.stackPtr D ir s)
    (v : VReg) (ht : b.term = .ret v) :
    PreExit W ro x S D s ⟨ir.vregs v, ir.mem, s.host⟩ none := by
  let loc : MachineState := {s with pc := termPc fc b, frames := fullFrames}
  obtain ⟨n, pre, z, hrun, hst, hfetch, hframes, hhost, hret, _, hstep, _, hmem, _⟩ :=
    (edge ir loc D hr.2.2.2.2.2.2 rfl hr.toRef).2.1 v ht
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
    hhost, runsTo_base hrun', ?_, ?_, fun _ h => by cases h⟩
  · simpa only [rebase, hpmem] using hr.2.2.2.2.1
  · intro fr hf a hp hs
    exact congrFun hpmem a


/-- `edge_return` for a return with two result words. -/
theorem edge_return_tag (p : Program) (W : Array Insn) (ro : ByteArray) (f : Func) (fc : FuncCert)
    (o : Nat) (x : Input) (S : Saved) (D : UInt64 → Prop) (b : Block) (ir : IRState)
    (s : MachineState) (ready : Ready p W f fc o) (edge : EdgeSimulation fc b)
    (hp : s.pc = o + termPc fc b)
    (hr : BlockStateRel fc (liveAtTerm fc b) ir.stackPtr D ir s)
    (t u : VReg) (ht : b.term = .retTagWord t u) :
    PreExit W ro x S D s ⟨ir.vregs t, ir.mem, s.host⟩ (some (ir.vregs u)) := by
  let loc : MachineState := {s with pc := termPc fc b, frames := fullFrames}
  obtain ⟨n, pre, z, hrun, hst, hfetch, hframes, hhost, hret, hword, _, hstep, _, _, hmem, _⟩ :=
    (edge ir loc D hr.2.2.2.2.2.2 rfl hr.toRef).2.2 t u ht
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
    hhost, runsTo_base hrun', ?_, ?_, fun _ h => by
      cases h
      exact hword⟩
  · simpa only [rebase, hpmem] using hr.2.2.2.2.1
  · intro fr hf a hp hs
    exact congrFun hpmem a


/-- Syscall argument moves, fetched host instruction, and return store compose with a spill frame. -/
theorem syscall_sim_keeps (p : Program) (fc : FuncCert) (x : Input) (depth : Nat) (S : Saved)
    (D D' : UInt64 → Prop) (d : Option VReg) (sym : String) (args : Array VReg) (live : List VReg)
    (cnt : Nat) (W : Array Insn) (ro : ByteArray) (ir : IRState) (s : MachineState)
    (rv : UInt64) (mem' : Mem) (env' : Host)
    (hcheck : checkStatement p fc (.syscall d sym args) live = true)
    (hp : Placed W s.pc (stmtCode fc (.syscall d sym args) cnt))
    (hr : BlockStateRel fc (liveBeforeStmt (.syscall d sym args) live) ir.stackPtr D ir s)
    (he : solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem s.host = some (rv, mem', env'))
    {cell : UInt64 → Prop} (hs : SyscallAdmissible cell (ActiveAndSaved fc ir.stackPtr S) D D' ir s.host sym args)
    (ha : FrameAdmissible x fc depth S ir.stackPtr) :
    ∃ z, RunsTo W ro s z ∧ z.pc = s.pc + (stmtCode fc (.syscall d sym args) cnt).length ∧
      BlockStateRel fc live (retState ir d rv mem').stackPtr D' (retState ir d rv mem') z ∧
      z.frames = s.frames ∧ z.host = env' ∧ z.rodataBase = s.rodataBase ∧ Keeps x S s z := by
  have hsim : SyscallSim fc live d sym args := (checked_call p fc _ live rfl hcheck).2
  have hat : checkCallRefinementAt p fc live (.syscall d sym args) = true :=
    (Bool.and_eq_true_iff.mp hcheck).2
  simp only [checkCallRefinementAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hat
  have hphase := argMoves_phase fc.alloc (fcBase fc) (fcTotal fc) D
    _ args W s ir hr.2.2.2.2.2.2 hr.toRef (by omega)
    (fun a hm => ⟨ProgramCallRefinement.used_mem_liveBefore _ live a hm, hat.1.1.2 a hm⟩)
  have hframe := hs.2.2.1 s.mem rv mem' env' hr.2.2.2.2.1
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
  have hcallSt : stepAt W a (.callSyscall sym) =
      { a with
        pc := s.pc + (argMoves fc.alloc args).length + 1
        mem := mem2
        host := env'
        regs := fun r => if r == Reg.r0 then rv else a.regs r } := by
    simp only [stepAt, callSyscall, hcall]
    rw [show a.pc = s.pc + (argMoves fc.alloc args).length from hpc1]
  have hrun3 := runsTo_runInsns W ro (retStore fc.alloc d) (stepAt W a (.callSyscall sym))
    (by simpa only [List.length_append, List.length_singleton, hcallSt, Nat.add_assoc] using hp.2)
    (by simpa only [hcallSt] using hphase.2.2.2.2.2.2.1) (retStore_safe _ _)
  let z := runInsns W (stepAt W a (.callSyscall sym)) (retStore fc.alloc d)
  have hrun : RunsTo W ro s z := hrun1.trans (hrun2.trans hrun3)
  have hSt3 := runInsns_safe W (retStore fc.alloc d) (retStore_safe fc.alloc d)
    (stepAt W a (.callSyscall sym)) (by simpa only [hcallSt] using hphase.2.2.2.2.2.2.1)
  have ⟨hLiveV, hLiveC⟩ := liveOkB_sound _ _ _ _ _ _ hat.1.2
  have hDst' := dstOkB_sound _ _ _ _ _ hat.2
  obtain ⟨hAgree, hKeepAct⟩ := hframe.2 he mem2 hmem2
  have hFSub : ∀ addr, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) addr → D' addr :=
    fun addr hF => hs.2.1 addr (Or.inl hF)
  have hRef : BlockStateRel fc live (retState ir d rv mem').stackPtr D' (retState ir d rv mem') z := by
    apply BlockStateRel.ofRef _ rfl _ hSt3.2.2.2.1
    · change IRRefinesMachSpill fc.alloc (fcBase fc) (fcTotal fc) D' live (retState ir d rv mem')
        (ProgramCallRefinement.toMach z)
      rw [hSt3.1]
      refine retStore_refines fc.alloc (fcBase fc) (fcTotal fc) D' live d ir (ProgramCallRefinement.toMach s)
        (ProgramCallRefinement.toMach (stepAt W a (.callSyscall sym))) rv mem' ?_ ?_ (hr.1.trans hr.2.1.symm)
        ?_ ?_ args.size ?_ ?_ ?_ hLiveV hLiveC hDst'
      · rw [hcallSt]
        exact hAgree.mono (fun _ hD => Or.inl hD)
      · intro addr hF
        rw [hcallSt]
        exact hKeepAct addr (Or.inl (Or.inl hF))
      · rw [hcallSt]
        simp only [ProgramCallRefinement.toMach, show (Reg.r10 == Reg.r0) = false from by decide,
          Bool.false_eq_true, ↓reduceIte]
        exact hphase.2.2.2.1 Reg.r10 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          (fun h => absurd (List.mem_of_mem_take h) (by decide))
      · rw [hcallSt]
        exact hr.2.2.2.2.2.1.symm.trans hphase.2.2.1.symm
      · intro r hrCS hNotArg
        rw [hcallSt]
        simp only [ProgramCallRefinement.toMach, callee_ne_r0 r hrCS, Bool.false_eq_true, ↓reduceIte]
        exact hphase.2.2.2.1 r (callee_to_r6_r10 r hrCS) hNotArg
      · rw [hcallSt]
        simp only [ProgramCallRefinement.toMach, beq_self_eq_true, ↓reduceIte]
      · intro u hu hne
        exact hr.2.2.2.1 u (liveAfter_mem_liveBefore _ _ u hu (by simpa [Stmt.defRegs, eq_comm] using hne))
    · cases d
      all_goals exact hFSub
  refine ⟨z, hrun, ?_, hRef, hSt3.2.2.1.trans (hcallSt ▸ hphase.2.2.2.2.2.1),
    hSt3.2.1.trans (by rw [hcallSt]), runsTo_base hrun, ?_⟩
  · rw [hSt3.2.2.2.2, hcallSt, hcode]
    simp only [List.length_append, List.length_singleton]
    omega
  · have hmstore := retStore_frame W fc live d (stepAt W a (.callSyscall sym)) hat.2
    have hcs : (stepAt W a (.callSyscall sym)).regs .r10 = ir.stackPtr := by
      rw [hcallSt]
      exact (hphase.2.2.2.1 .r10 (by simp)
        (fun h => absurd (List.mem_of_mem_take h) (by decide))).trans hr.2.1
    rw [hcs] at hmstore
    intro fr hf addr _ hsaved
    have hn := fun hc => ha.2.2.2.2.2 fr hf addr hc hsaved
    have hhostkeep := hKeepAct addr (Or.inl (Or.inr ⟨fr, hf, hsaved⟩))
    have hsstore := hmstore addr hn
    have hm2 : (stepAt W a (.callSyscall sym)).mem addr = mem2 addr := by rw [hcallSt]
    exact hsstore.trans (hm2.trans hhostkeep)


/-- Helper ABI moves run in the whole array and preserve all suspended spill frames. -/
theorem helper_prologue_whole (p : Program) (W : Array Insn) (ro : ByteArray) (f : Func)
    (fc : FuncCert) (o depth : Nat) (x : Input) (S : Saved) (D : UInt64 → Prop)
    (ir : IRState) (s : MachineState)
    (ready : Ready p W f fc o) (hc : checkHelperPrologue fc = true)
    (hp : s.pc = o) (hr : s.status = .running)
    (hm : MemAgreeOutside D ir.mem s.mem)
    (hsp : ir.stackPtr = s.regs .r10) (hro : ir.rodataBase = s.rodataBase)
    (ha : FrameAdmissible x fc depth S ir.stackPtr)
    (hargs : ∀ i (hi : i < fc.func.params.toList.length),
      ir.vregs fc.func.params.toList[i] = s.regs (argRegList[i]'(by
        have hh := (checkParameters_sound fc (checkHelperPrologue_parameters fc hc)).1
        simp only [argRegList, List.length_cons, List.length_nil] at *
        omega))) :
    ∃ z, RunsTo W ro s z ∧ z.pc = o + (1 + (prologueCode fc).length) ∧
      BlockStateRel fc fc.func.params.toList ir.stackPtr
        (fun a => D a ∨ inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a) ir z ∧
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
  · exact ⟨rfl, href.sp_eq.symm, fun _ => Or.inr, href.live_eq,
      (hm.mono fun _ => Or.inl).trans (hframe.mono fun _ => Or.inr), href.rodata_eq.symm, hst⟩

/-- The generalized induction property, quantified over functions, callers, and dirty postconditions. -/
def BlocksSim (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) (k : Nat) : Prop :=
  let W := certifiedInsns p ec hs
  ∀ (f : Func) (fc : FuncCert) (o depth : Nat) (S : Saved) (retD D : UInt64 → Prop)
    (bid : BlockId) (b : Block) (ir : IRState) (s : MachineState) (y : Output)
    (word? : Option UInt64),
    Ready p W f fc o → findBlock? f.blocks.toList bid = some b →
    s.pc = bodyPc W fc o b → s.frames.length = depth →
    (∀ a, ActiveAndSaved fc ir.stackPtr S a → D a) →
    (∀ a, D a → x.privateRegion a) →
    BlockStateRel fc (need fc b) ir.stackPtr D ir s →
    BlocksAdmissible p hs x k f fc depth S retD D bid ir s.host →
    evalIRProgBlocks p solanaSyscallSem f k bid ir s.host = outcomeOf word? y →
    PreExit W p.rodata x S retD s y word?

/-- Successful evaluation always has positive block fuel. -/
theorem halted_fuel_pos (p : Program) (f : Func) (fuel : Nat) (bid : BlockId) (ir : IRState)
    (env : Host) (y : Output) (word? : Option UInt64)
    (h : evalIRProgBlocks p solanaSyscallSem f fuel bid ir env = outcomeOf word? y) :
    fuel ≠ 0 := by
  intro he
  subst fuel
  simp only [evalIRProgBlocks] at h
  cases word?
  all_goals cases h


/-- Prefix composition retains the pre-exit frame and suspended-memory invariants. -/
theorem preExit_prepend (W : Array Insn) (ro : ByteArray) (x : Input) (S : Saved)
    (D : UInt64 → Prop) (s t : MachineState) (y : Output) (word? : Option UInt64)
    (hr : RunsTo W ro s t) (hf : t.frames = s.frames) (hk : Keeps x S s t)
    (he : PreExit W ro x S D t y word?) :
    PreExit W ro x S D s y word? := by
  obtain ⟨z, hz, hs, hg, hframes, hv, hh, hb, hm, hkeep, hword⟩ := he
  exact ⟨z, hr.trans hz, hs, hg, hframes.trans hf, hv, hh,
    hb.trans (runsTo_base hr), hm, Keeps.trans hk hkeep, hword⟩

/-- Equal-length argument binding supplies each incoming parameter value. -/
theorem initFunc_params (f : Func) (vals : List UInt64) (mem : Mem) (sp rb : UInt64) (ro : ByteArray)
    (hlen : f.params.toList.length = vals.length) (hnd : listNoDup f.params.toList = true)
    (i : Nat) (hi : i < f.params.toList.length) :
    (initFuncIRState f vals mem sp rb ro).vregs f.params.toList[i] = vals[i]'(by omega) :=
  bindParallelVals_vregs_mem_nodup _ _ _ hlen hnd i hi

/-- Successful evaluation identifies its first source block. -/
theorem halted_block (p : Program) (f : Func) (fuel : Nat) (bid : BlockId) (ir : IRState)
    (env : Host) (y : Output) (word? : Option UInt64)
    (h : evalIRProgBlocks p solanaSyscallSem f fuel bid ir env = outcomeOf word? y) :
    ∃ b, findBlock? f.blocks.toList bid = some b := by
  cases fuel with
  | zero =>
    exact absurd rfl (halted_fuel_pos p f 0 bid ir env y word? h)
  | succ fuel =>
    cases hb : findBlock? f.blocks.toList bid with
    | none =>
      simp only [evalIRProgBlocks, hb] at h
      cases word?
      all_goals cases h
    | some b => exact ⟨b, rfl⟩

/-- Program validation marks every helper as non-entry. -/
theorem helper_not_entry (p : Program) (ec : FuncCert) (hs : List FuncCert)
    (hv : validateMachineProgram p ec hs = true) (name : String) (hf : Func)
    (hh : findHelper? p.helpers.toList name = some hf) : hf.isEntry = false := by
  have hr := validateMachineProgram_refinement p ec hs hv
  simp only [validateProgramRefinement, Bool.and_eq_true] at hr
  have hi := List.all_eq_true.mp hr.1.1.1.1.1.1.2 hf (List.mem_of_find?_eq_some hh)
  simpa only [Bool.not_eq_true'] using hi

/-- The callee of a local call, from the machine state at its entry to its `exit`. -/
theorem callee_run (p : Program) (ec : FuncCert) (hs : List FuncCert) (fc : FuncCert)
    (x : Input) (fuel depth : Nat) (S : Saved) (D D' : UInt64 → Prop) (live : List VReg)
    (name : String) (args : Array VReg) (ir : IRState) (s c : MachineState) (hf : Func)
    (hc : FuncCert) (o : Nat) (rv : UInt64) (word? : Option UInt64) (mem' : Mem) (env' : Host)
    (hv : validateMachineProgram p ec hs = true) (ih : BlocksSim p ec hs x fuel)
    (ready : Ready p (certifiedInsns p ec hs) hf hc o)
    (hr : BlockStateRel fc live ir.stackPtr D ir s)
    (hAct : ∀ a, ActiveAndSaved fc ir.stackPtr S a → D a)
    (hPriv : ∀ a, D a → x.privateRegion a)
    (ha : FrameAdmissible x fc depth S ir.stackPtr)
    (hh : findHelper? p.helpers.toList name = some hf) (harity : args.size = hf.params.size)
    (hlen7 : args.size ≤ 7)
    (hcSafe : BlocksAdmissible p hs x fuel hf hc (depth + 1) ((ir.stackPtr, fcBase fc, fcTotal fc) :: S)
      D' (fun a => D a ∨ inFrameSpill (ir.stackPtr + 4096) (fcBase hc) (fcTotal hc) a) 0
      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) s.host)
    (hcpc : c.pc = o) (hcst : c.status = .running) (hcsp : c.regs .r10 = ir.stackPtr + 4096)
    (hcm : c.mem = s.mem) (hch : c.host = s.host) (hcro : c.rodataBase = s.rodataBase)
    (hcl : c.frames.length = depth + 1)
    (hcargs : ∀ (i : Nat) (hi : i < args.size) (r : Reg), argRegList[i]? = some r →
      c.regs r = ir.vregs args[i])
    (he : evalIRProgBlocks p solanaSyscallSem hf fuel 0
      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) s.host = outcomeOf word? ⟨rv, mem', env'⟩) :
    ∃ n pre, machineRun (certifiedInsns p ec hs) p.rodata n c = pre ∧ pre.status = .running ∧
      (certifiedInsns p ec hs)[pre.pc]? = some .exit ∧ pre.frames = c.frames ∧
      pre.regs .r0 = rv ∧ (∀ w, word? = some w → pre.regs .r1 = w) ∧ pre.host = env' ∧
      pre.rodataBase = s.rodataBase ∧
      MemAgreeOutside (fun a => D' a ∨ inFrameSpill ir.stackPtr (callBase fc) (callTotal fc) a)
        mem' pre.mem ∧
      (∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → pre.mem a = s.mem a) ∧
      Keeps x ((ir.stackPtr, fcBase fc, fcTotal fc) :: S) c pre := by
  let W := certifiedInsns p ec hs
  let ci := initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
    ir.rodataBase ir.rodataBytes
  let saved := (ir.stackPtr, fcBase fc, fcTotal fc) :: S
  let Dcal : UInt64 → Prop :=
    fun a => D a ∨ inFrameSpill (ir.stackPtr + 4096) (fcBase hc) (fcTotal hc) a
  have hpos := halted_fuel_pos p hf fuel 0 ci s.host ⟨rv, mem', env'⟩ word? he
  have hca : FrameAdmissible x hc (depth + 1) saved ci.stackPtr := by
    cases fuel with
    | zero => exact False.elim (hpos rfl)
    | succ fuel => exact hcSafe.1
  have harglen := hlen7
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
    simpa only [ready.params, ci, Array.getElem_toList] using hval.trans habi.symm
  have hcimem : ci.mem = ir.mem := by simp only [ci, initFuncIRState, bindParallelVals_mem]
  have hcisp : ci.stackPtr = ir.stackPtr + 4096 := by
    simp only [ci, initFuncIRState, bindParallelVals_stackPtr]
  have hciro : ci.rodataBase = ir.rodataBase := by
    simp only [ci, initFuncIRState, bindParallelVals_rodata]
  obtain ⟨body, hbodyrun, hbodypc, hbodyrel, hbodyframes, hbodyhost, hbodykeep⟩ :=
    helper_prologue_whole p W p.rodata hf hc o (depth + 1) x saved D ci c ready hpro hcpc hcst
      (by simpa only [hcimem, hcm] using hr.2.2.2.2.1)
      (hcisp.trans hcsp.symm) (hciro.trans (hr.2.2.2.2.2.1.symm.trans hcro.symm)) hca hcarg
  obtain ⟨b0, hb0⟩ := halted_block p hf fuel 0 ci s.host ⟨rv, mem', env'⟩ word? he
  have hb0id : b0.id = 0 := eq_of_beq (List.find?_some (p := fun b : Block => b.id == 0) hb0)
  have hbodydepth : body.frames.length = depth + 1 := by
    rw [hbodyframes, hcl]
  have hActCal : ∀ a, ActiveAndSaved hc ci.stackPtr saved a →
      (fun addr => D addr ∨ inFrameSpill ci.stackPtr (fcBase hc) (fcTotal hc) addr) a := by
    intro a hIn
    rcases hIn with hCur | ⟨fr, hFr, hSp⟩
    · exact Or.inr hCur
    · rcases List.mem_cons.mp hFr with rfl | hTail
      · exact Or.inl (hAct a (Or.inl hSp))
      · exact Or.inl (hAct a (Or.inr ⟨fr, hTail, hSp⟩))
  have hPrivCal : ∀ a, (fun addr => D addr ∨ inFrameSpill ci.stackPtr (fcBase hc) (fcTotal hc) addr) a →
      x.privateRegion a := by
    intro a hIn
    rcases hIn with hD | hF
    · exact hPriv a hD
    · exact hca.2.2.2.2.1 a hF
  have hpre := ih hf hc o (depth + 1) saved D'
    (fun a => D a ∨ inFrameSpill ci.stackPtr (fcBase hc) (fcTotal hc) a)
    0 b0 ci body ⟨rv, mem', env'⟩ word? ready hb0
    (by simpa only [bodyPc, hb0id, beq_self_eq_true, ↓reduceIte] using hbodypc) hbodydepth
    hActCal hPrivCal
    (by simpa only [need, hb0id, beq_self_eq_true, ↓reduceIte] using hbodyrel)
    (by simpa only [hbodyhost, hch, hcisp] using hcSafe) (by simpa only [hbodyhost, hch] using he)
  have hcal := preExit_prepend W p.rodata x saved _ c body ⟨rv, mem', env'⟩ word?
    hbodyrun hbodyframes hbodykeep hpre
  obtain ⟨pre, ⟨n, hn⟩, hprest, hprefetch, hpref, hpreret, hprehost, hprero, hpremem, hprekeep, hpreword⟩ :=
    hcal
  have hspill : ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → pre.mem a = s.mem a := by
    intro a hfa
    exact (hprekeep _ (List.mem_cons_self ..) a (ha.2.2.2.2.1 a hfa) hfa).trans (congrFun hcm a)
  exact ⟨n, pre, hn, hprest, hprefetch, hpref, hpreret, hpreword, hprehost, hprero.trans hcro,
    hpremem.mono (fun _ => Or.inl), hspill, hprekeep⟩

/-- A local call uses the smaller-fuel block theorem before executing the callee's exit. -/
theorem local_sim_keeps (p : Program) (ec : FuncCert) (hs : List FuncCert) (fc : FuncCert)
    (x : Input) (fuel depth : Nat) (S : Saved) (D D' : UInt64 → Prop) (d : Option VReg)
    (name : String) (args : Array VReg) (live : List VReg) (cnt : Nat) (ir : IRState)
    (s : MachineState) (hf : Func) (rv : UInt64) (mem' : Mem) (env' : Host)
    (hv : validateMachineProgram p ec hs = true) (ih : BlocksSim p ec hs x fuel)
    (hcheck : checkStatement p fc (.call d name args) live = true)
    (hp : Placed (certifiedInsns p ec hs) s.pc (stmtCode fc (.call d name args) cnt))
    (hr : BlockStateRel fc (liveBeforeStmt (.call d name args) live) ir.stackPtr D ir s)
    (hAct : ∀ a, ActiveAndSaved fc ir.stackPtr S a → D a)
    (hAct' : ∀ a, ActiveAndSaved fc ir.stackPtr S a → D' a)
    (hPriv : ∀ a, D a → x.privateRegion a)
    (hd : s.frames.length = depth) (ha : FrameAdmissible x fc depth S ir.stackPtr)
    (hh : findHelper? p.helpers.toList name = some hf) (harity : args.size = hf.params.size)
    (hsafe : ∀ hc ∈ hs, hc.func.name = hf.name →
      BlocksAdmissible p hs x fuel hf hc (depth + 1) ((ir.stackPtr, fcBase fc, fcTotal fc) :: S)
        D' (fun a => D a ∨ inFrameSpill (ir.stackPtr + 4096) (fcBase hc) (fcTotal hc) a) 0
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) s.host)
    (he : evalIRProgBlocks p solanaSyscallSem hf fuel 0
      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) s.host = .halted rv mem' env') :
    ∃ z, RunsTo (certifiedInsns p ec hs) p.rodata s z ∧
      z.pc = s.pc + (stmtCode fc (.call d name args) cnt).length ∧
      BlockStateRel fc live (retState ir d rv mem').stackPtr D' (retState ir d rv mem') z ∧
      z.frames = s.frames ∧ z.host = env' ∧ z.rodataBase = s.rodataBase ∧ Keeps x S s z := by
  let W := certifiedInsns p ec hs
  obtain ⟨hc, hcmem, o, hcname, hlabel, ready⟩ := ready_helper p ec hs name hf hv hh
  have hcSafe := hsafe hc hcmem hcname
  have hpos := halted_fuel_pos p hf fuel 0 _ s.host ⟨rv, mem', env'⟩ none he
  have hca : FrameAdmissible x hc (depth + 1) ((ir.stackPtr, fcBase fc, fcTotal fc) :: S)
      (ir.stackPtr + 4096) := by
    cases fuel with
    | zero => exact False.elim (hpos rfl)
    | succ fuel => simpa only [initFuncIRState, bindParallelVals_stackPtr] using hcSafe.1
  have hdepth : s.frames.length + 1 < ProgramMachine.maxCallDepth := hd ▸ hca.2.1
  have hsim : LocalCallSim p fc live d name args := (checked_call p fc _ live rfl hcheck).2
  have hat : checkCallRefinementAt p fc live (.call d name args) = true :=
    (Bool.and_eq_true_iff.mp hcheck).2
  simp only [checkCallRefinementAt, Bool.and_eq_true, List.all_eq_true] at hat
  have hphase := argMoves_phase fc.alloc (fcBase fc) (fcTotal fc) D
    _ args W s ir hr.2.2.2.2.2.2 hr.toRef hsim.2.1
    (fun a hm => ⟨ProgramCallRefinement.used_mem_liveBefore _ live a hm, hat.1.1.2 a hm⟩)
  have hpush := hsim.2.2 W s D D' ir hf rv mem' env' fuel o
    hr.2.2.2.2.2.2 hdepth hlabel hh hr.toRef he
  let c := stepAt W (runInsns W s (argMoves fc.alloc args)) (.callLocal name)
  obtain ⟨hcpc, hcst, hcsp, hcm, hch, hcro, hcf, hcargs⟩ := hpush.1
  change c.pc = o at hcpc
  change c.status = .running at hcst
  change c.regs .r10 = ir.stackPtr + 4096 at hcsp
  change c.mem = s.mem at hcm
  change c.host = s.host at hch
  change c.rodataBase = s.rodataBase at hcro
  change c.frames = pushedFrame (runInsns W s (argMoves fc.alloc args))
    (s.pc + (argMoves fc.alloc args).length + 1) :: s.frames at hcf
  obtain ⟨n, pre, hn, hprest, hprefetch, hpref, hpreret, _, hprehost, hprero, hPreMem', hspill,
      hprekeep⟩ :=
    callee_run p ec hs fc x fuel depth S D D' _ name args ir s c hf hc o rv none mem' env' hv ih
      ready hr hAct hPriv ha hh harity hsim.2.1 hcSafe hcpc hcst hcsp hcm hch hcro
      (by rw [hcf, List.length_cons, hd]) hcargs he
  have hpost := hpush.2 n (hn.symm ▸ hprest) (hn.symm ▸ hprefetch) (hn.symm ▸ hpref)
    (hn.symm ▸ hpreret) (hn.symm ▸ hprehost) (hn.symm ▸ hprero)
    (hn.symm ▸ hPreMem') (hn.symm ▸ hspill)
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
    have h10 := (hphase.2.2.2.1 .r10 (by simp)
      (fun h => absurd (List.mem_of_mem_take h) (by decide))).trans hr.2.1
    simpa (config := {decide := true}) [stepAt, hpref, hcf, popFrame, pushedFrame] using h10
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
    · simpa only [callBase, callTotal, fcBase, fcTotal,
        ProgramCallRefinement.toMach, ProgramBlockRefinement.toMach] using hpost.1
    · cases d
      all_goals exact fun a hfa => hAct' a (Or.inl hfa)
  · have hmstore := retStore_frame W fc live d (stepAt W pre .exit) hat.2
    rw [hexitsp] at hmstore
    intro fr hfmem a hpriv hsave
    have hm := hmstore a (fun h => ha.2.2.2.2.2 fr hfmem a h hsave)
    have hkeep := hprekeep fr (List.mem_cons_of_mem _ hfmem) a hpriv hsave
    have hexitmem : (stepAt W pre .exit).mem = pre.mem := by
      simp only [stepAt, hpref, hcf, popFrame]
    exact hm.trans ((congrFun hexitmem a).trans (hkeep.trans (congrFun hcm a)))


/-- `local_sim_keeps` for a call with two result words. -/
theorem local_tagword_sim_keeps (p : Program) (ec : FuncCert) (hs : List FuncCert) (fc : FuncCert)
    (x : Input) (fuel depth : Nat) (S : Saved) (D D' : UInt64 → Prop) (t w : VReg)
    (name : String) (args : Array VReg) (live : List VReg) (cnt : Nat) (ir : IRState)
    (s : MachineState) (hf : Func) (rv word : UInt64) (mem' : Mem) (env' : Host)
    (hv : validateMachineProgram p ec hs = true) (ih : BlocksSim p ec hs x fuel)
    (hcheck : checkStatement p fc (.callTagWord t w name args) live = true)
    (hp : Placed (certifiedInsns p ec hs) s.pc (stmtCode fc (.callTagWord t w name args) cnt))
    (hr : BlockStateRel fc (liveBeforeStmt (.callTagWord t w name args) live) ir.stackPtr D ir s)
    (hAct : ∀ a, ActiveAndSaved fc ir.stackPtr S a → D a)
    (hAct' : ∀ a, ActiveAndSaved fc ir.stackPtr S a → D' a)
    (hPriv : ∀ a, D a → x.privateRegion a)
    (hd : s.frames.length = depth) (ha : FrameAdmissible x fc depth S ir.stackPtr)
    (hh : findHelper? p.helpers.toList name = some hf) (harity : args.size = hf.params.size)
    (hsafe : ∀ hc ∈ hs, hc.func.name = hf.name →
      BlocksAdmissible p hs x fuel hf hc (depth + 1) ((ir.stackPtr, fcBase fc, fcTotal fc) :: S)
        D' (fun a => D a ∨ inFrameSpill (ir.stackPtr + 4096) (fcBase hc) (fcTotal hc) a) 0
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) s.host)
    (he : evalIRProgBlocks p solanaSyscallSem hf fuel 0
      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
        ir.rodataBase ir.rodataBytes) s.host = .haltedTagWord rv word mem' env') :
    ∃ z, RunsTo (certifiedInsns p ec hs) p.rodata s z ∧
      z.pc = s.pc + (stmtCode fc (.callTagWord t w name args) cnt).length ∧
      BlockStateRel fc live (tagWordState ir t w rv word mem').stackPtr D'
        (tagWordState ir t w rv word mem') z ∧
      z.frames = s.frames ∧ z.host = env' ∧ z.rodataBase = s.rodataBase ∧ Keeps x S s z := by
  let W := certifiedInsns p ec hs
  obtain ⟨hc, hcmem, o, hcname, hlabel, ready⟩ := ready_helper p ec hs name hf hv hh
  have hcSafe := hsafe hc hcmem hcname
  have hpos := halted_fuel_pos p hf fuel 0 _ s.host ⟨rv, mem', env'⟩ (some word) he
  have hca : FrameAdmissible x hc (depth + 1) ((ir.stackPtr, fcBase fc, fcTotal fc) :: S)
      (ir.stackPtr + 4096) := by
    cases fuel with
    | zero => exact False.elim (hpos rfl)
    | succ fuel => simpa only [initFuncIRState, bindParallelVals_stackPtr] using hcSafe.1
  have hdepth : s.frames.length + 1 < ProgramMachine.maxCallDepth := hd ▸ hca.2.1
  have hsim : LocalTagWordCallSim p fc live t w name args := (checked_call p fc _ live rfl hcheck).2
  have hat : checkCallRefinementAt p fc live (.callTagWord t w name args) = true :=
    (Bool.and_eq_true_iff.mp hcheck).2
  simp only [checkCallRefinementAt, checkTagWordCallAt, Bool.and_eq_true, List.all_eq_true] at hat
  have hDt := hat.1.2
  have hDw := hat.2
  have hphase := argMoves_phase fc.alloc (fcBase fc) (fcTotal fc) D
    _ args W s ir hr.2.2.2.2.2.2 hr.toRef hsim.2.1
    (fun a hm => ⟨ProgramCallRefinement.used_mem_liveBefore _ live a hm, hat.1.1.1.2 a hm⟩)
  have hpush := hsim.2.2 W s D D' ir hf rv word mem' env' fuel o
    hr.2.2.2.2.2.2 hdepth hlabel hh hr.toRef he
  let c := stepAt W (runInsns W s (argMoves fc.alloc args)) (.callLocal name)
  obtain ⟨hcpc, hcst, hcsp, hcm, hch, hcro, hcf, hcargs⟩ := hpush.1
  change c.pc = o at hcpc
  change c.status = .running at hcst
  change c.regs .r10 = ir.stackPtr + 4096 at hcsp
  change c.mem = s.mem at hcm
  change c.host = s.host at hch
  change c.rodataBase = s.rodataBase at hcro
  change c.frames = pushedFrame (runInsns W s (argMoves fc.alloc args))
    (s.pc + (argMoves fc.alloc args).length + 1) :: s.frames at hcf
  obtain ⟨n, pre, hn, hprest, hprefetch, hpref, hpreret, hpreword, hprehost, hprero, hPreMem', hspill,
      hprekeep⟩ :=
    callee_run p ec hs fc x fuel depth S D D' _ name args ir s c hf hc o rv (some word) mem' env' hv ih
      ready hr hAct hPriv ha hh harity hsim.2.1 hcSafe hcpc hcst hcsp hcm hch hcro
      (by rw [hcf, List.length_cons, hd]) hcargs he
  have hpost := hpush.2 n (hn.symm ▸ hprest) (hn.symm ▸ hprefetch) (hn.symm ▸ hpref)
    (hn.symm ▸ hpreret) (hn.symm ▸ hpreword word rfl) (hn.symm ▸ hprehost) (hn.symm ▸ hprero)
    (hn.symm ▸ hPreMem') (hn.symm ▸ hspill)
  rw [hn] at hpost
  let z := runInsns W (stepAt W pre .exit) (tagWordStore fc.alloc t w)
  have hcode : stmtCode fc (.callTagWord t w name args) cnt =
      argMoves fc.alloc args ++ [.callLocal name] ++ tagWordStore fc.alloc t w :=
    emitStmt_callTagWord_toList _ _ _ _ _ _ _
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
    have h10 := (hphase.2.2.2.1 .r10 (by simp)
      (fun h => absurd (List.mem_of_mem_take h) (by decide))).trans hr.2.1
    simpa (config := {decide := true}) [stepAt, hpref, hcf, popFrame, pushedFrame] using h10
  have hexitst : (stepAt W pre .exit).status = .running := by
    simpa only [stepAt, hpref, hcf, popFrame] using hprest
  have hrun3 := runsTo_runInsns W p.rodata _ (stepAt W pre .exit)
    (by simpa only [hexitpc, List.length_append, List.length_singleton, Nat.add_assoc] using hp.2)
    hexitst (tagWordStore_safe _ _ _)
  have hrun : RunsTo W p.rodata s z := hrun1.trans (hrun2.trans (hexit.trans hrun3))
  have hzpc := (runInsns_safe W _ (tagWordStore_safe fc.alloc t w) (stepAt W pre .exit)
    hexitst).2.2.2.2
  refine ⟨z, hrun, ?_, ?_, hpost.2.1, hpost.2.2.1, runsTo_base hrun, ?_⟩
  · rw [hzpc, hexitpc, hcode]
    simp only [List.length_append, List.length_singleton]
    omega
  · apply BlockStateRel.ofRef _ rfl _ hpost.2.2.2
    · simpa only [callBase, callTotal, fcBase, fcTotal,
        ProgramCallRefinement.toMach, ProgramBlockRefinement.toMach] using hpost.1
    · exact fun a hfa => hAct' a (Or.inl hfa)
  · have hmstore := tagWordStore_frame W fc live t w (stepAt W pre .exit) hDt hDw
    rw [hexitsp] at hmstore
    intro fr hfmem a hpriv hsave
    have hm := hmstore a (fun h => ha.2.2.2.2.2 fr hfmem a h hsave)
    have hkeep := hprekeep fr (List.mem_cons_of_mem _ hfmem) a hpriv hsave
    have hexitmem : (stepAt W pre .exit).mem = pre.mem := by
      simp only [stepAt, hpref, hcf, popFrame]
    exact hm.trans ((congrFun hexitmem a).trans (hkeep.trans (congrFun hcm a)))


/-- Expose the ordinary-statement branch without unfolding calls in the tail. -/
theorem statements_plain (p : Program) (hs : List FuncCert) (x : Input) (fuel : Nat)
    (fc : FuncCert) (depth : Nat) (S : Saved)
    (safe : Func → FuncCert → (UInt64 → Prop) → (UInt64 → Prop) → IRState → Host → Prop)
    (cont : (UInt64 → Prop) → IRState → Host → Prop) (D : UInt64 → Prop)
    (s : Stmt) (rest : List Stmt) (ir : IRState) (env : Host) (hc : callLike s = false) :
    StatementsAdmissible p hs x fuel fc depth S safe cont D (s :: rest) ir env ↔
      stmtAccessSafe (cellOf p) (ActiveAndSaved fc ir.stackPtr S) D ir s ∧
        ∀ ir', evalIRStmt s ir = some ir' →
          StatementsAdmissible p hs x fuel fc depth S safe cont (stmtNextDirty D ir s) rest ir' env := by
  cases s
  all_goals first | exact Iff.rfl | simp [callLike] at hc

/-- Store disjointness preserves `Active ⊆ stmtNextDirty D ir s` for ordinary statements. -/
theorem active_stmtNextDirty (Active D : UInt64 → Prop) (ir : IRState) (s : Stmt)
    (hc : callLike s = false) {cell : UInt64 → Prop} (hSafe : stmtAccessSafe cell Active D ir s) (hAct : ∀ a, Active a → D a) :
    ∀ a, Active a → stmtNextDirty D ir s a := by
  intro a ha
  by_cases hSt : stmtIsStore s = true
  · have hDisj : stmtMemDisjointFromSpills Active ir s := hSafe.store hSt
    simp only [stmtNextDirty, hSt, ↓reduceIte]
    refine And.intro (hAct a ha) ?_
    cases s
    all_goals simp only [stmtIsStore] at hSt
    all_goals try cases hSt
    all_goals intro ⟨k, hk, he⟩
    all_goals exact (he ▸ hDisj k hk) ha
  · have hF : stmtIsStore s = false := Bool.eq_false_iff.mpr hSt
    have hEq : stmtNextDirty D ir s = D := by
      cases s
      all_goals simp_all [stmtNextDirty, callLike]
    rw [hEq]
    exact hAct a ha

/-- Mixed statement induction updates `D` along stores, syscalls, and calls and passes `D'` to `cont`. -/
theorem mixed_sim (p : Program) (ec : FuncCert) (hs : List FuncCert) (fc : FuncCert) (x : Input)
    (fuel depth : Nat) (S : Saved) (sp : UInt64)
    (cont : (UInt64 → Prop) → IRState → Host → Prop)
    (hv : validateMachineProgram p ec hs = true) (ih : BlocksSim p ec hs x fuel)
    (ss : List Stmt) (out before : List VReg) (checked : CheckedStatements p fc ss out before)
    (cnt : Nat) (D : UInt64 → Prop) (ir ir' : IRState) (env' : Host) (s : MachineState)
    (hp : Placed (certifiedInsns p ec hs) s.pc (stmtsCode fc ss cnt))
    (hr : BlockStateRel fc before sp D ir s) (hd : s.frames.length = depth)
    (hAct : ∀ a, ActiveAndSaved fc sp S a → D a)
    (hPriv : ∀ a, D a → x.privateRegion a)
    (ha : FrameAdmissible x fc depth S sp)
    (had : StatementsAdmissible p hs x fuel fc depth S
      (fun hf hc retCal Dcal st env => BlocksAdmissible p hs x fuel hf hc (depth + 1)
        ((sp, fcBase fc, fcTotal fc) :: S) retCal Dcal 0 st env) cont D ss ir s.host)
    (he : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss ir s.host = some (ir', env')) :
    ∃ z D', RunsTo (certifiedInsns p ec hs) p.rodata s z ∧
      z.pc = s.pc + (stmtsCode fc ss cnt).length ∧
      BlockStateRel fc out sp D' ir' z ∧ z.frames = s.frames ∧
      z.host = env' ∧ z.rodataBase = s.rodataBase ∧ Keeps x S s z ∧
      (∀ a, ActiveAndSaved fc sp S a → D' a) ∧
      (∀ a, D' a → x.privateRegion a) ∧
      (∀ a, D' a → D a ∨ LaterSpills x hs depth a) ∧ cont D' ir' env' := by
  induction checked generalizing cnt D ir ir' env' s with
  | nil live =>
    simp only [evalIRProgStmts_nil, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨s, D, RunsTo.refl _ _ _, by simp [stmtsCode], hr, rfl, rfl, rfl, Keeps.refl x S s,
      hAct, hPriv, fun _ => Or.inl, had⟩
  | cons stmt rest out mid tail head tailIH =>
    simp only [stmtsCode] at hp
    rw [Placed_append] at hp
    have finish (ir1 : IRState) (env1 : Host) (D1 : UInt64 → Prop) (z : MachineState)
        (hRun : RunsTo (certifiedInsns p ec hs) p.rodata s z)
        (hpc : z.pc = s.pc + (stmtCode fc stmt cnt).length)
        (hrel : BlockStateRel fc mid sp D1 ir1 z)
        (hframes : z.frames = s.frames) (hhost : z.host = env1) (hkeep : Keeps x S s z)
        (hAct1 : ∀ a, ActiveAndSaved fc sp S a → D1 a)
        (hPriv1 : ∀ a, D1 a → x.privateRegion a)
        (hSub1 : ∀ a, D1 a → D a ∨ LaterSpills x hs depth a)
        (had1 : StatementsAdmissible p hs x fuel fc depth S
          (fun hf hc retCal Dcal st env => BlocksAdmissible p hs x fuel hf hc (depth + 1)
            ((sp, fcBase fc, fcTotal fc) :: S) retCal Dcal 0 st env) cont D1 rest ir1 env1)
        (he1 : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel rest ir1 env1 =
          some (ir', env')) :
        ∃ w D', RunsTo (certifiedInsns p ec hs) p.rodata s w ∧
          w.pc = s.pc + (stmtsCode fc (stmt :: rest) cnt).length ∧
          BlockStateRel fc out sp D' ir' w ∧ w.frames = s.frames ∧
          w.host = env' ∧ w.rodataBase = s.rodataBase ∧ Keeps x S s w ∧
          (∀ a, ActiveAndSaved fc sp S a → D' a) ∧
          (∀ a, D' a → x.privateRegion a) ∧
          (∀ a, D' a → D a ∨ LaterSpills x hs depth a) ∧ cont D' ir' env' := by
      obtain ⟨w, D', hRun2, hpc2, hrel2, hframes2, hhost2, _, hkeep2, hAct', hPriv', hSub2, hCont⟩ :=
        tailIH (emitStmt fc.func fc.alloc stmt cnt #[]).2 D1 ir1 ir' env' z
          (by simpa only [hpc] using hp.2) hrel (hframes ▸ hd) hAct1 hPriv1
          (by simpa only [hhost] using had1) (by simpa only [hhost] using he1)
      have hRunAll := hRun.trans hRun2
      refine ⟨w, D', hRunAll, ?_, hrel2, hframes2.trans hframes, hhost2, runsTo_base hRunAll,
        Keeps.trans hkeep hkeep2, hAct', hPriv', fun a ha => (hSub2 a ha).elim (hSub1 a) Or.inr, hCont⟩
      rw [hpc2, hpc]
      simp only [stmtsCode, List.length_append]
      omega
    by_cases hc : callLike stmt = false
    · have hplain : LowerIRBridge.isPlainStmt stmt = true := by
        cases stmt
        all_goals first | rfl | simp [callLike] at hc
      rw [LowerIRBridge.stmts_plain_eq p fuel stmt rest ir s.host hplain] at he
      obtain ⟨hsafe, htail⟩ :=
        (statements_plain p hs x fuel fc depth S _ cont D stmt rest ir s.host hc).mp had
      cases hstmt : evalIRStmt stmt ir with
      | none => simp only [hstmt] at he
                contradiction
      | some ir1 =>
        simp only [hstmt] at he
        have hsp := (evalIRStmt_sp stmt ir ir1 hstmt).trans hr.1
        obtain ⟨z, hz, hpc, hrel, hframes, hhost, _, hkeep⟩ :=
          plain_sim_keeps p fc x depth S D stmt mid cnt _ p.rodata ir ir1 s hc head hp.1 (cell := cellOf p)
            (hr.1.symm ▸ hr) hstmt (hr.1.symm ▸ hsafe) (hr.1.symm ▸ hAct) (hr.1.symm ▸ ha)
        have hAct1 := active_stmtNextDirty (ActiveAndSaved fc sp S) D ir stmt hc
          (hr.1.symm ▸ hsafe) hAct
        exact finish ir1 s.host (stmtNextDirty D ir stmt) z hz hpc (hsp ▸ hrel) hframes hhost hkeep
          hAct1 (fun a ha => hPriv a (stmtNextDirty_sub D ir stmt ha))
          (fun a ha => Or.inl (stmtNextDirty_sub D ir stmt ha)) (htail ir1 hstmt) he
    · cases stmt
      all_goals first | exact False.elim (hc rfl) | skip
      case syscall d sym args =>
        cases hcall : solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem s.host with
        | none => simp [evalIRProgStmts_cons_eq, hcall] at he
        | some result =>
          obtain ⟨rv, mem, env⟩ := result
          simp only [evalIRProgStmts_cons_eq, hcall] at he
          obtain ⟨D', hSyscAdm, hTail⟩ := had
          obtain ⟨z, hz, hpc, hrel, hframes, hhost, _, hkeep⟩ :=
            syscall_sim_keeps p fc x depth S D D' d sym args mid cnt _ p.rodata ir s rv mem env (cell := cellOf p)
              head hp.1 (hr.1.symm ▸ hr) hcall (hr.1.symm ▸ hSyscAdm) (hr.1.symm ▸ ha)
          have hsp : (retState ir d rv mem).stackPtr = sp := by
            cases d
            all_goals exact hr.1
          exact finish _ env D' z hz hpc (hsp ▸ hrel) hframes hhost hkeep
            (hr.1 ▸ hSyscAdm.2.1) (fun a ha => hPriv a (hSyscAdm.1 a ha))
            (fun a ha => Or.inl (hSyscAdm.1 a ha)) (hTail rv mem env hcall) he
      case callTagWord t w name args =>
        have hsim : LocalTagWordCallSim p fc mid t w name args := (checked_call p fc _ mid rfl head).2
        obtain ⟨hf, hh, harity⟩ := hsim.1
        simp only [evalIRProgStmts_cons_eq, hh, harity, beq_self_eq_true, ↓reduceIte] at he
        cases hcall : evalIRProgBlocks p solanaSyscallSem hf fuel 0
            (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
              ir.rodataBase ir.rodataBytes) s.host with
        | stuck => simp only [hcall] at he
                   contradiction
        | halted rv mem env => simp only [hcall] at he
                               contradiction
        | haltedTagWord rv word mem env =>
          simp only [hcall] at he
          obtain ⟨D', hAct', hPriv', hSub', hCallAdm⟩ := had
          have hsafe := hCallAdm hf hh harity
          obtain ⟨z, hz, hpc, hrel, hframes, hhost, _, hkeep⟩ :=
            local_tagword_sim_keeps p ec hs fc x fuel depth S D D' t w name args mid cnt ir s hf rv word
              mem env hv ih head hp.1 (hr.1.symm ▸ hr) (hr.1.symm ▸ hAct) (hr.1.symm ▸ hAct') hPriv hd
              (hr.1.symm ▸ ha) hh harity (by simpa only [hr.1] using hsafe.1) hcall
          have hsp : (tagWordState ir t w rv word mem).stackPtr = sp := hr.1
          exact finish _ env D' z hz hpc (hsp ▸ hrel) hframes hhost hkeep
            (hr.1 ▸ hAct') hPriv' hSub' (hsafe.2 rv word mem env hcall) he
      case call d name args =>
        have hsim : LocalCallSim p fc mid d name args := (checked_call p fc _ mid rfl head).2
        obtain ⟨hf, hh, harity⟩ := hsim.1
        simp only [evalIRProgStmts_cons_eq, hh, harity, beq_self_eq_true, ↓reduceIte] at he
        cases hcall : evalIRProgBlocks p solanaSyscallSem hf fuel 0
            (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
              ir.rodataBase ir.rodataBytes) s.host with
        | stuck => simp only [hcall] at he
                   contradiction
        | haltedTagWord a b mem env => simp only [hcall] at he
                                       contradiction
        | halted rv mem env =>
          simp only [hcall] at he
          obtain ⟨D', hAct', hPriv', hSub', hCallAdm⟩ := had
          have hsafe := hCallAdm hf hh harity
          obtain ⟨z, hz, hpc, hrel, hframes, hhost, _, hkeep⟩ :=
            local_sim_keeps p ec hs fc x fuel depth S D D' d name args mid cnt ir s hf rv mem env hv ih
              head hp.1 (hr.1.symm ▸ hr) (hr.1.symm ▸ hAct) (hr.1.symm ▸ hAct') hPriv hd (hr.1.symm ▸ ha)
              hh harity (by simpa only [hr.1] using hsafe.1) hcall
          have hsp : (retState ir d rv mem).stackPtr = sp := by
            cases d
            all_goals exact hr.1
          exact finish _ env D' z hz hpc (hsp ▸ hrel) hframes hhost hkeep
            (hr.1 ▸ hAct') hPriv' hSub' (hsafe.2 rv mem env hcall) he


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

/-- A return with two result words identifies both source operands. -/
theorem term_retTagWord_operands (t : Term) (ir : IRState) (rv word : UInt64)
    (h : evalIRTerm t ir = .retTagWord rv word) :
    ∃ a b, t = .retTagWord a b ∧ ir.vregs a = rv ∧ ir.vregs b = word := by
  cases t
  all_goals simp only [evalIRTerm] at h
  all_goals (repeat' split at h)
  all_goals (try cases h)
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- General fuel induction ends before the fetched exit and preserves every suspended caller. -/
theorem blocks_sim (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input)
    (hv : validateMachineProgram p ec hs = true) (k : Nat) : BlocksSim p ec hs x k := by
  induction k with
  | zero =>
    intro f fc o depth S retD D bid b ir s y word? ready hb hp hd hAct hPriv hr ha he
    exact absurd rfl (halted_fuel_pos p f 0 bid ir s.host y word? he)
  | succ k ih =>
    intro f fc o depth S retD D bid b ir s y word? ready hb hp hd hAct hPriv hr ha he
    have hbcert : findBlock? fc.func.blocks.toList bid = some b := (ready.source bid).symm.trans hb
    have hbmem := List.mem_of_find?_eq_some hbcert
    obtain ⟨c, L, hplaced, hlen, hchecked, hsub, hterm, hedge, hnozero⟩ := ready.blocks b hbmem
    have hbody := ha.2.2.2 b hb
    cases hstmts : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem k b.stmts.toList ir s.host with
    | none =>
      simp only [evalIRProgBlocks, hb, hstmts] at he
      cases word?
      all_goals cases he
    | some result =>
      obtain ⟨ir', env'⟩ := result
      have hrunstmts := mixed_sim p ec hs fc x k depth S ir.stackPtr _ hv ih
        b.stmts.toList (blockLiveOut fc b) L hchecked c D ir ir' env' s
        (by simpa only [hp, blockCode] using hplaced)
        (blockRel_mono fc _ L _ _ ir s hr hsub) hd hAct hPriv ha.1 hbody hstmts
      obtain ⟨body, D', hrun, hpc, hrel, hframes, hhost, _, hkeep, hAct', hPriv', _, hCont⟩ :=
        hrunstmts
      have htermpc : body.pc = o + termPc fc b := hpc.trans (by simpa only [hp, blockCode] using hlen)
      have hrelterm : BlockStateRel fc (liveAtTerm fc b) ir'.stackPtr D' ir' body :=
        hrel.1.symm ▸ blockRel_mono fc _ _ _ _ ir' body hrel hterm
      simp only [evalIRProgBlocks, hb, hstmts] at he
      cases ht : evalIRTerm b.term ir' with
      | trap =>
        simp only [ht] at he
        cases word?
        all_goals cases he
      | retTagWord rv word =>
        cases word? with
        | none => simp only [ht, outcomeOf] at he
                  cases he
        | some w =>
          simp only [ht, outcomeOf, IRProgOutcome.haltedTagWord.injEq] at he
          obtain ⟨t, u, htu, htv, huv⟩ := term_retTagWord_operands b.term ir' rv word ht
          have hy : y = ⟨ir'.vregs t, ir'.mem, body.host⟩ := by
            cases y
            simp only [Output.mk.injEq]
            exact ⟨he.1.symm.trans htv.symm, he.2.2.1.symm, he.2.2.2.symm.trans hhost.symm⟩
          have hw : w = ir'.vregs u := he.2.1.symm.trans huv.symm
          rw [hy, hw]
          have hPreRet := edge_return_tag p _ p.rodata f fc o x S D' b ir' body ready hedge htermpc
            hrelterm t u htu
          obtain ⟨z, hz, hs, hg, hfr, hret, hho, hro, hmem, hk, hword⟩ :=
            preExit_prepend _ p.rodata x S D' s body _ _ hrun hframes hkeep hPreRet
          exact ⟨z, hz, hs, hg, hfr, hret, hho, hro,
            hmem.mono (hCont.1 rv (Or.inr ⟨word, ht⟩)), hk, hword⟩
      | ret rv =>
        cases word? with
        | some w => simp only [ht, outcomeOf] at he
                    cases he
        | none =>
          simp only [ht, outcomeOf, IRProgOutcome.halted.injEq] at he
          obtain ⟨v, hvterm, hvval⟩ := term_ret_operand b.term ir' rv ht
          have hy : y = ⟨ir'.vregs v, ir'.mem, body.host⟩ := by
            cases y
            simp only [Output.mk.injEq] at he ⊢
            exact ⟨he.1.symm.trans hvval.symm, he.2.1.symm, he.2.2.symm.trans hhost.symm⟩
          rw [hy]
          have hPreRet := edge_return p _ p.rodata f fc o x S D' b ir' body ready hedge htermpc hrelterm v hvterm
          obtain ⟨z, hz, hs, hg, hfr, hret, hho, hro, hmem, hk, hword⟩ :=
            preExit_prepend _ p.rodata x S D' s body _ _ hrun hframes hkeep hPreRet
          exact ⟨z, hz, hs, hg, hfr, hret, hho, hro, hmem.mono (hCont.1 rv (Or.inl ht)), hk, hword⟩
      | jump tgt args =>
        simp only [ht] at he
        cases htarget : findBlock? f.blocks.toList tgt with
        | none =>
          simp only [htarget] at he
          cases word?
          all_goals cases he
        | some tb =>
          rw [htarget] at he
          by_cases harity : args.size = tb.params.size
          · simp only [harity, beq_self_eq_true, ↓reduceIte] at he
            have hne := hnozero tgt args (term_jump_edge b.term ir' tgt args ht)
            have hFSub : ∀ a, inFrameSpill ir'.stackPtr (fcBase fc) (fcTotal fc) a → D' a :=
              fun a hfa => hAct' a (Or.inl (hrel.1.symm ▸ hfa))
            obtain ⟨tb', next, htb', hrunedge, hpcnext, hrelnext, hfnext, hhnext, _, hknext⟩ :=
              edge_jump p _ p.rodata f fc o depth x S D' b ir' body ready hedge htermpc hrelterm hFSub
                (hrel.1.symm ▸ ha.1) tgt args ht hne
            have hsame : tb' = tb := Option.some.inj (htb'.symm.trans htarget)
            subst tb'
            have hspB : (bindBlockParams tb.params args ir').stackPtr = ir.stackPtr :=
              (show (bindBlockParams tb.params args ir').stackPtr = ir'.stackPtr by
                simp only [LowerProofs.bindBlockParams, bindParallelVals_stackPtr]).trans hrel.1
            have hnext := ih f fc o depth S retD D' tgt tb (bindBlockParams tb.params args ir') next y
              word? ready
              htarget hpcnext (by rw [hfnext, hframes, hd]) (hspB.symm ▸ hAct') hPriv' hrelnext
              (by simpa only [hhnext, hhost] using hCont.2 tgt args ht tb htarget harity)
              (by simpa only [hhnext, hhost] using he)
            exact preExit_prepend _ p.rodata x S retD s next y word?
              (hrun.trans hrunedge) (hfnext.trans hframes) (Keeps.trans hkeep hknext) hnext
          · simp only [beq_false_of_ne harity, Bool.false_eq_true, ↓reduceIte] at he
            cases word?
            all_goals cases he


/-- Initial ABI registers contain the input pointer followed by four zeroes. -/
theorem init_argReg (x : Input) (i : Nat) (hi : i < 7) :
    (initState x).regs (argRegList[i]'(by simpa only [argRegList, List.length_cons,
      List.length_nil] using hi)) = if i = 0 then x.ptr else 0 := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | n + 7 => omega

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
    (hlen : f.params.toList.length ≤ 7) (hnd : listNoDup f.params.toList = true)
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
theorem demo_helper_admissible (fuel : Nat) (retD D : UInt64 → Prop) (ir : IRState) (env : Host)
    (hsp : ir.stackPtr = demoInput.initStackSp + 4096)
    (hAct : ∀ a, ActiveAndSaved demoHelperCert ir.stackPtr [(demoInput.initStackSp, 0, 0)] a → D a)
    (hPriv : ∀ a, D a → demoInput.privateRegion a)
    (hRetD : ∀ a, D a → retD a) :
    BlocksAdmissible demoProgram [demoHelperCert] demoInput fuel demoHelper demoHelperCert 1
      [(demoInput.initStackSp, 0, 0)] retD D 0 ir env := by
  cases fuel with
  | zero => trivial
  | succ fuel =>
    refine ⟨hsp ▸ demo_helper_frame, hAct, hPriv, ?_⟩
    intro b hb
    have he : b = demoHelperBlock := by
      simpa [demoHelper, demoHelperBlock, findBlock?] using hb.symm
    subst b
    change True ∧ ∀ ir' : IRState, evalIRStmt (Stmt.constImm 0 42) ir = some ir' → _
    refine ⟨trivial, fun _ _ => ⟨fun _ _ => hRetD, fun tgt _ ht => ?_⟩⟩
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
theorem demo_yes_admissible (fuel : Nat) (retD D : UInt64 → Prop) (ir : IRState) (env : Host)
    (hsp : ir.stackPtr = demoInput.initStackSp)
    (hAct : ∀ a, ActiveAndSaved demoEntryCert ir.stackPtr [] a → D a)
    (hPriv : ∀ a, D a → demoInput.privateRegion a)
    (hRetD : ∀ a, D a → retD a) :
    BlocksAdmissible demoProgram [demoHelperCert] demoInput fuel demoProgram.entry demoEntryCert
      0 [] retD D 1 ir env := by
  cases fuel with
  | zero => trivial
  | succ fuel =>
    refine ⟨hsp ▸ demo_entry_frame, hAct, hPriv, ?_⟩
    intro b hb
    have he : b = demoYes := by
      simpa [demoProgram, demoEntry, demoCall, demoYes, demoNo, findBlock?] using hb.symm
    subst b
    refine ⟨fun _ _ => hRetD, fun tgt args ht => ?_⟩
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
      refine ⟨demo_entry_frame, fun _ h => h, fun _ h => demo_entry_frame.2.2.2.2.1 _ (by
        rcases h with h | ⟨fr, hMem, _⟩
        · exact h
        · cases hMem), ?_⟩
      intro b hb
      have he : b = demoCall := by
        simpa [demoProgram, demoEntry, findBlock?, demoCall, demoYes, demoNo] using hb.symm
      subst b
      refine ⟨fun a => ActiveAndSaved demoEntryCert demoInput.initStackSp [] a ∨
          inFrameSpill (demoInput.initStackSp + 4096) 0 8 a,
        fun _ => Or.inl, fun a hD => by
          rcases hD with (h0 | ⟨_, hFr, _⟩) | h1
          · exact demo_entry_frame.2.2.2.2.1 a h0
          · cases hFr
          · exact demo_helper_frame.2.2.2.2.1 a h1,
        fun a hD => hD.imp id fun h1 =>
          ⟨demo_helper_frame.2.2.2.2.1 a h1, 1, demoHelperCert, by decide, by decide,
            List.mem_cons_self .., h1⟩,
        fun hf hh ha => ?_⟩
      have he : hf = demoHelper := by
        simpa [demoProgram, findHelper?, demoHelper] using hh.symm
      subst hf
      constructor
      · intro hc hcMem hcName
        simp only [List.mem_singleton] at hcMem
        subst hc
        apply demo_helper_admissible fuel _ _ _ _ rfl
        · intro a hAct
          rcases hAct with hCur | ⟨fr, hFr, hSp⟩
          · exact Or.inr hCur
          · cases hFr with
            | head => exact Or.inl (Or.inl hSp)
            | tail _ hT => cases hT
        · intro a hD
          rcases hD with (h0 | ⟨fr, hFr, _⟩) | h1
          · exact demo_entry_frame.2.2.2.2.1 a h0
          · cases hFr
          · exact demo_helper_frame.2.2.2.2.1 a h1
        · intro a hD
          exact hD
      · intro rv mem env' hh
        refine ⟨fun _ ht => ?_, fun tgt args ht tb hb har => ?_⟩
        · rcases ht with ht | ⟨_, ht⟩
          all_goals simp only [demoCall, evalIRTerm] at ht
          all_goals split at ht
          all_goals cases ht
        · obtain ⟨rfl, rfl, rfl⟩ := demo_helper_result fuel _ _ rv mem env' hh
          simp only [demoCall, evalIRTerm] at ht
          simp only [bne] at ht
          cases ht
          have hb' : tb = demoYes := by
            simpa [demoProgram, demoEntry, demoCall, demoYes, demoNo, findBlock?] using hb.symm
          subst tb
          apply demo_yes_admissible fuel _ _ _ _ rfl
          · intro a hAct
            exact Or.inl hAct
          · intro a hD
            rcases hD with (h0 | ⟨fr, hFr, _⟩) | h1
            · exact demo_entry_frame.2.2.2.2.1 a h0
            · cases hFr
            · exact demo_helper_frame.2.2.2.2.1 a h1
          · intro a hD
            rcases hD with (h0 | ⟨fr, hFr, _⟩) | h1
            · exact demo_entry_frame.2.2.2.2.1 a h0
            · cases hFr
            · exact demo_helper_frame.2.2.2.2.1 a h1

/-- Accepted certified emission simulates every admissible successful whole-program IR run. -/
theorem validateMachineProgram_sound
    (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) (y : Output)
    (hv : validateMachineProgram p ec hs = true) (ha : MachineAdmissible p ec hs x)
    (hi : IRHalts p x y) :
    ∃ z, MachineHalts (certifiedInsns p ec hs) p.rodata x z ∧ ObsEq x y z := by
  obtain ⟨fuel, hi⟩ := hi
  let ir := initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata
  change evalIRProgBlocks p solanaSyscallSem p.entry fuel 0 ir x.hostState = outcomeOf none y at hi
  have ready := ready_entry p ec hs hv
  obtain ⟨b, hb⟩ := halted_block p p.entry fuel 0 ir x.hostState y none hi
  have hbid : b.id = 0 := eq_of_beq (List.find?_some (p := fun b : Block => b.id == 0) hb)
  have had := ha.2 fuel
  have hframe : FrameAdmissible x ec 0 [] ir.stackPtr := by
    cases fuel with
    | zero => exact False.elim (halted_fuel_pos p p.entry 0 0 ir x.hostState y none hi rfl)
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
  let D0 := ActiveAndSaved ec x.initStackSp []
  obtain ⟨n, body, hn, hpc, hst, hframes, hhost, href⟩ :=
    entryPrologue_refines_whole p ec hs hv D0 ec.func.params.toList ir (initState x)
      rfl rfl (fun _ h => h) (fun a _ => congrFun hmem a) hsp hro hargs
  have hF0 : ∀ a, inFrameSpill ir.stackPtr (fcBase ec) (fcTotal ec) a → D0 a :=
    fun _ ha0 => Or.inl (hsp ▸ ha0)
  have hrel : BlockStateRel ec (need ec b) ir.stackPtr D0 ir body := by
    simp only [need, hbid, beq_self_eq_true, ↓reduceIte]
    exact BlockStateRel.ofRef href rfl hF0 hst
  have hAct0 : ∀ a, ActiveAndSaved ec ir.stackPtr [] a → D0 a := fun a hA => by
    rcases hA with hF | ⟨fr, hMem, _⟩
    · exact Or.inl (hsp ▸ hF)
    · cases hMem
  have hPriv0 : ∀ a, D0 a → x.privateRegion a := fun a hD => by
    rcases hD with hF | ⟨fr, hMem, _⟩
    · exact hframe.2.2.2.2.1 a (hsp ▸ hF)
    · cases hMem
  have hpre := blocks_sim p ec hs x hv fuel p.entry ec 0 0 [] x.privateRegion D0 0 b ir body y none ready hb
    (by simpa only [bodyPc, hbid, beq_self_eq_true, ↓reduceIte, Nat.zero_add] using hpc)
    (by rw [hframes]
        rfl) hAct0 hPriv0 hrel
    (by simpa only [hhost, initState, hsp] using had) (by simpa only [hhost, initState] using hi)
  apply preExit_halts _ p.rodata x x.privateRegion y ha.1 (fun _ h => h) none
  exact preExit_prepend _ p.rodata x [] _ (initState x) body y none ⟨n, hn⟩ hframes (by simp [Keeps]) hpre

/-- The general theorem specializes to the spilling-helper and branch regression. -/
theorem demo_validateMachineProgram_sound :
    ∃ z, MachineHalts
      (certifiedInsns demoProgram demoEntryCert [demoHelperCert])
      demoProgram.rodata demoInput z ∧ ObsEq demoInput demoOutput z :=
  validateMachineProgram_sound _ _ _ _ _ demo_accepted demo_admissible demo_ir_halts

end LeanSVM.Compiler.ProgramEndToEnd

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ProgramEndToEnd."
