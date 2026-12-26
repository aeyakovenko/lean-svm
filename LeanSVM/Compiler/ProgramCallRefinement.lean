/-
  LeanSVM.Compiler.ProgramCallRefinement
  Step 27 of `aeyakovenko/lean-svm#70`: exact-arity syscall and local-call refinement.
-/
import LeanSVM.Compiler.ProgramMachine
import LeanSVM.Compiler.ProgramRefinement
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.ProgramCallRefinement

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramMachine

/-! ## Exact syscall arity -/

/-- Number of leading `r1..r5` values each `solanaSyscallSem` branch reads. -/
def emittedSyscallArity? (sym : String) : Option Nat :=
  match sym with
  | "sol_log_compute_units_" => some 0
  | "sol_get_clock_sysvar" | "sol_get_rent_sysvar" => some 1
  | "sol_log_" | "sol_set_return_data" => some 2
  | "sol_memcpy_" | "sol_memset_" | "sol_sha256" | "sol_keccak256"
  | "sol_blake3" | "sol_get_return_data" => some 3
  | "sol_memcmp_" | "sol_secp256k1_recover" | "sol_create_program_address" => some 4
  | "sol_log_64_" | "sol_try_find_program_address" | "sol_invoke_signed_c" => some 5
  | _ => none

/-- Two argument tuples agree on their first `k` components. -/
def ArgsAgree (k : Nat) (a b : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) : Prop :=
  (1 ≤ k → a.1 = b.1) ∧ (2 ≤ k → a.2.1 = b.2.1) ∧ (3 ≤ k → a.2.2.1 = b.2.2.1) ∧
  (4 ≤ k → a.2.2.2.1 = b.2.2.2.1) ∧ (5 ≤ k → a.2.2.2.2 = b.2.2.2.2)

theorem solanaSyscallSem_depends_only_on_arity (sym : String) (k : Nat)
    (hk : emittedSyscallArity? sym = some k)
    (a b : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) (hAgree : ArgsAgree k a b)
    (mem : UInt64 → UInt8) (md : SvmMeta) :
    solanaSyscallSem.call sym a mem md = solanaSyscallSem.call sym b mem md := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  unfold ArgsAgree at hAgree
  unfold emittedSyscallArity? at hk
  split at hk
  all_goals cases hk
  all_goals simp only [solanaSyscallSem]
  all_goals simp_all

/-! ## Machine bridge: straight emitted instructions -/

/-- ALU operator that never traps. -/
def aluOk : AluOp → Bool
  | .div | .mod => false
  | _ => true

/-- Straight, non-trapping instruction: not control flow, not a div/mod. -/
def SafeInsn : SBPF.Insn → Bool
  | .alu64Reg op _ _ | .alu64Imm op _ _ | .alu32Reg op _ _ | .alu32Imm op _ _ =>
    aluOk op
  | .label _ | .ja _ | .jccReg .. | .jccImm .. | .callLocal _ | .callSyscall _ | .exit => false
  | _ => true

/-- Fold `stepAt` over a list of instructions. -/
def runInsns (insns : Array SBPF.Insn) : MachineState → List SBPF.Insn → MachineState
  | s, [] => s
  | s, i :: is => runInsns insns (stepAt insns s i) is

/-- Pure-machine view of a `MachineState`. -/
def toMach (s : MachineState) : MachState :=
  { regs := s.regs, mem := s.mem, rodataBase := s.rodataBase }

theorem safe_execInsnChecked (i : SBPF.Insn) (hs : SafeInsn i = true) (m : MachState) :
    execInsnChecked i m = .ok (execInsn i m) := by
  cases i
  case alu64Reg op d s' =>
    cases op
    all_goals first
      | rfl
      | exact absurd hs (by simp [SafeInsn, aluOk])
  case alu64Imm op d imm =>
    cases op
    all_goals first
      | rfl
      | exact absurd hs (by simp [SafeInsn, aluOk])
  case alu32Reg op d s' =>
    cases op
    all_goals first
      | rfl
      | exact absurd hs (by simp [SafeInsn, aluOk])
  case alu32Imm op d imm =>
    cases op
    all_goals first
      | rfl
      | exact absurd hs (by simp [SafeInsn, aluOk])
  all_goals first
    | rfl
    | exact absurd hs (by simp [SafeInsn, aluOk])

theorem execInsn_rodataBase (i : SBPF.Insn) (m : MachState) :
    (execInsn i m).rodataBase = m.rodataBase := by
  cases i
  all_goals simp [execInsn, MachState.setReg, MachState.setMem]

theorem stepAt_safe (insns : Array SBPF.Insn) (s : MachineState) (i : SBPF.Insn)
    (hs : SafeInsn i = true) :
    stepAt insns s i =
      { s with regs := (execInsn i (toMach s)).regs, mem := (execInsn i (toMach s)).mem,
               pc := s.pc + 1, status := .running } := by
  have hApp := applyStraight_ok_eq_execInsn s i _ (safe_execInsnChecked i hs (toMach s))
  have hEq : stepAt insns s i = applyStraight s i := by
    cases i
    all_goals first
      | rfl
      | exact absurd hs (by simp [SafeInsn])
  rw [hEq, hApp]
  rfl

theorem runInsns_safe (insns : Array SBPF.Insn) (l : List SBPF.Insn)
    (hl : ∀ i ∈ l, SafeInsn i = true) (s : MachineState) (hRun : s.status = .running) :
    toMach (runInsns insns s l) = execStraight l (toMach s) ∧
    (runInsns insns s l).host = s.host ∧ (runInsns insns s l).frames = s.frames ∧
    (runInsns insns s l).status = .running ∧ (runInsns insns s l).pc = s.pc + l.length := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, hRun, rfl⟩
  | cons i is ih =>
    have hi := hl i (List.mem_cons_self ..)
    have hStep := stepAt_safe insns s i hi
    have hIs : ∀ j ∈ is, SafeInsn j = true := fun j hj => hl j (List.mem_cons_of_mem i hj)
    have hIH := ih hIs (stepAt insns s i) (by rw [hStep])
    simp only [runInsns, execStraight_cons]
    have hTM : toMach (stepAt insns s i) = execInsn i (toMach s) := by
      have hRB : (execInsn i (toMach s)).rodataBase = s.rodataBase :=
        execInsn_rodataBase i (toMach s)
      rw [hStep]
      generalize execInsn i (toMach s) = X at hRB ⊢
      cases X
      simp only at hRB
      subst hRB
      rfl
    rw [hTM] at hIH
    refine ⟨hIH.1, ?_, ?_, hIH.2.2.2.1, ?_⟩
    · rw [hIH.2.1, hStep]
    · rw [hIH.2.2.1, hStep]
    · rw [hIH.2.2.2.2, hStep]
      simp only [List.length_cons]
      omega

/-! ## Emitted move / return-store sequences are straight and trap-free -/

theorem safe_push (out : Array SBPF.Insn) (x : SBPF.Insn) (h : ∀ i ∈ out, SafeInsn i = true)
    (hx : SafeInsn x = true) : ∀ i ∈ out.push x, SafeInsn i = true := by
  intro i hi
  rcases Array.mem_push.mp hi with h1 | h1
  · exact h i h1
  · rw [h1]
    exact hx

theorem emitConst64_safe (dst : Reg) (val : UInt64) (out : Array SBPF.Insn)
    (h : ∀ i ∈ out, SafeInsn i = true) : ∀ i ∈ emitConst64 dst val out, SafeInsn i = true := by
  intro i hi
  unfold emitConst64 at hi
  split at hi
  · exact safe_push _ _ h (by simp [SafeInsn, aluOk]) i hi
  · split at hi
    · exact safe_push _ _ h (by simp [SafeInsn, aluOk]) i hi
    · exact safe_push _ _ h (by simp [SafeInsn]) i hi

theorem emitSingleLocMove_safe (dst src : Loc) (memTmp : Reg) (out : Array SBPF.Insn)
    (h : ∀ i ∈ out, SafeInsn i = true) :
    ∀ i ∈ emitSingleLocMove dst src memTmp out, SafeInsn i = true := by
  intro i hi
  cases dst
  all_goals cases src
  all_goals simp only [emitSingleLocMove] at hi
  all_goals first
    | exact safe_push _ _ h (by simp [SafeInsn, aluOk]) i hi
    | exact safe_push _ _ h (by simp [SafeInsn]) i hi
    | exact emitConst64_safe _ _ _ h i hi
    | exact h i hi
    | exact safe_push _ _ (safe_push _ _ h (by simp [SafeInsn])) (by simp [SafeInsn]) i hi
    | skip
  all_goals split at hi
  · exact safe_push _ _ h (by simp [SafeInsn]) i hi
  · exact safe_push _ _ (emitConst64_safe _ _ _ h) (by simp [SafeInsn]) i hi

theorem emitParallelLocMovesLoop_safe (fuel : Nat) :
    ∀ (pending : Array (Loc × Loc)) (cycleTmp memTmp : Reg) (acc : Array SBPF.Insn),
      (∀ i ∈ acc, SafeInsn i = true) →
      ∀ i ∈ emitParallelLocMovesLoop fuel pending cycleTmp memTmp acc, SafeInsn i = true := by
  induction fuel with
  | zero =>
    intro pending cycleTmp memTmp acc h i hi
    exact h i hi
  | succ n ih =>
    intro pending cycleTmp memTmp acc h i hi
    unfold emitParallelLocMovesLoop at hi
    split at hi
    · exact h i hi
    · split at hi
      · exact ih _ _ _ _ (emitSingleLocMove_safe _ _ _ _ h) i hi
      · refine ih _ _ _ _ (emitSingleLocMove_safe _ _ _ _ ?_) i hi
        split
        · exact safe_push _ _ h (by simp [SafeInsn, aluOk])
        · exact safe_push _ _ h (by simp [SafeInsn])
        · exact h

theorem emitParallelLocMoves_safe (moves : Array (Loc × Loc)) (c m : Reg) :
    ∀ i ∈ emitParallelLocMoves moves c m #[], SafeInsn i = true := by
  intro i hi
  exact emitParallelLocMovesLoop_safe _ _ _ _ _ (by
    intro j hj
    exact absurd hj (by simp)) i hi

theorem storeVReg_safe (alloc : AllocResult) (v : VReg) (src : Reg) :
    ∀ i ∈ storeVReg alloc v src #[], SafeInsn i = true := by
  intro i hi
  unfold storeVReg at hi
  split at hi
  · split at hi
    · exact absurd hi (by simp)
    · exact safe_push _ _ (by simp) (by simp [SafeInsn, aluOk]) i hi
  · exact safe_push _ _ (by simp) (by simp [SafeInsn]) i hi
  · exact absurd hi (by simp)

/-! ## Return-value store -/

/-- Emitted `r0 → d` move. -/
def retStore (alloc : AllocResult) (d? : Option VReg) : List SBPF.Insn :=
  match d? with
  | some d => (storeVReg alloc d Reg.r0 #[]).toList
  | none => []

/-- IR state after a host/helper call that produced `rv` and memory `mem'`. -/
def retState (irst : IRState) (d? : Option VReg) (rv : UInt64) (mem' : UInt64 → UInt8) : IRState :=
  match d? with
  | some d => (irst.setMem mem').setVReg d rv
  | none => irst.setMem mem'

theorem calleeSaved_cases (r : Reg) (h : isCalleeSavedReg r = true) :
    r = Reg.r6 ∨ r = Reg.r7 ∨ r = Reg.r8 ∨ r = Reg.r9 := by
  obtain ⟨x⟩ := r
  simp only [isCalleeSavedReg, Bool.and_eq_true, decide_eq_true_eq] at h
  have h6 : x.toNat = 6 ∨ x.toNat = 7 ∨ x.toNat = 8 ∨ x.toNat = 9 := by omega
  rcases h6 with h6 | h6 | h6 | h6
  · exact Or.inl (congrArg Reg.mk (UInt8.toNat_inj.mp h6))
  · exact Or.inr (Or.inl (congrArg Reg.mk (UInt8.toNat_inj.mp h6)))
  · exact Or.inr (Or.inr (Or.inl (congrArg Reg.mk (UInt8.toNat_inj.mp h6))))
  · exact Or.inr (Or.inr (Or.inr (congrArg Reg.mk (UInt8.toNat_inj.mp h6))))

theorem callee_to_r6_r10 (r : Reg) (h : isCalleeSavedReg r = true) :
    r = Reg.r6 ∨ r = Reg.r7 ∨ r = Reg.r8 ∨ r = Reg.r9 ∨ r = Reg.r10 := by
  rcases calleeSaved_cases r h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem callee_ne_r0 (r : Reg) (h : isCalleeSavedReg r = true) : (r == Reg.r0) = false := by
  rcases calleeSaved_cases r h with rfl | rfl | rfl | rfl
  all_goals decide

theorem retStore_refines (alloc : AllocResult) (base total : Nat) (outer : UInt64 → Prop)
    (liveAfter : List VReg) (d? : Option VReg) (irst : IRState) (ms0 mst2 : MachState)
    (rv : UInt64) (mem' : UInt64 → UInt8)
    (hMem : MemAgreeOutside (fun a => outer a ∨ inFrameSpill irst.stackPtr base total a)
      mem' mst2.mem)
    (hSpill : ∀ a, inFrameSpill irst.stackPtr base total a → mst2.mem a = ms0.mem a)
    (hSp : irst.stackPtr = ms0.regs Reg.r10) (hSp2 : mst2.regs Reg.r10 = ms0.regs Reg.r10)
    (hRo : irst.rodataBase = mst2.rodataBase)
    (nargs : Nat)
    (hCS : ∀ r, isCalleeSavedReg r = true → r ∉ argRegList.take nargs → mst2.regs r = ms0.regs r)
    (hR0 : mst2.regs Reg.r0 = rv)
    (hPre : ∀ u ∈ liveAfter, some u ≠ d? → irst.vregs u = readLoc ms0 (getLoc alloc u))
    (hValid : ∀ u ∈ liveAfter, vregLocValid base total alloc u = true)
    (hCall : ∀ u ∈ liveAfter, some u ≠ d? → locPreservedAcrossCall nargs (getLoc alloc u) = true)
    (hDst : ∀ d, d? = some d → vregLocValid base total alloc d = true ∧
      (∀ v, getLoc alloc d ≠ .imm v) ∧
      ∀ u ∈ liveAfter, u ≠ d → locsConflict (getLoc alloc d) (getLoc alloc u) = false) :
    IRRefinesMachSpill alloc base total outer liveAfter (retState irst d? rv mem')
      (execStraight (retStore alloc d?) mst2) := by
  have hLP : ∀ u ∈ liveAfter, some u ≠ d? →
      irst.vregs u = readLoc mst2 (getLoc alloc u) := by
    intro u hu hne
    rw [hPre u hu hne]
    have hPres := hCall u hu hne
    have hW := (vregLocValid_sound base total alloc u (hValid u hu)).1
    cases hloc : getLoc alloc u with
    | reg r =>
      rw [hloc] at hPres
      simp only [locPreservedAcrossCall, Bool.and_eq_true, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not] at hPres
      exact (hCS r hPres.1 hPres.2).symm
    | imm v => rfl
    | stack off =>
      rw [hloc] at hW
      have hB := (locWellFormed_sound base total).2.1 off hW
      simp only [readLoc]
      rw [hSp2]
      apply loadBytes_eq_of_mem_agree
      intro k hk
      refine (hSpill _ ?_).symm
      refine ⟨off, k, hB.2.1, hB.1, hk, ?_⟩
      rw [hSp]
  cases d? with
  | none =>
    refine ⟨hMem, ?_, hRo, fun u hu => hLP u hu (by simp)⟩
    exact hSp.trans hSp2.symm
  | some d =>
    obtain ⟨hDV, hNI, hInt⟩ := hDst d rfl
    exact storeVReg_refines_setVReg_spill alloc base total outer liveAfter d Reg.r0 rv
      (irst.setMem mem') mst2 hMem (hSp.trans hSp2.symm) hRo hR0
      (fun u hu hud => hLP u hu (by simpa using hud))
      (vregLocValid_sound base total alloc d hDV).1 hNI (fun u hu hud => hInt u hu hud)

/-! ## Argument marshaling phase -/

/-- Emitted `r1..rn ← args` parallel move sequence. -/
def argMoves (alloc : AllocResult) (args : Array VReg) : List SBPF.Insn :=
  (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]).toList

theorem argMoves_safe (alloc : AllocResult) (args : Array VReg) :
    ∀ i ∈ argMoves alloc args, SafeInsn i = true := by
  intro i hi
  exact emitParallelLocMoves_safe _ _ _ i (Array.mem_toList_iff.mp hi)

theorem retStore_safe (alloc : AllocResult) (d? : Option VReg) :
    ∀ i ∈ retStore alloc d?, SafeInsn i = true := by
  intro i hi
  cases d? with
  | none => exact absurd hi (by simp [retStore])
  | some d => exact storeVReg_safe alloc d Reg.r0 i (Array.mem_toList_iff.mp hi)

theorem argMoves_phase (alloc : AllocResult) (base total : Nat) (outer : UInt64 → Prop)
    (liveBefore : List VReg) (args : Array VReg) (insns : Array SBPF.Insn)
    (ms : MachineState) (irst : IRState) (hRun : ms.status = .running)
    (hRef : IRRefinesMachSpill alloc base total outer liveBefore irst (toMach ms))
    (hLen : args.size ≤ 7)
    (hArgsIn : ∀ a ∈ args.toList, a ∈ liveBefore ∧ vregLocValid base total alloc a = true) :
    (∀ (i : Nat) (hi : i < args.size) (r : Reg), argRegList[i]? = some r →
      (runInsns insns ms (argMoves alloc args)).regs r = irst.vregs args[i]) ∧
    (runInsns insns ms (argMoves alloc args)).mem = ms.mem ∧
    (runInsns insns ms (argMoves alloc args)).rodataBase = ms.rodataBase ∧
    (∀ r, r = Reg.r6 ∨ r = Reg.r7 ∨ r = Reg.r8 ∨ r = Reg.r9 ∨ r = Reg.r10 →
      r ∉ argRegList.take args.size →
      (runInsns insns ms (argMoves alloc args)).regs r = ms.regs r) ∧
    (runInsns insns ms (argMoves alloc args)).host = ms.host ∧
    (runInsns insns ms (argMoves alloc args)).frames = ms.frames ∧
    (runInsns insns ms (argMoves alloc args)).status = .running ∧
    (runInsns insns ms (argMoves alloc args)).pc = ms.pc + (argMoves alloc args).length := by
  have hB := runInsns_safe insns (argMoves alloc args) (argMoves_safe alloc args) ms hRun
  have hC := emitParallelLocMoves_refines_callArgs alloc base total outer liveBefore args.toList
    irst (toMach ms) hRef (by simpa using hLen) hArgsIn
  have hEq : toMach (runInsns insns ms (argMoves alloc args)) =
      execStraight (emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5
        #[]).toList (toMach ms) := hB.1
  refine ⟨?_, ?_, ?_, ?_, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2⟩
  · intro i hi r hr
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hr
    have h1 := hC.1 i (by simpa using hi)
    rw [← hEq] at h1
    rw [← hget]
    simpa [argRegList, toMach] using h1
  · have h2 := hC.2.1
    rw [← hEq] at h2
    exact h2
  · have h3 := hC.2.2.1
    rw [← hEq] at h3
    exact h3
  · intro r hr hNotArg
    have h4 := hC.2.2.2 r hr (by simpa using hNotArg)
    rw [← hEq] at h4
    exact h4

/-! ## Checker pieces -/

/-- Aligned user-stack base of the function. -/
def callBase (fc : FuncCert) : Nat := alignedBaseStack fc.func.stackAllocBytes

/-- Total frame bytes of the function. -/
def callTotal (fc : FuncCert) : Nat := fc.alloc.totalStackBytes

/-- Every live-after vreg is allocated and survives a call (callee-saved, spilled, immediate). -/
def liveOkB (nargs : Nat) (alloc : AllocResult) (base total : Nat) (liveAfter : List VReg)
    (d? : Option VReg) : Bool :=
  liveAfter.all fun u =>
    vregLocValid base total alloc u && (some u == d? || locPreservedAcrossCall nargs (getLoc alloc u))

/-- Destination allocated, never rematerialized, and non-interfering with live-after vregs. -/
def dstOkB (alloc : AllocResult) (base total : Nat) (liveAfter : List VReg)
    (d? : Option VReg) : Bool :=
  match d? with
  | none => true
  | some d =>
    vregLocValid base total alloc d &&
    (match getLoc alloc d with
     | .imm _ => false
     | _ => true) &&
    liveAfter.all fun u => u == d || !locsConflict (getLoc alloc d) (getLoc alloc u)

theorem liveOkB_sound (nargs : Nat) (alloc : AllocResult) (base total : Nat) (liveAfter : List VReg)
    (d? : Option VReg) (h : liveOkB nargs alloc base total liveAfter d? = true) :
    (∀ u ∈ liveAfter, vregLocValid base total alloc u = true) ∧
    (∀ u ∈ liveAfter, some u ≠ d? → locPreservedAcrossCall nargs (getLoc alloc u) = true) := by
  unfold liveOkB at h
  rw [List.all_eq_true] at h
  refine ⟨fun u hu => (Bool.and_eq_true_iff.mp (h u hu)).1, fun u hu hne => ?_⟩
  have h2 := (Bool.and_eq_true_iff.mp (h u hu)).2
  rcases Bool.or_eq_true_iff.mp h2 with h3 | h3
  · exact absurd (beq_iff_eq.mp h3) hne
  · exact h3

theorem dstOkB_sound (alloc : AllocResult) (base total : Nat) (liveAfter : List VReg)
    (d? : Option VReg) (h : dstOkB alloc base total liveAfter d? = true) :
    ∀ d, d? = some d → vregLocValid base total alloc d = true ∧
      (∀ v, getLoc alloc d ≠ .imm v) ∧
      ∀ u ∈ liveAfter, u ≠ d → locsConflict (getLoc alloc d) (getLoc alloc u) = false := by
  intro d hd
  subst hd
  unfold dstOkB at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨hV, hI⟩, hC⟩ := h
  refine ⟨hV, fun v hv => ?_, fun u hu hne => ?_⟩
  · rw [hv] at hI
    exact absurd hI (by simp)
  · rcases hC u hu with h1 | h1
    · exact absurd h1 hne
    · exact h1

theorem used_mem_liveBefore (s : Stmt) (liveAfter : List VReg) (u : VReg)
    (hu : u ∈ s.usedRegs.toList) : u ∈ liveBeforeStmt s liveAfter := by
  unfold liveBeforeStmt
  by_cases hDef : u ∈ s.defRegs
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu, by simp [hDef]⟩)
  · by_cases hIn : liveAfter.contains u
    · exact List.mem_append_left _ (List.mem_filter.mpr
        ⟨List.contains_iff_mem.mp hIn, by simp [hDef]⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu, by
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
        exact Or.inl hIn⟩)

theorem liveAfter_mem_liveBefore (s : Stmt) (liveAfter : List VReg) (u : VReg)
    (hu : u ∈ liveAfter) (hne : u ∉ s.defRegs) : u ∈ liveBeforeStmt s liveAfter := by
  unfold liveBeforeStmt
  exact List.mem_append_left _ (List.mem_filter.mpr ⟨hu, by simp [hne]⟩)

/-! ## `emitStmt` bridge -/

theorem forLoop_push (f : Nat → Loc × Loc) (l : List Nat) (acc : Array (Loc × Loc)) :
    (forIn (m := Id) l acc (fun i r => pure (ForInStep.yield (r.push (f i))))) =
    acc ++ (l.map f).toArray := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    show forIn xs (acc.push (f x)) _ = _
    rw [ih]
    simp

theorem movesLoop (alloc : AllocResult) (args : Array VReg) :
    callArgMoves alloc args = callArgMoveArray alloc args.toList := by
  unfold callArgMoves
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  show forIn _ _ _ = _
  rw [forLoop_push (fun i => (Loc.reg argRegList.toArray[i]!, getLoc alloc args[i]!))]
  apply Array.ext_getElem?
  intro i
  simp [callArgMoveArray]
  by_cases h : i < min args.size 7
  · have h7 : i < argRegList.length := Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)
    have hA : i < args.size := by omega
    have hz : (argRegList.zip args.toList)[i]? = some (argRegList[i], args[i]) := by
      rw [List.getElem?_eq_some_iff]
      refine ⟨?_, ?_⟩
      · rw [List.length_zip, Array.length_toList]
        exact Nat.lt_min.mpr ⟨h7, hA⟩
      · simp
    rw [hz, List.getElem?_range' (by omega)]
    simp [getElem!_pos, hA, h7]
  · have h1 : (List.range' 0 (min args.size 7))[i]? = none := by
      rw [List.getElem?_eq_none_iff]
      simp
      omega
    have h2 : (argRegList.zip args.toList)[i]? = none := by
      rw [List.getElem?_eq_none_iff, List.length_zip, Array.length_toList]
      show min 7 args.size ≤ i
      omega
    rw [h1, h2]
    rfl

theorem storeVReg_append (alloc : AllocResult) (v : VReg) (src : Reg) (o : Array SBPF.Insn) :
    storeVReg alloc v src o = o ++ storeVReg alloc v src #[] := by
  unfold storeVReg
  split
  · split
    · simp
    · simp
  · simp
  · simp

/-- `emitStmt` of a syscall from an empty buffer is exactly the argument moves, the
    `callSyscall`, then the return-value store. -/
theorem emitStmt_syscall_eq (f : Func) (alloc : AllocResult) (d? : Option VReg) (sym : String)
    (args : Array VReg) (c : Nat) :
    (emitStmt f alloc (.syscall d? sym args) c #[]).1 =
      emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]
        ++ #[.callSyscall sym] ++ (retStore alloc d?).toArray := by
  unfold emitStmt emitStmtWith
  dsimp only
  rw [movesLoop]
  generalize emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[] = X
  cases d? with
  | none => simp [retStore]
  | some d =>
    dsimp only
    rw [storeVReg_append alloc d Reg.r0 (X.push _)]
    simp [retStore]

/-- `emitStmt` of a local call from an empty buffer is exactly the argument moves, the
    `callLocal`, then the return-value store. -/
theorem emitStmt_call_eq (f : Func) (alloc : AllocResult) (d? : Option VReg) (tgt : String)
    (args : Array VReg) (c : Nat) :
    (emitStmt f alloc (.call d? tgt args) c #[]).1 =
      emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[]
        ++ #[.callLocal tgt] ++ (retStore alloc d?).toArray := by
  unfold emitStmt emitStmtWith
  dsimp only
  rw [movesLoop]
  generalize emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[] = X
  cases d? with
  | none => simp [retStore]
  | some d =>
    dsimp only
    rw [storeVReg_append alloc d Reg.r0 (X.push _)]
    simp [retStore]

/-- The `emitStmt` syscall sequence as a list is `argMoves ++ [callSyscall] ++ retStore`. -/
theorem emitStmt_syscall_toList (f : Func) (alloc : AllocResult) (d? : Option VReg)
    (sym : String) (args : Array VReg) (c : Nat) :
    (emitStmt f alloc (.syscall d? sym args) c #[]).1.toList =
      argMoves alloc args ++ [.callSyscall sym] ++ retStore alloc d? := by
  rw [emitStmt_syscall_eq]
  simp [argMoves]

theorem emitStmt_call_toList (f : Func) (alloc : AllocResult) (d? : Option VReg)
    (tgt : String) (args : Array VReg) (c : Nat) :
    (emitStmt f alloc (.call d? tgt args) c #[]).1.toList =
      argMoves alloc args ++ [.callLocal tgt] ++ retStore alloc d? := by
  rw [emitStmt_call_eq]
  simp [argMoves]

/-! ## Syscall simulation -/

/-- Host noninterference: the call's result value and final host are independent of the
    memory difference between the IR and the machine (they differ on spill slots). This is the
    condition that fails for CPI syscalls when `cpiBaselineMem` snapshots full memory
    (`Runtime.lean`, `cpiBaselineMem`): there `cpiBaselineMem` must be `none` or must not read
    spill bytes. Pure non-CPI syscalls satisfy it from the argument/memory facts alone. -/
def HostNonInterfering
    (run : (UInt64 → UInt8) → Option (UInt64 × (UInt64 → UInt8) × Host))
    (irMem machMem : UInt64 → UInt8) (rv : UInt64) (mem' : UInt64 → UInt8) (env' : Host) : Prop :=
  run irMem = some (rv, mem', env') → ∃ mem2, run machMem = some (rv, mem2, env')

/-- Memory part: any machine result agrees with the IR memory outside `S` and leaves the
    caller's spill slots `F` untouched. -/
def SpillMemFrame (S F : UInt64 → Prop)
    (run : (UInt64 → UInt8) → Option (UInt64 × (UInt64 → UInt8) × Host))
    (irMem machMem : UInt64 → UInt8) (rv : UInt64) (mem' : UInt64 → UInt8) (env' : Host) : Prop :=
  run irMem = some (rv, mem', env') → ∀ mem2, run machMem = some (rv, mem2, env') →
    MemAgreeOutside S mem' mem2 ∧ ∀ a, F a → mem2 a = machMem a

/-- Spill-frame hypothesis for a host call: host noninterference plus the memory frame.
    Discharged by Step 28 spill-disjointness. -/
def SpillFrame (S : UInt64 → Prop) (F : UInt64 → Prop)
    (run : (UInt64 → UInt8) → Option (UInt64 × (UInt64 → UInt8) × Host))
    (irMem machMem : UInt64 → UInt8) (rv : UInt64) (mem' : UInt64 → UInt8) (env' : Host) : Prop :=
  HostNonInterfering run irMem machMem rv mem' env' ∧
  SpillMemFrame S F run irMem machMem rv mem' env'

/-- Syscall case of `CallSimulation`. -/
def SyscallSim (fc : FuncCert) (liveAfter : List VReg) (d? : Option VReg) (sym : String)
    (args : Array VReg) : Prop :=
  emittedSyscallArity? sym = some args.size ∧
  ∀ (insns : Array SBPF.Insn) (ms : MachineState) (outer : UInt64 → Prop) (irst : IRState)
    (rv : UInt64) (mem' : UInt64 → UInt8) (env' : Host),
    ms.status = .running →
    IRRefinesMachSpill fc.alloc (callBase fc) (callTotal fc) outer
      (liveBeforeStmt (.syscall d? sym args) liveAfter) irst (toMach ms) →
    solanaSyscallSem.call sym (evalCallArgs irst args) irst.mem ms.host =
      some (rv, mem', env') →
    SpillFrame (fun a => outer a ∨ inFrameSpill irst.stackPtr (callBase fc) (callTotal fc) a)
      (inFrameSpill irst.stackPtr (callBase fc) (callTotal fc))
      (fun m => solanaSyscallSem.call sym (evalCallArgs irst args) m ms.host)
      irst.mem ms.mem rv mem' env' →
    let ms3 := runInsns insns (stepAt insns (runInsns insns ms (argMoves fc.alloc args))
      (.callSyscall sym)) (retStore fc.alloc d?)
    IRRefinesMachSpill fc.alloc (callBase fc) (callTotal fc) outer liveAfter
      (retState irst d? rv mem') (toMach ms3) ∧
    ms3.host = env' ∧ ms3.status = .running ∧ ms3.frames = ms.frames

theorem argsAgree_of_moves (irst : IRState) (args : Array VReg) (ms1 : MachineState)
    (hV : ∀ (i : Nat) (hi : i < args.size) (r : Reg), argRegList[i]? = some r →
      ms1.regs r = irst.vregs args[i]) :
    ArgsAgree args.size
      (ms1.regs Reg.r1, ms1.regs Reg.r2, ms1.regs Reg.r3, ms1.regs Reg.r4, ms1.regs Reg.r5)
      (evalCallArgs irst args) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [evalCallArgs, show 0 < args.size from by omega, ↓reduceDIte]
    exact hV 0 (by omega) Reg.r1 rfl
  · simp only [evalCallArgs, show 1 < args.size from by omega, ↓reduceDIte]
    exact hV 1 (by omega) Reg.r2 rfl
  · simp only [evalCallArgs, show 2 < args.size from by omega, ↓reduceDIte]
    exact hV 2 (by omega) Reg.r3 rfl
  · simp only [evalCallArgs, show 3 < args.size from by omega, ↓reduceDIte]
    exact hV 3 (by omega) Reg.r4 rfl
  · simp only [evalCallArgs, show 4 < args.size from by omega, ↓reduceDIte]
    exact hV 4 (by omega) Reg.r5 rfl

theorem syscallSim_of (fc : FuncCert) (liveAfter : List VReg) (d? : Option VReg) (sym : String)
    (args : Array VReg) (hAr : emittedSyscallArity? sym = some args.size)
    (hLen : args.size ≤ 5)
    (hArgsV : ∀ a ∈ args.toList, vregLocValid (callBase fc) (callTotal fc) fc.alloc a = true)
    (hLive : liveOkB args.size fc.alloc (callBase fc) (callTotal fc) liveAfter d? = true)
    (hDst : dstOkB fc.alloc (callBase fc) (callTotal fc) liveAfter d? = true) :
    SyscallSim fc liveAfter d? sym args := by
  refine ⟨hAr, ?_⟩
  intro insns ms outer irst rv mem' env' hRun hRef hIR hFrame
  obtain ⟨mem2, hM0⟩ := hFrame.1 hIR
  obtain ⟨hAgree, hSp⟩ := hFrame.2 hIR mem2 hM0
  have hM : solanaSyscallSem.call sym (evalCallArgs irst args) ms.mem ms.host =
      some (rv, mem2, env') := hM0
  have hPh := argMoves_phase fc.alloc (callBase fc) (callTotal fc) outer
    (liveBeforeStmt (.syscall d? sym args) liveAfter) args insns ms irst hRun hRef (by omega)
    (fun a ha => ⟨used_mem_liveBefore _ _ a ha, hArgsV a ha⟩)
  obtain ⟨hArgV, hMem1, hRo1, hCS1, hHost1, hFr1, hRun1, hPc1⟩ := hPh
  have hAg := solanaSyscallSem_depends_only_on_arity sym args.size hAr _ _
    (argsAgree_of_moves irst args _ hArgV) ms.mem ms.host
  have hCall : stepAt insns (runInsns insns ms (argMoves fc.alloc args)) (.callSyscall sym) =
      { (runInsns insns ms (argMoves fc.alloc args)) with
        pc := (runInsns insns ms (argMoves fc.alloc args)).pc + 1
        mem := mem2
        host := env'
        regs := fun r => if r == Reg.r0 then rv else
          (runInsns insns ms (argMoves fc.alloc args)).regs r } := by
    simp only [stepAt, callSyscall]
    rw [hMem1, hHost1, hAg, hM]
  obtain ⟨hLiveV, hLiveC⟩ := liveOkB_sound _ _ _ _ _ _ hLive
  have hDst' := dstOkB_sound _ _ _ _ _ hDst
  have hSt3 := runInsns_safe insns (retStore fc.alloc d?) (retStore_safe fc.alloc d?)
    (stepAt insns (runInsns insns ms (argMoves fc.alloc args)) (.callSyscall sym))
    (by
      rw [hCall]
      exact hRun1)
  refine ⟨?_, ?_, hSt3.2.2.2.1, ?_⟩
  · rw [hSt3.1]
    refine retStore_refines fc.alloc (callBase fc) (callTotal fc) outer liveAfter d? irst
      (toMach ms) _ rv mem' ?_ ?_ hRef.sp_eq ?_ ?_ args.size ?_ ?_ ?_ hLiveV hLiveC hDst'
    · rw [hCall]
      exact hAgree
    · intro a ha
      rw [hCall]
      exact hSp a ha
    · rw [hCall]
      simp only [toMach, show (Reg.r10 == Reg.r0) = false from by decide, Bool.false_eq_true,
        ↓reduceIte]
      exact hCS1 Reg.r10 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        (fun h => absurd (List.mem_of_mem_take h) (by decide))
    · rw [hCall]
      exact hRef.rodata_eq.trans hRo1.symm
    · intro r hr hNotArg
      rw [hCall]
      simp only [toMach, callee_ne_r0 r hr, Bool.false_eq_true, ↓reduceIte]
      exact hCS1 r (callee_to_r6_r10 r hr) hNotArg
    · rw [hCall]
      simp only [toMach, beq_self_eq_true, ↓reduceIte]
    · intro u hu hne
      exact hRef.live_eq u (liveAfter_mem_liveBefore _ _ u hu (by simpa [Stmt.defRegs, eq_comm] using hne))
  · rw [hSt3.2.1, hCall]
  · rw [hSt3.2.2.1, hCall]
    exact hFr1

/-! ## Pure non-CPI syscalls satisfy `SpillFrame` from memory facts alone

`sol_log_64_` never touches memory, so only `MemAgreeOutside S irMem machMem` is needed.
`sol_memset_` additionally needs its write range disjoint from the caller's spill slots `F`.
Neither reads `cpiBaselineMem`, so host noninterference holds unconditionally. -/

theorem log64_call (a b c d e : UInt64) (m : UInt64 → UInt8) (md : SvmMeta) :
    solanaSyscallSem.call "sol_log_64_" (a, b, c, d, e) m md =
      some (0, m, { md with logs := md.logs ++ [s!"{a} {b} {c} {d} {e}"] }) := by
  simp [solanaSyscallSem, sysLog64, SvmState.ofMemMeta, SvmState.toMeta]

theorem memset_loop_meta (dst val len : UInt64) (n : Nat) (st : SvmState) :
    (sysMemset.loop dst val len n st).toMeta = st.toMeta := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    simp only [sysMemset.loop]
    rw [ih]
    rfl

theorem memset_loop_agree (S : UInt64 → Prop) (dst val len : UInt64) (n : Nat)
    (st1 st2 : SvmState) (h : MemAgreeOutside S st1.mem st2.mem) :
    MemAgreeOutside S (sysMemset.loop dst val len n st1).mem (sysMemset.loop dst val len n st2).mem := by
  induction n generalizing st1 st2 with
  | zero => exact h
  | succ n ih =>
    simp only [sysMemset.loop]
    refine ih _ _ ?_
    intro a ha
    simp only [SvmState.writeU8]
    rw [h a ha]

/-- Addresses `sol_memset_(dst, _, len)` writes. -/
def MemsetWrites (dst len : UInt64) (a : UInt64) : Prop :=
  ∃ j : Nat, j < len.toNat ∧ a = dst + j.toUInt64

theorem memset_loop_unwritten (dst val len : UInt64) (a : UInt64) (hW : ¬ MemsetWrites dst len a)
    (n : Nat) (hn : n ≤ len.toNat) (st : SvmState) :
    (sysMemset.loop dst val len n st).mem a = st.mem a := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    simp only [sysMemset.loop]
    rw [ih (by omega)]
    simp only [SvmState.writeU8]
    have hne : (a == dst + (len.toNat - (n + 1)).toUInt64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      exact hW ⟨len.toNat - (n + 1), by omega, h⟩
    simp [hne]

theorem memset_call (dst val len a4 a5 : UInt64) (m : UInt64 → UInt8) (md : SvmMeta) :
    solanaSyscallSem.call "sol_memset_" (dst, val, len, a4, a5) m md =
      if dst == 0 && len != 0 then none else
      some (0, (sysMemset.loop dst val len len.toNat (SvmState.ofMemMeta m md)).mem, md) := by
  have hM := memset_loop_meta dst val len len.toNat (SvmState.ofMemMeta m md)
  by_cases hc : (dst == 0 && len != 0) = true
  · have hp : dst = 0 ∧ ¬ len = 0 := by simpa using hc
    simp [solanaSyscallSem, sysMemset_eq_loop, hp.1, hp.2]
  · simp only [solanaSyscallSem, sysMemset_eq_loop, hc]
    simp only [Bool.false_eq_true, ite_false]
    rw [hM]
    simp [SvmState.toMeta_ofMemMeta]

theorem memset_spillFrame (S F : UInt64 → Prop) (dst val len a4 a5 : UInt64) (md : SvmMeta)
    (irMem machMem : UInt64 → UInt8) (rv : UInt64) (mem' : UInt64 → UInt8)
    (env' : Host)
    (hAgree : MemAgreeOutside S irMem machMem)
    (hDisj : ∀ a, F a → ¬ MemsetWrites dst len a) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_memset_" (dst, val, len, a4, a5) m md)
      irMem machMem rv mem' env' := by
  by_cases hc : (dst == 0 && len != 0) = true
  · simp only [SpillFrame, HostNonInterfering, SpillMemFrame, memset_call, hc, ite_true]
    exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  · simp only [SpillFrame, HostNonInterfering, SpillMemFrame, memset_call, hc,
      Bool.false_eq_true, ite_false]
    refine ⟨fun h => ?_, fun h m2 h2 => ?_⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, rfl⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h h2
      obtain ⟨_, rfl, _⟩ := h
      obtain ⟨_, rfl, _⟩ := h2
      refine ⟨memset_loop_agree S dst val len _ _ _ hAgree, fun a ha => ?_⟩
      exact memset_loop_unwritten dst val len a (hDisj a ha) _ (Nat.le_refl _) _

theorem log64_spillFrame (S F : UInt64 → Prop) (a b c d e : UInt64) (md : SvmMeta)
    (irMem machMem : UInt64 → UInt8) (rv : UInt64) (mem' : UInt64 → UInt8)
    (env' : Host)
    (hAgree : MemAgreeOutside S irMem machMem) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_log_64_" (a, b, c, d, e) m md)
      irMem machMem rv mem' env' := by
  simp only [SpillFrame, HostNonInterfering, SpillMemFrame, log64_call]
  refine ⟨fun h => ?_, fun h m2 h2 => ?_⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at h h2
  obtain ⟨_, rfl, _⟩ := h
  obtain ⟨_, rfl, _⟩ := h2
  exact ⟨hAgree, fun a _ => rfl⟩

/-! ## Local helper call simulation -/

/-- Frame pushed by the emitted `callLocal`: `r6..r10` as the argument moves left them, and the
    return PC. -/
def pushedFrame (ms : MachineState) (retPc : Nat) : CallFrame :=
  { r6 := ms.regs Reg.r6, r7 := ms.regs Reg.r7, r8 := ms.regs Reg.r8, r9 := ms.regs Reg.r9,
    r10 := ms.regs Reg.r10, retPc := retPc }

/-- Local-call case of `CallSimulation`. The callee's run is the explicit assumption `hExit`:
    some run of the callee reaches its `exit` with the pushed frame still on top, the IR
    result in `r0`, host `env'`, memory agreeing with the IR outside spills, and the caller's
    spill slots untouched. -/
def LocalCallSim (p : Program) (fc : FuncCert) (liveAfter : List VReg) (d? : Option VReg)
    (tgt : String) (args : Array VReg) : Prop :=
  (∃ hf, findHelper? p.helpers.toList tgt = some hf ∧ args.size = hf.params.size) ∧
  args.size ≤ 7 ∧
  ∀ (insns : Array SBPF.Insn) (ms : MachineState) (outer postOuter : UInt64 → Prop)
    (irst : IRState) (hf : Func) (rv : UInt64) (mem' : UInt64 → UInt8) (env' : Host)
    (fuel tpc : Nat),
    ms.status = .running →
    ms.frames.length + 1 < maxCallDepth →
    findLabelIdx insns tgt = some tpc →
    findHelper? p.helpers.toList tgt = some hf →
    IRRefinesMachSpill fc.alloc (callBase fc) (callTotal fc) outer
      (liveBeforeStmt (.call d? tgt args) liveAfter) irst (toMach ms) →
    evalIRProgBlocks p solanaSyscallSem hf fuel 0
      (initFuncIRState hf (args.toList.map irst.vregs) irst.mem (irst.stackPtr + 4096)
        irst.rodataBase irst.rodataBytes) ms.host = .halted rv mem' env' →
    let ms1 := stepAt insns (runInsns insns ms (argMoves fc.alloc args)) (.callLocal tgt)
    (ms1.pc = tpc ∧ ms1.status = .running ∧ ms1.regs Reg.r10 = irst.stackPtr + 4096 ∧
      ms1.mem = ms.mem ∧ ms1.host = ms.host ∧ ms1.rodataBase = ms.rodataBase ∧
      ms1.frames = pushedFrame (runInsns insns ms (argMoves fc.alloc args))
        (ms.pc + (argMoves fc.alloc args).length + 1) :: ms.frames ∧
      ∀ (i : Nat) (hi : i < args.size) (r : Reg), argRegList[i]? = some r →
        ms1.regs r = irst.vregs args[i]) ∧
    ∀ (n : Nat),
      (machineRun insns p.rodata n ms1).status = .running →
      insns[(machineRun insns p.rodata n ms1).pc]? = some .exit →
      (machineRun insns p.rodata n ms1).frames = ms1.frames →
      (machineRun insns p.rodata n ms1).regs Reg.r0 = rv →
      (machineRun insns p.rodata n ms1).host = env' →
      (machineRun insns p.rodata n ms1).rodataBase = ms.rodataBase →
      MemAgreeOutside (fun a => postOuter a ∨
        inFrameSpill irst.stackPtr (callBase fc) (callTotal fc) a) mem'
        (machineRun insns p.rodata n ms1).mem →
      (∀ a, inFrameSpill irst.stackPtr (callBase fc) (callTotal fc) a →
        (machineRun insns p.rodata n ms1).mem a = ms.mem a) →
      let ms3 := runInsns insns (stepAt insns (machineRun insns p.rodata n ms1) .exit)
        (retStore fc.alloc d?)
      IRRefinesMachSpill fc.alloc (callBase fc) (callTotal fc)
        postOuter liveAfter (retState irst d? rv mem') (toMach ms3) ∧
      ms3.frames = ms.frames ∧ ms3.host = env' ∧ ms3.status = .running

/-- The argument moves and the `call` of a local call enter the callee. This half of
    `LocalCallSim` needs no result of the callee's run. -/
theorem localCall_entry (fc : FuncCert) (liveAfter : List VReg) (d? : Option VReg)
    (tgt : String) (args : Array VReg) (hLen : args.size ≤ 7)
    (hArgsV : ∀ a ∈ args.toList, vregLocValid (callBase fc) (callTotal fc) fc.alloc a = true)
    (insns : Array SBPF.Insn) (ms : MachineState) (outer : UInt64 → Prop) (irst : IRState)
    (tpc : Nat) (hRun : ms.status = .running) (hDepth : ms.frames.length + 1 < maxCallDepth)
    (hLab : findLabelIdx insns tgt = some tpc)
    (hRef : IRRefinesMachSpill fc.alloc (callBase fc) (callTotal fc) outer
      (liveBeforeStmt (.call d? tgt args) liveAfter) irst (toMach ms)) :
    let ms1 := stepAt insns (runInsns insns ms (argMoves fc.alloc args)) (.callLocal tgt)
    ms1.pc = tpc ∧ ms1.status = .running ∧ ms1.regs Reg.r10 = irst.stackPtr + 4096 ∧
      ms1.mem = ms.mem ∧ ms1.host = ms.host ∧ ms1.rodataBase = ms.rodataBase ∧
      ms1.frames = pushedFrame (runInsns insns ms (argMoves fc.alloc args))
        (ms.pc + (argMoves fc.alloc args).length + 1) :: ms.frames ∧
      ∀ (i : Nat) (hi : i < args.size) (r : Reg), argRegList[i]? = some r →
        ms1.regs r = irst.vregs args[i] := by
  have hPh := argMoves_phase fc.alloc (callBase fc) (callTotal fc) outer
    (liveBeforeStmt (.call d? tgt args) liveAfter) args insns ms irst hRun hRef hLen
    (fun a ha => ⟨used_mem_liveBefore _ _ a ha, hArgsV a ha⟩)
  obtain ⟨hArgV, hMem1, hRo1, hCS1, hHost1, hFr1, hRun1, hPc1⟩ := hPh
  have hNot : ¬ ((runInsns insns ms (argMoves fc.alloc args)).frames.length + 1 ≥ maxCallDepth) := by
    rw [hFr1]
    omega
  have hCall : stepAt insns (runInsns insns ms (argMoves fc.alloc args)) (.callLocal tgt) =
      pushFrame (runInsns insns ms (argMoves fc.alloc args))
        ((runInsns insns ms (argMoves fc.alloc args)).pc + 1) tpc := by
    simp only [stepAt, hNot, ↓reduceIte, hLab]
  have hR10 := hCS1 Reg.r10 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    (fun h => absurd (List.mem_of_mem_take h) (by decide))
  have hFrM : (stepAt insns (runInsns insns ms (argMoves fc.alloc args)) (.callLocal tgt)).frames =
      pushedFrame (runInsns insns ms (argMoves fc.alloc args))
        (ms.pc + (argMoves fc.alloc args).length + 1) :: ms.frames := by
    rw [hCall]
    simp only [pushFrame, pushedFrame, hFr1, hPc1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hCall]
    rfl
  · rw [hCall]
    exact hRun1
  · rw [hCall]
    simp only [pushFrame, beq_self_eq_true, ↓reduceIte]
    rw [hR10, hRef.sp_eq]
    rfl
  · rw [hCall]
    exact hMem1
  · rw [hCall]
    exact hHost1
  · rw [hCall]
    exact hRo1
  · exact hFrM
  · intro i hi r hr
    rw [hCall]
    have hr10 : (r == Reg.r10) = false := by
      have hmem : r ∈ argRegList := List.mem_of_getElem? hr
      simp only [argRegList, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide
    simp only [pushFrame, hr10, Bool.false_eq_true, ↓reduceIte]
    exact hArgV i hi r hr
theorem localCallSim_of (p : Program) (fc : FuncCert) (liveAfter : List VReg) (d? : Option VReg)
    (tgt : String) (args : Array VReg) (hf0 : Func)
    (hFind : findHelper? p.helpers.toList tgt = some hf0) (hAr : args.size = hf0.params.size)
    (hLen : args.size ≤ 7)
    (hArgsV : ∀ a ∈ args.toList, vregLocValid (callBase fc) (callTotal fc) fc.alloc a = true)
    (hLive : liveOkB args.size fc.alloc (callBase fc) (callTotal fc) liveAfter d? = true)
    (hDst : dstOkB fc.alloc (callBase fc) (callTotal fc) liveAfter d? = true) :
    LocalCallSim p fc liveAfter d? tgt args := by
  refine ⟨⟨hf0, hFind, hAr⟩, hLen, ?_⟩
  intro insns ms outer postOuter irst hf rv mem' env' fuel tpc hRun hDepth hLab _ hRef _
  have hPh := argMoves_phase fc.alloc (callBase fc) (callTotal fc) outer
    (liveBeforeStmt (.call d? tgt args) liveAfter) args insns ms irst hRun hRef hLen
    (fun a ha => ⟨used_mem_liveBefore _ _ a ha, hArgsV a ha⟩)
  obtain ⟨hArgV, hMem1, hRo1, hCS1, hHost1, hFr1, hRun1, hPc1⟩ := hPh
  have hNot : ¬ ((runInsns insns ms (argMoves fc.alloc args)).frames.length + 1 ≥ maxCallDepth) := by
    rw [hFr1]
    omega
  have hCall : stepAt insns (runInsns insns ms (argMoves fc.alloc args)) (.callLocal tgt) =
      pushFrame (runInsns insns ms (argMoves fc.alloc args))
        ((runInsns insns ms (argMoves fc.alloc args)).pc + 1) tpc := by
    simp only [stepAt, hNot, ↓reduceIte, hLab]
  obtain ⟨hLiveV, hLiveC⟩ := liveOkB_sound _ _ _ _ _ _ hLive
  have hDst' := dstOkB_sound _ _ _ _ _ hDst
  have hR10 := hCS1 Reg.r10 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    (fun h => absurd (List.mem_of_mem_take h) (by decide))
  have hFrM : (stepAt insns (runInsns insns ms (argMoves fc.alloc args)) (.callLocal tgt)).frames =
      pushedFrame (runInsns insns ms (argMoves fc.alloc args))
        (ms.pc + (argMoves fc.alloc args).length + 1) :: ms.frames := by
    rw [hCall]
    simp only [pushFrame, pushedFrame, hFr1, hPc1]
  refine ⟨localCall_entry fc liveAfter d? tgt args hLen hArgsV insns ms outer irst tpc
    hRun hDepth hLab hRef, ?_⟩
  · intro n hSt hExit hFr hR0 hHost hRo hMemC hSpill
    generalize machineRun insns p.rodata n
      (stepAt insns (runInsns insns ms (argMoves fc.alloc args)) (.callLocal tgt)) = sC
      at hSt hExit hFr hR0 hHost hRo hMemC hSpill ⊢
    have hExitEq : stepAt insns sC .exit =
        popFrame sC (pushedFrame (runInsns insns ms (argMoves fc.alloc args))
          (ms.pc + (argMoves fc.alloc args).length + 1)) ms.frames := by
      simp only [stepAt]
      rw [hFr, hFrM]
    have hSt3 := runInsns_safe insns (retStore fc.alloc d?) (retStore_safe fc.alloc d?)
      (stepAt insns sC .exit) (by
        rw [hExitEq]
        exact hSt)
    refine ⟨?_, ?_, ?_, hSt3.2.2.2.1⟩
    · rw [hSt3.1]
      refine retStore_refines fc.alloc (callBase fc) (callTotal fc)
        postOuter liveAfter d? irst (toMach ms) _ rv mem'
        ?_ ?_ hRef.sp_eq ?_ ?_ args.size ?_ ?_ ?_ hLiveV hLiveC hDst'
      · rw [hExitEq]
        exact hMemC
      · intro a ha
        rw [hExitEq]
        exact hSpill a ha
      · rw [hExitEq]
        simp (config := {decide := true}) [toMach, popFrame, pushedFrame, hR10]
      · rw [hExitEq]
        exact hRef.rodata_eq.trans hRo.symm
      · intro r hr hNotArg
        rw [hExitEq]
        have hKeep := hCS1 r (callee_to_r6_r10 r hr) hNotArg
        rcases calleeSaved_cases r hr with rfl | rfl | rfl | rfl
        all_goals simpa (config := {decide := true}) [toMach, popFrame, pushedFrame] using hKeep
      · rw [hExitEq]
        simp (config := {decide := true}) [toMach, popFrame, hR0]
      · intro u hu hne
        exact hRef.live_eq u (liveAfter_mem_liveBefore _ _ u hu (by simpa [Stmt.defRegs, eq_comm] using hne))
    · rw [hSt3.2.2.1, hExitEq]
      rfl
    · rw [hSt3.2.1, hExitEq]
      exact hHost

local instance : LawfulBEq Loc := locLawfulBEq

/-! ## Storing the two results -/

/-- The IR state after the callee ended with `tag` and `word` over the memory `mem'`. -/
def tagWordState (irst : IRState) (t w : VReg) (tag word : UInt64) (mem' : UInt64 → UInt8) :
    IRState :=
  ((irst.setMem mem').setVReg t tag).setVReg w word

/-- The emitted stores of `r0` to `t` and of `r1` to `w`. -/
def tagWordStore (alloc : AllocResult) (t w : VReg) : List SBPF.Insn :=
  if getLoc alloc t == .reg Reg.r1 then
    (storeVReg alloc w Reg.r1 #[]).toList ++ (storeVReg alloc t Reg.r0 #[]).toList
  else
    (storeVReg alloc t Reg.r0 #[]).toList ++ (storeVReg alloc w Reg.r1 #[]).toList

theorem tagWordStore_safe (alloc : AllocResult) (t w : VReg) :
    ∀ i ∈ tagWordStore alloc t w, SafeInsn i = true := by
  intro i hi
  unfold tagWordStore at hi
  split at hi
  all_goals
    rcases List.mem_append.mp hi with h | h
    all_goals exact storeVReg_safe _ _ _ i (Array.mem_toList_iff.mp h)

theorem emitStmt_callTagWord_toList (f : Func) (alloc : AllocResult) (t w : VReg) (tgt : String)
    (args : Array VReg) (c : Nat) :
    (emitStmt f alloc (.callTagWord t w tgt args) c #[]).1.toList =
      argMoves alloc args ++ [.callLocal tgt] ++ tagWordStore alloc t w := by
  unfold emitStmt emitStmtWith tagWordStore
  dsimp only
  rw [movesLoop]
  unfold argMoves
  generalize emitParallelLocMoves (callArgMoveArray alloc args.toList) Reg.r0 Reg.r5 #[] = X
  split
  · rw [storeVReg_append alloc t Reg.r0 (storeVReg _ _ _ _), storeVReg_append alloc w Reg.r1 (X.push _)]
    simp
  · rw [storeVReg_append alloc w Reg.r1 (storeVReg _ _ _ _), storeVReg_append alloc t Reg.r0 (X.push _)]
    simp

/-- A store to a location that is not `r` leaves `r` alone. -/
theorem storeVReg_keeps (alloc : AllocResult) (d : VReg) (src r : Reg) (mst : MachState)
    (hNot : getLoc alloc d ≠ .reg r) :
    (execStraight (storeVReg alloc d src #[]).toList mst).regs r = mst.regs r := by
  cases hloc : getLoc alloc d with
  | reg x =>
    have hx : r ≠ x := fun h => hNot (by rw [hloc, h])
    by_cases h : x = src
    · simp [storeVReg, hloc, h, execStraight_nil]
    · simp [storeVReg, hloc, h, execStraight_cons, execStraight_nil, execInsn, MachState.setReg, hx]
  | stack off => simp [storeVReg, hloc, execStraight_cons, execStraight_nil, execInsn, MachState.setMem]
  | imm v => simp [storeVReg, hloc, execStraight_nil]

private theorem setVReg_comm (st : IRState) (a b : VReg) (x y : UInt64) (h : a ≠ b) :
    (st.setVReg a x).setVReg b y = (st.setVReg b y).setVReg a x := by
  simp only [IRState.setVReg, IRState.mk.injEq, and_true]
  funext v
  by_cases hb : v = b
  · subst hb
    simp [Ne.symm h]
  · simp [hb]

/-- Two stores one after the other, the first of which leaves the second source alone. -/
private theorem twoStores (alloc : AllocResult) (base total : Nat) (outer : UInt64 → Prop)
    (liveAfter : List VReg) (d1 d2 : VReg) (src1 src2 : Reg) (v1 v2 : UInt64) (irst : IRState)
    (mst : MachState)
    (hMem : MemAgreeOutside (fun a => outer a ∨ inFrameSpill irst.stackPtr base total a)
      irst.mem mst.mem)
    (hSp : irst.stackPtr = mst.regs Reg.r10) (hRo : irst.rodataBase = mst.rodataBase)
    (h1 : mst.regs src1 = v1) (h2 : mst.regs src2 = v2)
    (hKeep : getLoc alloc d1 ≠ .reg src2)
    (hLive : ∀ u ∈ liveAfter, u ≠ d1 → u ≠ d2 → irst.vregs u = readLoc mst (getLoc alloc u))
    (hW1 : locWellFormed base total (getLoc alloc d1) = true)
    (hW2 : locWellFormed base total (getLoc alloc d2) = true)
    (hI1 : ∀ v, getLoc alloc d1 ≠ .imm v) (hI2 : ∀ v, getLoc alloc d2 ≠ .imm v)
    (hC1 : ∀ u ∈ liveAfter, u ≠ d1 → locsConflict (getLoc alloc d1) (getLoc alloc u) = false)
    (hC2 : ∀ u ∈ liveAfter, u ≠ d2 → locsConflict (getLoc alloc d2) (getLoc alloc u) = false) :
    IRRefinesMachSpill alloc base total outer liveAfter ((irst.setVReg d1 v1).setVReg d2 v2)
      (execStraight ((storeVReg alloc d1 src1 #[]).toList ++ (storeVReg alloc d2 src2 #[]).toList)
        mst) := by
  have hFirst := storeVReg_refines_setVReg_spill alloc base total outer
    (liveAfter.filter (· != d2)) d1 src1 v1 irst mst hMem hSp hRo h1
    (fun u hu hud => by
      obtain ⟨hu', hu2⟩ := List.mem_filter.mp hu
      exact hLive u hu' hud (by simpa using hu2))
    hW1 hI1 (fun u hu hud => hC1 u (List.mem_filter.mp hu).1 hud)
  rw [execStraight_append]
  refine storeVReg_refines_setVReg_spill alloc base total outer liveAfter d2 src2 v2
    (irst.setVReg d1 v1) _ hFirst.mem_agree hFirst.sp_eq hFirst.rodata_eq
    ((storeVReg_keeps alloc d1 src1 src2 mst hKeep).trans h2)
    (fun u hu hud => hFirst.live_eq u (List.mem_filter.mpr ⟨hu, by simpa using hud⟩))
    hW2 hI2 hC2

/-- The callee's two results are in `r0` and `r1`, and every value that stays live is where it was:
    the two stores give the state after the call. -/
theorem tagWordStore_refines (alloc : AllocResult) (base total : Nat) (outer : UInt64 → Prop)
    (liveAfter : List VReg) (t w : VReg) (irst : IRState) (mst : MachState) (tag word : UInt64)
    (mem' : UInt64 → UInt8) (hne : t ≠ w)
    (hMem : MemAgreeOutside (fun a => outer a ∨ inFrameSpill irst.stackPtr base total a)
      mem' mst.mem)
    (hSp : irst.stackPtr = mst.regs Reg.r10) (hRo : irst.rodataBase = mst.rodataBase)
    (h0 : mst.regs Reg.r0 = tag) (h1 : mst.regs Reg.r1 = word)
    (hLive : ∀ u ∈ liveAfter, u ≠ t → u ≠ w → irst.vregs u = readLoc mst (getLoc alloc u))
    (hWt : locWellFormed base total (getLoc alloc t) = true)
    (hWw : locWellFormed base total (getLoc alloc w) = true)
    (hIt : ∀ v, getLoc alloc t ≠ .imm v) (hIw : ∀ v, getLoc alloc w ≠ .imm v)
    (hCt : ∀ u ∈ liveAfter, u ≠ t → locsConflict (getLoc alloc t) (getLoc alloc u) = false)
    (hCw : ∀ u ∈ liveAfter, u ≠ w → locsConflict (getLoc alloc w) (getLoc alloc u) = false) :
    IRRefinesMachSpill alloc base total outer liveAfter (tagWordState irst t w tag word mem')
      (execStraight (tagWordStore alloc t w) mst) := by
  unfold tagWordState tagWordStore
  split
  · rename_i ht
    have ht' : getLoc alloc t = .reg Reg.r1 := eq_of_beq ht
    have hw0 : getLoc alloc w ≠ .reg Reg.r0 := by
      intro h
      rw [h] at hWw
      exact absurd hWw (by simp only [locWellFormed]; decide)
    rw [setVReg_comm _ t w tag word hne]
    exact twoStores alloc base total outer liveAfter w t Reg.r1 Reg.r0 word tag (irst.setMem mem')
      mst hMem hSp hRo h1 h0 hw0 (fun u hu a b => hLive u hu b a) hWw hWt hIw hIt
      hCw hCt
  · rename_i ht
    have ht' : getLoc alloc t ≠ .reg Reg.r1 := fun h => ht (by rw [h]; rfl)
    exact twoStores alloc base total outer liveAfter t w Reg.r0 Reg.r1 tag word (irst.setMem mem')
      mst hMem hSp hRo h0 h1 ht' hLive hWt hWw hIt hIw hCt hCw

/-! ## The call -/

/-- `LocalCallSim` for a callee that ends with a tag and a word: the callee's `exit` is reached with
    the tag in `r0` and the word in `r1`. -/
def LocalTagWordCallSim (p : Program) (fc : FuncCert) (liveAfter : List VReg) (t w : VReg)
    (tgt : String) (args : Array VReg) : Prop :=
  (∃ hf, findHelper? p.helpers.toList tgt = some hf ∧ args.size = hf.params.size) ∧
  args.size ≤ 7 ∧
  ∀ (insns : Array SBPF.Insn) (ms : MachineState) (outer postOuter : UInt64 → Prop)
    (irst : IRState) (hf : Func) (tag word : UInt64) (mem' : UInt64 → UInt8) (env' : Host)
    (fuel tpc : Nat),
    ms.status = .running →
    ms.frames.length + 1 < maxCallDepth →
    findLabelIdx insns tgt = some tpc →
    findHelper? p.helpers.toList tgt = some hf →
    IRRefinesMachSpill fc.alloc (callBase fc) (callTotal fc) outer
      (liveBeforeStmt (.callTagWord t w tgt args) liveAfter) irst (toMach ms) →
    evalIRProgBlocks p solanaSyscallSem hf fuel 0
      (initFuncIRState hf (args.toList.map irst.vregs) irst.mem (irst.stackPtr + 4096)
        irst.rodataBase irst.rodataBytes) ms.host = .haltedTagWord tag word mem' env' →
    let ms1 := stepAt insns (runInsns insns ms (argMoves fc.alloc args)) (.callLocal tgt)
    (ms1.pc = tpc ∧ ms1.status = .running ∧ ms1.regs Reg.r10 = irst.stackPtr + 4096 ∧
      ms1.mem = ms.mem ∧ ms1.host = ms.host ∧ ms1.rodataBase = ms.rodataBase ∧
      ms1.frames = pushedFrame (runInsns insns ms (argMoves fc.alloc args))
        (ms.pc + (argMoves fc.alloc args).length + 1) :: ms.frames ∧
      ∀ (i : Nat) (hi : i < args.size) (r : Reg), argRegList[i]? = some r →
        ms1.regs r = irst.vregs args[i]) ∧
    ∀ (n : Nat),
      (machineRun insns p.rodata n ms1).status = .running →
      insns[(machineRun insns p.rodata n ms1).pc]? = some .exit →
      (machineRun insns p.rodata n ms1).frames = ms1.frames →
      (machineRun insns p.rodata n ms1).regs Reg.r0 = tag →
      (machineRun insns p.rodata n ms1).regs Reg.r1 = word →
      (machineRun insns p.rodata n ms1).host = env' →
      (machineRun insns p.rodata n ms1).rodataBase = ms.rodataBase →
      MemAgreeOutside (fun a => postOuter a ∨
        inFrameSpill irst.stackPtr (callBase fc) (callTotal fc) a) mem'
        (machineRun insns p.rodata n ms1).mem →
      (∀ a, inFrameSpill irst.stackPtr (callBase fc) (callTotal fc) a →
        (machineRun insns p.rodata n ms1).mem a = ms.mem a) →
      let ms3 := runInsns insns (stepAt insns (machineRun insns p.rodata n ms1) .exit)
        (tagWordStore fc.alloc t w)
      IRRefinesMachSpill fc.alloc (callBase fc) (callTotal fc)
        postOuter liveAfter (tagWordState irst t w tag word mem') (toMach ms3) ∧
      ms3.frames = ms.frames ∧ ms3.host = env' ∧ ms3.status = .running

/-- Every value that stays live is allocated and survives the call. -/
def tagWordLiveOkB (nargs : Nat) (alloc : AllocResult) (base total : Nat) (liveAfter : List VReg)
    (t w : VReg) : Bool :=
  liveAfter.all fun u =>
    vregLocValid base total alloc u &&
      (u == t || u == w || locPreservedAcrossCall nargs (getLoc alloc u))

/-- The computable check of a call with two result words, for one live-after set. -/
def checkTagWordCallAt (p : Program) (fc : FuncCert) (liveAfter : List VReg) (t w : VReg)
    (tgt : String) (args : Array VReg) : Bool :=
  decide (args.size ≤ 7) && decide (t ≠ w) &&
  (match findHelper? p.helpers.toList tgt with
   | some hf => args.size == hf.params.size
   | none => false) &&
  args.toList.all (vregLocValid (callBase fc) (callTotal fc) fc.alloc) &&
  tagWordLiveOkB args.size fc.alloc (callBase fc) (callTotal fc) liveAfter t w &&
  dstOkB fc.alloc (callBase fc) (callTotal fc) liveAfter (some t) &&
  dstOkB fc.alloc (callBase fc) (callTotal fc) liveAfter (some w)

theorem checkTagWordCallAt_sound (p : Program) (fc : FuncCert) (liveAfter : List VReg)
    (t w : VReg) (tgt : String) (args : Array VReg)
    (h : checkTagWordCallAt p fc liveAfter t w tgt args = true) :
    LocalTagWordCallSim p fc liveAfter t w tgt args := by
  simp only [checkTagWordCallAt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hLen, hne⟩, hArity⟩, hArgs⟩, hLive⟩, hDt⟩, hDw⟩ := h
  have hArgsV := List.all_eq_true.mp hArgs
  have hHelper : ∃ hf, findHelper? p.helpers.toList tgt = some hf ∧ args.size = hf.params.size := by
    split at hArity
    · rename_i hf hFind
      exact ⟨hf, hFind, eq_of_beq hArity⟩
    · cases hArity
  unfold tagWordLiveOkB at hLive
  rw [List.all_eq_true] at hLive
  have hLiveV : ∀ u ∈ liveAfter, vregLocValid (callBase fc) (callTotal fc) fc.alloc u = true :=
    fun u hu => (Bool.and_eq_true_iff.mp (hLive u hu)).1
  have hLiveC : ∀ u ∈ liveAfter, u ≠ t → u ≠ w →
      locPreservedAcrossCall args.size (getLoc fc.alloc u) = true := by
    intro u hu hut huw
    have h2 := (Bool.and_eq_true_iff.mp (hLive u hu)).2
    simpa [hut, huw] using h2
  have hDt' := dstOkB_sound _ _ _ _ _ hDt t rfl
  have hDw' := dstOkB_sound _ _ _ _ _ hDw w rfl
  refine ⟨hHelper, hLen, ?_⟩
  intro insns ms outer postOuter irst hf tag word mem' env' fuel tpc hRun hDepth hLab _ hRef _
  have hKept : ∀ u ∈ liveAfter, u ≠ t → u ≠ w →
      u ∈ liveBeforeStmt (.callTagWord t w tgt args) liveAfter := fun u hu hut huw =>
    liveAfter_mem_liveBefore _ _ u hu (by simp [Stmt.defRegs, hut, huw])
  have hRefCall : IRRefinesMachSpill fc.alloc (callBase fc) (callTotal fc) outer
      (liveBeforeStmt (.call none tgt args)
        (liveAfter.filter (fun u => u != t && u != w))) irst (toMach ms) := by
    refine hRef.mono (fun v hv => ?_)
    have hv' : v ∈ args.toList ∨ v ∈ liveAfter.filter (fun u => u != t && u != w) := by
      simp only [liveBeforeStmt, Stmt.defRegs, Stmt.usedRegs, List.mem_append, List.mem_filter] at hv
      rcases hv with h | h
      all_goals simp_all
    rcases hv' with h | h
    · exact used_mem_liveBefore _ _ v h
    · obtain ⟨hu, hn⟩ := List.mem_filter.mp h
      simp only [Bool.and_eq_true, bne_iff_ne] at hn
      exact hKept v hu hn.1 hn.2
  have hEntry := localCall_entry fc (liveAfter.filter (fun u => u != t && u != w)) none tgt args
    hLen hArgsV insns ms outer irst tpc hRun hDepth hLab hRefCall
  have hPh := argMoves_phase fc.alloc (callBase fc) (callTotal fc) outer
    (liveBeforeStmt (.callTagWord t w tgt args) liveAfter) args insns ms irst hRun hRef hLen
    (fun a ha => ⟨used_mem_liveBefore _ _ a ha, hArgsV a ha⟩)
  obtain ⟨_, _, _, hCS1, _, _, _, _⟩ := hPh
  have hR10 := hCS1 Reg.r10 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    (fun h => absurd (List.mem_of_mem_take h) (by decide))
  refine ⟨hEntry, ?_⟩
  intro n hSt hExit hFr h0 h1 hHost hRo hMemC hSpill
  have hFrM := hEntry.2.2.2.2.2.2.1
  generalize machineRun insns p.rodata n
    (stepAt insns (runInsns insns ms (argMoves fc.alloc args)) (.callLocal tgt)) = sC
    at hSt hExit hFr h0 h1 hHost hRo hMemC hSpill ⊢
  have hExitEq : stepAt insns sC .exit =
      popFrame sC (pushedFrame (runInsns insns ms (argMoves fc.alloc args))
        (ms.pc + (argMoves fc.alloc args).length + 1)) ms.frames := by
    simp only [stepAt]
    rw [hFr, hFrM]
  have hSt3 := runInsns_safe insns (tagWordStore fc.alloc t w) (tagWordStore_safe fc.alloc t w)
    (stepAt insns sC .exit) (by
      rw [hExitEq]
      exact hSt)
  refine ⟨?_, ?_, ?_, hSt3.2.2.2.1⟩
  · rw [hSt3.1]
    refine tagWordStore_refines fc.alloc (callBase fc) (callTotal fc) postOuter liveAfter t w irst _
      tag word mem' hne ?_ ?_ ?_ ?_ ?_ ?_
      (vregLocValid_sound _ _ _ t hDt'.1).1 (vregLocValid_sound _ _ _ w hDw'.1).1
      hDt'.2.1 hDw'.2.1 hDt'.2.2 hDw'.2.2
    · rw [hExitEq]
      exact hMemC
    · rw [hExitEq]
      simp (config := {decide := true}) [toMach, popFrame, pushedFrame, hR10, hRef.sp_eq]
    · rw [hExitEq]
      exact hRef.rodata_eq.trans hRo.symm
    · rw [hExitEq]
      simp (config := {decide := true}) [toMach, popFrame, h0]
    · rw [hExitEq]
      simp (config := {decide := true}) [toMach, popFrame, h1]
    · intro u hu hut huw
      rw [hRef.live_eq u (hKept u hu hut huw)]
      have hPres := hLiveC u hu hut huw
      have hW := (vregLocValid_sound _ _ _ u (hLiveV u hu)).1
      cases hloc : getLoc fc.alloc u with
      | reg r =>
        rw [hloc] at hPres
        simp only [locPreservedAcrossCall, Bool.and_eq_true, Bool.not_eq_true',
          List.contains_eq_mem, decide_eq_false_iff_not] at hPres
        have hKeep := hCS1 r (callee_to_r6_r10 r hPres.1) hPres.2
        rw [hExitEq]
        rcases calleeSaved_cases r hPres.1 with rfl | rfl | rfl | rfl
        all_goals simpa (config := {decide := true}) [readLoc, toMach, popFrame, pushedFrame]
          using hKeep.symm
      | imm v => rfl
      | stack off =>
        rw [hloc] at hW
        have hB := (locWellFormed_sound (callBase fc) (callTotal fc)).2.1 off hW
        have hSp : (toMach (stepAt insns sC .exit)).regs Reg.r10 = (toMach ms).regs Reg.r10 := by
          rw [hExitEq]
          simp (config := {decide := true}) [toMach, popFrame, pushedFrame, hR10]
        simp only [readLoc]
        rw [hSp]
        apply loadBytes_eq_of_mem_agree
        intro k hk
        rw [hExitEq]
        refine (hSpill _ ?_).symm
        refine ⟨off, k, hB.2.1, hB.1, hk, ?_⟩
        rw [hRef.sp_eq]
  · rw [hSt3.2.2.1, hExitEq]
    rfl
  · rw [hSt3.2.1, hExitEq]
    exact hHost

/-! ## `CallSimulationAt`, the checker, and its soundness -/

/-- Simulation obligation for a call-like statement with live-after set `liveAfter`.
    Non-call statements have none (`False`). -/
def CallSimulationAt (p : Program) (fc : FuncCert) (liveAfter : List VReg) (s : Stmt) : Prop :=
  match s with
  | .syscall d? sym args => SyscallSim fc liveAfter d? sym args
  | .call d? tgt args => LocalCallSim p fc liveAfter d? tgt args
  | .callTagWord t w tgt args => LocalTagWordCallSim p fc liveAfter t w tgt args
  | _ => False

/-- Computable check for a fixed live-after set. -/
def checkCallRefinementAt (p : Program) (fc : FuncCert) (liveAfter : List VReg) (s : Stmt) : Bool :=
  match s with
  | .syscall d? sym args =>
    emittedSyscallArity? sym == some args.size && decide (args.size ≤ 5) &&
    args.toList.all (vregLocValid (callBase fc) (callTotal fc) fc.alloc) &&
    liveOkB args.size fc.alloc (callBase fc) (callTotal fc) liveAfter d? &&
    dstOkB fc.alloc (callBase fc) (callTotal fc) liveAfter d?
  | .call d? tgt args =>
    decide (args.size ≤ 7) &&
    (match findHelper? p.helpers.toList tgt with
     | some hf => args.size == hf.params.size
     | none => false) &&
    args.toList.all (vregLocValid (callBase fc) (callTotal fc) fc.alloc) &&
    liveOkB args.size fc.alloc (callBase fc) (callTotal fc) liveAfter d? &&
    dstOkB fc.alloc (callBase fc) (callTotal fc) liveAfter d?
  | .callTagWord t w tgt args => checkTagWordCallAt p fc liveAfter t w tgt args
  | _ => false

theorem checkCallRefinementAt_sound (p : Program) (fc : FuncCert) (liveAfter : List VReg)
    (s : Stmt) (h : checkCallRefinementAt p fc liveAfter s = true) :
    CallSimulationAt p fc liveAfter s := by
  cases s with
  | syscall d? sym args =>
    simp only [checkCallRefinementAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hAr, hLen⟩, hArgs⟩, hLive⟩, hDst⟩ := h
    exact syscallSim_of fc liveAfter d? sym args hAr hLen hArgs hLive hDst
  | call d? tgt args =>
    simp only [checkCallRefinementAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hLen, hFind⟩, hArgs⟩, hLive⟩, hDst⟩ := h
    cases hH : findHelper? p.helpers.toList tgt with
    | none =>
      rw [hH] at hFind
      exact absurd hFind (by simp)
    | some hf =>
      rw [hH] at hFind
      exact localCallSim_of p fc liveAfter d? tgt args hf hH (beq_iff_eq.mp hFind) hLen hArgs
        hLive hDst
  | callTagWord t w tgt args => exact checkTagWordCallAt_sound p fc liveAfter t w tgt args h
  | _ => simp [checkCallRefinementAt] at h

/-! ## Live-after sets derived from the certificate -/

/-- Backward walk over a reversed statement list, collecting the live-after set at each
    occurrence of `s` (same transfer function as `checkStmtsBackward`). -/
def liveAftersIn (s : Stmt) : List Stmt → List VReg → List (List VReg)
  | [], _ => []
  | t :: rest, live =>
    (if t == s then [live] else []) ++ liveAftersIn s rest (liveBeforeStmt t live)

/-- Live-after sets of every occurrence of `s` in `fc.alloc.orderedBlocks`, seeded exactly as
    `checkAllocCert` seeds its backward pass (`outCert` plus terminator uses). -/
def callLiveAfters (fc : FuncCert) (s : Stmt) : List (List VReg) :=
  fc.alloc.orderedBlocks.toList.flatMap fun blk =>
    let bOut := lookupLive fc.outCert blk.id
    liveAftersIn s blk.stmts.toList.reverse
      (bOut ++ blk.term.directUses.filter (fun u => !bOut.contains u))

/-- Simulation obligation for `s`: it occurs in the function, and holds at every occurrence. -/
def CallSimulation (p : Program) (fc : FuncCert) (s : Stmt) : Prop :=
  callLiveAfters fc s ≠ [] ∧ ∀ la ∈ callLiveAfters fc s, CallSimulationAt p fc la s

/-- Computable check at every occurrence of `s`. Rejects statements that never occur. -/
def checkCallRefinement (p : Program) (fc : FuncCert) (s : Stmt) : Bool :=
  !(callLiveAfters fc s).isEmpty && (callLiveAfters fc s).all (checkCallRefinementAt p fc · s)

theorem checkCallRefinement_sound (p : Program) (fc : FuncCert) (s : Stmt)
    (h : checkCallRefinement p fc s = true) : CallSimulation p fc s := by
  unfold checkCallRefinement at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨?_, fun la hla => checkCallRefinementAt_sound p fc la s (h.2 la hla)⟩
  intro hnil
  rw [hnil] at h
  exact absurd h.1 (by simp)


/-! ## Witnesses -/

-- Witness 1: five-argument `sol_log_64_` keeps a live callee-saved `r6`.

def wLoc : VReg → Loc
  | 0 => .reg Reg.r6
  | 1 => .reg Reg.r1
  | 2 => .reg Reg.r2
  | 3 => .reg Reg.r3
  | 4 => .reg Reg.r4
  | 5 => .reg Reg.r5
  | _ => .reg Reg.r0

def wAlloc : AllocResult :=
  { locs := (((((({} : Std.HashMap VReg Loc).insert 0 (.reg Reg.r6)).insert 1 (.reg Reg.r1)).insert 2
      (.reg Reg.r2)).insert 3 (.reg Reg.r3)).insert 4 (.reg Reg.r4)).insert 5 (.reg Reg.r5)
    orderedBlocks := #[], totalStackBytes := 0, spillCount := 0, usesScratch := false }

theorem wAlloc_get? (v : Nat) (hv : v ≤ 5) : wAlloc.locs.get? v = some (wLoc v) := by
  unfold wAlloc
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem getLoc_of_get? (alloc : AllocResult) (v : VReg) (loc : Loc)
    (h : alloc.locs.get? v = some loc) : getLoc alloc v = loc := by
  unfold getLoc
  rw [Std.HashMap.getD_eq_getD_getElem?]
  rw [Std.HashMap.get?_eq_getElem?] at h
  rw [h]
  rfl

theorem wGetLoc (v : Nat) (hv : v ≤ 5) : getLoc wAlloc v = wLoc v :=
  getLoc_of_get? wAlloc v _ (wAlloc_get? v hv)

theorem wValid (v : Nat) (hv : v ≤ 5) : vregLocValid 0 0 wAlloc v = true := by
  unfold vregLocValid
  rw [wAlloc_get? v hv]
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

/-- One-block function whose only statement is `st`, with block live-out `out`. -/
def wCertOf (st : Stmt) (out : List (BlockId × List VReg)) : FuncCert :=
  { func := { name := "w", params := #[],
              blocks := #[{ id := 0, stmts := #[st], term := .ret 0 }] },
    alloc := { wAlloc with orderedBlocks := #[{ id := 0, stmts := #[st], term := .ret 0 }] },
    inCert := [], outCert := out }

def wProg : Program :=
  { entry := { name := "w", params := #[], blocks := #[] }, rodata := ByteArray.empty }

def w1Stmt : Stmt := .syscall none "sol_log_64_" #[1, 2, 3, 4, 5]
def w1Cert : FuncCert := wCertOf w1Stmt [(0, [0])]

theorem w1Live : callLiveAfters w1Cert w1Stmt = [[0]] := by
  simp [callLiveAfters, w1Cert, wCertOf, liveAftersIn, lookupLive, Term.directUses]
  decide

theorem wBase (st : Stmt) (out : List (BlockId × List VReg)) : callBase (wCertOf st out) = 0 := by
  simp [callBase, alignedBaseStack, wCertOf]

theorem wTotal (st : Stmt) (out : List (BlockId × List VReg)) : callTotal (wCertOf st out) = 0 := by
  simp [callTotal, wCertOf, wAlloc]

theorem wCertOf_valid (st : Stmt) (out : List (BlockId × List VReg)) (v : Nat) (hv : v ≤ 5) :
    vregLocValid 0 0 (wCertOf st out).alloc v = true := wValid v hv

theorem wCertOf_getLoc (st : Stmt) (out : List (BlockId × List VReg)) (v : Nat) (hv : v ≤ 5) :
    getLoc (wCertOf st out).alloc v = wLoc v := wGetLoc v hv

theorem w1Check : checkCallRefinement wProg w1Cert w1Stmt = true := by
  have e : emittedSyscallArity? "sol_log_64_" = some 5 := by decide
  unfold checkCallRefinement
  rw [w1Live]
  simp only [checkCallRefinementAt, w1Stmt, liveOkB, dstOkB, wBase, wTotal, w1Cert, e,
    List.all_cons, List.all_nil, wCertOf_valid _ _ 0 (by omega), wCertOf_valid _ _ 1 (by omega),
    wCertOf_valid _ _ 2 (by omega), wCertOf_valid _ _ 3 (by omega),
    wCertOf_valid _ _ 4 (by omega), wCertOf_valid _ _ 5 (by omega),
    wCertOf_getLoc _ _ 0 (by omega)]
  decide

/-- Rejection 1: `sol_log_64_` with zero arguments reads five registers, so it is rejected. -/
def w1BadStmt : Stmt := .syscall none "sol_log_64_" #[]

theorem w1BadLive : callLiveAfters (wCertOf w1BadStmt [(0, [0])]) w1BadStmt = [[0]] := by
  simp [callLiveAfters, wCertOf, liveAftersIn, lookupLive, Term.directUses]
  decide

theorem w1RejectZeroArgs : checkCallRefinement wProg (wCertOf w1BadStmt [(0, [0])]) w1BadStmt =
    false := by
  have e : emittedSyscallArity? "sol_log_64_" = some 5 := by decide
  unfold checkCallRefinement
  rw [w1BadLive]
  simp [checkCallRefinementAt, w1BadStmt, e]

/-- Rejection 2: the same five-argument call with a live value in caller-saved `r2`. -/
theorem w1R2Live : callLiveAfters (wCertOf w1Stmt [(0, [2])]) w1Stmt = [[2, 0]] := by
  simp [callLiveAfters, wCertOf, liveAftersIn, lookupLive, Term.directUses, w1Stmt]
  decide

theorem w1RejectLiveR2 : checkCallRefinement wProg (wCertOf w1Stmt [(0, [2])]) w1Stmt = false := by
  unfold checkCallRefinement
  rw [w1R2Live]
  have hL : ∀ st, liveOkB 5 (wCertOf st [(0, [2])]).alloc 0 0 [2, 0] none = false := by
    intro st
    simp only [liveOkB, List.all_cons, List.all_nil, wCertOf_valid _ _ 2 (by omega),
      wCertOf_getLoc _ _ 2 (by omega)]
    simp [wLoc, locPreservedAcrossCall, isCalleeSavedReg, Reg.r2]
  simp [checkCallRefinementAt, w1Stmt, wBase, wTotal, hL]

-- Witness 2: a call with seven argument words. They overwrite `r6` and `r7`, so a value that
-- lives across the call must sit elsewhere.

def w7Stmt : Stmt := .call none "h" #[1, 2, 3, 4, 5, 1, 2]

def w7Prog : Program :=
  { wProg with helpers := #[{ name := "h", labelPrefix := "h", params := #[1, 2, 3, 4, 5, 6, 7], blocks := #[] }] }

def w7Alloc (keep : Reg) : AllocResult :=
  { wAlloc with locs := wAlloc.locs.insert 0 (.reg keep) }

def w7Cert (keep : Reg) : FuncCert :=
  let c := wCertOf w7Stmt [(0, [0])]
  { c with alloc := { c.alloc with locs := (w7Alloc keep).locs } }

theorem w7Live (keep : Reg) : callLiveAfters (w7Cert keep) w7Stmt = [[0]] := by
  have h : callLiveAfters (w7Cert keep) w7Stmt = callLiveAfters (w7Cert Reg.r8) w7Stmt := rfl
  rw [h]
  simp [callLiveAfters, lookupLive, Term.directUses, w7Stmt]
  decide

theorem w7Get (keep : Reg) (v : Nat) (hv : v ≤ 5) :
    (w7Alloc keep).locs.get? v = some (if v = 0 then .reg keep else wLoc v) := by
  have h := wAlloc_get? v hv
  simp only [Std.HashMap.get?_eq_getElem?] at h
  unfold w7Alloc
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, h]
  cases v <;> simp

theorem w7Check : checkCallRefinement w7Prog (w7Cert Reg.r8) w7Stmt = true := by
  have hValid : ∀ v : Nat, v ≤ 5 → vregLocValid 0 0 (w7Alloc Reg.r8) v = true := by
    intro v hv
    unfold vregLocValid
    rw [w7Get _ v hv]
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  have hGet : getLoc (w7Alloc Reg.r8) 0 = .reg Reg.r8 :=
    getLoc_of_get? _ 0 _ (w7Get Reg.r8 0 (by omega))
  have hB : callBase (w7Cert Reg.r8) = 0 := wBase w7Stmt [(0, [0])]
  have hT : callTotal (w7Cert Reg.r8) = 0 := by simp [callTotal, w7Cert, wCertOf, wAlloc]
  have hA : ∀ v, getLoc (w7Cert Reg.r8).alloc v = getLoc (w7Alloc Reg.r8) v := fun _ => rfl
  have hV : ∀ b t v, vregLocValid b t (w7Cert Reg.r8).alloc v =
      vregLocValid b t (w7Alloc Reg.r8) v := fun _ _ _ => rfl
  unfold checkCallRefinement
  rw [w7Live]
  simp only [List.all_cons, List.all_nil, Bool.and_true, w7Stmt, checkCallRefinementAt, liveOkB,
    dstOkB, hA, hV, hB, hT, hValid 0 (by omega), hValid 1 (by omega), hValid 2 (by omega),
    hValid 3 (by omega), hValid 4 (by omega), hValid 5 (by omega), hGet]
  decide

/-- The same call with the live value in `r6`, which the sixth argument overwrites. -/
theorem w7RejectLiveR6 : checkCallRefinement w7Prog (w7Cert Reg.r6) w7Stmt = false := by
  have hGet : getLoc (w7Alloc Reg.r6) 0 = .reg Reg.r6 :=
    getLoc_of_get? _ 0 _ (w7Get Reg.r6 0 (by omega))
  have hA : getLoc (w7Cert Reg.r6).alloc 0 = .reg Reg.r6 := hGet
  have hL : ∀ base total, liveOkB 7 (w7Cert Reg.r6).alloc base total [0] none = false := by
    intro base total
    simp only [liveOkB, List.all_cons, List.all_nil, hA]
    rw [show locPreservedAcrossCall 7 (.reg Reg.r6) = false from by decide]
    simp
  unfold checkCallRefinement
  rw [w7Live]
  have h7 : (#[1, 2, 3, 4, 5, 1, 2] : Array VReg).size = 7 := rfl
  simp [w7Stmt, checkCallRefinementAt, h7, hL]

/-- Rejection 3: `sol_memmove_` has no `solanaSyscallSem` semantics (it traps), so it is
    not in `emittedSyscallArity?` and a three-argument call is rejected. -/
def w3Stmt : Stmt := .syscall none "sol_memmove_" #[1, 2, 3]

theorem w3Live : callLiveAfters (wCertOf w3Stmt [(0, [0])]) w3Stmt = [[0]] := by
  simp [callLiveAfters, wCertOf, liveAftersIn, lookupLive, Term.directUses]
  decide

theorem memmove_not_emitted : emittedSyscallArity? "sol_memmove_" = none := by decide

theorem w3RejectMemmove : checkCallRefinement wProg (wCertOf w3Stmt [(0, [0])]) w3Stmt =
    false := by
  unfold checkCallRefinement
  rw [w3Live]
  simp [checkCallRefinementAt, w3Stmt, memmove_not_emitted]

def w1Ms : MachineState :=
  { pc := 0, regs := fun r => r.idx.toUInt64, mem := fun _ => 0, host := {}, frames := [],
    rodataBase := 0, status := .running }

def w1Irst : IRState :=
  { vregs := fun v => if v == 0 then 6 else UInt64.ofNat v, mem := fun _ => 0, stackPtr := 10,
    rodataBase := 0, rodataBytes := ByteArray.empty }

theorem w1Ref : IRRefinesMachSpill w1Cert.alloc (callBase w1Cert) (callTotal w1Cert)
    (fun _ => False) (liveBeforeStmt w1Stmt [0]) w1Irst (toMach w1Ms) := by
  refine ⟨fun a _ => rfl, rfl, rfl, fun v hv => ?_⟩
  simp only [w1Stmt, liveBeforeStmt, Stmt.usedRegs, Stmt.defRegs] at hv
  simp at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [w1Cert]
  all_goals rw [wCertOf_getLoc _ _ _ (by decide)]
  all_goals decide

/-- Non-vacuity: the five-argument `sol_log_64_` call succeeds in the IR, and the emitted
    marshal, `callSyscall`, and return sequence keeps the live callee-saved `r6` value. -/
theorem witness_syscall_log64_five_args_preserves_r6 (insns : Array SBPF.Insn) :
    ∃ env', solanaSyscallSem.call "sol_log_64_" (evalCallArgs w1Irst #[1, 2, 3, 4, 5])
        w1Irst.mem w1Ms.host = some (0, w1Irst.mem, env') ∧
      let ms3 := runInsns insns (stepAt insns (runInsns insns w1Ms (argMoves w1Cert.alloc
        #[1, 2, 3, 4, 5])) (.callSyscall "sol_log_64_")) (retStore w1Cert.alloc none)
      ms3.regs Reg.r6 = 6 ∧ ms3.host = env' ∧ ms3.status = .running := by
  have hex : ∃ env', solanaSyscallSem.call "sol_log_64_" (evalCallArgs w1Irst #[1, 2, 3, 4, 5])
      w1Irst.mem w1Ms.host = some (0, w1Irst.mem, env') := by
    simp [solanaSyscallSem, sysLog64, SvmState.ofMemMeta, SvmState.toMeta]
  obtain ⟨env', hIR⟩ := hex
  refine ⟨env', hIR, ?_⟩
  obtain ⟨_, hAll⟩ := checkCallRefinement_sound wProg w1Cert w1Stmt w1Check
  have hSim := hAll [0] (by
    rw [w1Live]
    simp)
  simp only [CallSimulationAt, SyscallSim, w1Stmt] at hSim
  obtain ⟨hRel, hHo, hSt, _⟩ := hSim.2 insns w1Ms (fun _ => False) w1Irst 0 w1Irst.mem env' rfl
    w1Ref hIR (⟨fun h => ⟨w1Irst.mem, h⟩, fun h m2 h2 =>
      by
        have h3 := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h3
        obtain ⟨_, rfl, _⟩ := h3
        exact ⟨fun a _ => rfl, fun a _ => rfl⟩⟩)
  have h0 := hRel.live_eq 0 (by simp)
  refine ⟨?_, hHo, hSt⟩
  simp only [w1Cert] at h0
  rw [wCertOf_getLoc _ _ 0 (by omega)] at h0
  exact h0.symm

/-! ### Witness 2: a nested local helper call -/

def n2Alloc : AllocResult :=
  { locs := (({} : Std.HashMap VReg Loc).insert 0 (.reg Reg.r6)).insert 1 (.reg Reg.r7)
    orderedBlocks := #[], totalStackBytes := 0, spillCount := 0, usesScratch := false }

theorem n2Get0 : n2Alloc.locs.get? 0 = some (.reg Reg.r6) := by
  unfold n2Alloc
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  decide

theorem n2Get1 : n2Alloc.locs.get? 1 = some (.reg Reg.r7) := by
  unfold n2Alloc
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  decide

def n2Helper : Func :=
  { name := "helper", labelPrefix := "helper", isEntry := false, params := #[],
    blocks := #[{ id := 0, stmts := #[.constImm 0 42], term := .ret 0 }] }

def n2Stmt : Stmt := .call (some 1) "helper" #[]

def n2Block : Block := { id := 0, stmts := #[n2Stmt], term := .ret 1 }

def n2Entry : Func := { name := "entry", params := #[], blocks := #[n2Block] }

def n2Cert : FuncCert :=
  { func := n2Entry, alloc := { n2Alloc with orderedBlocks := #[n2Block] }, inCert := [],
    outCert := [(0, [0])] }

def n2Prog : Program := { entry := n2Entry, helpers := #[n2Helper], rodata := ByteArray.empty }

theorem n2Live : callLiveAfters n2Cert n2Stmt = [[0, 1]] := by
  simp [callLiveAfters, n2Cert, n2Block, liveAftersIn, lookupLive, Term.directUses]
  decide

theorem n2Get0' : n2Cert.alloc.locs.get? 0 = some (.reg Reg.r6) := n2Get0

theorem n2Get1' : n2Cert.alloc.locs.get? 1 = some (.reg Reg.r7) := n2Get1

theorem n2Check : checkCallRefinement n2Prog n2Cert n2Stmt = true := by
  have hb : callBase n2Cert = 0 := by
    simp [callBase, alignedBaseStack, n2Cert, n2Entry]
  have ht : callTotal n2Cert = 0 := by
    simp [callTotal, n2Cert, n2Alloc]
  have hF : findHelper? n2Prog.helpers.toList "helper" = some n2Helper := by
    simp [findHelper?, n2Prog, n2Helper]
  unfold checkCallRefinement
  rw [n2Live]
  simp only [checkCallRefinementAt, n2Stmt, liveOkB, dstOkB, hb, ht, hF]
  simp only [List.all_cons, List.all_nil]
  unfold vregLocValid
  rw [n2Get0', n2Get1', getLoc_of_get? _ _ _ n2Get0', getLoc_of_get? _ _ _ n2Get1']
  decide

def n2Insns : Array SBPF.Insn := #[
  .callLocal "helper",
  .alu64Reg .mov Reg.r7 Reg.r0,
  .exit,
  .label "helper",
  .alu64Imm .mov Reg.r0 42,
  .alu64Imm .mov Reg.r6 99,
  .exit]

/-- An outer frame already on the stack, so the helper call is nested one level deep. -/
def n2Outer : CallFrame :=
  { r6 := 1, r7 := 2, r8 := 3, r9 := 4, r10 := 5, retPc := 9 }

def n2Ms : MachineState :=
  { pc := 0, regs := fun r => if r == Reg.r6 then 7 else if r == Reg.r10 then 0x200001000 else 0,
    mem := fun _ => 0, host := {}, frames := [n2Outer], rodataBase := 0, status := .running }

def n2Irst : IRState :=
  { vregs := fun v => if v == 0 then 7 else 0, mem := fun _ => 0, stackPtr := 0x200001000,
    rodataBase := 0, rodataBytes := ByteArray.empty }

theorem n2Ref : IRRefinesMachSpill n2Cert.alloc (callBase n2Cert) (callTotal n2Cert)
    (fun _ => False) (liveBeforeStmt n2Stmt [0, 1]) n2Irst (toMach n2Ms) := by
  refine ⟨fun a _ => rfl, rfl, rfl, fun v hv => ?_⟩
  simp only [n2Stmt, liveBeforeStmt, Stmt.usedRegs, Stmt.defRegs] at hv
  simp at hv
  subst hv
  rw [getLoc_of_get? _ _ _ n2Get0']
  decide

theorem n2IR : evalIRProgBlocks n2Prog solanaSyscallSem n2Helper 1 0
    (initFuncIRState n2Helper (#[].toList.map n2Irst.vregs) n2Irst.mem (n2Irst.stackPtr + 4096)
      n2Irst.rodataBase n2Irst.rodataBytes) n2Ms.host = .halted 42 n2Ms.mem n2Ms.host := by
  simp [evalIRProgBlocks, findBlock?, n2Helper, evalIRProgStmts_cons_eq, evalIRProgStmts_nil,
    evalIRStmt, evalIRTerm, IRState.setVReg]
  rfl

theorem n2ArgMoves : argMoves n2Cert.alloc #[] = [] := by
  simp [argMoves, callArgMoveArray, emitParallelLocMoves, emitParallelLocMovesLoop]

theorem n2Run : runInsns n2Insns n2Ms (argMoves n2Cert.alloc #[]) = n2Ms := by
  rw [n2ArgMoves]
  rfl

/-- Non-vacuity: the helper clobbers `r6` and writes `42` to `r0`, yet after `exit` the caller's
    `r6 = 7` is restored, the helper's `r0` reaches `r7`, and the outer frame is untouched. -/
theorem witness_nested_local_call_preserves_r6_returns_r0 :
    let ms1 := stepAt n2Insns (runInsns n2Insns n2Ms (argMoves n2Cert.alloc #[])) (.callLocal "helper")
    let sC := machineRun n2Insns n2Prog.rodata 3 ms1
    let ms3 := runInsns n2Insns (stepAt n2Insns sC .exit) (retStore n2Cert.alloc (some 1))
    ms1.frames.length = 2 ∧ ms1.regs Reg.r10 = n2Irst.stackPtr + 4096 ∧ sC.regs Reg.r6 = 99 ∧
    ms3.regs Reg.r6 = 7 ∧ ms3.regs Reg.r7 = 42 ∧ ms3.frames = [n2Outer] ∧
    ms3.status = .running := by
  simp only [n2Run]
  obtain ⟨_, hAll⟩ := checkCallRefinement_sound n2Prog n2Cert n2Stmt n2Check
  have hSim := hAll [0, 1] (by
    rw [n2Live]
    simp)
  simp only [CallSimulationAt, LocalCallSim, n2Stmt] at hSim
  obtain ⟨_, _, hS⟩ := hSim
  obtain ⟨⟨_, _, hR10, _⟩, hPost⟩ := hS n2Insns n2Ms (fun _ => False) (fun _ => False) n2Irst
    n2Helper 42 n2Ms.mem n2Ms.host 1 3 rfl (by decide) rfl
    (by simp [findHelper?, n2Prog, n2Helper]) n2Ref n2IR
  simp only [n2Run] at hR10 hPost
  have hMemEq : (machineRun n2Insns n2Prog.rodata 3
      (stepAt n2Insns n2Ms (.callLocal "helper"))).mem = n2Ms.mem := rfl
  obtain ⟨hRel, hFr, _, hSt⟩ := hPost 3 rfl rfl rfl rfl rfl rfl
    (fun a _ => congrFun hMemEq a |>.symm) (fun a _ => congrFun hMemEq a)
  have h0 := hRel.live_eq 0 (by simp)
  have h1 := hRel.live_eq 1 (by simp)
  rw [getLoc_of_get? _ _ _ n2Get0'] at h0
  rw [getLoc_of_get? _ _ _ n2Get1'] at h1
  refine ⟨rfl, hR10, rfl, ?_, ?_, hFr, hSt⟩
  · simpa [retState, IRState.setVReg, IRState.setMem, n2Irst, readLoc, toMach] using h0.symm
  · simpa [retState, IRState.setVReg, IRState.setMem, n2Irst, readLoc, toMach] using h1.symm

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ProgramCallRefinement."

end LeanSVM.Compiler.ProgramCallRefinement
