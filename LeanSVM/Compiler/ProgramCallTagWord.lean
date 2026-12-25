import LeanSVM.Compiler.ProgramCallRefinement
import LeanSVM.Verify.Hygiene

/-!
# A call that returns a tag and a word (lean-svm#173)

The machine side of `Stmt.callTagWord` and `Term.retTagWord`: the callee leaves the tag in `r0` and
the word in `r1`, and the caller stores both. The entry of the call is `localCall_entry`.
-/

namespace LeanSVM.Compiler.ProgramCallTagWord

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.ProgramCallRefinement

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

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ProgramCallTagWord."

end LeanSVM.Compiler.ProgramCallTagWord

