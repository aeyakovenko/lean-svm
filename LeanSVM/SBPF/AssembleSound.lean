/-
  LeanSVM.SBPF.AssembleSound
  Word-PC operational semantics (`RawSbpfMachine`) over raw sBPF v3 bytecode via `decodeInsnAt`,
  universal weak bisimulation (`assemble_sound`) with `ProgramMachine`, and `decide +kernel`
  witnesses executing real `.text` bytes extracted from `SBPF.emitElf`.
-/
import LeanSVM.SBPF.AssembleBridge
import LeanSVM.SBPF.ELF

set_option autoImplicit false

namespace LeanSVM.SBPF.AssembleSound

open LeanSVM LeanSVM.SBPF LeanSVM.SBPF.RawBytes LeanSVM.SBPF.RawDecoder LeanSVM.SBPF.AssembleBridge
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.LowerObservation

/-! ### 1. Raw sBPF Word-PC Operational Semantics (`RawSbpfMachine`) -/

def addSlotDelta (slot adv : Nat) (dlt : Int) : Option Nat :=
  let t : Int := ((slot + adv : Nat) : Int) + dlt
  if 0 ≤ t then some t.toNat else none
def rawJump (s : MachineState) (adv : Nat) (tgt : String) : MachineState :=
  match decodeDelta16 tgt >>= fun off => addSlotDelta s.pc adv off.toInt with
  | some tpc => { s with pc := tpc }
  | none => { s with status := .trapped }
def rawCallSyscall (s : MachineState) (adv : Nat) (sym : String) : MachineState :=
  let args := (s.regs Reg.r1, s.regs Reg.r2, s.regs Reg.r3, s.regs Reg.r4, s.regs Reg.r5)
  match solanaSyscallSem.call sym args s.mem s.host with
  | none => { s with status := .trapped }
  | some (rv, mem', host') =>
    { s with
      pc := s.pc + adv
      mem := mem'
      host := host'
      regs := fun r => if r == Reg.r0 then rv else s.regs r }
def rawApplyStraight (s : MachineState) (adv : Nat) (insn : Insn) : MachineState :=
  match execInsnChecked insn { regs := s.regs, mem := s.mem, rodataBase := s.rodataBase } with
  | .error _ => { s with status := .trapped }
  | .ok m' => { s with regs := m'.regs, mem := m'.mem, pc := s.pc + adv, status := .running }
def rawStepAt (s : MachineState) (insn : Insn) (adv : Nat) : MachineState :=
  match insn with
  | .ja tgt => rawJump s adv tgt
  | .jccReg cond dst src tgt =>
    if evalJmpCond cond (s.regs dst) (s.regs src) then rawJump s adv tgt else { s with pc := s.pc + adv }
  | .jccImm cond dst imm tgt =>
    if evalJmpCond cond (s.regs dst) (signExt32 imm) then rawJump s adv tgt else { s with pc := s.pc + adv }
  | .callLocal tgt =>
    if s.frames.length + 1 ≥ maxCallDepth then { s with status := .trapped }
    else match decodeDelta32 tgt >>= fun dlt => addSlotDelta s.pc adv dlt.toInt with
      | some tpc => pushFrame s (s.pc + adv) tpc
      | none => { s with status := .trapped }
  | .callSyscall sym => rawCallSyscall s adv sym
  | .exit => match s.frames with | [] => { s with status := .halted } | fr :: rest => popFrame s fr rest
  | other => rawApplyStraight s adv other
def rawMachineStep? (bytes _rodata : ByteArray) (s : MachineState) : Option MachineState :=
  match s.status with
  | .halted | .trapped => none
  | .running => match decodeInsnAt bytes s.pc with
    | none => some { s with status := .trapped }
    | some (insn, adv) => some (rawStepAt s insn adv)
def RawSbpfStep (bytes rodata : ByteArray) (s s' : MachineState) : Prop :=
  rawMachineStep? bytes rodata s = some s'
def rawMachineRun (bytes rodata : ByteArray) : Nat → MachineState → MachineState
  | 0, s => s
  | n + 1, s => match rawMachineStep? bytes rodata (rawMachineRun bytes rodata n s) with
    | some s' => s'
    | none => rawMachineRun bytes rodata n s
/-- Constant-stack `rawMachineRun`: steps forward from `s` and stops at the first `none`. -/
def rawMachineRunTR (bytes rodata : ByteArray) : Nat → MachineState → MachineState :=
  stepRunTR (rawMachineStep? bytes rodata)
@[csimp] theorem rawMachineRun_eq_TR : @rawMachineRun = @rawMachineRunTR := by
  funext bytes rodata
  exact stepRun_eq_TR _ _ (fun _ => rfl) (fun _ _ _ h => by rw [rawMachineRun, h])
    (fun _ _ h => by rw [rawMachineRun, h])
def RawMachineHalts (bytes rodata : ByteArray) (x : Input) (y : Output) : Prop :=
  ∃ s0 sN, MachineInputRel rodata x s0 ∧ (∃ fuel, rawMachineRun bytes rodata fuel s0 = sN) ∧
    MachineOutputRel sN y
theorem rawMachineStep?_not_running (bytes rodata : ByteArray) (s : MachineState) (h : s.status ≠ .running) :
    rawMachineStep? bytes rodata s = none := by
  cases hs : s.status with | running => exact absurd hs h | halted | trapped => simp [rawMachineStep?, hs]
theorem rawMachineRun_add (bytes rodata : ByteArray) (n k : Nat) (s : MachineState) :
    rawMachineRun bytes rodata (n + k) s = rawMachineRun bytes rodata k (rawMachineRun bytes rodata n s) := by
  induction k with | zero => rfl | succ k ih => rw [Nat.add_succ, rawMachineRun, rawMachineRun, ih]
theorem rawMachineRun_status_stable (bytes rodata : ByteArray) (s : MachineState) (n k : Nat)
    (h : (rawMachineRun bytes rodata n s).status ≠ .running) :
    rawMachineRun bytes rodata (n + k) s = rawMachineRun bytes rodata n s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, rawMachineRun, rawMachineStep?_not_running bytes rodata _ (ih ▸ h), ih]
theorem rawMachineHalts_deterministic (bytes rodata : ByteArray) (x : Input) (y1 y2 : Output)
    (h1 : RawMachineHalts bytes rodata x y1) (h2 : RawMachineHalts bytes rodata x y2) : y1 = y2 := by
  rcases h1 with ⟨sA, sN1, ⟨hsA, _⟩, ⟨f1, hR1⟩, hSt1, hRet1, hMem1, hHost1⟩
  rcases h2 with ⟨sB, sN2, ⟨hsB, _⟩, ⟨f2, hR2⟩, hSt2, hRet2, hMem2, hHost2⟩
  subst hsA hsB
  have hSame : sN1 = sN2 := by
    by_cases hle : f1 ≤ f2
    · have hS := rawMachineRun_status_stable bytes rodata (initState x) f1 (f2 - f1)
        (hR1.symm ▸ hSt1 ▸ Status.noConfusion)
      rw [Nat.add_sub_of_le hle, hR2] at hS
      exact hR1.symm.trans hS.symm
    · have hS := rawMachineRun_status_stable bytes rodata (initState x) f2 (f1 - f2)
        (hR2.symm ▸ hSt2 ▸ Status.noConfusion)
      rw [Nat.add_sub_of_le (Nat.le_of_not_le hle), hR1] at hS
      exact hS.trans hR2
  subst hSame
  exact Output.ext (hRet1.trans hRet2.symm) (hMem1.trans hMem2.symm) (hHost1.trans hHost2.symm)
/-! ### 2. Stuttering Bisimulation & Universal `assemble_sound` -/
def SimState (insns : Array Insn) (roBase : UInt64) (s r : MachineState) : Prop :=
  r.regs = s.regs ∧ r.mem = s.mem ∧ r.host = s.host ∧ r.rodataBase = s.rodataBase ∧
  s.rodataBase = roBase ∧ r.status = s.status ∧
  r.frames = s.frames.map (fun fr => { fr with retPc := slotAt insns.toList fr.retPc }) ∧
  (s.status = .running → r.pc = slotAt insns.toList s.pc)
private structure WfAsm (insns : Array Insn) (roBase : UInt64) (roSz : Nat) (asm : AssembledText) : Prop where
  hAsm : assemble insns roBase roSz = .ok asm
  hUniq : uniqueLabels (labelNames insns.toList) = true
  hRegs : insns.toList.all insnRegsFit4 = true
  hCall32 : callOffsetsFitInt32 (collectLabelsFrom insns.toList [] 0).1 insns.toList 0 = true
  hSys : noSyscallCollision insns = true

private theorem resolve_jmp_target {insns : Array Insn} {curPc : Nat}
    (hUniq : uniqueLabels (labelNames insns.toList) = true)
    {tgt : String} {o d s : UInt8} {imm : UInt32} {enc : ByteArray}
    (hJmp : encJmpWord (collectLabelsFrom insns.toList [] 0).1 curPc tgt o d s imm = .ok enc) :
    ∃ tIdx, findLabelIdx insns tgt = some tIdx ∧
      (collectLabelsFrom insns.toList [] 0).1.find? (fun p => p.1 == tgt) =
        some (tgt, slotAt insns.toList tIdx) ∧
      -32768 ≤ (slotAt insns.toList tIdx : Int) - ((curPc + 1 : Nat) : Int) ∧
      (slotAt insns.toList tIdx : Int) - ((curPc + 1 : Nat) : Int) ≤ 32767 := by
  simp only [encJmpWord] at hJmp
  cases hF : (collectLabelsFrom insns.toList [] 0).1.find? (fun p => p.1 == tgt) with
  | none => simp [hF] at hJmp
  | some p =>
    simp only [hF] at hJmp
    split at hJmp
    · cases hJmp
    · cases hJmp
      rename_i hRng
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hRng
      cases hIdx : findLabelIdx insns tgt with
      | none =>
        have hN := (findLabelList_collectLabels tgt insns.toList [] 0 hUniq).2 hIdx
        rw [hF] at hN
        cases hN
      | some tIdx =>
        have hS := (findLabelList_collectLabels tgt insns.toList [] 0 hUniq).1 tIdx hIdx
        simp only [Nat.zero_add] at hS
        rw [hF] at hS
        cases hS
        exact ⟨tIdx, rfl, rfl, by omega, by omega⟩
private theorem simState_jump_16 {insns : Array Insn} {roBase : UInt64} {s r : MachineState} {tgt : String}
    {o d st : UInt8} {imm : UInt32} {enc : ByteArray} (hUniq : uniqueLabels (labelNames insns.toList) = true)
    (hRpc : r.pc = slotAt insns.toList s.pc)
    (hJmp : encJmpWord (collectLabelsFrom insns.toList [] 0).1 (slotAt insns.toList s.pc) tgt o d st imm = .ok enc)
    (hReg : r.regs = s.regs) (hMem : r.mem = s.mem) (hHost : r.host = s.host)
    (hRo : r.rodataBase = s.rodataBase) (hRoB : s.rodataBase = roBase) (hSt : r.status = s.status)
    (hFr : r.frames = s.frames.map fun fr => { fr with retPc := slotAt insns.toList fr.retPc }) :
    let lp := (collectLabelsFrom insns.toList [] 0).1
    let dlt := encodeDelta16 (Int16.ofInt
      (((lp.find? (fun p => p.1 == tgt)).get!.2 : Int) - ((slotAt insns.toList s.pc + 1 : Nat) : Int)))
    SimState insns roBase (jumpTo insns s tgt) (rawJump r 1 dlt) := by
  obtain ⟨tIdx, hIdx, hF, h1, h2⟩ := resolve_jmp_target hUniq hJmp
  simp only [jumpTo, hIdx, rawJump, hF, Option.get!_some, decodeDelta16_encodeDelta16,
    bind, Option.bind, addSlotDelta]
  have hSum : ((r.pc + 1 : Nat) : Int) +
      (Int16.ofInt ((slotAt insns.toList tIdx : Int) - ((slotAt insns.toList s.pc + 1 : Nat) : Int))).toInt =
      slotAt insns.toList tIdx := by
    rw [int16_toInt_exact _ h1 h2, hRpc]
    omega
  rw [hSum]
  simp [SimState, hReg, hMem, hHost, hRo, hRoB, hSt, hFr]
private theorem syscall_none_of_not_known :
    ∀ t ∉ knownSyscalls, ∀ a m h, solanaSyscallSem.call t a m h = none := by
  intro t ht a m h
  unfold solanaSyscallSem
  simp only [knownSyscalls, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
  rcases ht with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  simp [*]
private theorem simState_jcc_16 {insns : Array Insn} {roBase : UInt64} {s r : MachineState} {cond : JmpCond}
    {a b : UInt64} {tgt : String} {o d st : UInt8} {imm : UInt32} {enc : ByteArray}
    (hUniq : uniqueLabels (labelNames insns.toList) = true) (hRpc : r.pc = slotAt insns.toList s.pc)
    (hJmp : encJmpWord (collectLabelsFrom insns.toList [] 0).1 (slotAt insns.toList s.pc) tgt o d st imm = .ok enc)
    (hReg : r.regs = s.regs) (hMem : r.mem = s.mem) (hHost : r.host = s.host)
    (hRo : r.rodataBase = s.rodataBase) (hRoB : s.rodataBase = roBase) (hSt : r.status = s.status)
    (hFr : r.frames = s.frames.map fun fr => { fr with retPc := slotAt insns.toList fr.retPc })
    (hSucc : slotAt insns.toList (s.pc + 1) = r.pc + 1) :
    let lp := (collectLabelsFrom insns.toList [] 0).1
    let dlt := encodeDelta16 (Int16.ofInt
      (((lp.find? (fun p => p.1 == tgt)).get!.2 : Int) - ((slotAt insns.toList s.pc + 1 : Nat) : Int)))
    SimState insns roBase (if evalJmpCond cond a b then jumpTo insns s tgt else { s with pc := s.pc + 1 })
      (if evalJmpCond cond a b then rawJump r 1 dlt else { r with pc := r.pc + 1 }) := by
  by_cases hC : evalJmpCond cond a b = true
  · simpa [hC] using simState_jump_16 hUniq hRpc hJmp hReg hMem hHost hRo hRoB hSt hFr
  · simp only [hC, Bool.false_eq_true, ↓reduceIte, SimState]
    exact ⟨hReg, hMem, hHost, hRo, hRoB, hSt, hFr, fun _ => hSucc.symm⟩

private theorem assemble_step_sim {insns : Array Insn} {roBase : UInt64} {roSz : Nat} {asm : AssembledText}
    (wf : WfAsm insns roBase roSz asm) (rodata : ByteArray) (s r s' : MachineState)
    (hSim : SimState insns roBase s r) (hStep : machineStep? insns rodata s = some s') :
    (s.pc < insns.size ∧ (∃ lbl, insns[s.pc]? = some (.label lbl)) ∧ SimState insns roBase s' r) ∨
    (∃ r', rawMachineStep? asm.bytes rodata r = some r' ∧ SimState insns roBase s' r') := by
  rcases hSim with ⟨hReg, hMem, hHost, hRo, hRoB, hSt, hFr, hPc⟩
  cases hStat : s.status with
  | halted | trapped =>
    rw [machineStep?_not_running insns rodata s (hStat ▸ Status.noConfusion)] at hStep
    cases hStep
  | running =>
    have hRpc := hPc hStat
    simp only [machineStep?, hStat] at hStep
    by_cases hLt : s.pc < insns.size
    · simp only [hLt, ↓reduceDIte] at hStep
      cases hStep
      by_cases hIsLbl : ∃ lbl, insns[s.pc] = .label lbl
      · rcases hIsLbl with ⟨lbl, hI⟩
        left
        refine ⟨hLt, ⟨lbl, by simp [hLt, hI]⟩, ?_⟩
        simp only [SimState, stepAt, applyStraight, execInsnChecked, execInsn, hI]
        refine ⟨hReg, hMem, hHost, hRo, hRoB, hSt.trans hStat, hFr, fun _ => ?_⟩
        rw [slotAt_succ insns.toList s.pc (by simpa using hLt), Array.getElem_toList, hI]
        simpa [Insn.slotCount] using hRpc
      · right
        have hNL : ∀ n, insns[s.pc] ≠ .label n := fun n hn => hIsLbl ⟨n, hn⟩
        obtain ⟨dec, enc, hEnc, hExp, hDec⟩ := decode_at_assemble insns roBase roSz asm wf.hAsm wf.hRegs s.pc hLt hNL
        have hSucc : slotAt insns.toList (s.pc + 1) = r.pc + insns[s.pc].slotCount := by
          rw [hRpc, slotAt_succ insns.toList s.pc (by simpa using hLt), Array.getElem_toList]
        generalize hI : insns[s.pc] = cur at hDec hEnc hExp hSucc ⊢
        refine ⟨rawStepAt r dec cur.slotCount, by simp only [rawMachineStep?, hSt.trans hStat, hRpc, hDec], ?_⟩
        cases cur with
        | label lbl => exact absurd hI (hNL lbl)
        | ja tgt =>
          simp only [encodeInsn] at hEnc
          obtain ⟨_, _, hF, _, _⟩ := resolve_jmp_target wf.hUniq hEnc
          simp only [expectedDecodedInsn, hF, Option.map_some, Option.some.injEq] at hExp
          subst hExp
          simpa [stepAt, rawStepAt, hF, Insn.slotCount] using
            simState_jump_16 wf.hUniq hRpc hEnc hReg hMem hHost hRo hRoB hSt hFr
        | jccReg c d st tgt =>
          simp only [encodeInsn] at hEnc
          obtain ⟨_, _, hF, _, _⟩ := resolve_jmp_target wf.hUniq hEnc
          simp only [expectedDecodedInsn, hF, Option.map_some, Option.some.injEq] at hExp
          subst hExp
          simpa [stepAt, rawStepAt, hReg, hF, Insn.slotCount] using
            simState_jcc_16 wf.hUniq hRpc hEnc hReg hMem hHost hRo hRoB hSt hFr (by simpa [Insn.slotCount] using hSucc)
        | jccImm c d i tgt =>
          simp only [encodeInsn] at hEnc
          obtain ⟨_, _, hF, _, _⟩ := resolve_jmp_target wf.hUniq hEnc
          simp only [expectedDecodedInsn, hF, Option.map_some, Option.some.injEq] at hExp
          subst hExp
          simpa [stepAt, rawStepAt, hReg, hF, Insn.slotCount] using
            simState_jcc_16 wf.hUniq hRpc hEnc hReg hMem hHost hRo hRoB hSt hFr (by simpa [Insn.slotCount] using hSucc)
        | callLocal tgt =>
          obtain ⟨nm, tPc, hF, h1, h2⟩ := callOffsetsFitInt32_at _ insns.toList 0 s.pc wf.hCall32
            (by simpa using hLt) tgt ((Array.getElem_toList (h := hLt)).trans hI)
          simp only [expectedDecodedInsn, hF, Option.map_some, Option.some.injEq] at hExp
          subst hExp
          have hIdx : ∃ tIdx, findLabelIdx insns tgt = some tIdx ∧ tPc = slotAt insns.toList tIdx := by
            cases hIdx : findLabelIdx insns tgt with
            | none =>
              have hN := (findLabelList_collectLabels tgt insns.toList [] 0 wf.hUniq).2 hIdx
              rw [hF] at hN
              cases hN
            | some tIdx =>
              have hS := (findLabelList_collectLabels tgt insns.toList [] 0 wf.hUniq).1 tIdx hIdx
              rw [hF] at hS
              cases hS
              exact ⟨tIdx, rfl, by simp⟩
          rcases hIdx with ⟨tIdx, hIdx, rfl⟩
          rw [show (Insn.callLocal tgt).slotCount = 1 from rfl] at hSucc ⊢
          simp only [stepAt, rawStepAt, hFr, List.length_map]
          by_cases hDep : s.frames.length + 1 ≥ maxCallDepth
          · simp [hDep, SimState, hReg, hMem, hHost, hRo, hRoB]
          · simp only [hDep, ↓reduceIte, hIdx, decodeDelta32_encodeDelta32, bind, Option.bind, addSlotDelta]
            have hSum : ((r.pc + 1 : Nat) : Int) + (Int32.ofInt
                ((slotAt insns.toList tIdx : Int) - ((slotAt insns.toList s.pc + 1 : Nat) : Int))).toInt =
                slotAt insns.toList tIdx := by
              rw [int32_toInt_exact _ (by simpa using h1) (by simpa using h2), hRpc]
              omega
            rw [hSum]
            simp [pushFrame, SimState, hReg, hMem, hHost, hRo, hRoB, hSt, hFr, hSucc]
        | callSyscall sym =>
          simp only [expectedDecodedInsn, Option.some.injEq] at hExp
          subst hExp
          have hMemSys := List.all_eq_true.mp wf.hSys (.callSyscall sym) (hI ▸ Array.getElem_mem_toList hLt)
          dsimp only at hMemSys
          have hCallEq : solanaSyscallSem.call (decodeSyscallTarget (hashSyscallName sym))
              (r.regs Reg.r1, r.regs Reg.r2, r.regs Reg.r3, r.regs Reg.r4, r.regs Reg.r5) r.mem r.host =
              solanaSyscallSem.call sym
              (s.regs Reg.r1, s.regs Reg.r2, s.regs Reg.r3, s.regs Reg.r4, s.regs Reg.r5) s.mem s.host := by
            rw [hReg, hMem, hHost]
            rcases Bool.or_eq_true _ _ |>.mp hMemSys with hK | hN
            · rw [decodeSyscallTarget_known (decide_eq_true_eq.mp hK)]
            · have hN' := Option.isNone_iff_eq_none.mp hN
              have hNotK : sym ∉ knownSyscalls := fun hK => by
                rw [syscallOfHash_known hK] at hN'
                cases hN'
              rw [show decodeSyscallTarget (hashSyscallName sym) = s!"hash:{hashSyscallName sym}" by
                  simp [decodeSyscallTarget, hN'],
                syscall_none_of_not_known _ hNotK, syscall_none_of_not_known _ (hash_prefix_not_known _)]
          simp only [stepAt, callSyscall, rawStepAt, rawCallSyscall, hCallEq]
          cases solanaSyscallSem.call sym
              (s.regs Reg.r1, s.regs Reg.r2, s.regs Reg.r3, s.regs Reg.r4, s.regs Reg.r5) s.mem s.host with
          | none => simp [SimState, hReg, hMem, hHost, hRo, hRoB, hFr]
          | some _ => simp [SimState, hReg, hRo, hRoB, hSt, hFr, hSucc]
        | exit =>
          simp only [expectedDecodedInsn, Option.some.injEq] at hExp
          subst hExp
          simp only [stepAt, rawStepAt]
          cases hSFr : s.frames with
          | nil => simp [hSFr, hFr, SimState, hReg, hMem, hHost, hRo, hRoB]
          | cons _ _ => simp [hSFr, hFr, popFrame, SimState, hReg, hMem, hHost, hRo, hRoB, hSt]
        | lddwRodata _ _ =>
          simp only [expectedDecodedInsn, Option.some.injEq] at hExp
          subst hExp
          simp only [stepAt, applyStraight, rawStepAt, rawApplyStraight, execInsnChecked, execInsn,
            hReg, hMem, hRo, hRoB, Insn.slotCount]
          exact ⟨rfl, rfl, hHost, rfl, rfl, rfl, hFr, fun _ => hSucc.symm⟩
        | alu64Reg _ _ _ | alu64Imm _ _ _ | alu32Reg _ _ _ | alu32Imm _ _ _ | neg64 _
        | lddw _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ =>
          simp only [expectedDecodedInsn, Option.some.injEq] at hExp
          subst hExp
          simp only [stepAt, applyStraight, rawStepAt, rawApplyStraight, hReg, hMem, hRo]
          cases execInsnChecked _ { regs := s.regs, mem := s.mem, rodataBase := s.rodataBase } with
          | error _ => simp [SimState, hHost, hRoB, hFr]
          | ok _ => simp [SimState, hHost, hRoB, hFr, hSucc]
    · right
      simp only [hLt, ↓reduceDIte] at hStep
      cases hStep
      have hGe : insns.toList.length ≤ s.pc := by simpa using Nat.le_of_not_lt hLt
      have hSlotAll : r.pc = asm.insnCount := by
        rw [hRpc, slotAt, List.take_of_length_le hGe, ← (assemble_slot_and_byte_size insns roBase roSz asm wf.hAsm).1]
      have hNone : decodeInsnAt asm.bytes r.pc = none := by
        have hNotLe : ¬ (r.pc * 8 + 8 ≤ asm.bytes.size) := by
          rw [hSlotAll, (assemble_slot_and_byte_size insns roBase roSz asm wf.hAsm).2]
          omega
        simp [decodeInsnAt, decodeWordAt, hNotLe, bind, Option.bind]
      refine ⟨{ r with status := .trapped }, by simp [rawMachineStep?, hSt.trans hStat, hNone], ?_⟩
      simp [SimState, hReg, hMem, hHost, hRo, hRoB, hFr]

private theorem assemble_fwd_run {insns : Array Insn} {roBase : UInt64} {roSz : Nat} {asm : AssembledText}
    (wf : WfAsm insns roBase roSz asm) (rodata : ByteArray) :
    ∀ n s r, SimState insns roBase s r →
      ∃ k, SimState insns roBase (machineRun insns rodata n s) (rawMachineRun asm.bytes rodata k r)
  | 0, _, _, hSim => ⟨0, hSim⟩
  | n + 1, s, r, hSim => by
    obtain ⟨k, hSimK⟩ := assemble_fwd_run wf rodata n s r hSim
    cases hSt : machineStep? insns rodata (machineRun insns rodata n s) with
    | none =>
      rw [machineRun, hSt]
      exact ⟨k, hSimK⟩
    | some s' =>
      rw [machineRun, hSt]
      rcases assemble_step_sim wf rodata _ _ s' hSimK hSt with hLbl | ⟨r', hr', hSim'⟩
      · exact ⟨k, hLbl.2.2⟩
      · refine ⟨k + 1, ?_⟩
        rw [rawMachineRun, hr']
        exact hSim'

private theorem skip_labels (insns : Array Insn) (roBase : UInt64) (rodata : ByteArray) :
    ∀ m s r, SimState insns roBase s r → insns.size - s.pc ≤ m →
      ∃ d s1, machineRun insns rodata d s = s1 ∧ SimState insns roBase s1 r ∧
        (s1.status = .running → ¬(s1.pc < insns.size ∧ ∃ lbl, insns[s1.pc]? = some (.label lbl)))
  | 0, s, r, hSim, hm => ⟨0, s, rfl, hSim, fun _ ⟨hlt, _⟩ => by omega⟩
  | m + 1, s, r, hSim, hm => by
    by_cases hHit : s.status = .running ∧ s.pc < insns.size ∧ ∃ lbl, insns[s.pc]? = some (.label lbl)
    · rcases hHit with ⟨hRun, hLt, lbl, hEq⟩
      have hEq' : insns[s.pc] = .label lbl := by simpa [hLt] using hEq
      have hStep : machineStep? insns rodata s = some { s with pc := s.pc + 1 } := by
        simp [machineStep?, hRun, hLt, hEq', stepAt, applyStraight, execInsnChecked, execInsn]
      rcases hSim with ⟨hReg, hMem, hHost, hRo, hRoB, hSt, hFr, hPc⟩
      have hSim' : SimState insns roBase { s with pc := s.pc + 1 } r :=
        ⟨hReg, hMem, hHost, hRo, hRoB, hSt, hFr, fun _ => by
          rw [hPc hRun, slotAt_succ insns.toList s.pc (by simpa using hLt), Array.getElem_toList, hEq']
          rfl⟩
      obtain ⟨d, s1, hRunD, hSim1, hNo⟩ := skip_labels insns roBase rodata m { s with pc := s.pc + 1 } r hSim'
        (show insns.size - (s.pc + 1) ≤ m by omega)
      refine ⟨1 + d, s1, ?_, hSim1, hNo⟩
      rw [machineRun_add, show machineRun insns rodata 1 s = { s with pc := s.pc + 1 } from by
        simp [machineRun, hStep], hRunD]
    · exact ⟨0, s, rfl, hSim, fun hRun hB => hHit ⟨hRun, hB⟩⟩

private theorem assemble_bwd_run {insns : Array Insn} {roBase : UInt64} {roSz : Nat} {asm : AssembledText}
    (wf : WfAsm insns roBase roSz asm) (rodata : ByteArray) :
    ∀ k s r, SimState insns roBase s r →
      ∃ n, SimState insns roBase (machineRun insns rodata n s) (rawMachineRun asm.bytes rodata k r)
  | 0, _, _, hSim => ⟨0, hSim⟩
  | k + 1, s, r, hSim => by
    obtain ⟨n0, hSim0⟩ := assemble_bwd_run wf rodata k s r hSim
    obtain ⟨d, s1, hRunD, hSim1, hNoLbl⟩ := skip_labels insns roBase rodata insns.size
      (machineRun insns rodata n0 s) (rawMachineRun asm.bytes rodata k r) hSim0 (Nat.sub_le _ _)
    cases hRStat : (rawMachineRun asm.bytes rodata k r).status with
    | halted | trapped =>
      rw [rawMachineRun, rawMachineStep?_not_running asm.bytes rodata _ (hRStat ▸ Status.noConfusion)]
      exact ⟨n0, hSim0⟩
    | running =>
      have hSStat : s1.status = .running := hSim1.2.2.2.2.2.1.symm.trans hRStat
      have hStep1 : ∃ s2, machineStep? insns rodata s1 = some s2 :=
        if hLt : s1.pc < insns.size then ⟨stepAt insns s1 insns[s1.pc], by simp [machineStep?, hSStat, hLt]⟩
        else ⟨{ s1 with status := .trapped }, by simp [machineStep?, hSStat, hLt]⟩
      rcases hStep1 with ⟨s2, hStep1⟩
      rcases assemble_step_sim wf rodata s1 _ s2 hSim1 hStep1 with hLbl | ⟨r', hr', hSim2⟩
      · exact absurd ⟨hLbl.1, hLbl.2.1⟩ (hNoLbl hSStat)
      · refine ⟨n0 + d + 1, ?_⟩
        rw [machineRun_add, machineRun_add, hRunD, machineRun]
        dsimp only [machineRun]
        rw [hStep1, rawMachineRun, hr']
        exact hSim2

/-- **THEOREM (`assemble_sound`)**: Universal weak bisimulation between `ProgramMachine` over
    `insns` and `RawSbpfMachine` decoding raw 8-byte words from `asm.bytes`. -/
theorem assemble_sound (insns : Array Insn) (roBase : UInt64) (roSz : Nat) (asm : AssembledText)
    (hAsm : assemble insns roBase roSz = .ok asm) (hUniq : uniqueLabels (labelNames insns.toList) = true)
    (hRegs : insns.toList.all insnRegsFit4 = true)
    (hCall32 : callOffsetsFitInt32 (collectLabelsFrom insns.toList [] 0).1 insns.toList 0 = true)
    (hSys : noSyscallCollision insns = true) (rodata : ByteArray) (x : Input) (y : Output)
    (hRoBase : x.rodataBase = roBase) :
    MachineHalts insns rodata x y ↔ RawMachineHalts asm.bytes rodata x y := by
  let wf : WfAsm insns roBase roSz asm := ⟨hAsm, hUniq, hRegs, hCall32, hSys⟩
  have hRefl : SimState insns roBase (initState x) (initState x) :=
    ⟨rfl, rfl, rfl, rfl, hRoBase, rfl, rfl, fun _ => rfl⟩
  constructor
  · intro ⟨s0, sN, ⟨hs0, hMir⟩, ⟨fuel, hRun⟩, hSt, hRet, hMem, hHost⟩
    subst hs0
    obtain ⟨k, hSimK⟩ := assemble_fwd_run wf rodata fuel (initState x) (initState x) hRefl
    rcases (hRun ▸ hSimK) with ⟨hReg, hMemK, hHostK, _, _, hStK, _, _⟩
    exact ⟨initState x, rawMachineRun asm.bytes rodata k (initState x), ⟨rfl, hMir⟩, ⟨k, rfl⟩,
      hStK.trans hSt, hRet.trans (congrFun hReg.symm _), hMem.trans hMemK.symm, hHost.trans hHostK.symm⟩
  · intro ⟨r0, rN, ⟨hr0, hMir⟩, ⟨fuel, hRun⟩, hSt, hRet, hMem, hHost⟩
    subst hr0
    obtain ⟨n, hSimN⟩ := assemble_bwd_run wf rodata fuel (initState x) (initState x) hRefl
    rcases (hRun ▸ hSimN) with ⟨hReg, hMemN, hHostN, _, _, hStN, _, _⟩
    exact ⟨initState x, machineRun insns rodata n (initState x), ⟨rfl, hMir⟩, ⟨n, rfl⟩,
      hStN.symm.trans hSt, hRet.trans (congrFun hReg _), hMem.trans hMemN, hHost.trans hHostN⟩
/-! ### 3. Kernel-Checked ELF `.text` Execution Witnesses (`decide +kernel`) -/
def elfWitnessProg : Array Insn := #[
  .label "entry", .lddw .r1 0x0000000100000005, .alu64Imm .mov .r2 3, .alu64Reg .add .r1 .r2,
  .jccImm .eq .r1 0 "trap_lbl", .callSyscall "sol_log_64_", .callLocal "helper", .exit,
  .label "trap_lbl", .alu64Imm .mov .r0 99, .exit,
  .label "helper", .alu32Imm .mov .r0 42, .exit]
theorem witness_elf_text_exec_agrees :
    let inp : Input := { ptr := 0x100, initMem := fun _ => 0, initStackSp := 0x2000, hostState := {} }
    (match emitElf elfWitnessProg ByteArray.empty with
    | .ok (elf, asm) =>
      let text := elf.extract 120 (120 + asm.bytes.size)
      let s := machineRun elfWitnessProg ByteArray.empty 11 (initState inp)
      let r := rawMachineRun text ByteArray.empty 9 (initState inp)
      text == asm.bytes && s.status == .halted && r.status == .halted &&
        s.regs .r0 == 42 && r.regs .r0 == 42 && s.regs .r1 == 0x100000008 &&
        r.regs .r1 == 0x100000008 && s.host.logs == r.host.logs
    | .error _ => false) = true := by decide +kernel
end LeanSVM.SBPF.AssembleSound
