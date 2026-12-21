/-
  LeanSVM.Compiler.ProgramMachine
  Step 24 of `aeyakovenko/lean-svm#70`: deterministic sBPF v3 machine over symbolic
  `SBPF.Insn`, observed via `LowerObservation.Input` / `Output`. Straight-line ops agree
  with `Proofs.execInsn` on success and trap on division/modulo by zero. A local `call`
  pushes `(r6, r7, r8, r9, r10, retPc)`, bumps `r10`
  by 4096, and lands at `pc + 1 + imm`. Syscalls use `solanaSyscallSem` on `r1..r5` (`r0`
  result). `exit` restores the caller, or halts with `r0` on an empty frame stack.
-/
import LeanSVM.Compiler.ObservationCore

namespace LeanSVM.Compiler.ProgramMachine

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerObservation

/-! ## State -/

/-- Flat byte-addressable memory (`LowerObservation` `initMem` / `finalMem`). -/
abbrev Mem := UInt64 → UInt8

/-- Host environment threaded through `solanaSyscallSem` (`SvmMeta`). -/
abbrev Host := SvmMeta

/-- sBPF v3 frame size. Each local call bumps `r10` by this many bytes. -/
def frameBytes : UInt64 := 4096

/-- Solana call-depth limit (`maxCallDepth`). One past this traps. -/
def maxCallDepth : Nat := 64

/-- Callee-saved registers and the return PC, saved by the VM on `call`. -/
structure CallFrame where
  r6 : UInt64
  r7 : UInt64
  r8 : UInt64
  r9 : UInt64
  r10 : UInt64
  retPc : Nat
  deriving Repr, DecidableEq

/-- Running, halted (`r0` is the return code), or trapped. -/
inductive Status where
  | running
  | halted
  | trapped
  deriving DecidableEq, Repr

/-- Concrete sBPF machine: PC, `r0..r10`, memory, host, frame stack, rodata base. -/
structure MachineState where
  pc : Nat
  regs : Reg → UInt64
  mem : Mem
  host : Host
  frames : List CallFrame
  rodataBase : UInt64
  status : Status

/-! ## Initialization (`r1 = x.ptr`, `r10 = x.initStackSp`) -/

/-- Entry register file: `r1` is the input pointer, `r10` the stack pointer, else `0`. -/
def initReg (x : Input) : Reg → UInt64 :=
  fun r =>
    if r == Reg.r1 then x.ptr
    else if r == Reg.r10 then x.initStackSp
    else 0

/-- Initial machine at PC `0`, running, with an empty frame stack. -/
def initState (x : Input) : MachineState where
  pc := 0
  regs := initReg x
  mem := x.initMem
  host := x.hostState
  frames := []
  rodataBase := x.rodataBase
  status := .running

/-- Initial state of `x`. Rodata bytes are mirrored in `x.initMem` at `x.rodataBase`. -/
def MachineInputRel (rodata : ByteArray) (x : Input) (s : MachineState) : Prop :=
  s = initState x ∧ RodataMirror x.initMem x.rodataBase rodata

/-- Halted machine yields return code `r0`, final memory, and final host. -/
def MachineOutputRel (s : MachineState) (y : Output) : Prop :=
  s.status = .halted ∧
  y.retCode = s.regs Reg.r0 ∧
  y.finalMem = s.mem ∧
  y.finalHost = s.host

theorem MachineInputRel.entry_regs (rodata : ByteArray) (x : Input) (s : MachineState)
    (h : MachineInputRel rodata x s) :
    s.regs Reg.r1 = x.ptr ∧ s.regs Reg.r10 = x.initStackSp ∧
    s.rodataBase = x.rodataBase ∧ s.pc = 0 ∧ s.frames = [] ∧
    s.status = .running ∧ RodataMirror s.mem s.rodataBase rodata := by
  unfold MachineInputRel initState initReg at h
  rcases h with ⟨rfl, hMir⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hMir⟩

/-! ## One step -/

/-- Resolve `tgt` and jump, or trap if the label is missing. -/
def jumpTo (insns : Array SBPF.Insn) (s : MachineState) (tgt : String) : MachineState :=
  match findLabelIdx insns tgt with
  | some tpc => { s with pc := tpc }
  | none => { s with status := .trapped }

/-- Push a frame and bump `r10`. `retPc` is the instruction after the call. -/
def pushFrame (s : MachineState) (retPc tpc : Nat) : MachineState :=
  let fr : CallFrame :=
    { r6 := s.regs Reg.r6, r7 := s.regs Reg.r7, r8 := s.regs Reg.r8
      r9 := s.regs Reg.r9, r10 := s.regs Reg.r10, retPc := retPc }
  { s with
    frames := fr :: s.frames
    pc := tpc
    regs := fun r =>
      if r == Reg.r10 then s.regs Reg.r10 + frameBytes else s.regs r }

/-- Pop `fr`, restore `r6..r10`, and resume at `fr.retPc`. `r0` is preserved. -/
def popFrame (s : MachineState) (fr : CallFrame) (rest : List CallFrame) : MachineState :=
  { s with
    frames := rest
    pc := fr.retPc
    regs := fun r =>
      if r == Reg.r6 then fr.r6
      else if r == Reg.r7 then fr.r7
      else if r == Reg.r8 then fr.r8
      else if r == Reg.r9 then fr.r9
      else if r == Reg.r10 then fr.r10
      else s.regs r }

/-- Straight-line step: checked execution, then PC + 1 on success, otherwise trap.
    Control ops are dispatched by `stepAt` before reaching this function. -/
def applyStraight (s : MachineState) (insn : SBPF.Insn) : MachineState :=
  let m : MachState := { regs := s.regs, mem := s.mem, rodataBase := s.rodataBase }
  match Proofs.execInsnChecked insn m with
  | .error _ => { s with status := .trapped }
  | .ok m' => { s with regs := m'.regs, mem := m'.mem, pc := s.pc + 1, status := .running }

/-- Successful checked steps reuse the total semantics, including
    `evalIRStmt_refines_emitStmt_spill`, in Steps 25–28. -/
theorem applyStraight_ok_eq_execInsn (s : MachineState) (insn : SBPF.Insn) (m' : MachState)
    (hOk : Proofs.execInsnChecked insn
      { regs := s.regs, mem := s.mem, rodataBase := s.rodataBase } = .ok m') :
    applyStraight s insn =
      let m := execInsn insn { regs := s.regs, mem := s.mem, rodataBase := s.rodataBase }
      { s with regs := m.regs, mem := m.mem, pc := s.pc + 1, status := .running } := by
  simp only [applyStraight, hOk]
  rw [Proofs.execInsnChecked_ok_eq_execInsn insn _ m' hOk]

/-- sBPF v3 syscalls read the actual `r1..r5`, without zero-filling registers.
    `solanaSyscallSem` ignores unused trailing arguments for runtime arities below five,
    while `sol_log_64_` uses all five (as do the other five-argument syscalls).
    Step 27 (`checkCallRefinement`) must enforce exact symbol-specific syscall arity,
    matching `hardwareIntrinsicRuntimeArity`, so IR and machine agree on every live
    syscall argument register. A failed syscall traps. -/
def callSyscall (s : MachineState) (sym : String) : MachineState :=
  let args :=
    (s.regs Reg.r1, s.regs Reg.r2, s.regs Reg.r3, s.regs Reg.r4, s.regs Reg.r5)
  match solanaSyscallSem.call sym args s.mem s.host with
  | none => { s with status := .trapped }
  | some (rv, mem', host') =>
    { s with
      pc := s.pc + 1
      mem := mem'
      host := host'
      regs := fun r => if r == Reg.r0 then rv else s.regs r }

/-- Execute `insn` at `s.pc`. `rodata` is not read: loads use flat `mem`.
    Calls, jumps, and exit are handled before `applyStraight`. In particular,
    `Proofs.isStraightInsn` alone does not exclude calls, so it is not a dispatch guard. -/
def stepAt (insns : Array SBPF.Insn) (s : MachineState) (insn : SBPF.Insn) : MachineState :=
  match insn with
  | .ja tgt => jumpTo insns s tgt
  | .jccReg cond dst src tgt =>
    if evalJmpCond cond (s.regs dst) (s.regs src) then
      jumpTo insns s tgt
    else
      { s with pc := s.pc + 1 }
  | .jccImm cond dst imm tgt =>
    if evalJmpCond cond (s.regs dst) (signExt32 imm) then
      jumpTo insns s tgt
    else
      { s with pc := s.pc + 1 }
  | .callLocal tgt =>
    if s.frames.length + 1 ≥ maxCallDepth then
      { s with status := .trapped }
    else
      match findLabelIdx insns tgt with
      | none => { s with status := .trapped }
      | some tpc => pushFrame s (s.pc + 1) tpc
  | .callSyscall sym => callSyscall s sym
  | .exit =>
    match s.frames with
    | [] => { s with status := .halted }
    | fr :: rest => popFrame s fr rest
  | other => applyStraight s other

/-- One transition from a running state. Halted and trapped states do not step. -/
def machineStep? (insns : Array SBPF.Insn) (_rodata : ByteArray) (s : MachineState) :
    Option MachineState :=
  match s.status with
  | .halted => none
  | .trapped => none
  | .running =>
    if h : s.pc < insns.size then
      some (stepAt insns s insns[s.pc])
    else
      some { s with status := .trapped }

/-- Small-step relation. `rodata` is the pool image mirrored by `MachineInputRel`. -/
def MachineStep (insns : Array SBPF.Insn) (rodata : ByteArray) :
    MachineState → MachineState → Prop :=
  fun s s' => machineStep? insns rodata s = some s'

/-- Fuel-indexed iteration. A missing step leaves the state unchanged. -/
def machineRun (insns : Array SBPF.Insn) (rodata : ByteArray) :
    Nat → MachineState → MachineState
  | 0, s => s
  | n + 1, s =>
    match machineStep? insns rodata (machineRun insns rodata n s) with
    | some s' => s'
    | none => machineRun insns rodata n s

/-- Constant-stack `machineRun`: steps forward from `s` and stops at the first `none`. -/
def machineRunTR (insns : Array SBPF.Insn) (rodata : ByteArray) :
    Nat → MachineState → MachineState :=
  SBPF.stepRunTR (machineStep? insns rodata)

@[csimp] theorem machineRun_eq_TR : @machineRun = @machineRunTR := by
  funext insns rodata
  exact SBPF.stepRun_eq_TR _ _ (fun _ => rfl) (fun _ _ _ h => by rw [machineRun, h])
    (fun _ _ h => by rw [machineRun, h])

/-- `x` runs to a halt whose observable result is `y`. -/
def MachineHalts (insns : Array SBPF.Insn) (rodata : ByteArray) (x : Input) (y : Output) :
    Prop :=
  ∃ s0 sN, MachineInputRel rodata x s0 ∧
    (∃ fuel, machineRun insns rodata fuel s0 = sN) ∧
    MachineOutputRel sN y

/-! ## Determinism -/

theorem machineStep?_not_running (insns : Array SBPF.Insn) (rodata : ByteArray)
    (s : MachineState) (h : s.status ≠ .running) :
    machineStep? insns rodata s = none := by
  unfold machineStep?
  revert h
  cases s.status with
  | running =>
    intro h
    exact absurd rfl h
  | halted =>
    intro _
    rfl
  | trapped =>
    intro _
    rfl

theorem machineRun_succ (insns : Array SBPF.Insn) (rodata : ByteArray)
    (n : Nat) (s : MachineState) :
    machineRun insns rodata (Nat.succ n) s =
      match machineStep? insns rodata (machineRun insns rodata n s) with
      | some s' => s'
      | none => machineRun insns rodata n s := rfl

theorem machineRun_status_stable (insns : Array SBPF.Insn) (rodata : ByteArray)
    (s : MachineState) (n k : Nat)
    (h : (machineRun insns rodata n s).status ≠ .running) :
    machineRun insns rodata (n + k) s = machineRun insns rodata n s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hRun : machineRun insns rodata (n + k) s = machineRun insns rodata n s := ih
    have hStat : (machineRun insns rodata (n + k) s).status ≠ .running := by
      rw [hRun]
      exact h
    rw [Nat.add_succ, machineRun_succ]
    rw [machineStep?_not_running insns rodata (machineRun insns rodata (n + k) s) hStat]
    exact hRun

theorem machineStep_deterministic (insns : Array SBPF.Insn) (rodata : ByteArray)
    (s a b : MachineState)
    (ha : MachineStep insns rodata s a) (hb : MachineStep insns rodata s b) :
    a = b := by
  unfold MachineStep at ha hb
  rw [ha] at hb
  injection hb

theorem machineHalts_deterministic (insns : Array SBPF.Insn) (rodata : ByteArray)
    (x : Input) (y₁ y₂ : Output)
    (h₁ : MachineHalts insns rodata x y₁) (h₂ : MachineHalts insns rodata x y₂) :
    y₁ = y₂ := by
  unfold MachineHalts MachineInputRel MachineOutputRel at h₁ h₂
  rcases h₁ with ⟨sA, sN1, ⟨hsA, _⟩, ⟨f1, hRun1⟩, hSt1, hRet1, hMem1, hHost1⟩
  rcases h₂ with ⟨sB, sN2, ⟨hsB, _⟩, ⟨f2, hRun2⟩, hSt2, hRet2, hMem2, hHost2⟩
  have hStart : sA = sB := hsA.trans hsB.symm
  subst hStart
  have hNe1 : (machineRun insns rodata f1 sA).status ≠ .running := by
    rw [hRun1, hSt1]
    intro hEq
    cases hEq
  have hNe2 : (machineRun insns rodata f2 sA).status ≠ .running := by
    rw [hRun2, hSt2]
    intro hEq
    cases hEq
  have hSame : sN1 = sN2 := by
    cases (inferInstance : Decidable (f1 ≤ f2)) with
    | isTrue hle =>
      have hS := machineRun_status_stable insns rodata sA f1 (f2 - f1) hNe1
      have hRun : machineRun insns rodata f2 sA = machineRun insns rodata f1 sA := by
        rw [Nat.add_sub_of_le hle] at hS
        exact hS
      rw [← hRun1, ← hRun2]
      exact hRun.symm
    | isFalse hgt =>
      have hle : f2 ≤ f1 := Nat.le_of_not_le hgt
      have hS := machineRun_status_stable insns rodata sA f2 (f1 - f2) hNe2
      have hRun : machineRun insns rodata f1 sA = machineRun insns rodata f2 sA := by
        rw [Nat.add_sub_of_le hle] at hS
        exact hS
      rw [← hRun1, ← hRun2]
      exact hRun
  subst hSame
  exact Output.ext (hRet1.trans hRet2.symm) (hMem1.trans hMem2.symm)
    (hHost1.trans hHost2.symm)

/-! ## Witness: callee-saved `r6` / `r10` survive a local call that returns 42 -/

/-- Entry stores `7` in `r6`, calls `helper`, and exits. The helper writes `42` to `r0`,
    clobbers `r6`, and exits. -/
def witnessInsns : Array SBPF.Insn := #[
  .alu64Imm .mov Reg.r6 7,
  .callLocal "helper",
  .exit,
  .label "helper",
  .alu64Imm .mov Reg.r0 42,
  .alu64Imm .mov Reg.r6 99,
  .exit]

/-- Input pointer `0x100000000`, stack `0x200001000`, empty rodata image. -/
def witnessInput : Input where
  ptr := 0x100000000
  initMem := fun _ => 0
  initStackSp := 0x200001000
  rodataBase := 0
  hostState := {}

/-- Observable result of `witnessInsns`: return code `42`, memory and host unchanged. -/
def witnessOutput : Output where
  retCode := 42
  finalMem := witnessInput.initMem
  finalHost := witnessInput.hostState

/-- State of the witness after `n` steps from `witnessInput`. -/
def witnessRun (n : Nat) : MachineState :=
  machineRun witnessInsns ByteArray.empty n (initState witnessInput)

theorem witness_local_call_restores_and_halts :
    (witnessRun 1).regs Reg.r6 = 7 ∧
    (witnessRun 2).regs Reg.r10 = witnessInput.initStackSp + frameBytes ∧
    (witnessRun 2).frames.length = 1 ∧
    (witnessRun 5).regs Reg.r0 = 42 ∧
    (witnessRun 5).regs Reg.r6 = 99 ∧
    (witnessRun 6).pc = 2 ∧
    (witnessRun 6).frames = [] ∧
    (witnessRun 6).regs Reg.r6 = 7 ∧
    (witnessRun 6).regs Reg.r10 = witnessInput.initStackSp ∧
    (witnessRun 7).status = .halted ∧
    (witnessRun 7).regs Reg.r0 = 42 ∧
    MachineHalts witnessInsns ByteArray.empty witnessInput witnessOutput := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold MachineHalts MachineInputRel MachineOutputRel
  refine ⟨initState witnessInput, witnessRun 7, ⟨rfl, ?_⟩, ⟨7, rfl⟩, rfl, rfl, rfl, rfl⟩
  intro k hk
  have hSize : ByteArray.empty.size = 0 := rfl
  rw [hSize] at hk
  exact absurd hk (Nat.not_lt_zero k)

/-! ## Negative witness: division by zero traps before exit -/

/-- A zero divisor must trap instead of producing zero and reaching `exit`. -/
def witnessDivZeroInsns : Array SBPF.Insn := #[
  .alu64Imm .mov .r0 7,
  .alu64Imm .mov .r1 0,
  .alu64Reg .div .r0 .r1,
  .exit]

/-- The third instruction traps, preserves the faulting PC and dividend, and no fuel
    can produce a halted observation, for any proposed output. -/
theorem witness_div_zero_traps :
    let run := fun n => machineRun witnessDivZeroInsns ByteArray.empty n (initState witnessInput)
    (run 2).status = .running ∧
    (run 3).status = .trapped ∧
    (run 3).pc = 2 ∧
    (run 3).regs .r0 = 7 ∧
    ∀ y, ¬ MachineHalts witnessDivZeroInsns ByteArray.empty witnessInput y := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro y hHalts
  rcases hHalts with ⟨s0, sN, ⟨rfl, _⟩, ⟨fuel, hRun⟩, hHalted, _⟩
  have hTrap :
      (machineRun witnessDivZeroInsns ByteArray.empty 3 (initState witnessInput)).status =
        .trapped := rfl
  have hNever : ∀ n,
      (machineRun witnessDivZeroInsns ByteArray.empty n (initState witnessInput)).status ≠
        .halted := by
    intro n
    cases n with
    | zero =>
      intro hEq
      cases hEq
    | succ n =>
      cases n with
      | zero =>
        intro hEq
        cases hEq
      | succ n =>
        cases n with
        | zero =>
          intro hEq
          cases hEq
        | succ k =>
          have hStable := machineRun_status_stable witnessDivZeroInsns ByteArray.empty
            (initState witnessInput) 3 k (by
              rw [hTrap]
              decide)
          rw [show k + 1 + 1 + 1 = 3 + k by omega, hStable, hTrap]
          decide
  rw [← hRun] at hHalted
  exact hNever fuel hHalted

end LeanSVM.Compiler.ProgramMachine
