/-
  LeanSVM.Compiler.ProgramBlockRefinement
  Step 25 of `aeyakovenko/lean-svm#70`: straight-line block refinement on `ProgramMachine`.

  `checkBlockRefinement fc b` is an executable check (per-statement allocation, liveness and
  scratch-register safety, plus a trap-free / control-free scan of the emitted instructions) that
  implies `BlockSimulation fc b`: if the code `emitStmt` produces for `b.stmts` is placed at
  `basePc` (every `.label` resolving to its own index) and `BlockStateRel` holds at entry, then
  whenever the IR evaluates `b.stmts` the machine (`machineRun`) reaches `basePc + code length`
  with `BlockStateRel` at the live-out. `.cmp` diamonds (both layouts and both branches),
  `.rodataLoad` and spilled operands/destinations are covered by reusing
  `cmp_diamond_refines_spill`, `evalIRStmt_refines_emitStmt_spill(_rodataLoad)` and
  `ProgramMachine.applyStraight_ok_eq_execInsn`.

  Scope: `.syscall`/`.call` statements are rejected. Register-divisor `div64`/`mod64`/`div32`/
  `mod32` `.binOp`s are accepted (Step 25b): the checked machine only traps on a zero divisor, and
  the IR already steps to `none` there, so `StraightOk` (no trap, no control) of the emitted code
  follows from the divisor register holding the IR operand (`binOp_straightOk`). Immediate
  `div`/`mod` need a non-zero immediate. The compare counter `cnt` is universally
  quantified. Memory safety of each statement (`MemSafeRun`, including the `.rodataLoad` image
  equation) is a dynamic premise on the IR run. The whole-function bridge to
  `generateFuncCodeWithAlloc` and `checkAllocCert` are left to later steps.
-/
import LeanSVM.Compiler.ProgramMachine
import LeanSVM.Compiler.ProgramRefinement
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.ProgramBlockRefinement

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramMachine

local instance : LawfulBEq Loc := locLawfulBEq

def Placed (insns : Array Insn) : Nat → List Insn → Prop
  | _, [] => True
  | pc, i :: L =>
    insns[pc]? = some i ∧ (∀ l, i = .label l → findLabelIdx insns l = some pc) ∧
      Placed insns (pc + 1) L

theorem Placed_append (insns : Array Insn) (A B : List Insn) (pc : Nat) :
    Placed insns pc (A ++ B) ↔ Placed insns pc A ∧ Placed insns (pc + A.length) B := by
  induction A generalizing pc with
  | nil => simp [Placed]
  | cons a A ih =>
    simp only [List.cons_append, Placed, ih, List.length_cons]
    rw [show pc + 1 + A.length = pc + (A.length + 1) by omega]
    simp only [and_assoc]

def insnTF : Insn → Bool
  | .label _ | .ja _ | .jccReg .. | .jccImm .. | .callLocal _ | .callSyscall _ | .exit => false
  | .alu64Reg op _ _ | .alu32Reg op _ _ => op != .div && op != .mod
  | .alu64Imm op _ imm => (op != .div && op != .mod) || signExt32 imm != 0
  | .alu32Imm op _ imm => (op != .div && op != .mod) || (zeroExt32 imm).toUInt32 != 0
  | _ => true

def insnNC : Insn → Bool
  | .label _ | .ja _ | .jccReg .. | .jccImm .. | .callLocal _ | .callSyscall _ | .exit => false
  | _ => true

theorem insnTF_nc (i : Insn) (h : insnTF i = true) : insnNC i = true := by
  cases i
  all_goals first | rfl | exact absurd h (by simp [insnTF])

def toMach (ms : MachineState) : MachState :=
  { regs := ms.regs, mem := ms.mem, rodataBase := ms.rodataBase }

theorem machineRun_add (insns : Array Insn) (ro : ByteArray) (a b : Nat) (s : MachineState) :
    machineRun insns ro (a + b) s = machineRun insns ro b (machineRun insns ro a s) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, machineRun_succ, machineRun_succ, ih]

theorem machineRun_stepTo (insns : Array Insn) (ro : ByteArray) (n : Nat) (s s1 : MachineState)
    (i : Insn) (hRun : machineRun insns ro n s = s1) (hSt : s1.status = .running)
    (hGet : insns[s1.pc]? = some i) :
    machineRun insns ro (n + 1) s = stepAt insns s1 i := by
  have hLt : s1.pc < insns.size := (Array.getElem?_eq_some_iff.mp hGet).1
  have hEl : insns[s1.pc] = i := by
    have := Array.getElem?_eq_some_iff.mp hGet
    exact this.2
  rw [machineRun_succ, hRun]
  unfold machineStep?
  rw [hSt]
  simp only [hLt, ↓reduceDIte, hEl]

theorem stepAt_plain (insns : Array Insn) (s : MachineState) (i : Insn) (h : insnNC i = true) :
    stepAt insns s i = applyStraight s i := by
  cases i
  all_goals first | rfl | exact absurd h (by simp [insnNC])

theorem execInsnChecked_tf (i : Insn) (m : MachState) (h : insnTF i = true) :
    execInsnChecked i m = .ok (execInsn i m) := by
  cases i
  all_goals first | rfl | skip
  case alu64Reg op d s =>
    cases op
    all_goals simp_all (config := {decide := true})
      [insnTF, bne, execInsnChecked, evalAlu64Checked, execInsn, bind, Except.bind, pure,
       Except.pure]
  case alu64Imm op d imm =>
    cases op
    all_goals simp_all (config := {decide := true})
      [insnTF, bne, execInsnChecked, evalAlu64Checked, execInsn, bind, Except.bind, pure,
       Except.pure]
  case alu32Reg op d s =>
    cases op
    all_goals simp_all (config := {decide := true})
      [insnTF, bne, execInsnChecked, evalAlu32SBPFChecked, execInsn, bind, Except.bind, pure,
       Except.pure]
  case alu32Imm op d imm =>
    cases op
    all_goals simp_all (config := {decide := true})
      [insnTF, bne, execInsnChecked, evalAlu32SBPFChecked, execInsn, bind, Except.bind, pure,
       Except.pure]

theorem execInsn_rodataBase (i : Insn) (m : MachState) :
    (execInsn i m).rodataBase = m.rodataBase := by
  cases i
  all_goals first | rfl | skip

/-- The straight-line run of `L` from `m` never traps (and contains no control instruction). -/
def StraightOk : List Insn → MachState → Prop
  | [], _ => True
  | i :: L, m => insnNC i = true ∧ execInsnChecked i m = .ok (execInsn i m) ∧
      StraightOk L (execInsn i m)

theorem StraightOk_append (A B : List Insn) (m : MachState) :
    StraightOk (A ++ B) m ↔ StraightOk A m ∧ StraightOk B (execStraight A m) := by
  induction A generalizing m with
  | nil => simp [StraightOk]
  | cons a A ih =>
    simp only [List.cons_append, StraightOk, ih, execStraight_cons, and_assoc]

theorem StraightOk_tf (L : List Insn) (m : MachState) (h : ∀ i ∈ L, insnTF i = true) :
    StraightOk L m := by
  induction L generalizing m with
  | nil => trivial
  | cons i L ih =>
    have hi := h i (List.mem_cons_self ..)
    exact ⟨insnTF_nc i hi, execInsnChecked_tf i m hi,
      ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj))⟩

theorem StraightOk_push (arr : Array Insn) (x : Insn) (m : MachState)
    (ha : StraightOk arr.toList m) (hx : insnTF x = true) : StraightOk (arr.push x).toList m := by
  rw [Array.toList_push, StraightOk_append]
  exact ⟨ha, StraightOk_tf _ _ (by simpa using hx)⟩

/-- Non-zero divisor guard for the trapping `div`/`mod` operators (low 32 bits for `*32`). -/
def DivOk (op : BinOp) (v : UInt64) : Prop :=
  ((op = .div64 ∨ op = .mod64) → v ≠ 0) ∧ ((op = .div32 ∨ op = .mod32) → v.toUInt32 ≠ 0)

theorem alu64_ok (op : BinOp) (d s : Reg) (m : MachState) (h32 : op.is32 = false)
    (hg : DivOk op (m.regs s)) :
    execInsnChecked (.alu64Reg op.toAluOp d s) m = .ok (execInsn (.alu64Reg op.toAluOp d s) m) := by
  obtain ⟨h1, -⟩ := hg
  cases op
  all_goals simp_all (config := {decide := true})
    [BinOp.toAluOp, execInsnChecked, evalAlu64Checked, execInsn, bind, Except.bind,
     pure, Except.pure]

theorem alu32_ok (op : BinOp) (d s : Reg) (m : MachState) (h32 : op.is32 = true)
    (hg : DivOk op (m.regs s)) :
    execInsnChecked (.alu32Reg op.toAluOp d s) m = .ok (execInsn (.alu32Reg op.toAluOp d s) m) := by
  obtain ⟨-, h2⟩ := hg
  cases op
  all_goals simp_all (config := {decide := true})
    [BinOp.toAluOp, execInsnChecked, evalAlu32SBPFChecked, execInsn, bind, Except.bind,
     pure, Except.pure]

theorem emitAlu_ok (op : BinOp) (d s : Reg) (acc : Array Insn) (st0 : MachState)
    (hacc : StraightOk acc.toList st0) (hg : DivOk op ((execStraight acc.toList st0).regs s)) :
    StraightOk ((if op.is32 then
                   let acc1 := acc.push (.alu32Reg op.toAluOp d s)
                   if op.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov d d) else acc1
                 else acc.push (.alu64Reg op.toAluOp d s)).toList) st0 := by
  have hOne : ∀ i : Insn, insnNC i = true →
      execInsnChecked i (execStraight acc.toList st0) = .ok (execInsn i (execStraight acc.toList st0)) →
      StraightOk (acc.push i).toList st0 := by
    intro i hnc hok
    rw [Array.toList_push, StraightOk_append]
    exact ⟨hacc, hnc, hok, trivial⟩
  cases h32 : op.is32
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hOne _ rfl (alu64_ok op d s _ h32 hg)
  · simp only [↓reduceIte]
    have h1 := hOne _ rfl (alu32_ok op d s _ h32 hg)
    cases hsx : op.toAluOp.signExtendsInAlu32
    · simpa only [Bool.false_eq_true, ↓reduceIte] using h1
    · simp only [↓reduceIte]
      exact StraightOk_push _ _ _ h1 (by simp (config := {decide := true}) [insnTF, bne])

theorem straight_run (insns : Array Insn) (ro : ByteArray) (L : List Insn) :
    ∀ s : MachineState, s.status = .running → Placed insns s.pc L → StraightOk L (toMach s) →
      machineRun insns ro L.length s =
        { s with regs := (execStraight L (toMach s)).regs,
                 mem := (execStraight L (toMach s)).mem, pc := s.pc + L.length } := by
  induction L with
  | nil =>
    intro s _ _ _
    cases s
    rfl
  | cons i L ih =>
    intro s hSt hPl hOk
    obtain ⟨hI, hOk1, hTail⟩ := hOk
    have hStep := machineRun_stepTo insns ro 0 s s i rfl hSt hPl.1
    rw [stepAt_plain insns s i hI] at hStep
    have hApp := applyStraight_ok_eq_execInsn s i (execInsn i (toMach s)) hOk1
    have hLen : (i :: L).length = 1 + L.length := by
      simp only [List.length_cons]
      omega
    have hRun1 : machineRun insns ro 1 s =
        { s with regs := (execInsn i (toMach s)).regs, mem := (execInsn i (toMach s)).mem,
                 pc := s.pc + 1, status := .running } := by
      rw [Nat.zero_add] at hStep
      rw [hStep]
      exact hApp
    generalize hM : execInsn i (toMach s) = m1 at hRun1 hTail
    have hRb : m1.rodataBase = s.rodataBase := by
      rw [← hM]
      exact execInsn_rodataBase i (toMach s)
    have hTM : toMach (MachineState.mk (s.pc + 1) m1.regs m1.mem s.host s.frames s.rodataBase
        Status.running) = m1 := by
      cases m1
      unfold toMach
      simp only at hRb
      simp only [hRb]
    have hIH := ih { s with regs := m1.regs, mem := m1.mem, pc := s.pc + 1, status := .running }
      rfl hPl.2.2 (hTM ▸ hTail)
    rw [hLen, machineRun_add, hRun1, hIH]
    rw [hTM, ← hM, ← execStraight_cons]
    have hPc : s.pc + 1 + L.length = s.pc + (L.length + 1) := by omega
    rw [hPc, ← hSt, Nat.add_comm L.length 1]

/-- Machine state after a successful straight instruction producing `m`. -/
def advance (s : MachineState) (m : MachState) : MachineState :=
  { s with regs := m.regs, mem := m.mem, pc := s.pc + 1, status := .running }

def RunsTo (insns : Array Insn) (ro : ByteArray) (s s' : MachineState) : Prop :=
  ∃ n, machineRun insns ro n s = s'

theorem RunsTo.trans {insns : Array Insn} {ro : ByteArray} {s1 s2 s3 : MachineState}
    (h12 : RunsTo insns ro s1 s2) (h23 : RunsTo insns ro s2 s3) : RunsTo insns ro s1 s3 := by
  rcases h12 with ⟨a, ha⟩
  rcases h23 with ⟨b, hb⟩
  exact ⟨a + b, by rw [machineRun_add, ha, hb]⟩

theorem runsTo_plain (insns : Array Insn) (ro : ByteArray) (s : MachineState) (i : Insn)
    (p : Nat) (hp : s.pc = p) (hSt : s.status = .running) (hG : insns[p]? = some i)
    (hI : insnTF i = true) : RunsTo insns ro s (advance s (execInsn i (toMach s))) := by
  subst hp
  refine ⟨0 + 1, ?_⟩
  rw [machineRun_stepTo insns ro 0 s s i rfl hSt hG, stepAt_plain insns s i (insnTF_nc i hI)]
  exact applyStraight_ok_eq_execInsn s i _ (execInsnChecked_tf i (toMach s) hI)

theorem runsTo_label (insns : Array Insn) (ro : ByteArray) (s : MachineState) (l : String)
    (p : Nat) (hp : s.pc = p) (hSt : s.status = .running) (hG : insns[p]? = some (.label l)) :
    RunsTo insns ro s { s with pc := s.pc + 1 } := by
  subst hp
  refine ⟨0 + 1, ?_⟩
  rw [machineRun_stepTo insns ro 0 s s _ rfl hSt hG]
  simp only [stepAt, applyStraight, execInsnChecked, execInsn]
  rw [← hSt]

theorem runsTo_jcc_taken (insns : Array Insn) (ro : ByteArray) (s : MachineState) (c : JmpCond)
    (a b : Reg) (t : String) (tp : Nat) (p : Nat) (hp : s.pc = p) (hSt : s.status = .running)
    (hG : insns[p]? = some (.jccReg c a b t)) (hF : findLabelIdx insns t = some tp)
    (hC : evalJmpCond c (s.regs a) (s.regs b) = true) : RunsTo insns ro s { s with pc := tp } := by
  subst hp
  refine ⟨0 + 1, ?_⟩
  rw [machineRun_stepTo insns ro 0 s s _ rfl hSt hG]
  simp only [stepAt, jumpTo, hF, hC, ↓reduceIte]

theorem runsTo_jcc_fall (insns : Array Insn) (ro : ByteArray) (s : MachineState) (c : JmpCond)
    (a b : Reg) (t : String) (p : Nat) (hp : s.pc = p) (hSt : s.status = .running)
    (hG : insns[p]? = some (.jccReg c a b t))
    (hC : evalJmpCond c (s.regs a) (s.regs b) = false) :
    RunsTo insns ro s { s with pc := s.pc + 1 } := by
  subst hp
  refine ⟨0 + 1, ?_⟩
  rw [machineRun_stepTo insns ro 0 s s _ rfl hSt hG]
  simp only [stepAt, hC]
  simp

theorem runsTo_ja (insns : Array Insn) (ro : ByteArray) (s : MachineState) (t : String)
    (tp : Nat) (p : Nat) (hp : s.pc = p) (hSt : s.status = .running)
    (hG : insns[p]? = some (.ja t))
    (hF : findLabelIdx insns t = some tp) : RunsTo insns ro s { s with pc := tp } := by
  subst hp
  refine ⟨0 + 1, ?_⟩
  rw [machineRun_stepTo insns ro 0 s s _ rfl hSt hG]
  simp only [stepAt, jumpTo, hF]

/-! ## `.cmp` diamond -/

/-- The branch diamond `emitStmt` places between the operand loads and the result store. -/
def cmpDiamond (f : Func) (c : Nat) (op : CmpOp) (lr rr tr : Reg) : List Insn :=
  if tr != lr && tr != rr then
    [.alu64Imm .mov tr 1, .jccReg op.toJmpCond lr rr s!"{f.labelPrefix}_cmp_{c}",
     .alu64Imm .mov tr 0, .label s!"{f.labelPrefix}_cmp_{c}"]
  else
    [.jccReg op.toJmpCond lr rr s!"{f.labelPrefix}_cmpt_{c}", .alu64Imm .mov tr 0,
     .ja s!"{f.labelPrefix}_cmp_{c}", .label s!"{f.labelPrefix}_cmpt_{c}", .alu64Imm .mov tr 1,
     .label s!"{f.labelPrefix}_cmp_{c}"]

theorem storeVReg_append (alloc : AllocResult) (v : VReg) (src : Reg) (acc : Array Insn) :
    storeVReg alloc v src acc = acc ++ storeVReg alloc v src #[] := by
  unfold storeVReg
  cases getLoc alloc v with
  | reg r =>
    by_cases h : (r == src) = true
    all_goals simp [h]
  | stack off => simp
  | imm val => simp

/-- Result register of the `.cmp` diamond, as chosen by `emitStmt`. -/
def cmpTarget (alloc : AllocResult) (d : VReg) (lr rr : Reg) : Reg :=
  match getLoc alloc d with
  | .reg dr => if dr != lr && dr != rr then dr else Reg.r0
  | .stack _ | .imm _ => Reg.r0

theorem emitCmp_toList (f : Func) (alloc : AllocResult) (op : CmpOp) (d l r : VReg) (c : Nat)
    (lr rr : Reg) (o1 o2 : Array Insn)
    (h1 : loadVReg alloc l Reg.r0 #[] = (lr, o1)) (h2 : loadVReg alloc r Reg.r5 o1 = (rr, o2)) :
    (emitStmt f alloc (.cmp op d l r) c #[]).1.toList =
      o2.toList ++ cmpDiamond f c op lr rr (cmpTarget alloc d lr rr) ++
        (storeVReg alloc d (cmpTarget alloc d lr rr) #[]).toList := by
  unfold emitStmt emitStmtWith
  dsimp only
  rw [h1]
  dsimp only
  rw [h2]
  dsimp only
  rw [storeVReg_append]
  unfold cmpTarget cmpDiamond
  cases hl : getLoc alloc d with
  | reg dr =>
    by_cases hc : (dr != lr && dr != rr) = true
    · simp [hc]
    · by_cases h0 : (Reg.r0 != lr && Reg.r0 != rr) = true
      all_goals simp [hc, h0]
  | stack off =>
    by_cases h0 : (Reg.r0 != lr && Reg.r0 != rr) = true
    all_goals simp [h0]
  | imm v =>
    by_cases h0 : (Reg.r0 != lr && Reg.r0 != rr) = true
    all_goals simp [h0]

theorem execInsn_movImm (m : MachState) (tr : Reg) (n : Int32) :
    execInsn (.alu64Imm .mov tr n) m = m.setReg tr (signExt32 n) := rfl

theorem sx_one : signExt32 (1 : Int32) = 1 := by decide

theorem sx_zero : signExt32 (0 : Int32) = 0 := by decide

theorem insnTF_movImm (tr : Reg) (n : Int32) : insnTF (.alu64Imm .mov tr n) = true := by
  simp (config := {decide := true}) [insnTF, bne]

/-- Machine state after the `.cmp` diamond: `tr` holds the comparison result. -/
def diamondOut (f : Func) (c : Nat) (op : CmpOp) (lr rr tr : Reg) (s : MachineState) :
    MachineState :=
  { s with regs := ((toMach s).setReg tr (if op.evalU64 (s.regs lr) (s.regs rr) then 1 else 0)).regs,
           pc := s.pc + (cmpDiamond f c op lr rr tr).length }

theorem ms_ext (a b : MachineState) (h1 : a.pc = b.pc) (h2 : a.regs = b.regs)
    (h3 : a.mem = b.mem) (h4 : a.host = b.host) (h5 : a.frames = b.frames)
    (h6 : a.rodataBase = b.rodataBase) (h7 : a.status = b.status) : a = b := by
  cases a
  cases b
  simp only at h1 h2 h3 h4 h5 h6 h7
  subst h1 h2 h3 h4 h5 h6 h7
  rfl

theorem RunsTo.of_eq {insns : Array Insn} {ro : ByteArray} {s a b : MachineState}
    (h : RunsTo insns ro s a) (e : a = b) : RunsTo insns ro s b := e ▸ h

theorem RunsTo.refl (insns : Array Insn) (ro : ByteArray) (s : MachineState) :
    RunsTo insns ro s s := ⟨0, rfl⟩

theorem RunsTo.plain {insns : Array Insn} {ro : ByteArray} {s s1 : MachineState}
    (r : RunsTo insns ro s s1) (i : Insn) (p : Nat) (hp : s1.pc = p) (hSt : s1.status = .running)
    (hG : insns[p]? = some i) (hI : insnTF i = true) :
    RunsTo insns ro s (advance s1 (execInsn i (toMach s1))) :=
  r.trans (runsTo_plain insns ro s1 i p hp hSt hG hI)

theorem RunsTo.label {insns : Array Insn} {ro : ByteArray} {s s1 : MachineState}
    (r : RunsTo insns ro s s1) (l : String) (p : Nat) (hp : s1.pc = p)
    (hSt : s1.status = .running) (hG : insns[p]? = some (.label l)) :
    RunsTo insns ro s { s1 with pc := s1.pc + 1 } :=
  r.trans (runsTo_label insns ro s1 l p hp hSt hG)

theorem RunsTo.jccTaken {insns : Array Insn} {ro : ByteArray} {s s1 : MachineState}
    (r : RunsTo insns ro s s1) (c : JmpCond) (a b : Reg) (t : String) (tp p : Nat)
    (hp : s1.pc = p) (hSt : s1.status = .running) (hG : insns[p]? = some (.jccReg c a b t))
    (hF : findLabelIdx insns t = some tp) (hC : evalJmpCond c (s1.regs a) (s1.regs b) = true) :
    RunsTo insns ro s { s1 with pc := tp } :=
  r.trans (runsTo_jcc_taken insns ro s1 c a b t tp p hp hSt hG hF hC)

theorem RunsTo.jccFall {insns : Array Insn} {ro : ByteArray} {s s1 : MachineState}
    (r : RunsTo insns ro s s1) (c : JmpCond) (a b : Reg) (t : String) (p : Nat)
    (hp : s1.pc = p) (hSt : s1.status = .running) (hG : insns[p]? = some (.jccReg c a b t))
    (hC : evalJmpCond c (s1.regs a) (s1.regs b) = false) :
    RunsTo insns ro s { s1 with pc := s1.pc + 1 } :=
  r.trans (runsTo_jcc_fall insns ro s1 c a b t p hp hSt hG hC)

theorem RunsTo.ja {insns : Array Insn} {ro : ByteArray} {s s1 : MachineState}
    (r : RunsTo insns ro s s1) (t : String) (tp p : Nat) (hp : s1.pc = p)
    (hSt : s1.status = .running) (hG : insns[p]? = some (.ja t))
    (hF : findLabelIdx insns t = some tp) : RunsTo insns ro s { s1 with pc := tp } :=
  r.trans (runsTo_ja insns ro s1 t tp p hp hSt hG hF)

theorem diamond_run (insns : Array Insn) (ro : ByteArray) (f : Func) (c : Nat) (op : CmpOp)
    (lr rr tr : Reg) (s : MachineState) (hSt : s.status = .running)
    (hPl : Placed insns s.pc (cmpDiamond f c op lr rr tr)) :
    RunsTo insns ro s (diamondOut f c op lr rr tr s) := by
  unfold cmpDiamond at hPl
  unfold diamondOut cmpDiamond
  by_cases h : (tr != lr && tr != rr) = true
  · simp only [h, ↓reduceIte] at hPl ⊢
    simp only [Placed] at hPl
    obtain ⟨g0, -, g1, -, g2, -, g3, hL3, -⟩ := hPl
    have hne : lr ≠ tr ∧ rr ≠ tr := by
      simp only [Bool.and_eq_true, bne_iff_ne] at h
      exact ⟨fun e => h.1 e.symm, fun e => h.2 e.symm⟩
    have r1 := (RunsTo.refl insns ro s).plain _ s.pc rfl hSt g0 (insnTF_movImm tr 1)
    rw [execInsn_movImm] at r1
    have hv1 : (advance s ((toMach s).setReg tr (signExt32 1))).regs lr = s.regs lr := by
      simp only [advance, MachState.setReg]
      simp [beq_iff_eq, hne.1, toMach]
    have hv2 : (advance s ((toMach s).setReg tr (signExt32 1))).regs rr = s.regs rr := by
      simp only [advance, MachState.setReg]
      simp [beq_iff_eq, hne.2, toMach]
    rw [sx_one] at r1 hv1 hv2
    by_cases hC : evalJmpCond op.toJmpCond (s.regs lr) (s.regs rr) = true
    · have hE : op.evalU64 (s.regs lr) (s.regs rr) = true := by
        rw [← CmpOp.toJmpCond_sound]
        exact hC
      have r2 := r1.jccTaken _ lr rr _ _ (s.pc + 1) rfl rfl g1 (hL3 _ rfl) (by
        rw [hv1, hv2]
        exact hC)
      have r3 := r2.label _ (s.pc + 1 + 1 + 1) rfl rfl g3
      refine r3.of_eq ?_
      apply ms_ext
      all_goals simp [advance, toMach, MachState.setReg, hE, hSt]
    · have hC' : evalJmpCond op.toJmpCond (s.regs lr) (s.regs rr) = false := by simpa using hC
      have hE : op.evalU64 (s.regs lr) (s.regs rr) = false := by
        rw [← CmpOp.toJmpCond_sound]
        exact hC'
      have r2 := r1.jccFall _ lr rr _ (s.pc + 1) rfl rfl g1 (by
        rw [hv1, hv2]
        exact hC')
      have r3 := r2.plain _ (s.pc + 1 + 1) rfl rfl g2 (insnTF_movImm tr 0)
      have r4 := r3.label _ (s.pc + 1 + 1 + 1) rfl rfl g3
      refine r4.of_eq ?_
      apply ms_ext
      all_goals simp [advance, toMach, MachState.setReg, hE, sx_zero, execInsn_movImm, hSt]
      funext r'
      by_cases hr : r' = tr
      · simp [hr]
      · simp [hr]
  · have hn : (tr != lr && tr != rr) = false := by simpa using h
    simp only [hn, Bool.false_eq_true, ↓reduceIte] at hPl ⊢
    simp only [Placed] at hPl
    obtain ⟨g0, -, g1, -, g2, -, g3, hL3, g4, -, g5, hL5, -⟩ := hPl
    by_cases hC : evalJmpCond op.toJmpCond (s.regs lr) (s.regs rr) = true
    · have hE : op.evalU64 (s.regs lr) (s.regs rr) = true := by
        rw [← CmpOp.toJmpCond_sound]
        exact hC
      have r1 := (RunsTo.refl insns ro s).jccTaken _ lr rr _ _ s.pc rfl hSt g0 (hL3 _ rfl) hC
      have r2 := r1.label _ (s.pc + 1 + 1 + 1) rfl hSt g3
      have r3 := r2.plain _ (s.pc + 1 + 1 + 1 + 1) rfl hSt g4 (insnTF_movImm tr 1)
      have r4 := r3.label _ (s.pc + 1 + 1 + 1 + 1 + 1) rfl rfl g5
      refine r4.of_eq ?_
      apply ms_ext
      all_goals simp [advance, toMach, MachState.setReg, hE, sx_one, execInsn_movImm, hSt]
    · have hC' : evalJmpCond op.toJmpCond (s.regs lr) (s.regs rr) = false := by simpa using hC
      have hE : op.evalU64 (s.regs lr) (s.regs rr) = false := by
        rw [← CmpOp.toJmpCond_sound]
        exact hC'
      have r1 := (RunsTo.refl insns ro s).jccFall _ lr rr _ s.pc rfl hSt g0 hC'
      have r2 := r1.plain _ (s.pc + 1) rfl hSt g1 (insnTF_movImm tr 0)
      have r3 := r2.ja _ _ (s.pc + 1 + 1) rfl rfl g2 (hL5 _ rfl)
      have r4 := r3.label _ (s.pc + 1 + 1 + 1 + 1 + 1) rfl rfl g5
      refine r4.of_eq ?_
      apply ms_ext
      all_goals simp [advance, toMach, MachState.setReg, hE, sx_zero, execInsn_movImm, hSt]

def isCmpStmt : Stmt → Bool
  | .cmp .. => true
  | _ => false

theorem emitStmt_cnt (f : Func) (alloc : AllocResult) (s : Stmt) (c c' : Nat) (out : Array Insn)
    (h : isCmpStmt s = false) :
    (emitStmt f alloc s c out).1 = (emitStmt f alloc s c' out).1 ∧
      (emitStmt f alloc s c out).2 = c := by
  cases s
  case cmp op d l r => simp [isCmpStmt] at h
  all_goals unfold emitStmt emitStmtWith
  all_goals dsimp only
  all_goals (repeat' split)
  all_goals exact ⟨rfl, rfl⟩

/-! ## State relation and per-statement check -/

def fcBase (fc : FuncCert) : Nat := alignedBaseStack fc.func.stackAllocBytes

def fcTotal (fc : FuncCert) : Nat := fc.alloc.totalStackBytes

/-- IR state `irst` and machine state `ms` agree on every `live` vreg (register, stack spill slot,
    or rematerialized immediate per `fc.alloc`), the stack pointer, memory outside the private
    region `priv` (which contains this frame's spill slots), and the rodata base. -/
def BlockStateRel (fc : FuncCert) (live : List VReg) (sp : UInt64) (priv : UInt64 → Prop)
    (irst : IRState) (ms : MachineState) : Prop :=
  irst.stackPtr = sp ∧ ms.regs Reg.r10 = sp ∧
  (∀ a, inFrameSpill sp (fcBase fc) (fcTotal fc) a → priv a) ∧
  (∀ v ∈ live, irst.vregs v = readLoc (toMach ms) (getLoc fc.alloc v)) ∧
  MemAgreeOutside priv irst.mem ms.mem ∧
  ms.rodataBase = irst.rodataBase ∧ ms.status = .running

theorem BlockStateRel.toRef {fc : FuncCert} {live : List VReg} {sp : UInt64}
    {priv : UInt64 → Prop} {irst : IRState} {ms : MachineState}
    (h : BlockStateRel fc live sp priv irst ms) :
    IRRefinesMachSpill fc.alloc (fcBase fc) (fcTotal fc) priv live irst (toMach ms) :=
  ⟨h.2.2.2.2.1.mono (fun _ ha => Or.inl ha), h.1.trans h.2.1.symm, h.2.2.2.2.2.1.symm, h.2.2.2.1⟩

theorem BlockStateRel.ofRef {fc : FuncCert} {live : List VReg} {sp : UInt64}
    {priv : UInt64 → Prop} {irst : IRState} {ms : MachineState}
    (h : IRRefinesMachSpill fc.alloc (fcBase fc) (fcTotal fc) priv live irst (toMach ms))
    (hsp : irst.stackPtr = sp) (hPriv : ∀ a, inFrameSpill sp (fcBase fc) (fcTotal fc) a → priv a)
    (hSt : ms.status = .running) : BlockStateRel fc live sp priv irst ms := by
  refine ⟨hsp, ?_, hPriv, h.live_eq, ?_, h.rodata_eq.symm, hSt⟩
  · exact h.sp_eq.symm.trans hsp
  · refine h.mem_agree.mono ?_
    intro a ha
    rcases ha with ha | ha
    · exact ha
    · rw [hsp] at ha
      exact hPriv a ha

theorem evalIRStmt_sp (s : Stmt) (st st' : IRState) (h : evalIRStmt s st = some st') :
    st'.stackPtr = st.stackPtr := by
  cases s
  all_goals simp only [evalIRStmt] at h
  all_goals (repeat' split at h)
  all_goals (try (cases h))
  all_goals rfl

def stmtCode (fc : FuncCert) (s : Stmt) (c : Nat) : List Insn :=
  (emitStmt fc.func fc.alloc s c #[]).1.toList

/-- Static, per-statement side conditions (the reusable checks of `checkStmtsBackward`). -/
def stmtGen (fc : FuncCert) (s : Stmt) (la : List VReg) : Bool :=
  stmtDstValid (fcBase fc) (fcTotal fc) fc.alloc s &&
  s.usedRegs.toList.all (vregLocValid (fcBase fc) (fcTotal fc) fc.alloc) &&
  stmtRegSafety fc.alloc s la &&
  la.all (vregLocValid (fcBase fc) (fcTotal fc) fc.alloc) &&
  (match s.defReg? with
   | none => true
   | some d => la.all (fun u => u == d || !locsConflict (getLoc fc.alloc d) (getLoc fc.alloc u)))

theorem stmtGen_sound (fc : FuncCert) (s : Stmt) (la : List VReg) (h : stmtGen fc s la = true) :
    stmtDstValid (fcBase fc) (fcTotal fc) fc.alloc s = true ∧
    (∀ u ∈ s.usedRegs.toList, vregLocValid (fcBase fc) (fcTotal fc) fc.alloc u = true) ∧
    stmtRegSafety fc.alloc s la = true ∧
    (∀ u ∈ la, vregLocValid (fcBase fc) (fcTotal fc) fc.alloc u = true) ∧
    (∀ d, s.defReg? = some d → ∀ u ∈ la, u ≠ d →
      locsConflict (getLoc fc.alloc d) (getLoc fc.alloc u) = false) := by
  unfold stmtGen at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hD, hU⟩, hR⟩, hL⟩, hI⟩ := h
  refine ⟨hD, hU, hR, hL, ?_⟩
  intro d hd u hu hne
  rw [hd] at hI
  dsimp only at hI
  simp only [List.all_eq_true] at hI
  have hu' := hI u hu
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hu'
  exact hu'.resolve_left hne

/-- Kind-specific checks: emitted code is trap-free and control-free except for the `.cmp` diamond. -/
def stmtKind (fc : FuncCert) (s : Stmt) (la : List VReg) : Bool :=
  match s with
  | .cmp _ _ l r => (liveBeforeStmt s la).contains l && (liveBeforeStmt s la).contains r
  | .syscall .. => false
  | .call .. => false
  | .rodataLoad .. => (stmtCode fc s 0).all insnTF
  | .binOp op _ _ _ =>
    isStraightIRStmt s && stmtImmWellFormed s && (op.mayTrap || (stmtCode fc s 0).all insnTF)
  | _ => isStraightIRStmt s && stmtImmWellFormed s && (stmtCode fc s 0).all insnTF

def stmtOk (fc : FuncCert) (s : Stmt) (la : List VReg) : Bool :=
  stmtGen fc s la && stmtKind fc s la

theorem push_tf (arr : Array Insn) (x : Insn) (ha : ∀ i ∈ arr.toList, insnTF i = true)
    (hx : insnTF x = true) : ∀ i ∈ (arr.push x).toList, insnTF i = true := by
  intro i hi
  rw [Array.toList_push, List.mem_append] at hi
  rcases hi with h | h
  · exact ha i h
  · simp only [List.mem_singleton] at h
    rw [h]
    exact hx

theorem emitConst64_tf (dst : Reg) (val : UInt64) (acc : Array Insn)
    (ha : ∀ i ∈ acc.toList, insnTF i = true) :
    ∀ i ∈ (emitConst64 dst val acc).toList, insnTF i = true := by
  unfold emitConst64
  cases fitsInt32 val with
  | some v => exact push_tf acc _ ha (insnTF_movImm dst v)
  | none =>
    cases fitsUInt32 val with
    | some v => exact push_tf acc _ ha (by simp (config := {decide := true}) [insnTF, bne])
    | none => exact push_tf acc _ ha rfl

theorem loadVReg_tf (alloc : AllocResult) (v : VReg) (sc : Reg) (acc : Array Insn)
    (ha : ∀ i ∈ acc.toList, insnTF i = true) :
    ∀ i ∈ (loadVReg alloc v sc acc).2.toList, insnTF i = true := by
  unfold loadVReg
  cases getLoc alloc v with
  | reg _ => exact ha
  | stack _ => exact push_tf acc _ ha rfl
  | imm val => exact emitConst64_tf sc val acc ha

theorem storeVReg_tf (alloc : AllocResult) (v : VReg) (src : Reg) :
    ∀ i ∈ (storeVReg alloc v src #[]).toList, insnTF i = true := by
  have hNil : ∀ i ∈ (#[] : Array Insn).toList, insnTF i = true := fun i hi => by simp at hi
  unfold storeVReg
  cases getLoc alloc v with
  | reg r =>
    by_cases h : (r == src) = true
    · simp only [h]
      exact hNil
    · simp only [h]
      exact push_tf _ _ hNil (by simp (config := {decide := true}) [insnTF, bne])
  | stack _ => exact push_tf _ _ hNil rfl
  | imm _ => exact hNil

theorem mayTrap_not_comm (op : BinOp) (h : op.mayTrap = true) : op.isCommutative = false := by
  cases op
  all_goals simp_all [BinOp.mayTrap, BinOp.isCommutative]

theorem binOp_straightOk (f : Func) (alloc : AllocResult) (op : BinOp)
    (dst lhs rhs : VReg) (cnt : Nat) (st : MachState) (hop : op.mayTrap = true)
    (hDstNotImm : ∀ val, getLoc alloc dst ≠ .imm val)
    (hDstNotR10 : getLoc alloc dst ≠ .reg Reg.r10)
    (hRhsNotR0 : getLoc alloc rhs ≠ .reg Reg.r0)
    (hDiv : DivOk op (readLoc st (getLoc alloc rhs))) :
    StraightOk (emitStmt f alloc (.binOp op dst lhs rhs) cnt #[]).1.toList st := by
  unfold emitStmt emitStmtWith
  dsimp only
  let lhsScratch : Reg :=
    match getLoc alloc dst with
    | .reg dr => if getLoc alloc rhs != .reg dr then dr else Reg.r0
    | _ => Reg.r0
  have hlhsScr_notR10 : lhsScratch ≠ Reg.r10 := by
    cases h : getLoc alloc dst with
    | reg dr =>
      cases hne : (getLoc alloc rhs != .reg dr) with
      | true =>
        have : lhsScratch = dr := by simp only [lhsScratch, h, hne, ↓reduceIte]
        rw [this]
        exact fun heq => hDstNotR10 (h.trans (congrArg Loc.reg heq))
      | false =>
        have : lhsScratch = Reg.r0 := by
          simp only [lhsScratch, h, hne, Bool.false_eq_true, ↓reduceIte]
        rw [this]
        decide
    | stack _ =>
      have : lhsScratch = Reg.r0 := by simp only [lhsScratch, h]
      rw [this]
      decide
    | imm _ =>
      have : lhsScratch = Reg.r0 := by simp only [lhsScratch, h]
      rw [this]
      decide
  have hlhsScr_neRhs : Loc.reg lhsScratch ≠ getLoc alloc rhs := by
    cases h : getLoc alloc dst with
    | reg dr =>
      cases hne : (getLoc alloc rhs != .reg dr) with
      | true =>
        have : lhsScratch = dr := by simp only [lhsScratch, h, hne, ↓reduceIte]
        rw [this]
        intro heq
        rw [← heq] at hne
        simp [bne] at hne
      | false =>
        have : lhsScratch = Reg.r0 := by
          simp only [lhsScratch, h, hne, Bool.false_eq_true, ↓reduceIte]
        rw [this]
        exact hRhsNotR0.symm
    | stack _ =>
      have : lhsScratch = Reg.r0 := by simp only [lhsScratch, h]
      rw [this]
      exact hRhsNotR0.symm
    | imm _ =>
      have : lhsScratch = Reg.r0 := by simp only [lhsScratch, h]
      rw [this]
      exact hRhsNotR0.symm
  have hRapp := loadVReg_append alloc rhs Reg.r5 (loadVReg alloc lhs lhsScratch #[]).2
  have hL := loadVReg_sound alloc lhs lhsScratch st
  have hNil : ∀ i ∈ (#[] : Array Insn).toList, insnTF i = true := fun i hi => by simp at hi
  have hLtf := loadVReg_tf alloc lhs lhsScratch #[] hNil
  rcases hpL : loadVReg alloc lhs lhsScratch #[] with ⟨lr, o1⟩
  rw [hpL] at hL hRapp hLtf
  dsimp only at hL hRapp hLtf
  let st1 := execStraight o1.toList st
  have hR := loadVReg_sound alloc rhs Reg.r5 st1
  have hRtf := loadVReg_tf alloc rhs Reg.r5 o1 hLtf
  rcases hpR : loadVReg alloc rhs Reg.r5 #[] with ⟨rr, o20⟩
  rw [hpR] at hR hRapp
  dsimp only at hR hRapp
  have ho2_eq : loadVReg alloc rhs Reg.r5 o1 = (rr, o1 ++ o20) := by
    have h := hRapp
    rcases hp : loadVReg alloc rhs Reg.r5 o1 with ⟨r_, o_⟩
    rw [hp] at h
    dsimp only at h
    refine Prod.ext h.1 (Array.ext' ?_)
    rw [Array.toList_append]
    exact h.2
  dsimp only
  rw [ho2_eq]
  dsimp only
  rw [ho2_eq] at hRtf
  let st2 := execStraight (o1 ++ o20).toList st
  have hst2_eq : st2 = execStraight o20.toList st1 := by simp [st2, st1, execStraight_append]
  have hst2_rr : st2.regs rr = readLoc st (getLoc alloc rhs) := by
    rw [hst2_eq]
    have hread : readLoc st1 (getLoc alloc rhs) = readLoc st (getLoc alloc rhs) := by
      cases hr : getLoc alloc rhs with
      | reg r => exact hL.2.1 r (fun h => hlhsScr_neRhs ((congrArg Loc.reg h.symm).trans hr.symm))
      | stack off =>
        have hr10 : st1.regs Reg.r10 = st.regs Reg.r10 := hL.2.1 Reg.r10 hlhsScr_notR10.symm
        have hm1 : st1.mem = st.mem := hL.2.2.1
        simp only [readLoc, hr10, hm1]
      | imm v => rfl
    exact hR.1.trans hread
  have hrrNotR0 : rr ≠ Reg.r0 := by
    have hrr := loadVReg_result_reg alloc rhs Reg.r5
    rw [hpR] at hrr
    dsimp only at hrr
    cases hr : getLoc alloc rhs with
    | reg r =>
      rw [hr] at hrr
      rw [hrr]
      exact fun h => hRhsNotR0 (hr.trans (congrArg Loc.reg h))
    | stack _ =>
      rw [hr] at hrr
      rw [hrr]
      exact (by decide : Reg.r5 ≠ Reg.r0)
    | imm _ =>
      rw [hr] at hrr
      rw [hrr]
      exact (by decide : Reg.r5 ≠ Reg.r0)
  have hgd : DivOk op (st2.regs rr) := by
    rw [hst2_rr]
    exact hDiv
  have hacc : StraightOk (o1 ++ o20).toList st := StraightOk_tf _ _ hRtf
  have hMovTf : ∀ a b : Reg, insnTF (.alu64Reg .mov a b) = true := fun a b => by
    simp (config := {decide := true}) [insnTF, bne]
  have hStx : ∀ off, insnTF (.stx .b8 Reg.r10 Reg.r0 off) = true := fun _ => rfl
  cases hdst : getLoc alloc dst with
  | imm val => exact absurd hdst (hDstNotImm val)
  | reg dr =>
    dsimp only
    cases h1 : (dr == lr) with
    | true =>
      simp only [↓reduceIte]
      exact emitAlu_ok op dr rr _ st hacc hgd
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h2 : (dr == rr) with
      | true =>
        have hdrrr : dr = rr := eq_of_beq h2
        simp only [↓reduceIte]
        rw [mayTrap_not_comm op hop]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine StraightOk_push _ _ _ (emitAlu_ok op Reg.r0 rr _ st
          (StraightOk_push _ _ _ hacc (hMovTf _ _)) ?_) (hMovTf _ _)
        rw [Array.toList_push, execStraight_append]
        simp only [execStraight_cons, execStraight_nil, execInsn, setReg_ne _ Reg.r0 rr _ hrrNotR0]
        exact hgd
      | false =>
        have hdrneR : dr ≠ rr := ne_of_beq_false h2
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine emitAlu_ok op dr rr _ st (StraightOk_push _ _ _ hacc (hMovTf _ _)) ?_
        rw [Array.toList_push, execStraight_append]
        simp only [execStraight_cons, execStraight_nil, execInsn, setReg_ne _ dr rr _ hdrneR.symm]
        exact hgd
  | stack off =>
    dsimp only
    have hmid : StraightOk (if lr == Reg.r0 then (o1 ++ o20) else (o1 ++ o20).push
        (.alu64Reg .mov Reg.r0 lr)).toList st ∧
        DivOk op ((execStraight (if lr == Reg.r0 then (o1 ++ o20) else (o1 ++ o20).push
        (.alu64Reg .mov Reg.r0 lr)).toList st).regs rr) := by
      cases hl0 : (lr == Reg.r0) with
      | true =>
        simp only [↓reduceIte]
        exact ⟨hacc, hgd⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨StraightOk_push _ _ _ hacc (hMovTf _ _), ?_⟩
        rw [Array.toList_push, execStraight_append]
        simp only [execStraight_cons, execStraight_nil, execInsn, setReg_ne _ Reg.r0 rr _ hrrNotR0]
        exact hgd
    exact StraightOk_push _ _ _ (emitAlu_ok op Reg.r0 rr _ st hmid.1 hmid.2) (hStx off)

theorem execStraight_rodataBase (L : List Insn) (m : MachState) :
    (execStraight L m).rodataBase = m.rodataBase := by
  induction L generalizing m with
  | nil => rfl
  | cons i L ih => rw [execStraight_cons, ih, execInsn_rodataBase]

/-- Machine state after a straight-line run producing `m` and landing at `p`. -/
def upd (ms : MachineState) (m : MachState) (p : Nat) : MachineState :=
  { ms with regs := m.regs, mem := m.mem, pc := p }

theorem toMach_upd (ms : MachineState) (m : MachState) (p : Nat)
    (h : m.rodataBase = ms.rodataBase) : toMach (upd ms m p) = m := by
  cases m
  simp only at h
  simp [toMach, upd, h]

theorem straight_exec_ok (insns : Array Insn) (ro : ByteArray) (L : List Insn) (ms : MachineState)
    (basePc : Nat) (hOk : StraightOk L (toMach ms)) (hPl : Placed insns basePc L)
    (hpc : ms.pc = basePc) (hSt : ms.status = .running) :
    RunsTo insns ro ms (upd ms (execStraight L (toMach ms)) (basePc + L.length)) := by
  subst hpc
  exact ⟨L.length, straight_run insns ro L ms hSt hPl hOk⟩

theorem straight_exec (insns : Array Insn) (ro : ByteArray) (L : List Insn) (ms : MachineState)
    (basePc : Nat) (hTF : ∀ i ∈ L, insnTF i = true) (hPl : Placed insns basePc L)
    (hpc : ms.pc = basePc) (hSt : ms.status = .running) :
    RunsTo insns ro ms (upd ms (execStraight L (toMach ms)) (basePc + L.length)) :=
  straight_exec_ok insns ro L ms basePc (StraightOk_tf L _ hTF) hPl hpc hSt

/-- Outcome of simulating a statement (or block) from `ms`, ending at `endPc` in `ms'`. -/
def StmtResult (fc : FuncCert) (la : List VReg) (sp : UInt64) (priv : UInt64 → Prop)
    (irst' : IRState) (insns : Array Insn) (ro : ByteArray) (ms : MachineState) (endPc : Nat) :
    Prop :=
  ∃ ms', RunsTo insns ro ms ms' ∧ ms'.pc = endPc ∧ BlockStateRel fc la sp priv irst' ms' ∧
    ms'.frames = ms.frames ∧ ms'.host = ms.host

theorem result_of_straight (fc : FuncCert) (la : List VReg) (sp : UInt64) (priv : UInt64 → Prop)
    (irst' : IRState) (insns : Array Insn) (ro : ByteArray) (ms : MachineState) (basePc : Nat)
    (L : List Insn) (hOk : StraightOk L (toMach ms)) (hPl : Placed insns basePc L)
    (hpc : ms.pc = basePc) (hSt : ms.status = .running)
    (hRef : IRRefinesMachSpill fc.alloc (fcBase fc) (fcTotal fc) priv la irst'
      (execStraight L (toMach ms)))
    (hsp : irst'.stackPtr = sp) (hPriv : ∀ a, inFrameSpill sp (fcBase fc) (fcTotal fc) a → priv a) :
    StmtResult fc la sp priv irst' insns ro ms (basePc + L.length) := by
  have hRb : (execStraight L (toMach ms)).rodataBase = ms.rodataBase :=
    execStraight_rodataBase L (toMach ms)
  refine ⟨upd ms (execStraight L (toMach ms)) (basePc + L.length),
    straight_exec_ok insns ro L ms basePc hOk hPl hpc hSt, rfl, ?_, rfl, rfl⟩
  refine BlockStateRel.ofRef ?_ hsp hPriv hSt
  rw [toMach_upd ms _ _ hRb]
  exact hRef

theorem stmtKind_straight (fc : FuncCert) (s : Stmt) (la : List VReg)
    (hS : isStraightIRStmt s = true) (hNb : ∀ op d l r, s ≠ .binOp op d l r)
    (h : stmtKind fc s la = true) :
    stmtImmWellFormed s = true ∧ (stmtCode fc s 0).all insnTF = true := by
  cases s
  case binOp op d l r => exact absurd rfl (hNb op d l r)
  all_goals simp_all [stmtKind, isStraightIRStmt]

theorem stmtCode_cnt (fc : FuncCert) (s : Stmt) (c : Nat) (h : isCmpStmt s = false) :
    stmtCode fc s c = stmtCode fc s 0 := by
  unfold stmtCode
  rw [(emitStmt_cnt fc.func fc.alloc s c 0 #[] h).1]

theorem stmt_sim_straight_ok (fc : FuncCert) (s : Stmt) (la : List VReg)
    (hG : stmtGen fc s la = true) (hS : isStraightIRStmt s = true)
    (hImm : stmtImmWellFormed s = true) (cnt : Nat) (insns : Array Insn) (ro : ByteArray)
    (basePc : Nat) (sp : UInt64) (priv : UInt64 → Prop) (irst irst' : IRState)
    (ms : MachineState) (hPl : Placed insns basePc (stmtCode fc s cnt)) (hpc : ms.pc = basePc)
    (hRel : BlockStateRel fc (liveBeforeStmt s la) sp priv irst ms)
    (hStep : evalIRStmt s irst = some irst')
    (hMem : stmtMemDisjointFromSpills
      (fun a => priv a ∨ inFrameSpill irst.stackPtr (fcBase fc) (fcTotal fc) a) irst s)
    (hOk : StraightOk (stmtCode fc s 0) (toMach ms)) :
    StmtResult fc la sp priv irst' insns ro ms (basePc + (stmtCode fc s cnt).length) := by
  obtain ⟨hD, hU, hR, hL, hI⟩ := stmtGen_sound fc s la hG
  have hNc : isCmpStmt s = false := by
    cases s
    all_goals simp_all [isStraightIRStmt, isCmpStmt]
  rw [stmtCode_cnt fc s cnt hNc] at hPl ⊢
  have hRef := evalIRStmt_refines_emitStmt_spill fc.func fc.alloc (fcBase fc) (fcTotal fc) priv s
    la hS hImm hD hU hR hI hL irst irst' (toMach ms) cnt hMem hStep hRel.toRef
  refine result_of_straight fc la sp priv irst' insns ro ms basePc _ hOk hPl hpc
    hRel.2.2.2.2.2.2 ?_ (hStep |> evalIRStmt_sp s irst irst' |>.trans hRel.1) hRel.2.2.1
  rw [← stmtCode_cnt fc s cnt hNc]
  exact hRef

theorem stmt_sim_straight (fc : FuncCert) (s : Stmt) (la : List VReg)
    (hG : stmtGen fc s la = true) (hK : stmtKind fc s la = true)
    (hS : isStraightIRStmt s = true) (hNb : ∀ op d l r, s ≠ .binOp op d l r) (cnt : Nat)
    (insns : Array Insn) (ro : ByteArray)
    (basePc : Nat) (sp : UInt64) (priv : UInt64 → Prop) (irst irst' : IRState)
    (ms : MachineState) (hPl : Placed insns basePc (stmtCode fc s cnt)) (hpc : ms.pc = basePc)
    (hRel : BlockStateRel fc (liveBeforeStmt s la) sp priv irst ms)
    (hStep : evalIRStmt s irst = some irst')
    (hMem : stmtMemDisjointFromSpills
      (fun a => priv a ∨ inFrameSpill irst.stackPtr (fcBase fc) (fcTotal fc) a) irst s) :
    StmtResult fc la sp priv irst' insns ro ms (basePc + (stmtCode fc s cnt).length) := by
  obtain ⟨hImm, hTF0⟩ := stmtKind_straight fc s la hS hNb hK
  exact stmt_sim_straight_ok fc s la hG hS hImm cnt insns ro basePc sp priv irst irst' ms hPl hpc
    hRel hStep hMem (StraightOk_tf _ _ (fun i hi => List.all_eq_true.mp hTF0 i hi))

/-- Every used vreg is live before its statement. -/
theorem used_mem_liveBefore (s : Stmt) (la : List VReg) (u : VReg) (hu : u ∈ s.usedRegs.toList) :
    u ∈ liveBeforeStmt s la := by
  unfold liveBeforeStmt
  by_cases hDef : some u = s.defReg?
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu, by simp [hDef]⟩)
  · by_cases hIn : la.contains u
    · exact List.mem_append_left _ (List.mem_filter.mpr
        ⟨List.contains_iff_mem.mp hIn, by simp [bne, beq_false_of_ne hDef]⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu, by
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
        exact Or.inl hIn⟩)

/-- A successful IR `binOp` implies the non-zero divisor guard. -/
theorem divOk_of_eval (op : BinOp) (d l r : VReg) (irst irst' : IRState)
    (h : evalIRStmt (.binOp op d l r) irst = some irst') : DivOk op (irst.vregs r) := by
  unfold evalIRStmt at h
  dsimp only at h
  constructor
  · intro ho hz
    rcases ho with rfl | rfl
    all_goals simp (config := {decide := true}) [hz] at h
  · intro ho hz
    rcases ho with rfl | rfl
    all_goals simp (config := {decide := true}) [hz] at h

theorem stmt_sim_binOp (fc : FuncCert) (op : BinOp) (d l r : VReg) (la : List VReg)
    (hG : stmtGen fc (.binOp op d l r) la = true)
    (hK : stmtKind fc (.binOp op d l r) la = true) (cnt : Nat) (insns : Array Insn)
    (ro : ByteArray) (basePc : Nat) (sp : UInt64) (priv : UInt64 → Prop) (irst irst' : IRState)
    (ms : MachineState) (hPl : Placed insns basePc (stmtCode fc (.binOp op d l r) cnt))
    (hpc : ms.pc = basePc)
    (hRel : BlockStateRel fc (liveBeforeStmt (.binOp op d l r) la) sp priv irst ms)
    (hStep : evalIRStmt (.binOp op d l r) irst = some irst')
    (hMem : stmtMemDisjointFromSpills
      (fun a => priv a ∨ inFrameSpill irst.stackPtr (fcBase fc) (fcTotal fc) a) irst
      (.binOp op d l r)) :
    StmtResult fc la sp priv irst' insns ro ms
      (basePc + (stmtCode fc (.binOp op d l r) cnt).length) := by
  simp only [stmtKind, Bool.and_eq_true, Bool.or_eq_true] at hK
  obtain ⟨⟨hS, hImm⟩, hKo⟩ := hK
  refine stmt_sim_straight_ok fc _ la hG hS hImm cnt insns ro basePc sp priv irst irst' ms hPl hpc
    hRel hStep hMem ?_
  rcases hKo with hm | hTF0
  · obtain ⟨hD, hU, -, -, -⟩ := stmtGen_sound fc _ la hG
    have hdstP := stmtDstValid_sound (fcBase fc) (fcTotal fc) fc.alloc (.binOp op d l r) d hD rfl
    have hNI : ∀ v, getLoc fc.alloc d ≠ .imm v := hdstP.2.2.2.1 (fun _ _ h => by cases h)
    have hrV := vregLocValid_sound (fcBase fc) (fcTotal fc) fc.alloc r
      (hU r (by simp [Stmt.usedRegs]))
    have hRead : irst.vregs r = readLoc (toMach ms) (getLoc fc.alloc r) :=
      hRel.2.2.2.1 r (used_mem_liveBefore _ la r (by simp [Stmt.usedRegs]))
    have hDiv : DivOk op (readLoc (toMach ms) (getLoc fc.alloc r)) := by
      rw [← hRead]
      exact divOk_of_eval op d l r irst irst' hStep
    exact binOp_straightOk fc.func fc.alloc op d l r 0 (toMach ms) hm hNI hdstP.2.2.1 hrV.2.1 hDiv
  · exact StraightOk_tf _ _ (fun i hi => List.all_eq_true.mp hTF0 i hi)

theorem stmt_sim_rodata (fc : FuncCert) (sz : MemSize) (d idx : VReg) (roOff : UInt32) (n : Nat)
    (la : List VReg) (hG : stmtGen fc (.rodataLoad sz d idx roOff n) la = true)
    (hK : stmtKind fc (.rodataLoad sz d idx roOff n) la = true) (cnt : Nat)
    (insns : Array Insn) (ro : ByteArray) (basePc : Nat) (sp : UInt64) (priv : UInt64 → Prop)
    (irst irst' : IRState) (ms : MachineState)
    (hPl : Placed insns basePc (stmtCode fc (.rodataLoad sz d idx roOff n) cnt))
    (hpc : ms.pc = basePc)
    (hRel : BlockStateRel fc (liveBeforeStmt (.rodataLoad sz d idx roOff n) la) sp priv irst ms)
    (hStep : evalIRStmt (.rodataLoad sz d idx roOff n) irst = some irst')
    (hMem : stmtMemDisjointFromSpills
      (fun a => priv a ∨ inFrameSpill irst.stackPtr (fcBase fc) (fcTotal fc) a) irst
      (.rodataLoad sz d idx roOff n)) :
    StmtResult fc la sp priv irst' insns ro ms
      (basePc + (stmtCode fc (.rodataLoad sz d idx roOff n) cnt).length) := by
  obtain ⟨hD, -, hR, hL, hI⟩ := stmtGen_sound fc _ la hG
  have hNc : isCmpStmt (.rodataLoad sz d idx roOff n) = false := rfl
  rw [stmtCode_cnt fc _ cnt hNc] at hPl ⊢
  have hTF : ∀ i ∈ stmtCode fc (.rodataLoad sz d idx roOff n) 0, insnTF i = true := by
    intro i hi
    exact List.all_eq_true.mp hK i hi
  have hRef := evalIRStmt_refines_emitStmt_spill_rodataLoad fc.func fc.alloc (fcBase fc)
    (fcTotal fc) priv sz d idx roOff n la hD hR hI hL irst irst' (toMach ms) cnt hMem hStep
    hRel.toRef
  refine result_of_straight fc la sp priv irst' insns ro ms basePc _ (StraightOk_tf _ _ hTF) hPl hpc hRel.2.2.2.2.2.2 ?_
    (hStep |> evalIRStmt_sp _ irst irst' |>.trans hRel.1) hRel.2.2.1
  rw [← stmtCode_cnt fc _ cnt hNc]
  exact hRef

theorem toMach_diamondOut (f : Func) (c : Nat) (op : CmpOp) (lr rr tr : Reg) (s : MachineState) :
    toMach (diamondOut f c op lr rr tr s) =
      (toMach s).setReg tr (if op.evalU64 (s.regs lr) (s.regs rr) then 1 else 0) := by
  simp [toMach, diamondOut, MachState.setReg]

theorem stmt_sim_cmp (fc : FuncCert) (op : CmpOp) (d l r : VReg) (la : List VReg)
    (hG : stmtGen fc (.cmp op d l r) la = true) (hK : stmtKind fc (.cmp op d l r) la = true)
    (cnt : Nat) (insns : Array Insn) (ro : ByteArray) (basePc : Nat) (sp : UInt64)
    (priv : UInt64 → Prop) (irst irst' : IRState) (ms : MachineState)
    (hPl : Placed insns basePc (stmtCode fc (.cmp op d l r) cnt)) (hpc : ms.pc = basePc)
    (hRel : BlockStateRel fc (liveBeforeStmt (.cmp op d l r) la) sp priv irst ms)
    (hStep : evalIRStmt (.cmp op d l r) irst = some irst') :
    StmtResult fc la sp priv irst' insns ro ms
      (basePc + (stmtCode fc (.cmp op d l r) cnt).length) := by
  obtain ⟨hD, hU, hR, hL, hI⟩ := stmtGen_sound fc _ la hG
  have hIn : l ∈ liveBeforeStmt (.cmp op d l r) la ∧ r ∈ liveBeforeStmt (.cmp op d l r) la := by
    simp only [stmtKind, Bool.and_eq_true, List.contains_iff_mem] at hK
    exact hK
  have hNil : ∀ i ∈ (#[] : Array Insn).toList, insnTF i = true := fun i hi => by simp at hi
  rcases hp1 : loadVReg fc.alloc l Reg.r0 #[] with ⟨lr, o1⟩
  rcases hp2 : loadVReg fc.alloc r Reg.r5 o1 with ⟨rr, o2⟩
  have hT1 := loadVReg_tf fc.alloc l Reg.r0 #[] hNil
  rw [hp1] at hT1
  have hT2 := loadVReg_tf fc.alloc r Reg.r5 o1 hT1
  rw [hp2] at hT2
  have hCode : stmtCode fc (.cmp op d l r) cnt =
      o2.toList ++ cmpDiamond fc.func cnt op lr rr (cmpTarget fc.alloc d lr rr) ++
        (storeVReg fc.alloc d (cmpTarget fc.alloc d lr rr) #[]).toList :=
    emitCmp_toList fc.func fc.alloc op d l r cnt lr rr o1 o2 hp1 hp2
  rw [hCode] at hPl ⊢
  rw [Placed_append, Placed_append] at hPl
  obtain ⟨⟨hPA, hPD⟩, hPS⟩ := hPl
  have hSt : ms.status = .running := hRel.2.2.2.2.2.2
  have r1 := straight_exec insns ro o2.toList ms basePc hT2 hPA hpc hSt
  have r2 := diamond_run insns ro fc.func cnt op lr rr (cmpTarget fc.alloc d lr rr)
    (upd ms (execStraight o2.toList (toMach ms)) (basePc + o2.toList.length)) hSt hPD
  have hStore := storeVReg_tf fc.alloc d (cmpTarget fc.alloc d lr rr)
  have r3 := straight_exec insns ro (storeVReg fc.alloc d (cmpTarget fc.alloc d lr rr) #[]).toList
    (diamondOut fc.func cnt op lr rr (cmpTarget fc.alloc d lr rr)
      (upd ms (execStraight o2.toList (toMach ms)) (basePc + o2.toList.length)))
    (basePc + (o2.toList ++ cmpDiamond fc.func cnt op lr rr (cmpTarget fc.alloc d lr rr)).length)
    hStore hPS (by
      simp only [diamondOut, upd, List.length_append]
      omega) hSt
  have hLiveSub : ∀ u ∈ la, u ≠ d → u ∈ liveBeforeStmt (.cmp op d l r) la := by
    intro u hu hne
    unfold liveBeforeStmt
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨hu, by simp [bne, Stmt.defReg?, hne]⟩)
  have hUsesV : vregLocValid (fcBase fc) (fcTotal fc) fc.alloc l = true ∧
      vregLocValid (fcBase fc) (fcTotal fc) fc.alloc r = true :=
    ⟨hU l (by simp [Stmt.usedRegs]), hU r (by simp [Stmt.usedRegs])⟩
  have key := cmp_diamond_refines_spill fc.alloc (fcBase fc) (fcTotal fc) priv
    (liveBeforeStmt (.cmp op d l r) la) la op d l r irst (toMach ms) hRel.toRef hLiveSub
    (fun u hu _ => hL u hu) hIn hD hUsesV hR (fun u hu hne => hI d rfl u hu hne)
  rw [hp1] at key
  dsimp only at key
  rw [hp2] at key
  dsimp only at key
  obtain ⟨-, -, hRef⟩ := key
  simp only [evalIRStmt, Option.some.injEq] at hStep
  subst hStep
  refine ⟨_, r1.trans (r2.trans r3), ?_, ?_, rfl, rfl⟩
  · simp only [upd, List.length_append]
    omega
  · refine BlockStateRel.ofRef ?_ hRel.1 hRel.2.2.1 hSt
    have hM1 : toMach (upd ms (execStraight o2.toList (toMach ms)) (basePc + o2.toList.length)) =
        execStraight o2.toList (toMach ms) :=
      toMach_upd _ _ _ (execStraight_rodataBase _ _)
    rw [toMach_upd _ _ _ (execStraight_rodataBase _ _), toMach_diamondOut, hM1]
    exact hRef

theorem stmt_sim (fc : FuncCert) (s : Stmt) (la : List VReg) (hOk : stmtOk fc s la = true)
    (cnt : Nat) (insns : Array Insn) (ro : ByteArray) (basePc : Nat) (sp : UInt64)
    (priv : UInt64 → Prop) (irst irst' : IRState) (ms : MachineState)
    (hPl : Placed insns basePc (stmtCode fc s cnt)) (hpc : ms.pc = basePc)
    (hRel : BlockStateRel fc (liveBeforeStmt s la) sp priv irst ms)
    (hStep : evalIRStmt s irst = some irst')
    (hMem : stmtMemDisjointFromSpills
      (fun a => priv a ∨ inFrameSpill irst.stackPtr (fcBase fc) (fcTotal fc) a) irst s) :
    StmtResult fc la sp priv irst' insns ro ms (basePc + (stmtCode fc s cnt).length) := by
  unfold stmtOk at hOk
  rw [Bool.and_eq_true] at hOk
  obtain ⟨hG, hK⟩ := hOk
  cases s with
  | cmp op d l r =>
    exact stmt_sim_cmp fc op d l r la hG hK cnt insns ro basePc sp priv irst irst' ms
      hPl hpc hRel hStep
  | rodataLoad sz d idx roOff n =>
    exact stmt_sim_rodata fc sz d idx roOff n la hG hK cnt insns ro basePc sp priv irst irst'
      ms hPl hpc hRel hStep hMem
  | syscall _ _ _ => simp [stmtKind] at hK
  | call _ _ _ => simp [stmtKind] at hK
  | binOp op d l r =>
    exact stmt_sim_binOp fc op d l r la hG hK cnt insns ro basePc sp priv irst irst' ms hPl hpc
      hRel hStep hMem
  | _ =>
    exact stmt_sim_straight fc _ la hG hK (by simp [isStraightIRStmt])
      (fun op d l r h => by cases h) cnt insns ro basePc sp priv irst irst' ms hPl hpc hRel hStep
      hMem

/-! ## Block level -/

def stmtsCode (fc : FuncCert) : List Stmt → Nat → List Insn
  | [], _ => []
  | s :: rest, c => stmtCode fc s c ++ stmtsCode fc rest (emitStmt fc.func fc.alloc s c #[]).2

/-- Instructions emitted for the statements of `b`, starting from compare counter `cnt`. -/
def blockCode (fc : FuncCert) (b : Block) (cnt : Nat) : List Insn :=
  stmtsCode fc b.stmts.toList cnt

/-- Forward (tail first) liveness and side-condition check: `some liveBefore` iff every statement
    passes `stmtOk` against the live set computed from its successors. -/
def checkBody (fc : FuncCert) : List Stmt → List VReg → Option (List VReg)
  | [], live => some live
  | s :: rest, live =>
    match checkBody fc rest live with
    | none => none
    | some mid => if stmtOk fc s mid then some (liveBeforeStmt s mid) else none

/-- Dynamic memory premise: along the IR run, every statement avoids the spill region (and
    `.rodataLoad` reads exactly the immutable image value). -/
def MemSafeRun (fc : FuncCert) (priv : UInt64 → Prop) : List Stmt → IRState → Prop
  | [], _ => True
  | s :: rest, ir =>
    stmtMemDisjointFromSpills
      (fun a => priv a ∨ inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a) ir s ∧
    ∀ ir', evalIRStmt s ir = some ir' → MemSafeRun fc priv rest ir'

theorem stmts_sim (fc : FuncCert) : ∀ (stmts : List Stmt) (la lb : List VReg),
    checkBody fc stmts la = some lb →
    ∀ (cnt : Nat) (insns : Array Insn) (ro : ByteArray) (basePc : Nat) (sp : UInt64)
      (priv : UInt64 → Prop) (irst irst' : IRState) (ms : MachineState),
    Placed insns basePc (stmtsCode fc stmts cnt) → ms.pc = basePc →
    BlockStateRel fc lb sp priv irst ms → evalIRStmts stmts irst = some irst' →
    MemSafeRun fc priv stmts irst →
    StmtResult fc la sp priv irst' insns ro ms (basePc + (stmtsCode fc stmts cnt).length) := by
  intro stmts
  induction stmts with
  | nil =>
    intro la lb hC cnt insns ro basePc sp priv irst irst' ms _ hpc hRel hEv _
    simp only [checkBody, Option.some.injEq] at hC
    simp only [evalIRStmts_nil, Option.some.injEq] at hEv
    subst hC hEv
    exact ⟨ms, RunsTo.refl insns ro ms, by simp [stmtsCode, hpc], hRel, rfl, rfl⟩
  | cons s rest ih =>
    intro la lb hC cnt insns ro basePc sp priv irst irst' ms hPl hpc hRel hEv hMem
    simp only [checkBody] at hC
    cases hr : checkBody fc rest la with
    | none =>
      rw [hr] at hC
      cases hC
    | some mid =>
      rw [hr] at hC
      by_cases hok : stmtOk fc s mid = true
      · simp only [hok, ↓reduceIte, Option.some.injEq] at hC
        subst hC
        simp only [evalIRStmts_cons] at hEv
        cases hs : evalIRStmt s irst with
        | none =>
          rw [hs] at hEv
          cases hEv
        | some irst1 =>
          rw [hs] at hEv
          simp only [stmtsCode] at hPl
          rw [Placed_append] at hPl
          obtain ⟨hPs, hPr⟩ := hPl
          obtain ⟨hM1, hM2⟩ := hMem
          obtain ⟨ms1, r1, hpc1, hRel1, hF1, hH1⟩ := stmt_sim fc s mid hok cnt insns ro basePc sp
            priv irst irst1 ms hPs hpc hRel hs hM1
          obtain ⟨ms2, r2, hpc2, hRel2, hF2, hH2⟩ := ih la mid hr
            (emitStmt fc.func fc.alloc s cnt #[]).2 insns ro (basePc + (stmtCode fc s cnt).length)
            sp priv irst1 irst' ms1 hPr hpc1 hRel1 hEv (hM2 irst1 hs)
          refine ⟨ms2, r1.trans r2, ?_, hRel2, hF2.trans hF1, hH2.trans hH1⟩
          rw [hpc2]
          simp only [stmtsCode, List.length_append]
          omega
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hC
        cases hC

/-- Live set at the block terminator: the certified live-out plus the terminator's direct uses. -/
def blockLiveOut (fc : FuncCert) (b : Block) : List VReg :=
  lookupLive fc.outCert b.id ++
    b.term.directUses.filter (fun u => !(lookupLive fc.outCert b.id).contains u)

/-- Executable per-block check. Rejected: `.syscall`/`.call` statements and any allocation whose
    spill slot / register collides with a live value. -/
def checkBlockRefinement (fc : FuncCert) (b : Block) : Bool :=
  (blockLiveOut fc b).all (vregLocValid (fcBase fc) (fcTotal fc) fc.alloc) &&
  (checkBody fc b.stmts.toList (blockLiveOut fc b)).isSome

/-- Straight-line block simulation: from any entry state related at the live-in set, wherever the
    emitted block code is placed (with its labels resolving), the machine reaches
    `basePc + code length` with the live-out related to the IR post-state. -/
def BlockSimulation (fc : FuncCert) (b : Block) : Prop :=
  ∃ liveIn, checkBody fc b.stmts.toList (blockLiveOut fc b) = some liveIn ∧
  ∀ (cnt : Nat) (insns : Array Insn) (ro : ByteArray) (basePc : Nat) (sp : UInt64)
    (priv : UInt64 → Prop) (irst irst' : IRState) (ms : MachineState),
    Placed insns basePc (blockCode fc b cnt) → ms.pc = basePc →
    BlockStateRel fc liveIn sp priv irst ms → evalIRStmts b.stmts.toList irst = some irst' →
    MemSafeRun fc priv b.stmts.toList irst →
    StmtResult fc (blockLiveOut fc b) sp priv irst' insns ro ms (basePc + (blockCode fc b cnt).length)

theorem checkBlockRefinement_sound (fc : FuncCert) (b : Block)
    (h : checkBlockRefinement fc b = true) : BlockSimulation fc b := by
  unfold checkBlockRefinement at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, hS⟩ := h
  cases hc : checkBody fc b.stmts.toList (blockLiveOut fc b) with
  | none =>
    rw [hc] at hS
    cases hS
  | some liveIn =>
    refine ⟨liveIn, hc, ?_⟩
    intro cnt insns ro basePc sp priv irst irst' ms hPl hpc hRel hEv hMem
    exact stmts_sim fc b.stmts.toList (blockLiveOut fc b) liveIn hc cnt insns ro basePc sp priv irst
      irst' ms hPl hpc hRel hEv hMem

/-! ## Concrete witnesses -/

/-- `v0 := 7` (r6), `v1 := v0 + 3` (spilled at `[r10 - 8]`), `v3 := 10` (r7),
    `v2 := v0 <u v3` (r8, a `.cmp` diamond). `v0`, `v1`, `v2` are live out. -/
def wBlk : Block :=
  { id := 0
    stmts := #[.constImm 0 7, .binImm .add64 1 0 3, .constImm 3 10, .cmp .ult 2 0 3]
    term := .ret 2 }

/-- Allocation of the witness, with `v2` placed at `l2`. -/
def wLocs (l2 : Loc) : Std.HashMap VReg Loc :=
  ((((({} : Std.HashMap VReg Loc).insert 0 (.reg Reg.r6)).insert 1 (.stack (-8))).insert 2 l2).insert 3
    (.reg Reg.r7))

def wFc (l2 : Loc) : FuncCert :=
  { func := { name := "w", params := #[], blocks := #[wBlk] }
    alloc :=
      { locs := wLocs l2
        orderedBlocks := #[wBlk], totalStackBytes := 8, spillCount := 1, usesScratch := false }
    inCert := [(0, [])]
    outCert := [(0, [0, 1, 2])] }

theorem wFc_accepts_core (fc : FuncCert) (hOut : fc.outCert = [(0, [0, 1, 2])])
    (hB : fcBase fc = 0) (hT : fcTotal fc = 8)
    (hv0 : fc.alloc.locs[0]? = some (.reg Reg.r6))
    (hv1 : fc.alloc.locs[1]? = some (.stack (-8)))
    (hv2 : fc.alloc.locs[2]? = some (.reg Reg.r8))
    (hv3 : fc.alloc.locs[3]? = some (.reg Reg.r7))
    (hg0 : getLoc fc.alloc 0 = .reg Reg.r6) (hg1 : getLoc fc.alloc 1 = .stack (-8))
    (hg2 : getLoc fc.alloc 2 = .reg Reg.r8) (hg3 : getLoc fc.alloc 3 = .reg Reg.r7) :
    checkBlockRefinement fc wBlk = true := by
  simp (config := {decide := true}) [checkBlockRefinement, blockLiveOut, wBlk, hOut, hB, hT,
    checkBody, stmtOk, stmtGen, stmtKind, stmtCode, hv0, hv1, hv2, hv3, hg0, hg1, hg2, hg3,
    vregLocValid, lookupLive, Term.directUses, stmtDstValid, Stmt.usedRegs, Stmt.defReg?,
    stmtRegSafety, stmtUsesScratchR5, isNonRegLoc, locsConflict, liveBeforeStmt, isStraightIRStmt,
    stmtImmWellFormed, emitStmt, emitStmtWith, loadVReg, emitConst64, insnTF, locWellFormed]


theorem wFc_slot_core (fc : FuncCert) (hOut : fc.outCert = [(0, [0, 1, 2])])
    (hB : fcBase fc = 0) (hT : fcTotal fc = 8)
    (hv0 : fc.alloc.locs[0]? = some (.reg Reg.r6))
    (hv1 : fc.alloc.locs[1]? = some (.stack (-8)))
    (hv2 : fc.alloc.locs[2]? = some (.stack (-8)))
    (hv3 : fc.alloc.locs[3]? = some (.reg Reg.r7))
    (hg0 : getLoc fc.alloc 0 = .reg Reg.r6) (hg1 : getLoc fc.alloc 1 = .stack (-8))
    (hg2 : getLoc fc.alloc 2 = .stack (-8)) (hg3 : getLoc fc.alloc 3 = .reg Reg.r7) :
    checkBlockRefinement fc wBlk = false := by
  simp (config := {decide := true}) [checkBlockRefinement, blockLiveOut, wBlk, hOut, hB, hT,
    checkBody, stmtOk, stmtGen, stmtKind, hv0, hv1, hv2, hv3, hg0, hg1, hg2, hg3,
    vregLocValid, lookupLive, Term.directUses, stmtDstValid, Stmt.usedRegs, Stmt.defReg?,
    stmtRegSafety, stmtUsesScratchR5, isNonRegLoc, locsConflict, liveBeforeStmt, locWellFormed]


theorem wFc_reg_core (fc : FuncCert) (hOut : fc.outCert = [(0, [0, 1, 2])])
    (hB : fcBase fc = 0) (hT : fcTotal fc = 8)
    (hv0 : fc.alloc.locs[0]? = some (.reg Reg.r6))
    (hv1 : fc.alloc.locs[1]? = some (.stack (-8)))
    (hv2 : fc.alloc.locs[2]? = some (.reg Reg.r6))
    (hv3 : fc.alloc.locs[3]? = some (.reg Reg.r7))
    (hg0 : getLoc fc.alloc 0 = .reg Reg.r6) (hg1 : getLoc fc.alloc 1 = .stack (-8))
    (hg2 : getLoc fc.alloc 2 = .reg Reg.r6) (hg3 : getLoc fc.alloc 3 = .reg Reg.r7) :
    checkBlockRefinement fc wBlk = false := by
  simp (config := {decide := true}) [checkBlockRefinement, blockLiveOut, wBlk, hOut, hB, hT,
    checkBody, stmtOk, stmtGen, stmtKind, hv0, hv1, hv2, hv3, hg0, hg1, hg2, hg3,
    vregLocValid, lookupLive, Term.directUses, stmtDstValid, Stmt.usedRegs, Stmt.defReg?,
    stmtRegSafety, stmtUsesScratchR5, isNonRegLoc, locsConflict, liveBeforeStmt, locWellFormed]


theorem wFc_facts (l2 : Loc) :
    (wFc l2).outCert = [(0, [0, 1, 2])] ∧ fcBase (wFc l2) = 0 ∧ fcTotal (wFc l2) = 8 ∧
    (wFc l2).alloc.locs[0]? = some (.reg Reg.r6) ∧ (wFc l2).alloc.locs[1]? = some (.stack (-8)) ∧
    (wFc l2).alloc.locs[2]? = some l2 ∧ (wFc l2).alloc.locs[3]? = some (.reg Reg.r7) ∧
    getLoc (wFc l2).alloc 0 = .reg Reg.r6 ∧ getLoc (wFc l2).alloc 1 = .stack (-8) ∧
    getLoc (wFc l2).alloc 2 = l2 ∧ getLoc (wFc l2).alloc 3 = .reg Reg.r7 := by
  refine ⟨rfl, by simp [fcBase, wFc, alignedBaseStack], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [wFc, wLocs, getLoc, Std.HashMap.getElem?_insert, Std.HashMap.getD_insert,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]


/-- Machine code of `wBlk` under the accepted allocation, for label prefix `p`. -/
def wCodeL (p : String) : List Insn :=
  [.alu64Imm .mov Reg.r6 7, .alu64Reg .mov Reg.r0 Reg.r6, .alu64Imm .add Reg.r0 3,
   .stx .b8 Reg.r10 Reg.r0 (-8), .alu64Imm .mov Reg.r7 10, .alu64Imm .mov Reg.r8 1,
   .jccReg CmpOp.ult.toJmpCond Reg.r6 Reg.r7 s!"{p}_cmp_{0}", .alu64Imm .mov Reg.r8 0,
   .label s!"{p}_cmp_{0}"]

theorem wCode_core (fc : FuncCert)
    (hg0 : getLoc fc.alloc 0 = .reg Reg.r6) (hg1 : getLoc fc.alloc 1 = .stack (-8))
    (hg2 : getLoc fc.alloc 2 = .reg Reg.r8) (hg3 : getLoc fc.alloc 3 = .reg Reg.r7) :
    blockCode fc wBlk 0 = wCodeL fc.func.labelPrefix := by
  simp (config := {decide := true}) [blockCode, wBlk, stmtsCode, stmtCode, emitStmt, emitStmtWith, loadVReg,
    storeVReg, emitConst64, hg0, hg1, hg2, hg3, wCodeL, BinOp.maskShiftImm, fitsInt32, BinOp.toAluOp]


def wSp : UInt64 := 0x200001000

/-- Entry IR state: all vregs and memory zero. -/
def wIr0 : IRState :=
  { vregs := fun _ => 0, mem := fun _ => 0, stackPtr := wSp, rodataBase := 0,
    rodataBytes := ByteArray.empty }

/-- Entry machine state at pc `0`, `r10 = wSp`, everything else zero. -/
def wMs0 : MachineState :=
  { pc := 0, regs := fun r => if r == Reg.r10 then wSp else 0, mem := fun _ => 0, host := {},
    frames := [], rodataBase := 0, status := .running }

def wInsns : Array Insn := (wCodeL "").toArray

theorem wPlaced : Placed wInsns 0 (wCodeL "") := by
  unfold wInsns wCodeL
  simp [Placed, findLabelIdx, findLabelList]

theorem wRel0 (fc : FuncCert) : BlockStateRel fc [] wSp (fun _ => True) wIr0 wMs0 :=
  ⟨rfl, rfl, fun _ _ => trivial, fun _ h => absurd h (by simp), fun _ h => absurd trivial h,
    rfl, rfl⟩


theorem wLive_core (fc : FuncCert) (hOut : fc.outCert = [(0, [0, 1, 2])])
    (hB : fcBase fc = 0) (hT : fcTotal fc = 8)
    (hv0 : fc.alloc.locs[0]? = some (.reg Reg.r6))
    (hv1 : fc.alloc.locs[1]? = some (.stack (-8)))
    (hv2 : fc.alloc.locs[2]? = some (.reg Reg.r8))
    (hv3 : fc.alloc.locs[3]? = some (.reg Reg.r7))
    (hg0 : getLoc fc.alloc 0 = .reg Reg.r6) (hg1 : getLoc fc.alloc 1 = .stack (-8))
    (hg2 : getLoc fc.alloc 2 = .reg Reg.r8) (hg3 : getLoc fc.alloc 3 = .reg Reg.r7) :
    checkBody fc wBlk.stmts.toList (blockLiveOut fc wBlk) = some [] := by
  simp (config := {decide := true}) [blockLiveOut, wBlk, hOut, hB, hT,
    checkBody, stmtOk, stmtGen, stmtKind, stmtCode, hv0, hv1, hv2, hv3, hg0, hg1, hg2, hg3,
    vregLocValid, lookupLive, Term.directUses, stmtDstValid, Stmt.usedRegs, Stmt.defReg?,
    stmtRegSafety, stmtUsesScratchR5, isNonRegLoc, locsConflict, liveBeforeStmt, isStraightIRStmt,
    stmtImmWellFormed, emitStmt, emitStmtWith, loadVReg, emitConst64, insnTF, locWellFormed]

def wIrF : IRState :=
  (((wIr0.setVReg 0 7).setVReg 1 10).setVReg 3 10).setVReg 2 1

theorem wAdd : evalAlu64 BinOp.add64.toAluOp 7 (signExt32 3) = 10 := by decide

theorem wEval : evalIRStmts wBlk.stmts.toList wIr0 = some wIrF := by
  simp (config := {decide := true}) [wBlk, evalIRStmts, evalIRStmt, wIrF, evalBinImm, wAdd]


theorem wMemSafe (fc : FuncCert) : MemSafeRun fc (fun _ => True) wBlk.stmts.toList wIr0 := by
  simp [MemSafeRun, wBlk, stmtMemDisjointFromSpills]

theorem wFc_accepts : checkBlockRefinement (wFc (.reg Reg.r8)) wBlk = true := by
  obtain ⟨hO, hB, hT, hv0, hv1, hv2, hv3, hg0, hg1, hg2, hg3⟩ := wFc_facts (.reg Reg.r8)
  exact wFc_accepts_core _ hO hB hT hv0 hv1 hv2 hv3 hg0 hg1 hg2 hg3

/-- `v2` shares `v1`'s spill slot while both are live: rejected. -/
theorem wFc_rejects_slot_collision :
    checkBlockRefinement (wFc (.stack (-8))) wBlk = false := by
  obtain ⟨hO, hB, hT, hv0, hv1, hv2, hv3, hg0, hg1, hg2, hg3⟩ := wFc_facts (.stack (-8))
  exact wFc_slot_core _ hO hB hT hv0 hv1 hv2 hv3 hg0 hg1 hg2 hg3

/-- `v2` shares `v0`'s physical register while both are live: rejected. -/
theorem wFc_rejects_reg_collision :
    checkBlockRefinement (wFc (.reg Reg.r6)) wBlk = false := by
  obtain ⟨hO, hB, hT, hv0, hv1, hv2, hv3, hg0, hg1, hg2, hg3⟩ := wFc_facts (.reg Reg.r6)
  exact wFc_reg_core _ hO hB hT hv0 hv1 hv2 hv3 hg0 hg1 hg2 hg3

theorem wLiveOut : blockLiveOut (wFc (.reg Reg.r8)) wBlk = [0, 1, 2] := by
  decide

/-- The accepted block runs: from the entry state the machine reaches pc `9`, `v0 = 7` in `r6`,
    the comparison result `1` in `r8`, and the spilled `v1 = 10` sits in `[r10 - 8]`. -/
theorem wFc_runs (ro : ByteArray) :
    ∃ ms', RunsTo wInsns ro wMs0 ms' ∧ ms'.pc = 9 ∧ ms'.regs Reg.r6 = 7 ∧ ms'.regs Reg.r8 = 1 ∧
      loadBytes ms'.mem (wSp + signExt16 (-8)) .b8 = 10 := by
  obtain ⟨hO, hB, hT, hv0, hv1, hv2, hv3, hg0, hg1, hg2, hg3⟩ := wFc_facts (.reg Reg.r8)
  obtain ⟨liveIn, hLive, hSim⟩ := checkBlockRefinement_sound _ _ wFc_accepts
  rw [wLive_core _ hO hB hT hv0 hv1 hv2 hv3 hg0 hg1 hg2 hg3] at hLive
  have hNil : liveIn = [] := (Option.some.inj hLive).symm
  subst hNil
  have hPl : Placed wInsns 0 (blockCode (wFc (.reg Reg.r8)) wBlk 0) := by
    rw [wCode_core _ hg0 hg1 hg2 hg3]
    exact wPlaced
  obtain ⟨ms', hRun, hpc, hRel, -, -⟩ := hSim 0 wInsns ro 0 wSp (fun _ => True) wIr0 wIrF wMs0 hPl
    rfl (wRel0 _) wEval (wMemSafe _)
  rw [wLiveOut] at hRel
  have hLen : (blockCode (wFc (.reg Reg.r8)) wBlk 0).length = 9 := by
    rw [wCode_core _ hg0 hg1 hg2 hg3]
    rfl
  have h0 := hRel.2.2.2.1 0 (by simp)
  have h1 := hRel.2.2.2.1 1 (by simp)
  have h2 := hRel.2.2.2.1 2 (by simp)
  rw [hg0] at h0
  rw [hg1] at h1
  rw [hg2] at h2
  refine ⟨ms', hRun, by rw [hpc, hLen], h0.symm, h2.symm, ?_⟩
  have hR10 := hRel.2.1
  simp only [readLoc, toMach] at h1
  rw [hR10] at h1
  exact h1.symm

/-! ## Guarded register-divisor `div`/`mod` witness (Step 25b) -/

/-- `v2 := 7`, `v3 := v2 / v1` (`div64` or `div32`) with `v1` a live-in divisor. -/
def gBlk (op : BinOp) : Block :=
  { id := 0
    stmts := #[.constImm 2 7, .binOp op 3 2 1]
    term := .ret 3 }

def gLocs : Std.HashMap VReg Loc :=
  ((({} : Std.HashMap VReg Loc).insert 1 (.reg Reg.r6)).insert 2 (.reg Reg.r7)).insert 3
    (.reg Reg.r8)

def gFc (op : BinOp) : FuncCert :=
  { func := { name := "g", params := #[], blocks := #[gBlk op] }
    alloc :=
      { locs := gLocs
        orderedBlocks := #[gBlk op], totalStackBytes := 0, spillCount := 0, usesScratch := false }
    inCert := [(0, [1])]
    outCert := [(0, [3])] }



theorem gFc_facts (op : BinOp) :
    (gFc op).outCert = [(0, [3])] ∧ fcBase (gFc op) = 0 ∧ fcTotal (gFc op) = 0 ∧
    (gFc op).alloc.locs[1]? = some (.reg Reg.r6) ∧ (gFc op).alloc.locs[2]? = some (.reg Reg.r7) ∧
    (gFc op).alloc.locs[3]? = some (.reg Reg.r8) ∧
    getLoc (gFc op).alloc 1 = .reg Reg.r6 ∧ getLoc (gFc op).alloc 2 = .reg Reg.r7 ∧
    getLoc (gFc op).alloc 3 = .reg Reg.r8 := by
  refine ⟨rfl, by simp [fcBase, gFc, alignedBaseStack], rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [gFc, gLocs, getLoc, Std.HashMap.getElem?_insert, Std.HashMap.getD_insert,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]

theorem gAccept_core (op : BinOp) (hop : op = .div64 ∨ op = .div32) (fc : FuncCert)
    (hOut : fc.outCert = [(0, [3])]) (hB : fcBase fc = 0) (hT : fcTotal fc = 0)
    (hv1 : fc.alloc.locs[1]? = some (.reg Reg.r6)) (hv2 : fc.alloc.locs[2]? = some (.reg Reg.r7))
    (hv3 : fc.alloc.locs[3]? = some (.reg Reg.r8))
    (hg1 : getLoc fc.alloc 1 = .reg Reg.r6) (hg2 : getLoc fc.alloc 2 = .reg Reg.r7)
    (hg3 : getLoc fc.alloc 3 = .reg Reg.r8) :
    checkBlockRefinement fc (gBlk op) = true ∧
    checkBody fc (gBlk op).stmts.toList (blockLiveOut fc (gBlk op)) = some [1] := by
  rcases hop with rfl | rfl
  all_goals
    simp (config := {decide := true}) [checkBlockRefinement, blockLiveOut, gBlk, hOut, hB, hT,
      checkBody, stmtOk, stmtGen, stmtKind, stmtCode, hv1, hv2, hv3, hg1, hg2, hg3,
      vregLocValid, lookupLive, Term.directUses, stmtDstValid, Stmt.usedRegs, Stmt.defReg?,
      stmtRegSafety, stmtUsesScratchR5, isNonRegLoc, locsConflict, liveBeforeStmt,
      isStraightIRStmt, stmtImmWellFormed, emitStmt, emitStmtWith, loadVReg, emitConst64, insnTF, locWellFormed,
      BinOp.mayTrap]

/-- Machine code of `gBlk op` under the accepted allocation: `mov r7 7`, `mov r8 r7`, `div r8 r6`. -/
def gCodeL (op : BinOp) : List Insn :=
  [.alu64Imm .mov Reg.r7 7, .alu64Reg .mov Reg.r8 Reg.r7,
   if op.is32 then .alu32Reg .div Reg.r8 Reg.r6 else .alu64Reg .div Reg.r8 Reg.r6]

theorem gCode_core (op : BinOp) (hop : op = .div64 ∨ op = .div32) (fc : FuncCert)
    (hg1 : getLoc fc.alloc 1 = .reg Reg.r6) (hg2 : getLoc fc.alloc 2 = .reg Reg.r7)
    (hg3 : getLoc fc.alloc 3 = .reg Reg.r8) : blockCode fc (gBlk op) 0 = gCodeL op := by
  rcases hop with rfl | rfl
  all_goals
    simp (config := {decide := true}) [blockCode, gBlk, stmtsCode, stmtCode, emitStmt, emitStmtWith, loadVReg,
      emitConst64, hg1, hg2, hg3, gCodeL, BinOp.toAluOp, fitsInt32]

/-- Entry IR state: the divisor `v1 = 2`, everything else zero. -/
def gIr0 : IRState :=
  { vregs := fun v => if v == 1 then 2 else 0, mem := fun _ => 0, stackPtr := wSp,
    rodataBase := 0, rodataBytes := ByteArray.empty }

/-- Entry machine state: `r6 = 2` (the divisor), `r10 = wSp`, everything else zero. -/
def gMs0 : MachineState :=
  { pc := 0, regs := fun r => if r == Reg.r10 then wSp else if r == Reg.r6 then 2 else 0,
    mem := fun _ => 0, host := {}, frames := [], rodataBase := 0, status := .running }

def gInsns (op : BinOp) : Array Insn := (gCodeL op).toArray

theorem gPlaced (op : BinOp) : Placed (gInsns op) 0 (gCodeL op) := by
  unfold gInsns gCodeL
  cases op.is32
  all_goals simp [Placed]

theorem gRel0 (fc : FuncCert) (hg1 : getLoc fc.alloc 1 = .reg Reg.r6) :
    BlockStateRel fc [1] wSp (fun _ => True) gIr0 gMs0 := by
  refine ⟨rfl, rfl, fun _ _ => trivial, ?_, fun _ h => absurd trivial h, rfl, rfl⟩
  intro v hv
  simp only [List.mem_singleton] at hv
  subst hv
  rw [hg1]
  simp (config := {decide := true})

def gIrF : IRState := (gIr0.setVReg 2 7).setVReg 3 3

theorem gEval (op : BinOp) (hop : op = .div64 ∨ op = .div32) :
    evalIRStmts (gBlk op).stmts.toList gIr0 = some gIrF := by
  rcases hop with rfl | rfl
  all_goals
    simp (config := {decide := true}) [gBlk, evalIRStmts, evalIRStmt, gIrF, gIr0, IRState.setVReg,
      evalBinOp, evalAlu64, evalAlu32, BinOp.toAluOp]

theorem gMemSafe (fc : FuncCert) (op : BinOp) :
    MemSafeRun fc (fun _ => True) (gBlk op).stmts.toList gIr0 := by
  simp [MemSafeRun, gBlk, stmtMemDisjointFromSpills]

/-- The accepted guarded-division blocks run through `BlockSimulation`: from the entry state the
    machine reaches pc `3` with `v3 = 7 / 2 = 3` in `r8`. -/
theorem gFc_runs (op : BinOp) (hop : op = .div64 ∨ op = .div32) (ro : ByteArray) :
    ∃ ms', RunsTo (gInsns op) ro gMs0 ms' ∧ ms'.pc = 3 ∧ ms'.regs Reg.r8 = 3 ∧
      ms'.status = .running := by
  obtain ⟨hO, hB, hT, hv1, hv2, hv3, hg1, hg2, hg3⟩ := gFc_facts op
  obtain ⟨hAcc, hLive⟩ := gAccept_core op hop _ hO hB hT hv1 hv2 hv3 hg1 hg2 hg3
  obtain ⟨liveIn, hLive', hSim⟩ := checkBlockRefinement_sound _ _ hAcc
  rw [hLive] at hLive'
  have hIn : liveIn = [1] := (Option.some.inj hLive').symm
  subst hIn
  have hPl : Placed (gInsns op) 0 (blockCode (gFc op) (gBlk op) 0) := by
    rw [gCode_core op hop _ hg1 hg2 hg3]
    exact gPlaced op
  obtain ⟨ms', hRun, hpc, hRel, -, -⟩ := hSim 0 (gInsns op) ro 0 wSp (fun _ => True) gIr0 gIrF
    gMs0 hPl rfl (gRel0 _ hg1) (gEval op hop) (gMemSafe _ op)
  have hOut : blockLiveOut (gFc op) (gBlk op) = [3] := by
    simp (config := {decide := true}) [blockLiveOut, gBlk, hO, lookupLive, Term.directUses]
  rw [hOut] at hRel
  have hLen : (blockCode (gFc op) (gBlk op) 0).length = 3 := by
    rw [gCode_core op hop _ hg1 hg2 hg3]
    rfl
  have h3 := hRel.2.2.2.1 3 (by simp)
  rw [hg3] at h3
  refine ⟨ms', hRun, by rw [hpc, hLen], ?_, hRel.2.2.2.2.2.2⟩
  have : gIrF.vregs 3 = 3 := by
    simp [gIrF, IRState.setVReg]
  rw [this] at h3
  exact h3.symm

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ProgramBlockRefinement."

end LeanSVM.Compiler.ProgramBlockRefinement
