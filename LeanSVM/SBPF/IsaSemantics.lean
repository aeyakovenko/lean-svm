import LeanSVM.SBPF.ISA

/-!
# LeanSVM.SBPF.IsaSemantics

Minimal, zero-compiler-import operational semantics of Solana sBPF v3 instructions
(`lean-svm#124`). Holds the exact definitions of `signExt32`, `zeroExt32`, `signExt16`,
`loadBytes`, `writeByte`, `storeBytes`, `evalAlu64`, `evalAlu32`, `signExt32U32`,
`evalAlu32SBPF`, `evalJmpCond`, `MachState`, `execInsn`, `MachTrap`, `evalAlu64Checked`,
`evalAlu32SBPFChecked`, `execInsnChecked`, plus `rodataByte`, `MemAgreeOutside`,
`IRSyscallSem`, and `RodataMirror` in their canonical namespaces so `LeanSVM.Svm.Chain`
never imports `Compiler.Proofs`, `Compiler.LowerProofs`, `Compiler.ProgramRefinement`,
`Compiler.Lower`, `Compiler.Optimize`, `Compiler.RegAlloc`, `Compiler.CodeGen`, or
`Compiler.Validate`.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.Proofs

open LeanSVM.SBPF

instance : LawfulBEq Reg where
  eq_of_beq {a b} h := by
    cases a with
    | mk i =>
      cases b with
      | mk j =>
        have hij : i = j := eq_of_beq (show (i == j) = true from h)
        subst hij
        rfl
  rfl {a} := by
    cases a with
    | mk i =>
      exact beq_self_eq_true i

/-- Exact sign-extension of a 32-bit signed immediate to 64-bit unsigned (`sBPF` ALU64/JMP imm). -/
def signExt32 (i : Int32) : UInt64 :=
  Int64.toUInt64 (Int64.ofInt i.toInt)

/-- Exact zero-extension of a 32-bit immediate to 64-bit unsigned (`sBPF` ALU32 `mov32` imm). -/
def zeroExt32 (i : Int32) : UInt64 :=
  i.toUInt32.toUInt64

/-- Exact sign-extension of a 16-bit signed memory offset to 64-bit unsigned (`[reg + off]`). -/
def signExt16 (o : Int16) : UInt64 :=
  Int64.toUInt64 (Int64.ofInt o.toInt)

/-- Little-endian zero-extending memory load matching Solana sBPF hardware semantics. -/
def loadBytes (mem : UInt64 → UInt8) (addr : UInt64) : MemSize → UInt64
  | .b1 => (mem addr).toUInt64
  | .b2 =>
    (mem addr).toUInt64 ||| ((mem (addr + 1)).toUInt64 <<< 8)
  | .b4 =>
    (mem addr).toUInt64 |||
    ((mem (addr + 1)).toUInt64 <<< 8) |||
    ((mem (addr + 2)).toUInt64 <<< 16) |||
    ((mem (addr + 3)).toUInt64 <<< 24)
  | .b8 =>
    (mem addr).toUInt64 |||
    ((mem (addr + 1)).toUInt64 <<< 8) |||
    ((mem (addr + 2)).toUInt64 <<< 16) |||
    ((mem (addr + 3)).toUInt64 <<< 24) |||
    ((mem (addr + 4)).toUInt64 <<< 32) |||
    ((mem (addr + 5)).toUInt64 <<< 40) |||
    ((mem (addr + 6)).toUInt64 <<< 48) |||
    ((mem (addr + 7)).toUInt64 <<< 56)

/-- Write a single byte at `addr`. -/
def writeByte (mem : UInt64 → UInt8) (addr : UInt64) (b : UInt8) : UInt64 → UInt8 :=
  fun a => if a == addr then b else mem a

/-- Little-endian memory store matching Solana sBPF hardware semantics. -/
def storeBytes (mem : UInt64 → UInt8) (addr : UInt64) (sz : MemSize) (val : UInt64) :
    UInt64 → UInt8 :=
  match sz with
  | .b1 => writeByte mem addr val.toUInt8
  | .b2 =>
    let m1 := writeByte mem addr val.toUInt8
    writeByte m1 (addr + 1) (val >>> 8).toUInt8
  | .b4 =>
    let m1 := writeByte mem addr val.toUInt8
    let m2 := writeByte m1 (addr + 1) (val >>> 8).toUInt8
    let m3 := writeByte m2 (addr + 2) (val >>> 16).toUInt8
    writeByte m3 (addr + 3) (val >>> 24).toUInt8
  | .b8 =>
    let m1 := writeByte mem addr val.toUInt8
    let m2 := writeByte m1 (addr + 1) (val >>> 8).toUInt8
    let m3 := writeByte m2 (addr + 2) (val >>> 16).toUInt8
    let m4 := writeByte m3 (addr + 3) (val >>> 24).toUInt8
    let m5 := writeByte m4 (addr + 4) (val >>> 32).toUInt8
    let m6 := writeByte m5 (addr + 5) (val >>> 40).toUInt8
    let m7 := writeByte m6 (addr + 6) (val >>> 48).toUInt8
    writeByte m7 (addr + 7) (val >>> 56).toUInt8

/-- Exact 64-bit sBPF ALU semantics. -/
def evalAlu64 (op : AluOp) (a b : UInt64) : UInt64 :=
  match op with
  | .add  => a + b
  | .sub  => a - b
  | .mul  => a * b
  | .div  => if b == 0 then 0 else a / b
  | .or   => a ||| b
  | .and  => a &&& b
  | .lsh  => a <<< (b &&& 63)
  | .rsh  => a >>> (b &&& 63)
  | .mod  => if b == 0 then 0 else a % b
  | .xor  => a ^^^ b
  | .mov  => b
  | .arsh => (a.toInt64 >>> (b &&& 63).toInt64).toUInt64

/-- Exact 32-bit zero-extending IR ALU semantics (matches Lean `UInt32` ops widened to `UInt64`). -/
def evalAlu32 (op : AluOp) (a b : UInt64) : UInt64 :=
  let a32 := a.toUInt32
  let b32 := b.toUInt32
  let res : UInt32 :=
    match op with
    | .add  => a32 + b32
    | .sub  => a32 - b32
    | .mul  => a32 * b32
    | .div  => if b32 == 0 then 0 else a32 / b32
    | .or   => a32 ||| b32
    | .and  => a32 &&& b32
    | .lsh  => a32 <<< (b32 &&& 31)
    | .rsh  => a32 >>> (b32 &&& 31)
    | .mod  => if b32 == 0 then 0 else a32 % b32
    | .xor  => a32 ^^^ b32
    | .mov  => b32
    | .arsh => (a32.toInt32 >>> (b32 &&& 31).toInt32).toUInt32
  res.toUInt64

/-- Sign-extend a 32-bit word into 64 bits (`i32 → i64 → u64`), matching Solana sBPF v3's
    `add32`, `sub32`, and `mul32` register writeback semantics. -/
def signExt32U32 (v : UInt32) : UInt64 :=
  v.toInt32.toInt64.toUInt64

/-- Exact Solana sBPF v3 hardware `ALU32` semantics:
    `add32`, `sub32`, and `mul32` sign-extend bit 31 into bits `32..63`, while all other
    32-bit ALU operations zero-extend into bits `32..63`. -/
def evalAlu32SBPF (op : AluOp) (a b : UInt64) : UInt64 :=
  let res32 := (evalAlu32 op a b).toUInt32
  if op.signExtendsInAlu32 then signExt32U32 res32 else res32.toUInt64

/-- Exact sBPF conditional jump semantics. -/
def evalJmpCond (c : JmpCond) (a b : UInt64) : Bool :=
  match c with
  | .eq  => a == b
  | .ne  => a != b
  | .gt  => a > b
  | .ge  => a >= b
  | .lt  => a < b
  | .le  => a <= b
  | .sgt => a.toInt64 > b.toInt64
  | .sge => a.toInt64 >= b.toInt64
  | .slt => a.toInt64 < b.toInt64
  | .sle => a.toInt64 <= b.toInt64
  | .set => (a &&& b) != 0

/-- Abstract sBPF machine state (registers + byte-addressable flat memory + `.rodata` base VA). -/
structure MachState where
  regs       : Reg → UInt64
  mem        : UInt64 → UInt8
  rodataBase : UInt64

def MachState.setReg (st : MachState) (r : Reg) (v : UInt64) : MachState :=
  { st with regs := fun r' => if r' == r then v else st.regs r' }

def MachState.setMem (st : MachState) (m : UInt64 → UInt8) : MachState :=
  { st with mem := m }

@[simp] theorem setReg_same (st : MachState) (r : Reg) (v : UInt64) :
    (st.setReg r v).regs r = v := by
  simp [MachState.setReg]

@[simp] theorem setReg_ne (st : MachState) (r r' : Reg) (v : UInt64) (h : r' ≠ r) :
    (st.setReg r v).regs r' = st.regs r' := by
  simp [MachState.setReg, h]

@[simp] theorem setReg_mem (st : MachState) (r : Reg) (v : UInt64) :
    (st.setReg r v).mem = st.mem := rfl

@[simp] theorem setReg_rodata (st : MachState) (r : Reg) (v : UInt64) :
    (st.setReg r v).rodataBase = st.rodataBase := rfl

@[simp] theorem setMem_regs (st : MachState) (m : UInt64 → UInt8) :
    (st.setMem m).regs = st.regs := rfl

@[simp] theorem setMem_mem (st : MachState) (m : UInt64 → UInt8) :
    (st.setMem m).mem = m := rfl

@[simp] theorem setMem_rodata (st : MachState) (m : UInt64 → UInt8) :
    (st.setMem m).rodataBase = st.rodataBase := rfl

/-- Execute one straight-line Solana sBPF v3 instruction (total ALU semantics for non-trapping
    executions, see `execInsnChecked` below for exact Agave `DivideByZero` trap semantics). -/
def execInsn (insn : Insn) (st : MachState) : MachState :=
  match insn with
  | .label _ => st
  | .alu64Reg op d s => st.setReg d (evalAlu64 op (st.regs d) (st.regs s))
  | .alu64Imm op d imm => st.setReg d (evalAlu64 op (st.regs d) (signExt32 imm))
  | .alu32Reg op d s => st.setReg d (evalAlu32SBPF op (st.regs d) (st.regs s))
  | .alu32Imm op d imm => st.setReg d (evalAlu32SBPF op (st.regs d) (zeroExt32 imm))
  | .neg64 d => st.setReg d (0 - st.regs d)
  | .lddw d imm => st.setReg d imm
  | .lddwRodata d off => st.setReg d (st.rodataBase + off.toUInt64)
  | .ldx sz d s off =>
    let addr := st.regs s + signExt16 off
    st.setReg d (loadBytes st.mem addr sz)
  | .stx sz d s off =>
    let addr := st.regs d + signExt16 off
    st.setMem (storeBytes st.mem addr sz (st.regs s))
  | .stImm sz d off imm =>
    let addr := st.regs d + signExt16 off
    st.setMem (storeBytes st.mem addr sz (signExt32 imm))
  | _ => st

/-- Explicit runtime trap kind for trap-aware sBPF v3 ALU execution. -/
inductive MachTrap where
  | divideByZero
  deriving DecidableEq, Repr

/-- Trap-aware 64-bit sBPF v3 ALU evaluator: throws `MachTrap.divideByZero` on `div`/`mod` by 0. -/
def evalAlu64Checked (op : AluOp) (a b : UInt64) : Except MachTrap UInt64 :=
  match op with
  | .div | .mod => if b == 0 then .error .divideByZero else .ok (evalAlu64 op a b)
  | _ => .ok (evalAlu64 op a b)

/-- Trap-aware 32-bit sBPF v3 ALU evaluator: throws `MachTrap.divideByZero` when `b.toUInt32 == 0`. -/
def evalAlu32SBPFChecked (op : AluOp) (a b : UInt64) : Except MachTrap UInt64 :=
  match op with
  | .div | .mod => if b.toUInt32 == 0 then .error .divideByZero else .ok (evalAlu32SBPF op a b)
  | _ => .ok (evalAlu32SBPF op a b)

/-- Trap-aware single-instruction sBPF v3 step: matches Agave `solana-sbpf` `DivideByZero` traps
    on `div64`/`mod64`/`div32`/`mod32` (both reg and imm forms), and agrees with `execInsn` on
    every non-trapping execution. -/
def execInsnChecked (insn : Insn) (st : MachState) : Except MachTrap MachState :=
  match insn with
  | .alu64Reg op d s => do
    let v ← evalAlu64Checked op (st.regs d) (st.regs s)
    pure (st.setReg d v)
  | .alu64Imm op d imm => do
    let v ← evalAlu64Checked op (st.regs d) (signExt32 imm)
    pure (st.setReg d v)
  | .alu32Reg op d s => do
    let v ← evalAlu32SBPFChecked op (st.regs d) (st.regs s)
    pure (st.setReg d v)
  | .alu32Imm op d imm => do
    let v ← evalAlu32SBPFChecked op (st.regs d) (zeroExt32 imm)
    pure (st.setReg d v)
  | other => .ok (execInsn other st)

private theorem evalAlu64Checked_ok (op : AluOp) (a b v : UInt64)
    (h : evalAlu64Checked op a b = .ok v) : v = evalAlu64 op a b := by
  unfold evalAlu64Checked at h
  cases op with
  | div | mod =>
    dsimp only at h
    split at h
    · cases h
    · exact (Except.ok.inj h).symm
  | _ => exact (Except.ok.inj h).symm

private theorem evalAlu32SBPFChecked_ok (op : AluOp) (a b v : UInt64)
    (h : evalAlu32SBPFChecked op a b = .ok v) : v = evalAlu32SBPF op a b := by
  unfold evalAlu32SBPFChecked at h
  cases op with
  | div | mod =>
    dsimp only at h
    split at h
    · cases h
    · exact (Except.ok.inj h).symm
  | _ => exact (Except.ok.inj h).symm

/-- Every non-trapping execution of `execInsnChecked` agrees bit-for-bit with total `execInsn`. -/
theorem execInsnChecked_ok_eq_execInsn (insn : Insn) (st st' : MachState)
    (hOk : execInsnChecked insn st = .ok st') :
    st' = execInsn insn st := by
  cases insn with
  | alu64Reg op d s =>
    unfold execInsnChecked at hOk
    simp only [bind, Except.bind, pure, Except.pure] at hOk
    cases hV : evalAlu64Checked op (st.regs d) (st.regs s) with
    | error _ =>
      rw [hV] at hOk
      cases hOk
    | ok v =>
      rw [hV] at hOk
      cases hOk
      rw [evalAlu64Checked_ok op _ _ v hV]
      rfl
  | alu64Imm op d imm =>
    unfold execInsnChecked at hOk
    simp only [bind, Except.bind, pure, Except.pure] at hOk
    cases hV : evalAlu64Checked op (st.regs d) (signExt32 imm) with
    | error _ =>
      rw [hV] at hOk
      cases hOk
    | ok v =>
      rw [hV] at hOk
      cases hOk
      rw [evalAlu64Checked_ok op _ _ v hV]
      rfl
  | alu32Reg op d s =>
    unfold execInsnChecked at hOk
    simp only [bind, Except.bind, pure, Except.pure] at hOk
    cases hV : evalAlu32SBPFChecked op (st.regs d) (st.regs s) with
    | error _ =>
      rw [hV] at hOk
      cases hOk
    | ok v =>
      rw [hV] at hOk
      cases hOk
      rw [evalAlu32SBPFChecked_ok op _ _ v hV]
      rfl
  | alu32Imm op d imm =>
    unfold execInsnChecked at hOk
    simp only [bind, Except.bind, pure, Except.pure] at hOk
    cases hV : evalAlu32SBPFChecked op (st.regs d) (zeroExt32 imm) with
    | error _ =>
      rw [hV] at hOk
      cases hOk
    | ok v =>
      rw [hV] at hOk
      cases hOk
      rw [evalAlu32SBPFChecked_ok op _ _ v hV]
      rfl
  | _ =>
    simp only [execInsnChecked, Except.ok.injEq] at hOk
    exact hOk.symm

/-- Find the index of a label in a symbolic instruction list (clean structural recursion). -/
def findLabelList (lbl : String) : List Insn → Option Nat
  | [] => none
  | .label n :: rest => if n == lbl then some 0 else (findLabelList lbl rest).map (· + 1)
  | _ :: rest => (findLabelList lbl rest).map (· + 1)

def findLabelIdx (insns : Array Insn) (lbl : String) : Option Nat :=
  findLabelList lbl insns.toList

end LeanSVM.Compiler.Proofs

namespace LeanSVM.Compiler.LowerProofs

/-- Read byte `i` of an immutable `.rodata` image (0 when out of bounds). -/
def rodataByte (ro : ByteArray) (i : Nat) : UInt8 := ro.data.getD i 0

end LeanSVM.Compiler.LowerProofs

namespace LeanSVM.Compiler.ProgramRefinement

open LeanSVM.Compiler.LowerProofs

/-- Two byte memories agree everywhere outside a forbidden address predicate `S`. -/
def MemAgreeOutside (S : UInt64 → Prop) (m1 m2 : UInt64 → UInt8) : Prop :=
  ∀ a : UInt64, ¬ S a → m1 a = m2 a

theorem MemAgreeOutside.symm {S : UInt64 → Prop} {m1 m2 : UInt64 → UInt8}
    (h : MemAgreeOutside S m1 m2) : MemAgreeOutside S m2 m1 :=
  fun a hna => (h a hna).symm

theorem MemAgreeOutside.trans {S : UInt64 → Prop} {m1 m2 m3 : UInt64 → UInt8}
    (h12 : MemAgreeOutside S m1 m2) (h23 : MemAgreeOutside S m2 m3) :
    MemAgreeOutside S m1 m3 :=
  fun a hna => (h12 a hna).trans (h23 a hna)

theorem MemAgreeOutside.mono {S1 S2 : UInt64 → Prop} {m1 m2 : UInt64 → UInt8}
    (h : MemAgreeOutside S1 m1 m2) (hSub : ∀ a, S1 a → S2 a) :
    MemAgreeOutside S2 m1 m2 :=
  fun a hna => h a (fun hs1 => hna (hSub a hs1))

/-- Host syscall semantics parameterized by an arbitrary host environment `σ`. -/
structure IRSyscallSem (σ : Type) where
  /-- Execute syscall `sym` on register arguments `(r1, r2, r3, r4, r5)`, byte memory `mem`, and
      host environment `env`, returning `some (retVal, mem', env')` on success or `none` on trap. -/
  call : String → (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) → (UInt64 → UInt8) → σ →
    Option (UInt64 × (UInt64 → UInt8) × σ)

/-- Flat memory `mem` mirrors the immutable pool image `ro` at virtual address `base`: the
    loader-side fact (ELF `PF_R` segment, never writable) that `.rodata` loads rely on. -/
def RodataMirror (mem : UInt64 → UInt8) (base : UInt64) (ro : ByteArray) : Prop :=
  ∀ k < ro.size, mem (base + UInt64.ofNat k) = rodataByte ro k

end LeanSVM.Compiler.ProgramRefinement
