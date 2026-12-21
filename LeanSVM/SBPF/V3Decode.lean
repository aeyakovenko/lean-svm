/-
  LeanSVM.SBPF.V3Decode
  Extended sBPF v3 instruction AST (`V3Insn` = `SBPF.Insn` + 30 V3 extension forms:
  22 `JMP32` Imm/Reg ops completing all 44 conditional jumps, 6 `LE`/`BE` endian ops, `NEG32`,
  and `CALL_REG`), executable decoder `decodeV3InsnAt`, `decodeV3InsnAt_extends_raw`, and
  kernel-checked roundtrip witnesses across all V3 instruction categories.
-/
import LeanSVM.SBPF.RawDecoder
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.SBPF.V3Decode

open LeanSVM.SBPF LeanSVM.SBPF.RawBytes LeanSVM.SBPF.RawDecoder

/-- Explicit static verification and V3 decode errors matching `solana-sbpf`'s `VerifierError`. -/
inductive VerifyError where
  | emptyProgram
  | unalignedProgramLength (size : Nat)
  | truncatedInstruction (slot : Nat)
  | truncatedLddw (slot : Nat)
  | invalidLddwSecondSlot (slot : Nat)
  | unknownOpcode (slot : Nat) (opc : UInt8)
  | invalidEndianSize (slot : Nat) (imm : UInt32)
  | invalidRegister (slot : Nat) (reg : UInt8)
  | cannotWriteR10 (slot : Nat)
  | divisionByZero (slot : Nat)
  | invalidShiftImmediate (slot : Nat) (imm : Int32)
  | jumpOutOfBounds (slot : Nat) (target : Int)
  | jumpToMiddleOfLddw (slot : Nat) (targetSlot : Nat)
  | cannotFallOffEnd
  deriving Repr, BEq, DecidableEq

/-- Bit width for byte-swap / endianness instructions (`LE16`/`32`/`64`, `BE16`/`32`/`64`). -/
inductive EndianWidth where
  | w16 | w32 | w64
  deriving Repr, BEq, DecidableEq

def EndianWidth.toImm : EndianWidth → UInt32
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64

/-- Full sBPF v3 instruction set extending `SBPF.Insn` without altering `Compiler/` matches. -/
inductive V3Insn where
  | core (insn : SBPF.Insn)
  | jmp32Reg (cond : JmpCond) (dst src : Reg) (target : String)
  | jmp32Imm (cond : JmpCond) (dst : Reg) (imm : Int32) (target : String)
  | endian (isBe : Bool) (width : EndianWidth) (dst : Reg)
  | neg32 (dst : Reg)
  | callReg (dst : Reg)
  deriving Repr, BEq

private instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
  | .ok a, .ok b => a == b
  | .error e1, .error e2 => e1 == e2
  | _, _ => false

def V3Insn.slotCount : V3Insn → Nat
  | .core i => i.slotCount
  | _ => 1

-- Opcode constants for the sBPF v3 forms (re-exported from `LeanSVM.SBPF`).
export LeanSVM.SBPF (neg32Opc callRegOpc leOpc beOpc jmp32RegOpc jmp32ImmOpc)

/-- Encode a single V3 extension word (for roundtrip testing and bytecode assembly). -/
def encodeV3Word (lp : List (String × Nat)) (roBase : UInt64) (roSize curPc : Nat) :
    V3Insn → Except String ByteArray
  | .core i => encodeInsn lp roBase roSize curPc i
  | .jmp32Reg c d s tgt => encJmpWord lp curPc tgt (jmp32RegOpc c) d.idx s.idx 0
  | .jmp32Imm c d i tgt => encJmpWord lp curPc tgt (jmp32ImmOpc c) d.idx 0 i.toUInt32
  | .endian isBe w d => .ok (rawWordBytes (if isBe then beOpc else leOpc) d.idx 0 0 w.toImm)
  | .neg32 d => .ok (rawWordBytes neg32Opc d.idx 0 0 0)
  | .callReg d => .ok (rawWordBytes callRegOpc d.idx 0 0 0)

/-- Decode the 30 sBPF v3 extension forms (22 `JMP32`, 6 `LE`/`BE`, `NEG32`, `CALL_REG`). -/
def decodeV3ExtWord (slot : Nat) (w : RawWord) : Except VerifyError (V3Insn × Nat) :=
  if w.opc == neg32Opc then
    .ok (.neg32 ⟨w.dst⟩, 1)
  else if w.opc == callRegOpc then
    .ok (.callReg ⟨w.dst⟩, 1)
  else if w.opc == leOpc || w.opc == beOpc then
    let isBe := w.opc == beOpc
    if w.imm == 16 then .ok (.endian isBe .w16 ⟨w.dst⟩, 1)
    else if w.imm == 32 then .ok (.endian isBe .w32 ⟨w.dst⟩, 1)
    else if w.imm == 64 then .ok (.endian isBe .w64 ⟨w.dst⟩, 1)
    else .error (.invalidEndianSize slot w.imm)
  else
    let lo := w.opc &&& 0x0F
    let hi := w.opc &&& 0xF0
    if lo == 0x0e then
      match jmpCondOfBaseOpc hi with
      | some c => .ok (.jmp32Reg c ⟨w.dst⟩ ⟨w.src⟩ (encodeDelta16 w.off), 1)
      | none => .error (.unknownOpcode slot w.opc)
    else if lo == 0x06 then
      match jmpCondOfBaseOpc hi with
      | some c => .ok (.jmp32Imm c ⟨w.dst⟩ w.imm.toInt32 (encodeDelta16 w.off), 1)
      | none => .error (.unknownOpcode slot w.opc)
    else
      .error (.unknownOpcode slot w.opc)

/-- Decode one sBPF v3 instruction (`V3Insn`, 1 or 2 slots) at `slot` in `bytes`. -/
def decodeV3InsnAt (bytes : ByteArray) (slot : Nat) : Except VerifyError (V3Insn × Nat) :=
  match decodeWordAt bytes slot with
  | none => .error (.truncatedInstruction slot)
  | some w =>
    if w.opc == 0x18 then
      match decodeWordAt bytes (slot + 1) with
      | none => .error (.truncatedLddw slot)
      | some w2 =>
        if w2.opc == 0 && w2.dst == 0 && w2.src == 0 && w2.off == 0 then
          .ok (.core (.lddw ⟨w.dst⟩ (w.imm.toUInt64 ||| (w2.imm.toUInt64 <<< 32))), 2)
        else
          .error (.invalidLddwSecondSlot slot)
    else
      match decodeOneWord w with
      | some insn => .ok (.core insn, 1)
      | none => decodeV3ExtWord slot w

/-- **THEOREM (`decodeV3InsnAt_extends_raw`)**:
    `decodeV3InsnAt` strictly extends `decodeInsnAt` on all existing core instructions. -/
theorem decodeV3InsnAt_extends_raw (bytes : ByteArray) (slot : Nat) (insn : SBPF.Insn) (nextSlot : Nat)
    (h : decodeInsnAt bytes slot = some (insn, nextSlot)) :
    decodeV3InsnAt bytes slot = .ok (.core insn, nextSlot) := by
  unfold decodeInsnAt at h
  unfold decodeV3InsnAt
  cases hW : decodeWordAt bytes slot with
  | none => simp [hW, bind, Option.bind] at h
  | some w =>
    simp only [hW, bind, Option.bind] at h
    by_cases h18 : w.opc == 0x18
    · simp only [h18, ↓reduceIte] at h ⊢
      cases hW2 : decodeWordAt bytes (slot + 1) with
      | none => simp [hW2] at h
      | some w2 =>
        simp only [hW2] at h
        by_cases hZero : (w2.opc == 0 && w2.dst == 0 && w2.src == 0 && w2.off == 0) = true
        · simp only [hZero, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp [hZero]
        · simp [hZero] at h
    · simp only [h18] at h ⊢
      cases hD : decodeOneWord w with
      | none => simp [hD] at h
      | some dec =>
        simp only [hD, Option.map_some] at h
        rcases h with ⟨rfl, rfl⟩
        simp

/-! ### Exact Roundtrip Invertibility of V3 Extension Instructions -/

theorem decodeV3_neg32 (pre suf : ByteArray) (slot : Nat) (hPre : pre.size = slot * 8)
    (d : Reg) (hd : d.idx < 16) :
    decodeV3InsnAt (pre ++ rawWordBytes neg32Opc d.idx 0 0 0 ++ suf) slot = .ok (.neg32 d, 1) := by
  unfold decodeV3InsnAt
  rw [decodeWordAt_rawWordBytes pre suf slot hPre neg32Opc d.idx 0 hd (by decide)]
  simp [decodeOneWord, neg64Opc, neg32Opc, aluOpOfBaseOpc, decodeV3ExtWord]

theorem decodeV3_callReg (pre suf : ByteArray) (slot : Nat) (hPre : pre.size = slot * 8)
    (d : Reg) (hd : d.idx < 16) :
    decodeV3InsnAt (pre ++ rawWordBytes callRegOpc d.idx 0 0 0 ++ suf) slot = .ok (.callReg d, 1) := by
  unfold decodeV3InsnAt
  rw [decodeWordAt_rawWordBytes pre suf slot hPre callRegOpc d.idx 0 hd (by decide)]
  simp [decodeOneWord, neg64Opc, callRegOpc, jmpCondOfBaseOpc, decodeV3ExtWord, neg32Opc]

theorem decodeV3_endian (pre suf : ByteArray) (slot : Nat) (hPre : pre.size = slot * 8)
    (isBe : Bool) (w : EndianWidth) (d : Reg) (hd : d.idx < 16) :
    decodeV3InsnAt (pre ++ rawWordBytes (if isBe then beOpc else leOpc) d.idx 0 0 w.toImm ++ suf) slot =
      .ok (.endian isBe w d, 1) := by
  unfold decodeV3InsnAt
  rw [decodeWordAt_rawWordBytes pre suf slot hPre _ d.idx 0 hd (by decide)]
  cases isBe
  all_goals cases w
  all_goals simp [leOpc, beOpc, EndianWidth.toImm, decodeOneWord, neg64Opc, aluOpOfBaseOpc,
      decodeV3ExtWord, neg32Opc, callRegOpc]

private theorem decodeV3_jmp32_words (c : JmpCond) (d s : UInt8) (off : Int16) (imm : UInt32) :
    ((jmp32RegOpc c ≠ 0x18 ∧ decodeOneWord ⟨jmp32RegOpc c, d, s, off, 0⟩ = none ∧
      decodeV3ExtWord 0 ⟨jmp32RegOpc c, d, s, off, 0⟩ =
        .ok (.jmp32Reg c ⟨d⟩ ⟨s⟩ (encodeDelta16 off), 1))) ∧
    ((jmp32ImmOpc c ≠ 0x18 ∧ decodeOneWord ⟨jmp32ImmOpc c, d, 0, off, imm⟩ = none ∧
      decodeV3ExtWord 0 ⟨jmp32ImmOpc c, d, 0, off, imm⟩ =
        .ok (.jmp32Imm c ⟨d⟩ imm.toInt32 (encodeDelta16 off), 1))) := by
  cases c
  all_goals simp [jmp32RegOpc, jmp32ImmOpc, jmpBaseOpc, decodeOneWord, neg64Opc,
    ldxOfOpc, stxOfOpc, stImmOfOpc, decodeV3ExtWord, neg32Opc, callRegOpc, leOpc, beOpc,
    jmpCondOfBaseOpc]

theorem decodeV3_jmp32Reg (pre suf : ByteArray) (slot : Nat) (hPre : pre.size = slot * 8)
    (c : JmpCond) (d s : Reg) (hd : d.idx < 16) (hs : s.idx < 16) (off : Int16) :
    decodeV3InsnAt (pre ++ rawWordBytes (jmp32RegOpc c) d.idx s.idx off 0 ++ suf) slot =
      .ok (.jmp32Reg c d s (encodeDelta16 off), 1) := by
  have hW := (decodeV3_jmp32_words c d.idx s.idx off 0).1
  unfold decodeV3InsnAt
  rw [decodeWordAt_rawWordBytes pre suf slot hPre _ d.idx s.idx hd hs]
  have hExt : ∀ sl, decodeV3ExtWord sl ⟨jmp32RegOpc c, d.idx, s.idx, off, 0⟩ =
      .ok (.jmp32Reg c d s (encodeDelta16 off), 1) := by
    cases c
    all_goals
      intro sl
      simp [jmp32RegOpc, jmpBaseOpc, decodeV3ExtWord, neg32Opc,
        callRegOpc, leOpc, beOpc, jmpCondOfBaseOpc]
  simp [hW.1, hW.2.1, hExt slot]

theorem decodeV3_jmp32Imm (pre suf : ByteArray) (slot : Nat) (hPre : pre.size = slot * 8)
    (c : JmpCond) (d : Reg) (hd : d.idx < 16) (i : Int32) (off : Int16) :
    decodeV3InsnAt (pre ++ rawWordBytes (jmp32ImmOpc c) d.idx 0 off i.toUInt32 ++ suf) slot =
      .ok (.jmp32Imm c d i (encodeDelta16 off), 1) := by
  have hW := (decodeV3_jmp32_words c d.idx 0 off i.toUInt32).2
  unfold decodeV3InsnAt
  rw [decodeWordAt_rawWordBytes pre suf slot hPre _ d.idx 0 hd (by decide)]
  have hExt : ∀ sl, decodeV3ExtWord sl ⟨jmp32ImmOpc c, d.idx, 0, off, i.toUInt32⟩ =
      .ok (.jmp32Imm c d i (encodeDelta16 off), 1) := by
    cases c
    all_goals
      intro sl
      simp [jmp32ImmOpc, jmpBaseOpc, decodeV3ExtWord, neg32Opc,
        callRegOpc, leOpc, beOpc, jmpCondOfBaseOpc, Int32.toInt32_toUInt32]
  simp [hW.1, hW.2.1, hExt slot]

/-! ### Kernel-Checked Concrete Witnesses (`decide +kernel`) -/

private def allJmpConds : List JmpCond :=
  [.eq, .gt, .ge, .set, .ne, .sgt, .sge, .lt, .le, .slt, .sle]

theorem witness_v3_all_jmp32_roundtrip :
    allJmpConds.all (fun c =>
      let bImm := rawWordBytes (jmp32ImmOpc c) 1 0 3 (42 : Int32).toUInt32
      let bReg := rawWordBytes (jmp32RegOpc c) 2 3 (-2) 0
      decodeV3InsnAt bImm 0 == .ok (.jmp32Imm c .r1 42 (encodeDelta16 3), 1) &&
      decodeV3InsnAt bReg 0 == .ok (.jmp32Reg c .r2 .r3 (encodeDelta16 (-2)), 1)) = true := by
  decide +kernel

theorem witness_v3_endian_neg32_callReg_roundtrip :
    let prog : ByteArray :=
      rawWordBytes leOpc 1 0 0 16 ++
      rawWordBytes leOpc 1 0 0 32 ++
      rawWordBytes leOpc 1 0 0 64 ++
      rawWordBytes beOpc 2 0 0 16 ++
      rawWordBytes beOpc 2 0 0 32 ++
      rawWordBytes beOpc 2 0 0 64 ++
      rawWordBytes neg32Opc 3 0 0 0 ++
      rawWordBytes callRegOpc 4 0 0 0
    decodeV3InsnAt prog 0 == .ok (.endian false .w16 .r1, 1) &&
    decodeV3InsnAt prog 1 == .ok (.endian false .w32 .r1, 1) &&
    decodeV3InsnAt prog 2 == .ok (.endian false .w64 .r1, 1) &&
    decodeV3InsnAt prog 3 == .ok (.endian true .w16 .r2, 1) &&
    decodeV3InsnAt prog 4 == .ok (.endian true .w32 .r2, 1) &&
    decodeV3InsnAt prog 5 == .ok (.endian true .w64 .r2, 1) &&
    decodeV3InsnAt prog 6 == .ok (.neg32 .r3, 1) &&
    decodeV3InsnAt prog 7 == .ok (.callReg .r4, 1) := by
  decide +kernel

end LeanSVM.SBPF.V3Decode

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.V3Decode.")
