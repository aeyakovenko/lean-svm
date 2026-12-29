/-
  LeanSVM.SBPF.RequisiteVerifier
  Static sBPF v3 bytecode verifier (`verifyProgram`) matching `solana-sbpf`'s `RequisiteVerifier`:
  non-empty 8-byte-aligned code, clean V3 decoding, valid register bounds (`≤ 10`), no writes to
  `r10`, no immediate div/mod by 0, valid 2-slot `LDDW` boundaries, in-bounds jump/call targets
  landing on instruction starts, and terminating final instruction.
-/
import LeanSVM.SBPF.V3Decode

set_option autoImplicit false

namespace LeanSVM.SBPF.RequisiteVerifier

open LeanSVM.SBPF LeanSVM.SBPF.RawBytes LeanSVM.SBPF.RawDecoder LeanSVM.SBPF.V3Decode

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun he => h (Except.ok.inj he))
  | .error e1, .error e2 => if h : e1 = e2 then isTrue (h ▸ rfl) else isFalse (fun he => h (Except.error.inj he))
  | .ok _, .error _ => isFalse (fun he => by cases he)
  | .error _, .ok _ => isFalse (fun he => by cases he)

/-- Decode every instruction boundary in `bytes` starting at `slot` with bounded fuel `rem`. -/
def decodeAllV3 (bytes : ByteArray) (slot rem : Nat) :
    Except VerifyError (List (Nat × V3Insn × Nat)) :=
  match rem with
  | 0 => if slot * 8 < bytes.size then .error (.truncatedInstruction slot) else .ok []
  | rem' + 1 =>
    if slot * 8 ≥ bytes.size then .ok []
    else do
      let (insn, adv) ← decodeV3InsnAt bytes slot
      let rest ← decodeAllV3 bytes (slot + adv) rem'
      pure ((slot, insn, adv) :: rest)

/-- Instructions whose `dst` field may be `r10`: stores only, where `dst` is the base
    register of the memory address rather than a written register. This matches
    `solana-sbpf`'s `check_registers`, which exempts stores from `CannotWriteR10` but
    rejects every other instruction with `dst = r10`, conditional jumps included. -/
def allowsDstR10 : V3Insn → Bool
  | .core (.stx _ _ _ _) | .core (.stImm _ _ _ _) => true
  | _ => false

def checkRawRegs (bytes : ByteArray) (slot : Nat) (insn : V3Insn) : Except VerifyError Unit :=
  match decodeWordAt bytes slot with
  | none => .error (.truncatedInstruction slot)
  | some w =>
    if w.dst > 10 then .error (.invalidRegister slot w.dst)
    else if w.src > 10 then .error (.invalidRegister slot w.src)
    else if w.dst == 10 && !allowsDstR10 insn then .error (.cannotWriteR10 slot)
    else .ok ()

def checkRegValid (slot : Nat) (r : Reg) : Except VerifyError Unit :=
  if r.idx ≤ 10 then .ok () else .error (.invalidRegister slot r.idx)

def checkRegWritable (slot : Nat) (r : Reg) : Except VerifyError Unit := do
  checkRegValid slot r
  if r.idx == 10 then .error (.cannotWriteR10 slot) else .ok ()

def checkDivImm (slot : Nat) (op : AluOp) (imm : Int32) : Except VerifyError Unit :=
  if (op == .div || op == .mod) && imm == 0 then .error (.divisionByZero slot) else .ok ()

def checkShiftImm (slot : Nat) (limit : Int) (op : AluOp) (imm : Int32) : Except VerifyError Unit :=
  if (op == .lsh || op == .rsh || op == .arsh) && (imm.toInt < 0 || imm.toInt ≥ limit) then
    .error (.invalidShiftImmediate slot imm)
  else .ok ()

/-- Verify register bounds, read-only `r10`, `CALL_REG` `< r10`, div/mod by 0, and shift bounds. -/
def checkInsnOperands (slot : Nat) : V3Insn → Except VerifyError Unit
  | .core (.alu64Reg _ d s) => do
    checkRegWritable slot d
    checkRegValid slot s
  | .core (.alu32Reg _ d s) => do
    checkRegWritable slot d
    checkRegValid slot s
  | .core (.alu64Imm op d imm) => do
    checkRegWritable slot d
    checkDivImm slot op imm
    checkShiftImm slot 64 op imm
  | .core (.alu32Imm op d imm) => do
    checkRegWritable slot d
    checkDivImm slot op imm
    checkShiftImm slot 32 op imm
  | .core (.neg64 d) | .neg32 d | .endian _ _ d | .core (.lddw d _) | .core (.lddwRodata d _) =>
    checkRegWritable slot d
  | .core (.ldx _ d s _) => do
    checkRegWritable slot d
    checkRegValid slot s
  | .core (.stx _ d s _) => do
    checkRegValid slot d
    checkRegValid slot s
  | .core (.stImm _ d _ _) =>
    checkRegValid slot d
  | .core (.jccReg _ d s _) | .jmp32Reg _ d s _ => do
    checkRegValid slot d
    checkRegValid slot s
  | .core (.jccImm _ d _ _) | .jmp32Imm _ d _ _ =>
    checkRegValid slot d
  | .callReg d =>
    checkRegWritable slot d
  | .core (.ja _) | .core (.callLocal _) | .core (.callSyscall _) | .core .exit | .core (.label _) =>
    .ok ()

def hasSlotStart (decoded : List (Nat × V3Insn × Nat)) (tSlot : Nat) : Bool :=
  decoded.any (fun p => p.1 == tSlot)

/-- Relative-target check over an abstract instruction-start predicate `hasTarget` (only ever queried
    at in-bounds slots `< numSlots`). -/
def checkRelativeTargetWith (hasTarget : Nat → Bool) (numSlots slot adv : Nat) (delta : Int) :
    Except VerifyError Unit :=
  let targetInt : Int := ((slot + adv : Nat) : Int) + delta
  if targetInt < 0 || targetInt ≥ (numSlots : Int) then
    .error (.jumpOutOfBounds slot targetInt)
  else
    let tSlot := targetInt.toNat
    if !hasTarget tSlot then
      .error (.jumpToMiddleOfLddw slot tSlot)
    else
      .ok ()

/-- Verify that every relative jump or internal `callLocal` lands in-bounds on an instruction start. -/
def checkInsnJumpTargetWith (hasTarget : Nat → Bool) (numSlots slot adv : Nat) :
    V3Insn → Except VerifyError Unit
  | .core (.ja tgt) | .core (.jccReg _ _ _ tgt) | .core (.jccImm _ _ _ tgt)
  | .jmp32Reg _ _ _ tgt | .jmp32Imm _ _ _ tgt =>
    match decodeDelta16 tgt with
    | some off => checkRelativeTargetWith hasTarget numSlots slot adv off.toInt
    | none => .error (.jumpOutOfBounds slot (-1))
  | .core (.callLocal tgt) =>
    match decodeDelta32 tgt with
    | some dlt => checkRelativeTargetWith hasTarget numSlots slot adv dlt.toInt
    | none => .error (.jumpOutOfBounds slot (-1))
  | _ => .ok ()

def checkRelativeTarget (numSlots : Nat) (decoded : List (Nat × V3Insn × Nat)) :
    Nat → Nat → Int → Except VerifyError Unit :=
  checkRelativeTargetWith (hasSlotStart decoded) numSlots

def checkInsnJumpTarget (numSlots : Nat) (decoded : List (Nat × V3Insn × Nat)) :
    Nat → Nat → V3Insn → Except VerifyError Unit :=
  checkInsnJumpTargetWith (hasSlotStart decoded) numSlots

/-- Terminating instructions allowed at the end of `.text` so execution cannot fall off the end. -/
def isTerminatingInsn : V3Insn → Bool
  | .core .exit => true
  | .core (.ja _) => true
  | .core (.callSyscall sym) =>
    sym == "abort" || sym == s!"hash:{hashSyscallName "abort"}"
  | _ => false

/-- Per-instruction register / operand / jump-target checks over an abstract `hasTarget` predicate. -/
def checkAllDecodedWith (bytes : ByteArray) (numSlots : Nat) (hasTarget : Nat → Bool) :
    List (Nat × V3Insn × Nat) → Except VerifyError Unit
  | [] => .ok ()
  | (slot, insn, adv) :: rest => do
    checkRawRegs bytes slot insn
    checkInsnOperands slot insn
    checkInsnJumpTargetWith hasTarget numSlots slot adv insn
    checkAllDecodedWith bytes numSlots hasTarget rest

def checkAllDecoded (bytes : ByteArray) (numSlots : Nat) (allDecoded : List (Nat × V3Insn × Nat)) :
    List (Nat × V3Insn × Nat) → Except VerifyError Unit :=
  checkAllDecodedWith bytes numSlots (hasSlotStart allDecoded)

/-! ### `O(1)` Instruction-Start Table (`O(N)` jump-target checking behind `@[csimp]`) -/

/-- Instruction-start table: entry `t < numSlots` is `hasSlotStart decoded t`. -/
def slotStartTable (numSlots : Nat) (decoded : List (Nat × V3Insn × Nat)) : Array Bool :=
  decoded.foldl (fun tbl p => tbl.setIfInBounds p.1 true) (Array.replicate numSlots false)

theorem slotStartTable_eq_hasSlotStart (numSlots : Nat) (decoded : List (Nat × V3Insn × Nat)) (t : Nat)
    (ht : t < numSlots) : (slotStartTable numSlots decoded)[t]?.getD false = hasSlotStart decoded t := by
  have hGen : ∀ (l : List (Nat × V3Insn × Nat)) (tbl : Array Bool), t < tbl.size →
      (l.foldl (fun tbl p => tbl.setIfInBounds p.1 true) tbl)[t]?.getD false =
        (tbl[t]?.getD false || l.any (fun p => p.1 == t)) := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro tbl hT
      rw [List.foldl_cons, ih _ (by simpa using hT), List.any_cons, Array.getElem?_setIfInBounds]
      by_cases hp : p.1 = t
      · simp [hp, hT]
      · simp [hp, show (p.1 == t) = false from by simpa using hp]
  simpa [slotStartTable, hasSlotStart, ht] using hGen decoded (Array.replicate numSlots false) (by simpa using ht)

/-- `checkAllDecoded` with the instruction-start table built once (`O(N)` instead of `O(N^2)`). -/
def checkAllDecodedFast (bytes : ByteArray) (numSlots : Nat) (allDecoded : List (Nat × V3Insn × Nat)) :
    List (Nat × V3Insn × Nat) → Except VerifyError Unit :=
  let tbl := slotStartTable numSlots allDecoded
  checkAllDecodedWith bytes numSlots (fun t => tbl[t]?.getD false)

theorem checkRelativeTargetWith_congr (f g : Nat → Bool) (numSlots : Nat)
    (hfg : ∀ t, t < numSlots → f t = g t) :
    checkRelativeTargetWith f numSlots = checkRelativeTargetWith g numSlots := by
  funext slot adv delta
  unfold checkRelativeTargetWith
  dsimp only
  split
  next => rfl
  next hIn =>
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hIn
    rw [hfg _ (by omega)]

theorem checkInsnJumpTargetWith_congr (f g : Nat → Bool) (numSlots : Nat)
    (hfg : ∀ t, t < numSlots → f t = g t) :
    checkInsnJumpTargetWith f numSlots = checkInsnJumpTargetWith g numSlots := by
  funext slot adv insn
  unfold checkInsnJumpTargetWith
  rw [checkRelativeTargetWith_congr f g numSlots hfg]

@[csimp] theorem checkAllDecoded_eq_fast : @checkAllDecoded = @checkAllDecodedFast := by
  funext bytes numSlots allDecoded rest
  unfold checkAllDecoded checkAllDecodedFast
  induction rest with
  | nil => rfl
  | cons p rest ih =>
    rw [checkAllDecodedWith, checkAllDecodedWith, ih, checkInsnJumpTargetWith_congr _ _ numSlots
      fun t ht => (slotStartTable_eq_hasSlotStart numSlots allDecoded t ht).symm]

/-- Static sBPF v3 bytecode verifier matching `solana-sbpf`'s `RequisiteVerifier`. -/
def verifyProgram (bytes : ByteArray) : Except VerifyError Unit := do
  if bytes.size == 0 then
    .error .emptyProgram
  else if bytes.size % 8 != 0 then
    .error (.unalignedProgramLength bytes.size)
  else
    let numSlots := bytes.size / 8
    let decoded ← decodeAllV3 bytes 0 numSlots
    checkAllDecoded bytes numSlots decoded decoded
    match decoded.getLast? with
    | none => .error .emptyProgram
    | some (_, lastInsn, _) =>
      if isTerminatingInsn lastInsn then .ok () else .error .cannotFallOffEnd

/-! ### Structural Soundness Properties of `verifyProgram` -/

theorem verifyProgram_size_aligned (bytes : ByteArray) (hOk : verifyProgram bytes = .ok ()) :
    bytes.size > 0 ∧ bytes.size % 8 = 0 := by
  unfold verifyProgram at hOk
  by_cases hE : (bytes.size == 0) = true
  · simp [hE] at hOk
  · by_cases hM : (bytes.size % 8 != 0) = true
    · simp [hE, hM] at hOk
    · have hNz : bytes.size ≠ 0 := by simpa using hE
      have hMod : bytes.size % 8 = 0 := by
        simpa [bne] using hM
      exact ⟨Nat.pos_of_ne_zero hNz, hMod⟩

theorem verifyProgram_terminates (bytes : ByteArray) (hOk : verifyProgram bytes = .ok ()) :
    ∃ decoded, decodeAllV3 bytes 0 (bytes.size / 8) = .ok decoded ∧
      checkAllDecoded bytes (bytes.size / 8) decoded decoded = .ok () ∧
      ∃ slot lastInsn adv, decoded.getLast? = some (slot, lastInsn, adv) ∧
        isTerminatingInsn lastInsn = true := by
  unfold verifyProgram at hOk
  by_cases hE : (bytes.size == 0) = true
  · simp [hE] at hOk
  · by_cases hM : (bytes.size % 8 != 0) = true
    · simp [hE, hM] at hOk
    · simp only [hE, Bool.false_eq_true, ↓reduceIte, hM, bind, Except.bind] at hOk
      cases hD : decodeAllV3 bytes 0 (bytes.size / 8) with
      | error e => simp [hD] at hOk
      | ok decoded =>
        simp only [hD] at hOk
        cases hC : checkAllDecoded bytes (bytes.size / 8) decoded decoded with
        | error e => simp [hC] at hOk
        | ok _ =>
          simp only [hC] at hOk
          cases hL : decoded.getLast? with
          | none => simp [hL] at hOk
          | some p =>
            rcases p with ⟨slot, lastInsn, adv⟩
            simp only [hL] at hOk
            by_cases hT : isTerminatingInsn lastInsn = true
            · exact ⟨decoded, rfl, hC, slot, lastInsn, adv, hL, hT⟩
            · simp [hT] at hOk

/-! ### Kernel-Checked Positive & Negative Witnesses (`decide +kernel`) -/

private def validSampleV3Bytes : ByteArray :=
  pushRawInsn (rawWordBytes 0x18 1 0 0 0x11223344) 0 0 0 0 0x55667788 ++
  rawWordBytes (jmp32ImmOpc .eq) 1 0 1 0x11223344 ++
  rawWordBytes neg32Opc 1 0 0 0 ++
  rawWordBytes beOpc 1 0 0 32 ++
  rawWordBytes 0x7b 10 1 (-8) 0 ++
  rawWordBytes 0x95 0 0 0 0

theorem witness_verify_valid_v3_passes :
    verifyProgram validSampleV3Bytes = .ok () := by
  decide +kernel

theorem witness_verify_empty_and_unaligned :
    verifyProgram ByteArray.empty = .error .emptyProgram ∧
    verifyProgram (ByteArray.mk #[1, 2, 3]) = .error (.unalignedProgramLength 3) := by
  decide +kernel

theorem witness_verify_write_r10 :
    let b := rawWordBytes (alu64ImmOpc .mov) 10 0 0 5 ++ rawWordBytes 0x95 0 0 0 0
    verifyProgram b = .error (.cannotWriteR10 0) := by
  decide +kernel

theorem witness_verify_invalid_reg :
    let b := rawWordBytes (alu64RegOpc .add) 1 11 0 0 ++ rawWordBytes 0x95 0 0 0 0
    verifyProgram b = .error (.invalidRegister 0 11) := by
  decide +kernel

theorem witness_verify_div_mod_zero :
    let bDiv := rawWordBytes (alu64ImmOpc .div) 1 0 0 0 ++ rawWordBytes 0x95 0 0 0 0
    let bMod := rawWordBytes (alu32ImmOpc .mod) 1 0 0 0 ++ rawWordBytes 0x95 0 0 0 0
    verifyProgram bDiv = .error (.divisionByZero 0) ∧
    verifyProgram bMod = .error (.divisionByZero 0) := by
  decide +kernel

theorem witness_verify_jump_oob :
    let bFwd := rawWordBytes 0x05 0 0 5 0 ++ rawWordBytes 0x95 0 0 0 0
    let bNeg := rawWordBytes (jmp32ImmOpc .ne) 1 0 (-2) 0 ++ rawWordBytes 0x95 0 0 0 0
    verifyProgram bFwd = .error (.jumpOutOfBounds 0 6) ∧
    verifyProgram bNeg = .error (.jumpOutOfBounds 0 (-1)) := by
  decide +kernel

theorem witness_verify_jump_into_lddw_imm64 :
    let b :=
      pushRawInsn (rawWordBytes 0x18 1 0 0 1) 0 0 0 0 2 ++
      rawWordBytes (jmp32ImmOpc .eq) 1 0 (-2) 0 ++
      rawWordBytes 0x95 0 0 0 0
    verifyProgram b = .error (.jumpToMiddleOfLddw 2 1) := by
  decide +kernel

theorem witness_verify_truncated_and_bad_lddw :
    let bTrunc := rawWordBytes 0x18 1 0 0 42
    let bBad2 := pushRawInsn (rawWordBytes 0x18 1 0 0 42) 0x95 0 0 0 0 ++ rawWordBytes 0x95 0 0 0 0
    verifyProgram bTrunc = .error (.truncatedLddw 0) ∧
    verifyProgram bBad2 = .error (.invalidLddwSecondSlot 0) := by
  decide +kernel

theorem witness_verify_invalid_opc_endian_and_falloff :
    let bOpc := rawWordBytes 0xFF 0 0 0 0 ++ rawWordBytes 0x95 0 0 0 0
    let bEnd := rawWordBytes beOpc 1 0 0 24 ++ rawWordBytes 0x95 0 0 0 0
    let bFall := rawWordBytes (alu64ImmOpc .mov) 0 0 0 1
    verifyProgram bOpc = .error (.unknownOpcode 0 0xFF) ∧
    verifyProgram bEnd = .error (.invalidEndianSize 0 24) ∧
    verifyProgram bFall = .error .cannotFallOffEnd := by
  decide +kernel

theorem witness_verify_conditional_jump_r10 :
    let bJeqReg := rawWordBytes (jmp64RegOpc .eq) 10 1 0 0 ++ rawWordBytes 0x95 0 0 0 0
    let bJeqImm := rawWordBytes (jmp64ImmOpc .eq) 10 0 0 0 ++ rawWordBytes 0x95 0 0 0 0
    let bJeq32Reg := rawWordBytes (jmp32RegOpc .eq) 10 1 0 0 ++ rawWordBytes 0x95 0 0 0 0
    let bJne32Imm := rawWordBytes (jmp32ImmOpc .ne) 10 0 0 0 ++ rawWordBytes 0x95 0 0 0 0
    let bJeqR1 := rawWordBytes (jmp64RegOpc .eq) 1 2 0 0 ++ rawWordBytes 0x95 0 0 0 0
    let bStxR10 := rawWordBytes (stxOpc .b8) 10 1 (-8) 0 ++ rawWordBytes 0x95 0 0 0 0
    let bStImmR10 := rawWordBytes (stImmOpc .b8) 10 0 (-8) 0 ++ rawWordBytes 0x95 0 0 0 0
    verifyProgram bJeqReg = .error (.cannotWriteR10 0) ∧
    verifyProgram bJeqImm = .error (.cannotWriteR10 0) ∧
    verifyProgram bJeq32Reg = .error (.cannotWriteR10 0) ∧
    verifyProgram bJne32Imm = .error (.cannotWriteR10 0) ∧
    verifyProgram bJeqR1 = .ok () ∧
    verifyProgram bStxR10 = .ok () ∧
    verifyProgram bStImmR10 = .ok () := by
  decide +kernel

theorem witness_verify_callReg_r10_shifts_and_unused_nibbles :
    let bCallR10 := rawWordBytes callRegOpc 10 0 0 0 ++ rawWordBytes 0x95 0 0 0 0
    let bSh32Oob := rawWordBytes (alu32ImmOpc .lsh) 1 0 0 32 ++ rawWordBytes 0x95 0 0 0 0
    let bSh64Neg := rawWordBytes (alu64ImmOpc .arsh) 1 0 0 (-1 : Int32).toUInt32 ++
      rawWordBytes 0x95 0 0 0 0
    let bUnusedNib := rawWordBytes 0x95 12 0 0 0
    let bExitR10 := rawWordBytes 0x95 10 0 0 0
    let bJaR10 := rawWordBytes 0x05 10 0 0 0 ++ rawWordBytes 0x95 0 0 0 0
    verifyProgram bCallR10 = .error (.cannotWriteR10 0) ∧
    verifyProgram bSh32Oob = .error (.invalidShiftImmediate 0 32) ∧
    verifyProgram bSh64Neg = .error (.invalidShiftImmediate 0 (-1)) ∧
    verifyProgram bUnusedNib = .error (.invalidRegister 0 12) ∧
    verifyProgram bExitR10 = .error (.cannotWriteR10 0) ∧
    verifyProgram bJaR10 = .error (.cannotWriteR10 0) := by
  decide +kernel

end LeanSVM.SBPF.RequisiteVerifier

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.RequisiteVerifier.")
