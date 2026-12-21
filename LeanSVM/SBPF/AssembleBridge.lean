/-
  LeanSVM.SBPF.AssembleBridge
  Pass-1 / Pass-2 equational bridge from `SBPF.assemble` to `encodeSeg`, bytecode indexing via
  `decodeInsnAt`, well-formedness predicates (`uniqueLabels`, `callOffsetsFitInt32`,
  `noSyscallCollision`), and exact label-offset agreement with `findLabelIdx`.
-/
import LeanSVM.SBPF.RawDecoder
import LeanSVM.Compiler.ProgramMachine

set_option autoImplicit false

namespace LeanSVM.SBPF.AssembleBridge

open LeanSVM LeanSVM.SBPF LeanSVM.SBPF.RawBytes LeanSVM.SBPF.RawDecoder
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.ProgramMachine

def slotAt (xs : List Insn) (k : Nat) : Nat := ((xs.take k).map Insn.slotCount).sum

def collectLabelsFrom (xs : List Insn) (acc : List (String × Nat)) (pc : Nat) :
    List (String × Nat) × Nat :=
  xs.foldl (fun st i => match i with
    | .label n => ((n, st.2) :: st.1, st.2)
    | _ => (st.1, st.2 + i.slotCount)) (acc, pc)

private theorem collectLabelsFrom_cons (i : Insn) (xs : List Insn) (acc : List (String × Nat)) (pc : Nat) :
    collectLabelsFrom (i :: xs) acc pc = match i with
      | .label n => collectLabelsFrom xs ((n, pc) :: acc) pc
      | _ => collectLabelsFrom xs acc (pc + i.slotCount) := by
  cases i
  all_goals rfl

def encodeSeg (lp : List (String × Nat)) (roBase : UInt64) (roSz startPc : Nat) :
    List Insn → Except String (ByteArray × Nat)
  | [] => .ok (ByteArray.empty, startPc)
  | insn :: rest => do
    let b ← encodeInsn lp roBase roSz startPc insn
    let (bs, endPc) ← encodeSeg lp roBase roSz (startPc + insn.slotCount) rest
    Except.ok (b ++ bs, endPc)

/-- `encodeSeg` appending onto `buf`: tail-recursive, each instruction's bytes are copied once. -/
def encodeSegGo (lp : List (String × Nat)) (roBase : UInt64) (roSz : Nat) :
    ByteArray → Nat → List Insn → Except String (ByteArray × Nat)
  | buf, pc, [] => .ok (buf, pc)
  | buf, pc, insn :: rest =>
    match encodeInsn lp roBase roSz pc insn with
    | .error e => .error e
    | .ok b => encodeSegGo lp roBase roSz (buf ++ b) (pc + insn.slotCount) rest

/-- `encodeSeg` into one buffer preallocated for the `≤ 16` bytes each instruction encodes to. -/
def encodeSegFast (lp : List (String × Nat)) (roBase : UInt64) (roSz startPc : Nat) (xs : List Insn) :
    Except String (ByteArray × Nat) :=
  encodeSegGo lp roBase roSz (ByteArray.emptyWithCapacity (16 * xs.length)) startPc xs

private theorem encodeSegGo_eq (lp : List (String × Nat)) (roBase : UInt64) (roSz : Nat) :
    ∀ xs buf pc, encodeSegGo lp roBase roSz buf pc xs =
      (encodeSeg lp roBase roSz pc xs).map (fun p => (buf ++ p.1, p.2))
  | [], buf, pc => congrArg (fun b => Except.ok (b, pc)) (ByteArray.ext (by simp))
  | insn :: rest, buf, pc => by
    simp only [encodeSegGo, encodeSeg, bind, Except.bind]
    cases encodeInsn lp roBase roSz pc insn with
    | error _ => rfl
    | ok b =>
      simp only [encodeSegGo_eq lp roBase roSz rest]
      cases encodeSeg lp roBase roSz (pc + insn.slotCount) rest with
      | error _ => rfl
      | ok p => exact congrArg (fun b => Except.ok (b, p.2)) (ByteArray.ext (by simp [Array.append_assoc]))

@[csimp] theorem encodeSeg_eq_fast : @encodeSeg = @encodeSegFast := by
  funext lp roBase roSz startPc xs
  rw [encodeSegFast, encodeSegGo_eq]
  cases encodeSeg lp roBase roSz startPc xs with
  | error _ => rfl
  | ok p =>
    exact congrArg (fun b => Except.ok (b, p.2))
      (ByteArray.ext (by simp [show (ByteArray.emptyWithCapacity (16 * xs.length)).data = #[] from rfl])).symm

theorem rawWordBytes_size (o d s : UInt8) (off : Int16) (imm : UInt32) :
    (rawWordBytes o d s off imm).size = 8 :=
  pushRawInsn_size ByteArray.empty o d s off imm

theorem except_bind_elim {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem forIn_pass1
    (step : Insn → List (String × Nat) × Nat → Except String (ForInStep (List (String × Nat) × Nat)))
    (xs : List Insn) (acc : List (String × Nat)) (pc : Nat)
    (hStep : ∀ insn acc pc, step insn (acc, pc) = .ok (.yield (match insn with
      | .label n => ((n, pc) :: acc, pc) | _ => (acc, pc + insn.slotCount)))) :
    forIn (m := Except String) xs (acc, pc) step = .ok (collectLabelsFrom xs acc pc) := by
  induction xs generalizing acc pc with
  | nil => rfl
  | cons insn rest ih =>
    rw [List.forIn_cons, hStep]
    cases insn
    all_goals simp only [bind, Except.bind, collectLabelsFrom, List.foldl_cons]
    all_goals exact ih _ _

private theorem forIn_pass2_rev (lp : List (String × Nat)) (roBase : UInt64) (roSz : Nat)
    (step : Insn → ByteArray × Nat → Except String (ForInStep (ByteArray × Nat))) :
    ∀ xs buf curPc out, forIn (m := Except String) xs (buf, curPc) step = .ok out →
      (∀ insn buf curPc s', step insn (buf, curPc) = .ok s' →
        ∃ b buf' pc', s' = .yield (buf', pc') ∧ encodeInsn lp roBase roSz curPc insn = .ok b ∧
          buf' = buf ++ b ∧ pc' = curPc + insn.slotCount) →
      ∃ bs, encodeSeg lp roBase roSz curPc xs = .ok (bs, out.2) ∧ out.1 = buf ++ bs
  | [], buf, curPc, out, h, _ => by
    cases h
    exact ⟨ByteArray.empty, rfl, (ByteArray.ext (by simp)).symm⟩
  | insn :: rest, buf, curPc, out, h, hStep => by
    rw [List.forIn_cons] at h
    obtain ⟨s', hs', hRest⟩ := except_bind_elim h
    obtain ⟨b, buf', pc', rfl, hb, rfl, rfl⟩ := hStep insn buf curPc s' hs'
    obtain ⟨bs, hSeg, hEq⟩ := forIn_pass2_rev lp roBase roSz step rest (buf ++ b)
      (curPc + insn.slotCount) out hRest hStep
    refine ⟨b ++ bs, ?_, ?_⟩
    · simp only [encodeSeg, hb, bind, Except.bind, hSeg]
    · rw [hEq]
      exact ByteArray.ext (by simp [ByteArray.data_append, Array.append_assoc])

private theorem encodeInsn_size {lp : List (String × Nat)} {roBase : UInt64} {roSz curPc : Nat}
    {insn : Insn} {b : ByteArray} (h : encodeInsn lp roBase roSz curPc insn = .ok b) :
    b.size = 8 * insn.slotCount := by
  cases insn with
  | label _ =>
    cases h
    simp [Insn.slotCount]
  | lddw _ _ =>
    cases h
    simp [Insn.slotCount, pushRawInsn_size]
  | lddwRodata _ _ =>
    simp only [encodeInsn] at h
    split at h
    · cases h
    · cases h
      simp [Insn.slotCount, pushRawInsn_size]
  | ja tgt | jccReg _ _ _ tgt | jccImm _ _ _ tgt =>
    simp only [encodeInsn, encJmpWord] at h
    cases hF : lp.find? (fun p => p.1 == tgt) with
    | none => simp [hF] at h
    | some p =>
      simp only [hF] at h
      split at h
      · cases h
      · cases h
        simp [Insn.slotCount, rawWordBytes_size]
  | callLocal tgt =>
    simp only [encodeInsn] at h
    cases hF : lp.find? (fun p => p.1 == tgt) with
    | none => simp [hF] at h
    | some p =>
      simp only [hF] at h
      split at h
      · cases h
      · cases h
        simp [Insn.slotCount, rawWordBytes_size]
  | _ =>
    cases h
    simp [Insn.slotCount, rawWordBytes_size]

private theorem encodeSeg_append_elim (lp : List (String × Nat)) (roBase : UInt64) (roSz : Nat) :
    ∀ a b sPc bs ePc, encodeSeg lp roBase roSz sPc (a ++ b) = .ok (bs, ePc) →
      ∃ b1 b2, encodeSeg lp roBase roSz sPc a = .ok (b1, sPc + (a.map Insn.slotCount).sum) ∧
        encodeSeg lp roBase roSz (sPc + (a.map Insn.slotCount).sum) b = .ok (b2, ePc) ∧
        bs = b1 ++ b2 ∧ b1.size = 8 * (a.map Insn.slotCount).sum
  | [], b, sPc, bs, ePc, h => ⟨ByteArray.empty, bs, rfl, h, (ByteArray.ext (by simp)).symm, rfl⟩
  | insn :: rest, b, sPc, bs, ePc, h => by
    obtain ⟨hd, hHd, hR⟩ := except_bind_elim (by simpa only [List.cons_append, encodeSeg] using h)
    obtain ⟨⟨tl, _⟩, hTl, hP⟩ := except_bind_elim hR
    cases hP
    obtain ⟨b1, b2, hA, hB, rfl, hSz⟩ := encodeSeg_append_elim lp roBase roSz rest b _ _ _ hTl
    have hSzHd : hd.size = 8 * insn.slotCount := encodeInsn_size hHd
    refine ⟨hd ++ b1, b2, ?_, ?_, ByteArray.ext (by simp [ByteArray.data_append, Array.append_assoc]), ?_⟩
    · simp only [encodeSeg, hHd, bind, Except.bind, hA, List.map_cons, List.sum_cons, Nat.add_assoc]
    · simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using hB
    · simp only [ByteArray.size_append, hSzHd, hSz, List.map_cons, List.sum_cons]
      omega

theorem assemble_eq_encodeSeg (insns : Array Insn) (roBase : UInt64) (roSz : Nat) (asm : AssembledText)
    (hAsm : assemble insns roBase roSz = .ok asm) :
    let lp := (collectLabelsFrom insns.toList [] 0).1
    encodeSeg lp roBase roSz 0 insns.toList = .ok (asm.bytes, asm.insnCount) := by
  unfold assemble at hAsm
  obtain ⟨st1, hP1, hRest⟩ := except_bind_elim hAsm
  rw [← Array.forIn_toList] at hP1
  rw [forIn_pass1 _ insns.toList [] 0 (fun insn acc pc => by
    cases insn
    all_goals rfl)] at hP1
  cases hP1
  obtain ⟨st2, hP2, hRet⟩ := except_bind_elim hRest
  cases hRet
  rw [← Array.forIn_toList] at hP2
  let lp := (collectLabelsFrom insns.toList [] 0).1
  obtain ⟨bs, hSeg, hEq⟩ := forIn_pass2_rev lp roBase roSz _ insns.toList
    (ByteArray.emptyWithCapacity ((collectLabelsFrom insns.toList [] 0).2 * 8)) 0 st2 hP2
    (fun insn buf curPc s' hs' => by
      dsimp only at hs'
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hs'
      cases insn with
      | label _ =>
        cases hs'
        exact ⟨ByteArray.empty, buf, curPc, rfl, rfl, (ByteArray.ext (by simp)).symm, rfl⟩
      | lddw _ _ =>
        cases hs'
        refine ⟨_, _, _, rfl, rfl, ?_, rfl⟩
        rw [pushRawInsn_eq_app (pushRawInsn buf _ _ _ _ _), pushRawInsn_eq_app buf,
          pushRawInsn_eq_app (rawWordBytes _ _ _ _ _)]
        exact ByteArray.ext (by simp [ByteArray.data_append, Array.append_assoc])
      | lddwRodata dst roOff =>
        by_cases hRo : roOff.toNat ≥ roSz
        · simp [hRo] at hs'
        · simp [hRo] at hs'
          cases hs'
          refine ⟨pushRawInsn (rawWordBytes 0x18 dst.idx 0 0 (roBase + roOff.toUInt64).toUInt32)
            0 0 0 0 ((roBase + roOff.toUInt64) >>> 32).toUInt32, _, _, rfl, ?_, ?_, rfl⟩
          · simp [encodeInsn, hRo]
          · rw [pushRawInsn_eq_app (pushRawInsn buf _ _ _ _ _), pushRawInsn_eq_app buf,
              pushRawInsn_eq_app (rawWordBytes _ _ _ _ _)]
            exact ByteArray.ext (by simp [ByteArray.data_append, Array.append_assoc])
      | ja tgt | jccReg _ _ _ tgt | jccImm _ _ _ tgt =>
        cases hF : (collectLabelsFrom insns.toList [] 0).1.find? (fun p => p.1 == tgt) with
        | none => simp [hF] at hs'
        | some p =>
          simp only [hF] at hs'
          by_cases hRng : (p.2 : Int) - ((curPc + 1 : Nat) : Int) < -32768 ∨
              (p.2 : Int) - ((curPc + 1 : Nat) : Int) > 32767
          · have hT : (decide ((p.2 : Int) - ↑(curPc + 1) < -32768) ||
                decide ((p.2 : Int) - ↑(curPc + 1) > 32767)) = true := by
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              exact hRng
            rw [ite_eq_left_of_eq_true _ _ (eq_true hT)] at hs'
            cases hs'
          · have hFl : (decide ((p.2 : Int) - ↑(curPc + 1) < -32768) ||
                decide ((p.2 : Int) - ↑(curPc + 1) > 32767)) = false := by
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
              exact not_or.mp hRng
            rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => by
              rw [hFl] at h
              cases h))] at hs'
            cases hs'
            refine ⟨_, _, _, rfl, ?_, pushRawInsn_eq_app _ _ _ _ _ _, rfl⟩
            simp only [encodeInsn, encJmpWord, lp, hF]
            rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => by
              simp only [Bool.or_eq_true, decide_eq_true_eq] at h
              omega))]
      | callLocal tgt =>
        cases hF : (collectLabelsFrom insns.toList [] 0).1.find? (fun p => p.1 == tgt) with
        | none => simp [hF] at hs'
        | some p =>
          simp only [hF] at hs'
          by_cases hSelf : (p.2 : Int) - ((curPc + 1 : Nat) : Int) = -1
          · rw [ite_eq_left_of_eq_true _ _ (eq_true (beq_iff_eq.mpr hSelf))] at hs'
            cases hs'
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hSelf (beq_iff_eq.mp h)))] at hs'
            cases hs'
            refine ⟨_, _, _, rfl, ?_, pushRawInsn_eq_app _ _ _ _ _ _, rfl⟩
            simp only [encodeInsn, lp, hF]
            rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => by
              simp only [beq_iff_eq] at h
              omega))]
      | _ =>
        cases hs'
        exact ⟨_, _, _, rfl, rfl, pushRawInsn_eq_app _ _ _ _ _ _, rfl⟩)
  change encodeSeg lp roBase roSz 0 insns.toList = .ok (st2.1, st2.2)
  have hEmpty : ByteArray.emptyWithCapacity ((collectLabelsFrom insns.toList [] 0).2 * 8) =
      ByteArray.empty := ByteArray.ext rfl
  rw [hEq, hEmpty]
  simpa [ByteArray.empty_append] using hSeg

theorem assemble_slot_and_byte_size (insns : Array Insn) (roBase : UInt64) (roSz : Nat)
    (asm : AssembledText) (hAsm : assemble insns roBase roSz = .ok asm) :
    asm.insnCount = (insns.toList.map Insn.slotCount).sum ∧ asm.bytes.size = 8 * asm.insnCount := by
  have hSeg := assemble_eq_encodeSeg insns roBase roSz asm hAsm
  have hAp : insns.toList = insns.toList ++ [] := (List.append_nil _).symm
  rw [hAp] at hSeg
  obtain ⟨b1, b2, _, h2, hBs, hSz⟩ := encodeSeg_append_elim _ roBase roSz insns.toList [] 0
    asm.bytes asm.insnCount hSeg
  simp only [encodeSeg, Except.ok.injEq, Prod.mk.injEq] at h2
  rcases h2 with ⟨rfl, hCnt⟩
  have hB1 : asm.bytes = b1 := by
    rw [hBs]
    exact ByteArray.ext (by simp)
  rw [hB1, hSz, ← hCnt]
  simp

theorem decode_at_assemble (insns : Array Insn) (roBase : UInt64) (roSz : Nat) (asm : AssembledText)
    (hAsm : assemble insns roBase roSz = .ok asm) (hRegs : insns.toList.all insnRegsFit4 = true)
    (i : Nat) (hi : i < insns.size) (hNonLbl : ∀ n, insns[i] ≠ .label n) :
    let lp := (collectLabelsFrom insns.toList [] 0).1
    ∃ dec enc, encodeInsn lp roBase roSz (slotAt insns.toList i) insns[i] = .ok enc ∧
      expectedDecodedInsn lp roBase (slotAt insns.toList i) insns[i] = some dec ∧
      decodeInsnAt asm.bytes (slotAt insns.toList i) = some (dec, insns[i].slotCount) := by
  have hSeg := assemble_eq_encodeSeg insns roBase roSz asm hAsm
  have hSplit : insns.toList = insns.toList.take i ++ insns[i] :: insns.toList.drop (i + 1) := by
    have h1 := List.take_append_drop i insns.toList
    have hiL : i < insns.toList.length := by simpa using hi
    have h2 : insns.toList.drop i = insns[i] :: insns.toList.drop (i + 1) := by
      simpa using List.drop_eq_getElem_cons hiL
    rw [h2] at h1
    exact h1.symm
  have hSeg' := hSeg
  rw [hSplit] at hSeg'
  obtain ⟨pre, rest, _, hB, hBytes, hPre⟩ :=
    encodeSeg_append_elim _ roBase roSz _ _ 0 asm.bytes asm.insnCount hSeg'
  obtain ⟨enc, hEnc, hR⟩ := except_bind_elim (by simpa only [encodeSeg, Nat.zero_add] using hB)
  obtain ⟨⟨suf, _⟩, _, hP⟩ := except_bind_elim hR
  cases hP
  rw [← hSplit] at hEnc
  have hFit : insnRegsFit4 insns[i] = true :=
    List.all_eq_true.mp hRegs insns[i] (Array.getElem_mem_toList hi)
  have hPre' : pre.size = slotAt insns.toList i * 8 := by
    rw [hPre]
    simp [slotAt, Nat.mul_comm]
  obtain ⟨dec, hExp, hDec⟩ := encodeInsn_decodeInsn_roundtrip (collectLabelsFrom insns.toList [] 0).1
    roBase roSz (slotAt insns.toList i) insns[i] enc pre suf hNonLbl hFit hPre' hEnc
  refine ⟨dec, enc, ?_, ?_, ?_⟩
  · simpa [slotAt] using hEnc
  · simpa [slotAt] using hExp
  · rw [hBytes, ← ByteArray.append_assoc]
    simpa [slotAt] using hDec

/-! ### Well-Formedness Predicates & Label Lookup Agreement -/

def labelNames : List Insn → List String
  | [] => []
  | .label n :: rest => n :: labelNames rest
  | _ :: rest => labelNames rest

def uniqueLabels : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && uniqueLabels xs

def callOffsetOk (lp : List (String × Nat)) (pc : Nat) : Insn → Bool
  | .callLocal tgt =>
    Option.elim (lp.find? (fun p => p.1 == tgt)) false fun (_, tPc) =>
      let d : Int := (tPc : Int) - ((pc + 1 : Nat) : Int)
      decide (-2147483648 ≤ d) && decide (d ≤ 2147483647)
  | _ => true

def callOffsetsFitInt32 (lp : List (String × Nat)) (xs : List Insn) (pc : Nat := 0) : Bool :=
  match xs with
  | [] => true
  | insn :: rest => callOffsetOk lp pc insn && callOffsetsFitInt32 lp rest (pc + insn.slotCount)

def noSyscallCollision (insns : Array Insn) : Bool :=
  insns.toList.all fun
    | .callSyscall sym => sym ∈ knownSyscalls || (syscallOfHash (hashSyscallName sym)).isNone
    | _ => true

private theorem collectLabelsFrom_not_mem (lbl : String) :
    ∀ xs acc pc, lbl ∉ labelNames xs →
      (collectLabelsFrom xs acc pc).1.find? (fun p => p.1 == lbl) = acc.find? (fun p => p.1 == lbl)
  | [], acc, _, _ => rfl
  | insn :: rest, acc, pc, hNot => by
    rw [collectLabelsFrom_cons]
    cases insn with
    | label n =>
      simp only [labelNames, List.mem_cons, not_or] at hNot
      rw [collectLabelsFrom_not_mem lbl rest ((n, pc) :: acc) pc hNot.2]
      simp [List.find?, beq_false_of_ne (Ne.symm hNot.1)]
    | _ =>
      simp only [labelNames] at hNot
      exact collectLabelsFrom_not_mem lbl rest acc (pc + _) hNot

private theorem findLabelList_mem_labelNames (lbl : String) :
    ∀ xs, findLabelList lbl xs = none → lbl ∉ labelNames xs
  | [], _ => by simp [labelNames]
  | insn :: rest, h => by
    cases insn with
    | label n =>
      simp only [findLabelList] at h
      split at h
      · cases h
      · rename_i hNe
        simp only [Option.map_eq_none_iff] at h
        simp only [labelNames, List.mem_cons, not_or]
        exact ⟨fun he => hNe (beq_iff_eq.mpr he.symm), findLabelList_mem_labelNames lbl rest h⟩
    | _ =>
      simp only [findLabelList, Option.map_eq_none_iff] at h
      exact findLabelList_mem_labelNames lbl rest h

theorem findLabelList_collectLabels (lbl : String) :
    ∀ xs acc pc, uniqueLabels (labelNames xs) = true →
      (∀ tIdx, findLabelList lbl xs = some tIdx →
        (collectLabelsFrom xs acc pc).1.find? (fun p => p.1 == lbl) = some (lbl, pc + slotAt xs tIdx)) ∧
      (findLabelList lbl xs = none →
        (collectLabelsFrom xs acc pc).1.find? (fun p => p.1 == lbl) = acc.find? (fun p => p.1 == lbl))
  | [], acc, pc, _ => ⟨(fun _ h => by cases h), (fun _ => rfl)⟩
  | insn :: rest, acc, pc, hU => by
    constructor
    · intro tIdx hF
      rw [collectLabelsFrom_cons]
      cases insn with
      | label n =>
        simp only [uniqueLabels, labelNames, Bool.and_eq_true, Bool.not_eq_true',
          List.contains_eq_mem, decide_eq_false_iff_not] at hU
        simp only [findLabelList] at hF
        split at hF
        · cases hF
          rename_i hEq
          obtain rfl := (beq_iff_eq.mp hEq).symm
          rw [collectLabelsFrom_not_mem lbl rest ((lbl, pc) :: acc) pc hU.1]
          simp [List.find?, slotAt]
        · cases hR : findLabelList lbl rest with
          | none =>
            rw [hR] at hF
            cases hF
          | some k =>
            rw [hR] at hF
            cases hF
            rw [(findLabelList_collectLabels lbl rest ((n, pc) :: acc) pc hU.2).1 k hR]
            simp [slotAt, Insn.slotCount]
      | _ =>
        simp only [findLabelList] at hF
        cases hR : findLabelList lbl rest with
        | none =>
          rw [hR] at hF
          cases hF
        | some k =>
          rw [hR] at hF
          cases hF
          rw [(findLabelList_collectLabels lbl rest acc (pc + _) hU).1 k hR]
          simp only [slotAt, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]
    · intro hN
      exact collectLabelsFrom_not_mem lbl _ acc pc (findLabelList_mem_labelNames lbl _ hN)

theorem callOffsetsFitInt32_at (lp : List (String × Nat)) :
    ∀ xs pc k, callOffsetsFitInt32 lp xs pc = true → (hk : k < xs.length) →
      ∀ tgt, xs[k] = .callLocal tgt →
        ∃ nm tPc, lp.find? (fun p => p.1 == tgt) = some (nm, tPc) ∧
          -2147483648 ≤ (tPc : Int) - ((pc + slotAt xs k + 1 : Nat) : Int) ∧
          (tPc : Int) - ((pc + slotAt xs k + 1 : Nat) : Int) ≤ 2147483647
  | [], _, _, _, hk, _, _ => by cases hk
  | insn :: rest, pc, 0, hFit, _, tgt, hEq => by
    dsimp only [List.getElem_cons_zero] at hEq
    subst hEq
    simp only [callOffsetsFitInt32, callOffsetOk, Bool.and_eq_true] at hFit
    cases hF : lp.find? (fun p => p.1 == tgt) with
    | none => simp [hF] at hFit
    | some p =>
      rcases p with ⟨nm, tPc⟩
      simp only [hF, Option.elim_some, Bool.and_eq_true, decide_eq_true_eq] at hFit
      exact ⟨nm, tPc, rfl, by simpa [slotAt] using hFit.1.1, by simpa [slotAt] using hFit.1.2⟩
  | insn :: rest, pc, k + 1, hFit, hk, tgt, hEq => by
    simp only [callOffsetsFitInt32, Bool.and_eq_true] at hFit
    have hk' : k < rest.length := by simpa using hk
    obtain ⟨nm, tPc, hF, h1, h2⟩ := callOffsetsFitInt32_at lp rest (pc + insn.slotCount) k hFit.2 hk' tgt hEq
    refine ⟨nm, tPc, hF, ?_, ?_⟩
    · simpa [slotAt, Nat.add_assoc] using h1
    · simpa [slotAt, Nat.add_assoc] using h2

theorem int16_toInt_exact (d : Int) (h1 : -32768 ≤ d) (h2 : d ≤ 32767) : (Int16.ofInt d).toInt = d := by
  rw [Int16.toInt_ofInt, show Int16.size = 65536 by rfl, Int.bmod_eq_of_le (by omega) (by omega)]

theorem int32_toInt_exact (d : Int) (h1 : -2147483648 ≤ d) (h2 : d ≤ 2147483647) : (Int32.ofInt d).toInt = d := by
  rw [Int32.toInt_ofInt, show Int32.size = 4294967296 by rfl, Int.bmod_eq_of_le (by omega) (by omega)]

theorem slotAt_succ (xs : List Insn) (i : Nat) (hi : i < xs.length) :
    slotAt xs (i + 1) = slotAt xs i + xs[i].slotCount := by
  simp only [slotAt, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

theorem machineRun_add (insns : Array Insn) (rodata : ByteArray) (n k : Nat) (s : MachineState) :
    machineRun insns rodata (n + k) s = machineRun insns rodata k (machineRun insns rodata n s) := by
  induction k with | zero => rfl | succ k ih => rw [Nat.add_succ, machineRun, machineRun, ih]

end LeanSVM.SBPF.AssembleBridge
