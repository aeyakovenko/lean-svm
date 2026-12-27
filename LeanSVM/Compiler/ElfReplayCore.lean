/- LeanSVM.Compiler.ElfReplay: Chunked two-pass ELF assembly and serialization replay for Solana sBPF v3. -/
import LeanSVM.Compiler.CertifiedAdmissibilityCore
import LeanSVM.Compiler.CertificateSHA256Chunks

set_option autoImplicit false
namespace LeanSVM.Compiler.ElfReplay
open LeanSVM LeanSVM.SBPF CertifiedElf CertifiedEmission CertifiedAdmissibility CertificateSHA256Chunks
/-! ### ByteArray Append Algebra -/
private theorem ba_emptyCap (n : Nat) : ByteArray.emptyWithCapacity n = ByteArray.empty := ByteArray.ext rfl
private theorem ba_empty_app (b : ByteArray) : ByteArray.empty ++ b = b := ByteArray.ext (by simp)
private theorem ba_app_empty (a : ByteArray) : a ++ ByteArray.empty = a := ByteArray.ext (by simp)
private theorem ba_app_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) :=
  ByteArray.ext (by simp [ByteArray.data_append, Array.append_assoc])
private theorem ba_app_congr {a b c d : ByteArray} (h1 : a = b) (h2 : c = d) : a ++ c = b ++ d := h1 ▸ h2 ▸ rfl
private theorem ba_app_push (a b : ByteArray) (x : UInt8) : (a ++ b).push x = a ++ b.push x := ByteArray.ext
  (by rw [ByteArray.data_push, ByteArray.data_append, ByteArray.data_append, ByteArray.data_push, Array.append_push])
private theorem pushU16LE_app (a b : ByteArray) (v : UInt16) : pushU16LE (a ++ b) v = a ++ pushU16LE b v := by
  simp only [pushU16LE, ba_app_push]
private theorem pushU32LE_app (a b : ByteArray) (v : UInt32) : pushU32LE (a ++ b) v = a ++ pushU32LE b v := by
  simp only [pushU32LE, ba_app_push]
private theorem pushU64LE_app (a b : ByteArray) (v : UInt64) : pushU64LE (a ++ b) v = a ++ pushU64LE b v := by
  simp only [pushU64LE, pushU32LE_app]
private theorem pushRawInsn_app (a b : ByteArray) (opc dst src : UInt8) (off : Int16) (imm : UInt32) :
    pushRawInsn (a ++ b) opc dst src off imm = a ++ pushRawInsn b opc dst src off imm := by
  simp only [pushRawInsn, pushU32LE_app, pushU16LE_app, ba_app_push]
private theorem pushRawInsn_eq_app (buf : ByteArray) (opc dst src : UInt8) (off : Int16) (imm : UInt32) :
    pushRawInsn buf opc dst src off imm = buf ++ pushRawInsn ByteArray.empty opc dst src off imm := by
  rw [← pushRawInsn_app, ba_app_empty]

/-! ### Pass-1 Label Collection and Pass-2 Segment Encoding -/
def collectLabelsFrom (insns : List Insn) (acc : List (String × Nat)) (pc : Nat) : List (String × Nat) × Nat :=
  insns.foldl (fun st i => match i with | .label n => ((n, st.2) :: st.1, st.2) | _ => (st.1, st.2 + i.slotCount))
    (acc, pc)
def collectLabels (insns : List Insn) : List (String × Nat) × Nat := collectLabelsFrom insns [] 0
theorem collectLabelsFrom_append (seg1 seg2 : List Insn) (acc : List (String × Nat)) (pc : Nat) :
    collectLabelsFrom (seg1 ++ seg2) acc pc =
      let r1 := collectLabelsFrom seg1 acc pc
      collectLabelsFrom seg2 r1.1 r1.2 := List.foldl_append
def findLabelPc (lp : List (String × Nat)) (name : String) : Except String Nat :=
  match lp.find? (fun p => p.1 == name) with | some (_, t) => .ok t | none => .error s!"undefined sBPF label: {name}"
private abbrev raw1 (o d s : UInt8) (off : Int16) (i : UInt32) : ByteArray := pushRawInsn ByteArray.empty o d s off i
private def encJmp (find : String → Except String Nat) (curPc : Nat) (tgt msg : String) (o d s : UInt8) (i : UInt32) :
    Except String ByteArray := do
  let dlt : Int := ((← find tgt) : Int) - ((curPc + 1 : Nat) : Int)
  if dlt < -32768 || dlt > 32767 then throw s!"{msg} offset out of Int16 range for label {tgt}: {dlt}"
  .ok (raw1 o d s (Int16.ofInt dlt) i)
/-- `encodeInsn` with the lookup of a jump's target as an argument, so that a certificate can use a faster one. -/
def encodeInsnAt (find : String → Except String Nat) (roBase : UInt64) (roSize curPc : Nat) : Insn → Except String ByteArray
  | .label _ => .ok ByteArray.empty
  | .alu64Reg op d s => .ok (raw1 (alu64RegOpc op) d.idx s.idx 0 0)
  | .alu64Imm op d i => .ok (raw1 (alu64ImmOpc op) d.idx 0 0 i.toUInt32)
  | .alu32Reg op d s => .ok (raw1 (alu32RegOpc op) d.idx s.idx 0 0)
  | .alu32Imm op d i => .ok (raw1 (alu32ImmOpc op) d.idx 0 0 i.toUInt32)
  | .neg64 d => .ok (raw1 neg64Opc d.idx 0 0 0)
  | .lddw d imm => .ok (pushRawInsn (raw1 0x18 d.idx 0 0 imm.toUInt32) 0 0 0 0 (imm >>> 32).toUInt32)
  | .lddwRodata d o => if o.toNat >= roSize then .error s!"rodata offset out of bounds: {o} >= rodataSize ({roSize})"
    else let va := roBase + o.toUInt64
      .ok (pushRawInsn (raw1 0x18 d.idx 0 0 va.toUInt32) 0 0 0 0 (va >>> 32).toUInt32)
  | .ldx sz d s off => .ok (raw1 (ldxOpc sz) d.idx s.idx off 0)
  | .stx sz d s off => .ok (raw1 (stxOpc sz) d.idx s.idx off 0)
  | .stImm sz d off i => .ok (raw1 (stImmOpc sz) d.idx 0 off i.toUInt32)
  | .ja tgt => encJmp find curPc tgt "jump" 0x05 0 0 0
  | .jccReg c d s tgt => encJmp find curPc tgt "branch" (jmpBaseOpc c ||| 0x0d) d.idx s.idx 0
  | .jccImm c d i tgt => encJmp find curPc tgt "branch" (jmpBaseOpc c ||| 0x05) d.idx 0 i.toUInt32
  | .callLocal tgt => do
    let d : Int := ((← find tgt) : Int) - ((curPc + 1 : Nat) : Int)
    if d == -1 then throw s!"invalid self-call (delta = -1) to label {tgt}"
    .ok (raw1 0x85 0 1 0 (Int32.ofInt d).toUInt32)
  | .callSyscall sym => .ok (raw1 0x85 0 0 0 (hashSyscallName sym))
  | .exit => .ok (raw1 0x95 0 0 0 0)
def encodeInsn (lp : List (String × Nat)) (roBase : UInt64) (roSize curPc : Nat) (i : Insn) :
    Except String ByteArray :=
  encodeInsnAt (findLabelPc lp) roBase roSize curPc i

def encodeSegment (lp : List (String × Nat)) (roBase : UInt64) (roSize startPc : Nat) :
    List Insn → Except String (ByteArray × Nat)
  | [] => .ok (ByteArray.empty, startPc)
  | insn :: rest => do
    let b ← encodeInsn lp roBase roSize startPc insn
    let (bs, endPc) ← encodeSegment lp roBase roSize (startPc + insn.slotCount) rest
    pure (b ++ bs, endPc)
private theorem except_bind_ok_elim {α β ε : Type} :
    {x : Except ε α} → {f : α → Except ε β} → {r : β} → (x >>= f) = .ok r → ∃ a, x = .ok a ∧ f a = .ok r
  | .ok a, _, _, h => ⟨a, rfl, h⟩
/-- Encoding `seg1 ++ seg2` composes cleanly from the encodings of `seg1` and `seg2`. -/
theorem assemble_segment_append (lp : List (String × Nat)) (roBase : UInt64) (roSize : Nat) :
    ∀ (sPc mPc ePc : Nat) (seg1 seg2 : List Insn) (b1 b2 : ByteArray),
      encodeSegment lp roBase roSize sPc seg1 = .ok (b1, mPc) →
      encodeSegment lp roBase roSize mPc seg2 = .ok (b2, ePc) →
      encodeSegment lp roBase roSize sPc (seg1 ++ seg2) = .ok (b1 ++ b2, ePc)
  | _, _, _, [], _, _, _, h1, h2 => by
    rcases (by simpa only [encodeSegment, Except.ok.injEq, Prod.mk.injEq] using h1) with ⟨rfl, rfl⟩
    simpa only [List.nil_append, ba_empty_app] using h2
  | sPc, _, ePc, insn :: rest, seg2, _, b2, h1, h2 => by
    obtain ⟨b, hb, hRest⟩ := except_bind_ok_elim (by simpa only [encodeSegment] using h1)
    obtain ⟨⟨bs, _⟩, hSeg, hPure⟩ := except_bind_ok_elim hRest
    rcases (by simpa only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] using hPure) with ⟨rfl, rfl⟩
    simp only [List.cons_append, encodeSegment, hb]
    change (encodeSegment lp roBase roSize (sPc + insn.slotCount) (rest ++ seg2) >>=
      fun p => pure (b ++ p.1, p.2)) = .ok ((b ++ bs) ++ b2, ePc)
    rw [assemble_segment_append lp roBase roSize _ _ ePc rest seg2 bs b2 hSeg h2]
    simp only [bind, Except.bind, pure, Except.pure, ba_app_assoc]

/-! ### List equality for the kernel -/
/-- Equality of two lists with the recursive call in tail position: the kernel's recursion does not grow with the
    lists, while `rfl` or `decide` on a list equality nests once per element. -/
def sameList {α : Type} [DecidableEq α] : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => if a = b then sameList as bs else false
  | _, _ => false

theorem eq_of_sameList {α : Type} [DecidableEq α] : ∀ a b : List α, sameList a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [sameList] at h
    split at h
    · next hab => rw [hab, eq_of_sameList as bs h]
    · exact absurd h (by decide)
  | [], _ :: _, h => by simp [sameList] at h
  | _ :: _, [], h => by simp [sameList] at h

/-! ### Encoding into a list of bytes, for the kernel -/
/-- `encodeSegment` with the bytes as a list: appending lists costs the kernel the length of the first, appending
    byte arrays costs it a push for each byte of the second. -/
def encodeList (lp : List (String × Nat)) (roBase : UInt64) (roSize startPc : Nat) :
    List Insn → Except String (List UInt8 × Nat)
  | [] => .ok ([], startPc)
  | insn :: rest =>
    match encodeInsn lp roBase roSize startPc insn with
    | .error e => .error e
    | .ok b =>
      match encodeList lp roBase roSize (startPc + insn.slotCount) rest with
      | .error e => .error e
      | .ok (bs, endPc) => .ok (b.data.toList ++ bs, endPc)

theorem append_ofList (b : ByteArray) (bs : List UInt8) :
    b ++ ByteArray.mk bs.toArray = ByteArray.mk (b.data.toList ++ bs).toArray := by
  apply ByteArray.ext
  rw [ByteArray.data_append]
  apply Array.ext'
  simp


/-- `encodeList` with the lookup of a jump's target as an argument. -/
def encodeListAt (find : String → Except String Nat) (roBase : UInt64) (roSize startPc : Nat) :
    List Insn → Except String (List UInt8 × Nat)
  | [] => .ok ([], startPc)
  | insn :: rest =>
    match encodeInsnAt find roBase roSize startPc insn with
    | .error e => .error e
    | .ok b =>
      match encodeListAt find roBase roSize (startPc + insn.slotCount) rest with
      | .error e => .error e
      | .ok (bs, endPc) => .ok (b.data.toList ++ bs, endPc)

theorem encodeSegment_of_list (lp : List (String × Nat)) (roBase : UInt64) (roSize : Nat) :
    ∀ (xs : List Insn) (startPc endPc : Nat) (bs : List UInt8),
      encodeList lp roBase roSize startPc xs = .ok (bs, endPc) →
      encodeSegment lp roBase roSize startPc xs = .ok (ByteArray.mk bs.toArray, endPc)
  | [], startPc, endPc, bs, h => by
    simp only [encodeList, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | insn :: rest, startPc, endPc, bs, h => by
    simp only [encodeList] at h
    split at h
    · exact nomatch h
    · rename_i b hb
      split at h
      · exact nomatch h
      · rename_i tail e ht
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ih := encodeSegment_of_list lp roBase roSize rest _ _ _ ht
        simp only [encodeSegment, hb, bind, Except.bind, ih, pure, Except.pure, append_ofList]

theorem encodeList_append (lp : List (String × Nat)) (roBase : UInt64) (roSize : Nat) :
    ∀ (a c : List Insn) (startPc midPc endPc : Nat) (x y : List UInt8),
      encodeList lp roBase roSize startPc a = .ok (x, midPc) →
      encodeList lp roBase roSize midPc c = .ok (y, endPc) →
      encodeList lp roBase roSize startPc (a ++ c) = .ok (x ++ y, endPc)
  | [], c, startPc, midPc, endPc, x, y, h1, h2 => by
    simp only [encodeList, Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simpa only [List.nil_append] using h2
  | insn :: rest, c, startPc, midPc, endPc, x, y, h1, h2 => by
    simp only [encodeList] at h1
    split at h1
    · exact nomatch h1
    · rename_i b hb
      split at h1
      · exact nomatch h1
      · rename_i tail e ht
        simp only [Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        have ih := encodeList_append lp roBase roSize rest c _ _ _ _ _ ht h2
        simp only [List.cons_append, encodeList, hb, ih, List.append_assoc]

/-! ### Exact Equivalence with `SBPF.assemble` -/
private theorem forIn_pass1_eq
    (step : Insn → List (String × Nat) × Nat → Except String (ForInStep (List (String × Nat) × Nat)))
    (hStep : ∀ insn acc pc, step insn (acc, pc) = .ok (.yield (
      match insn with | .label n => ((n, pc) :: acc, pc) | _ => (acc, pc + insn.slotCount)))) :
    ∀ (xs : List Insn) (acc : List (String × Nat)) (pc : Nat),
      forIn (m := Except String) xs (acc, pc) step = .ok (collectLabelsFrom xs acc pc)
  | [], _, _ => rfl
  | insn :: rest, acc, pc => by
    rw [List.forIn_cons, hStep]
    cases insn
    all_goals simp only [bind, Except.bind, collectLabelsFrom, List.foldl_cons]
    all_goals exact forIn_pass1_eq step hStep rest _ _
private theorem forIn_except_segment (lp : List (String × Nat)) (roBase : UInt64) (roSize : Nat)
    (step : Insn → ByteArray × Nat → Except String (ForInStep (ByteArray × Nat)))
    (hStep : ∀ insn buf curPc b, encodeInsn lp roBase roSize curPc insn = .ok b →
      step insn (buf, curPc) = .ok (.yield (buf ++ b, curPc + insn.slotCount))) :
    ∀ (xs : List Insn) (buf : ByteArray) (curPc : Nat) (bs : ByteArray) (endPc : Nat),
      encodeSegment lp roBase roSize curPc xs = .ok (bs, endPc) →
      forIn (m := Except String) xs (buf, curPc) step = .ok (buf ++ bs, endPc)
  | [], buf, curPc, _, _, hEnc => by
    rcases (by simpa only [encodeSegment, Except.ok.injEq, Prod.mk.injEq] using hEnc) with ⟨rfl, rfl⟩
    exact congrArg (fun x => Except.ok (x, curPc)) (ba_app_empty buf).symm
  | insn :: rest, buf, curPc, _, _, hEnc => by
    obtain ⟨b, hb, hRest⟩ := except_bind_ok_elim (by simpa only [encodeSegment] using hEnc)
    obtain ⟨⟨bs', _⟩, hSeg, hPure⟩ := except_bind_ok_elim hRest
    rcases (by simpa only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] using hPure) with ⟨rfl, rfl⟩
    rw [List.forIn_cons, hStep insn buf curPc b hb]
    dsimp only [bind, Except.bind]
    rw [forIn_except_segment lp roBase roSize step hStep rest (buf ++ b) _ bs' _ hSeg, ba_app_assoc]
/-- End-to-end equivalence between `SBPF.assemble` and Pass-1 `collectLabels` + Pass-2 `encodeSegment`. -/
theorem assemble_eq_of_encodeSegment (insns : Array Insn) (roBase : UInt64) (roSize : Nat)
    (lp : List (String × Nat)) (totalPc : Nat) (textBytes : ByteArray) (endPc : Nat)
    (hPass1 : collectLabels insns.toList = (lp, totalPc))
    (hPass2 : encodeSegment lp roBase roSize 0 insns.toList = .ok (textBytes, endPc)) :
    assemble insns roBase roSize = .ok { bytes := textBytes, insnCount := endPc } := by
  unfold assemble assemblePass2
  dsimp only
  rw [← Array.forIn_toList, forIn_pass1_eq _ (by
    intro insn _ _
    cases insn
    all_goals rfl), show collectLabelsFrom insns.toList [] 0 = (lp, totalPc) from hPass1]
  dsimp only [bind, Except.bind]
  rw [← Array.forIn_toList, ba_emptyCap,
    forIn_except_segment lp roBase roSize _ ?_ insns.toList ByteArray.empty 0 textBytes endPc hPass2, ba_empty_app]
  · rfl
  · intro insn buf curPc b hb
    cases insn with
    | label _ =>
      cases hb
      simp only [Insn.slotCount, Nat.add_zero, ba_app_empty]
      rfl
    | lddw _ _ =>
      cases hb
      dsimp only [Insn.slotCount]
      rw [pushRawInsn_eq_app buf, pushRawInsn_app]
      rfl
    | lddwRodata _ _ =>
      simp only [encodeInsn, encodeInsnAt] at hb
      split at hb
      · cases hb
      · cases hb
        simp only [*, ↓reduceIte, Insn.slotCount]
        rw [pushRawInsn_eq_app buf, pushRawInsn_app]
        rfl
    | ja tgt | jccReg _ _ _ tgt | jccImm _ _ _ tgt | callLocal tgt =>
      obtain ⟨_, ht, hCond⟩ := except_bind_ok_elim (by simpa only [encodeInsn, encodeInsnAt, encJmp] using hb)
      split at hCond
      · cases hCond
      · cases hCond
        change (findLabelPc lp tgt >>= _) = _
        simp only [bind, Except.bind, *, Insn.slotCount]
        rw [pushRawInsn_eq_app buf]
        rfl
    | _ =>
      cases hb
      dsimp only [Insn.slotCount]
      rw [pushRawInsn_eq_app buf]
      rfl

/-! ### ELF Header Prefix and Section Suffix Decomposition -/
private def elfAlignUp (n align : Nat) : Nat := if align <= 1 then n else ((n + align - 1) / align) * align
private def elfPadBytes (curSize targetSize : Nat) : ByteArray :=
  if curSize < targetSize then ByteArray.mk (Array.replicate (targetSize - curSize) 0) else ByteArray.empty
private def elfPushPhdr (buf : ByteArray) (pType pFlags : UInt32) (o va pa fs ms al : UInt64) : ByteArray :=
  pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE
    (pushU32LE (pushU32LE buf pType) pFlags) o) va) pa) fs) ms) al
private def elfPushShdr (buf : ByteArray) (n t : UInt32) (f ad o s : UInt64) (l i : UInt32) (al es : UInt64) :
    ByteArray := pushU64LE (pushU64LE (pushU32LE (pushU32LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE
      (pushU32LE (pushU32LE buf n) t) f) ad) o) s) l) i) al) es
private def elfShstrtabBytes (hasRo : Bool) : ByteArray :=
  if hasRo then ⟨#[0, 46, 114, 111, 100, 97, 116, 97, 0, 46, 116, 101, 120, 116, 0,
    46, 115, 104, 115, 116, 114, 116, 97, 98, 0]⟩
  else ⟨#[0, 46, 116, 101, 120, 116, 0, 46, 115, 104, 115, 116, 114, 116, 97, 98, 0]⟩
private def elfRodataPadded (rodata : ByteArray) : ByteArray :=
  if rodata.size > 0 then let p := ByteArray.mk (Array.replicate 8 0) ++ rodata
    if p.size < elfAlignUp p.size 8 then p ++ ByteArray.mk (Array.replicate (elfAlignUp p.size 8 - p.size) 0) else p
  else ByteArray.empty
def elfHeaderPrefix (rodata : ByteArray) (textSize : Nat) : ByteArray :=
  let hasRo := rodata.size > 0
  let roPad := elfRodataPadded rodata
  let textOff : Nat := (if hasRo then 176 else 120) + roPad.size
  let shoff := elfAlignUp (elfAlignUp (textOff + textSize) 8 + (elfShstrtabBytes hasRo).size) 8
  let b := pushEhdr ByteArray.empty 247 0x100000000 64 shoff.toUInt64 3
    (if hasRo then 2 else 1) (if hasRo then 4 else 3) (if hasRo then 3 else 2)
  let b := if hasRo then elfPushPhdr b 1 4 176 0 0 roPad.size.toUInt64 roPad.size.toUInt64 8 else b
  let b := elfPushPhdr b 1 1 textOff.toUInt64 0x100000000 0x100000000 textSize.toUInt64 textSize.toUInt64 8
  if hasRo then b ++ roPad else b
def elfSectionSuffix (rodata : ByteArray) (textSize : Nat) : ByteArray :=
  let hasRo := rodata.size > 0
  let roPad := elfRodataPadded rodata
  let textOff : Nat := (if hasRo then 176 else 120) + roPad.size
  let shstr := elfShstrtabBytes hasRo
  let shstrOff := elfAlignUp (textOff + textSize) 8
  let b := elfPadBytes (textOff + textSize) shstrOff ++ shstr ++
    elfPadBytes (shstrOff + shstr.size) (elfAlignUp (shstrOff + shstr.size) 8)
  let b := elfPushShdr b 0 0 0 0 0 0 0 0 0 0
  let b := if hasRo then elfPushShdr b 1 1 2 0 176 roPad.size.toUInt64 0 0 8 0 else b
  let b := elfPushShdr b (if hasRo then 9 else 1) 1 6 0x100000000 textOff.toUInt64 textSize.toUInt64 0 0 8 0
  elfPushShdr b (if hasRo then 15 else 7) 3 0 0 shstrOff.toUInt64 shstr.size.toUInt64 0 0 1 0
private theorem elfPushPhdr_size (buf : ByteArray) (a b : UInt32) (c d e f g h : UInt64) :
    (elfPushPhdr buf a b c d e f g h).size = buf.size + 56 := by
  simp only [elfPushPhdr, pushU32LE, pushU64LE, ByteArray.size_push]
private theorem elfPushShdr_app (a b : ByteArray) (n t : UInt32) (f ad o s : UInt64) (l i : UInt32) (al es : UInt64) :
    elfPushShdr (a ++ b) n t f ad o s l i al es = a ++ elfPushShdr b n t f ad o s l i al es := by
  simp only [elfPushShdr, pushU32LE_app, pushU64LE_app]
private theorem elfPushShdr_congr {a b : ByteArray} {n n' t t' : UInt32} {f f' ad ad' o o' s s' : UInt64}
    {l l' i i' : UInt32} {al al' es es' : UInt64} (h : a = b) (hn : n = n') (ht : t = t') (hf : f = f')
    (had : ad = ad') (ho : o = o') (hs : s = s') (hl : l = l') (hi : i = i') (hal : al = al') (hes : es = es') :
    elfPushShdr a n t f ad o s l i al es = elfPushShdr b n' t' f' ad' o' s' l' i' al' es' :=
  h ▸ hn ▸ ht ▸ hf ▸ had ▸ ho ▸ hs ▸ hl ▸ hi ▸ hal ▸ hes ▸ rfl
private theorem elfPushPhdr_congr {a b : ByteArray} {pt pt' pf pf' : UInt32}
    {o o' va va' pa pa' fs fs' ms ms' al al' : UInt64} (h : a = b) (h1 : pt = pt') (h2 : pf = pf') (h3 : o = o')
    (h4 : va = va') (h5 : pa = pa') (h6 : fs = fs') (h7 : ms = ms') (h8 : al = al') :
    elfPushPhdr a pt pf o va pa fs ms al = elfPushPhdr b pt' pf' o' va' pa' fs' ms' al' :=
  h ▸ h1 ▸ h2 ▸ h3 ▸ h4 ▸ h5 ▸ h6 ▸ h7 ▸ h8 ▸ rfl
private theorem elfPad_congr {a b : ByteArray} {t t' : Nat} (h : a = b) (ht : t = t') :
    (if a.size < t then a ++ ByteArray.mk (Array.replicate (t - a.size) 0) else a) = b ++ elfPadBytes b.size t' := by
  subst_vars
  unfold elfPadBytes
  split
  · rfl
  · exact (ba_app_empty _).symm
private theorem elfPad_align8_size (n : Nat) : n + (elfPadBytes n (elfAlignUp n 8)).size = elfAlignUp n 8 := by
  have hge : n ≤ elfAlignUp n 8 := by
    simp only [elfAlignUp, show ¬(8 ≤ 1) by decide, ↓reduceIte]
    omega
  unfold elfPadBytes
  split
  all_goals simp [ByteArray.size]
  all_goals omega
private theorem emitElf_decompose (insns : Array Insn) (rodata : ByteArray) (asm : AssembledText)
    (hAsm : assemble insns (if rodata.size > 0 then 8 else 0) rodata.size = .ok asm) :
    emitElf insns rodata =
      .ok (elfHeaderPrefix rodata asm.bytes.size ++ asm.bytes ++ elfSectionSuffix rodata asm.bytes.size, asm) := by
  simp only [emitElf, emitElfCore, hAsm, bind, Except.bind, pure, Except.pure]
  by_cases hRo : rodata.size > 0
  · simp only [hRo, ↓reduceIte]
    apply congrArg (fun b => Except.ok (b, asm))
    rw [ba_emptyCap]
    have hRoEq : elfRodataPadded rodata = let p := ByteArray.mk (Array.replicate 8 0) ++ rodata
        if p.size < elfAlignUp p.size 8 then p ++ ByteArray.mk (Array.replicate (elfAlignUp p.size 8 - p.size) 0)
        else p := by simp only [elfRodataPadded, hRo, ↓reduceIte]
    have hSz1 : (elfHeaderPrefix rodata asm.bytes.size ++ asm.bytes).size =
        176 + (elfRodataPadded rodata).size + asm.bytes.size := by
      simp only [elfHeaderPrefix, hRo, ↓reduceIte, ByteArray.size_append, elfPushPhdr_size,
        pushEhdr_size, ByteArray.size_empty]
    let mid1 := elfHeaderPrefix rodata asm.bytes.size ++ asm.bytes ++
      elfPadBytes (176 + (elfRodataPadded rodata).size + asm.bytes.size)
        (elfAlignUp (176 + (elfRodataPadded rodata).size + asm.bytes.size) 8)
    have hSz2 : (mid1 ++ elfShstrtabBytes true).size =
        elfAlignUp (176 + (elfRodataPadded rodata).size + asm.bytes.size) 8 + 25 := by
      rw [ByteArray.size_append, ByteArray.size_append, hSz1, elfPad_align8_size]
      rfl
    simp only [elfSectionSuffix, hRo, ↓reduceIte, ← elfPushShdr_app, hRoEq]
    refine elfPushShdr_congr ?_ (by decide +kernel) rfl rfl rfl rfl (by decide +kernel) rfl rfl rfl rfl
    refine elfPushShdr_congr ?_ (by decide +kernel) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine elfPushShdr_congr ?_ (by decide +kernel) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine elfPushShdr_congr ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine (elfPad_congr (ba_app_congr (b := mid1) (d := elfShstrtabBytes true) ?_ (by decide +kernel))
      (congrArg (f := fun k => elfAlignUp (elfAlignUp (176 + _ + asm.bytes.size) 8 + k) 8)
        (a₂ := 25) (by decide +kernel))).trans ?_
    · refine (elfPad_congr (congrArg (a₂ := elfHeaderPrefix rodata asm.bytes.size) (· ++ asm.bytes) ?_) rfl).trans ?_
      · simp only [elfHeaderPrefix, hRo, ↓reduceIte, hRoEq]
        refine ba_app_congr ?_ rfl
        refine elfPushPhdr_congr ?_ rfl rfl rfl rfl rfl rfl rfl rfl
        refine elfPushPhdr_congr ?_ rfl rfl rfl rfl rfl rfl rfl rfl
        apply congrArg (fun s => pushEhdr ByteArray.empty 247 0x100000000 64 s 3 2 4 3)
        exact congrArg (f := fun k => (elfAlignUp (elfAlignUp (176 + _ + asm.bytes.size) 8 + k) 8).toUInt64)
          (a₂ := 25) (by decide +kernel)
      · simp only [mid1, hSz1, hRoEq]
        rfl
    · rw [hSz2]
      simp only [mid1, ba_app_assoc, hRoEq]
      rfl
  · simp only [hRo, ↓reduceIte]
    apply congrArg (fun b => Except.ok (b, asm))
    rw [ba_emptyCap]
    have hSz1 : (elfHeaderPrefix rodata asm.bytes.size ++ asm.bytes).size = 120 + asm.bytes.size := by
      simp only [elfHeaderPrefix, hRo, ↓reduceIte, ByteArray.size_append, elfPushPhdr_size,
        pushEhdr_size, ByteArray.size_empty]
    let mid2 := elfHeaderPrefix rodata asm.bytes.size ++ asm.bytes ++
      elfPadBytes (120 + asm.bytes.size) (elfAlignUp (120 + asm.bytes.size) 8)
    have hSz2 : (mid2 ++ elfShstrtabBytes false).size = elfAlignUp (120 + asm.bytes.size) 8 + 17 := by
      rw [ByteArray.size_append, ByteArray.size_append, hSz1, elfPad_align8_size]
      rfl
    simp only [elfSectionSuffix, elfRodataPadded, hRo, ↓reduceIte, ByteArray.size_empty, Nat.add_zero,
      ← elfPushShdr_app]
    refine elfPushShdr_congr ?_ (by decide +kernel) rfl rfl rfl rfl (by decide +kernel) rfl rfl rfl rfl
    refine elfPushShdr_congr ?_ (by decide +kernel) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine elfPushShdr_congr ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine (elfPad_congr (ba_app_congr (b := mid2) (d := elfShstrtabBytes false) ?_ (by decide +kernel))
      (congrArg (f := fun k => elfAlignUp (elfAlignUp (120 + asm.bytes.size) 8 + k) 8)
        (a₂ := 17) (by decide +kernel))).trans ?_
    · refine (elfPad_congr (congrArg (a₂ := elfHeaderPrefix rodata asm.bytes.size) (· ++ asm.bytes) ?_) rfl).trans ?_
      · simp only [elfHeaderPrefix, elfRodataPadded, hRo, ↓reduceIte, ByteArray.size_empty, Nat.add_zero]
        refine elfPushPhdr_congr ?_ rfl rfl rfl rfl rfl rfl rfl rfl
        apply congrArg (fun s => pushEhdr ByteArray.empty 247 0x100000000 64 s 3 1 3 2)
        exact congrArg (f := fun k => (elfAlignUp (elfAlignUp (120 + asm.bytes.size) 8 + k) 8).toUInt64)
          (a₂ := 17) (by decide +kernel)
      · simp only [mid2, hSz1]
        rfl
    · rw [hSz2]
      simp only [mid2, ba_app_assoc]
      rfl
/-! ### Composable Replay Witness Structures -/
/-- Verified Pass-1 label-to-PC collection witness for an instruction slice. -/
structure LabelTableWitness where
  insns : List Insn
  initLabels : List (String × Nat)
  initPc : Nat
  finalLabels : List (String × Nat)
  finalPc : Nat
  hStep : collectLabelsFrom insns initLabels initPc = (finalLabels, finalPc)
def LabelTableWitness.compose (w1 w2 : LabelTableWitness)
    (hL : w1.finalLabels = w2.initLabels) (hP : w1.finalPc = w2.initPc) : LabelTableWitness :=
  ⟨w1.insns ++ w2.insns, w1.initLabels, w1.initPc, w2.finalLabels, w2.finalPc,
   by rw [collectLabelsFrom_append, w1.hStep, hL, hP, w2.hStep]⟩
/-- A checked `LabelTableWitness` starting from `([], 0)` matches full Pass-1 label collection. -/
theorem labelTable_correct (w : LabelTableWitness) (hInit : w.initLabels = []) (hPc : w.initPc = 0) :
    collectLabels w.insns = (w.finalLabels, w.finalPc) := by rw [collectLabels, ← hInit, ← hPc, w.hStep]
/-- Verified Pass-2 instruction-encoding witness for a contiguous instruction chunk. -/
structure TextChunkWitness (labelPc : List (String × Nat)) (roBase : UInt64) (roSize : Nat) where
  insns : List Insn
  startPc : Nat
  endPc : Nat
  bytes : ByteArray
  hEncode : encodeSegment labelPc roBase roSize startPc insns = .ok (bytes, endPc)
def TextChunkWitness.compose {lp : List (String × Nat)} {roBase : UInt64} {roSize : Nat}
    (c1 c2 : TextChunkWitness lp roBase roSize) (hPc : c1.endPc = c2.startPc) :
    TextChunkWitness lp roBase roSize :=
  ⟨c1.insns ++ c2.insns, c1.startPc, c2.endPc, c1.bytes ++ c2.bytes,
   assemble_segment_append lp roBase roSize c1.startPc c1.endPc c2.endPc
     c1.insns c2.insns c1.bytes c2.bytes c1.hEncode (hPc ▸ c2.hEncode)⟩
/-- Complete chunked two-pass ELF assembly and serialization replay witness. -/
structure ElfReplay (insns : Array Insn) (rodata elfBytes : ByteArray) where
  labelTable : LabelTableWitness
  textChunk : TextChunkWitness labelTable.finalLabels (if rodata.size > 0 then 8 else 0) rodata.size
  hLabelInit : labelTable.initLabels = []
  hLabelPc : labelTable.initPc = 0
  hLabelInsns : labelTable.insns = insns.toList
  hTextStart : textChunk.startPc = 0
  hTextInsns : textChunk.insns = insns.toList
  hElf : elfBytes = elfHeaderPrefix rodata textChunk.bytes.size ++ textChunk.bytes ++
    elfSectionSuffix rodata textChunk.bytes.size
/-- A valid `ElfReplay` proves `SBPF.assemble` produces the exact composed `.text` bytes. -/
theorem assemble_of_replay {insns : Array Insn} {rodata elfBytes : ByteArray} (r : ElfReplay insns rodata elfBytes) :
    assemble insns (if rodata.size > 0 then 8 else 0) rodata.size =
      .ok { bytes := r.textChunk.bytes, insnCount := r.textChunk.endPc } := by
  have h2 := r.textChunk.hEncode
  rw [r.hTextStart, r.hTextInsns] at h2
  exact assemble_eq_of_encodeSegment insns _ rodata.size _ _ _ _
    (r.hLabelInsns ▸ labelTable_correct r.labelTable r.hLabelInit r.hLabelPc) h2
/-- A valid `ElfReplay` proves `SBPF.emitElf` produces the exact literal ELF bytes. -/
theorem emitElf_of_replay {insns : Array Insn} {rodata elfBytes : ByteArray} (r : ElfReplay insns rodata elfBytes) :
    emitElf insns rodata = .ok (elfBytes, { bytes := r.textChunk.bytes, insnCount := r.textChunk.endPc }) := by
  have hD := emitElf_decompose insns rodata _ (assemble_of_replay r)
  rw [← r.hElf] at hD
  exact hD
theorem elfHeaderPrefix_eq (rodata : ByteArray) (textSize : Nat) :
    elfHeaderPrefix rodata textSize = LeanSVM.Compiler.elfHeaderPrefix rodata textSize := rfl
theorem elfSectionSuffix_eq (rodata : ByteArray) (textSize : Nat) :
    elfSectionSuffix rodata textSize = LeanSVM.Compiler.elfSectionSuffix rodata textSize := rfl
/-- The ELF readback, discharged in constant time, for any `ElfReplay` with non-empty 8-byte-aligned `.text`
    within 64-bit ELF bounds — avoids per-program kernel evaluation of `verifyCertifiedElfBytes`
    (`lean-svm#124`). -/
theorem ElfReplay.readback_universal {insns : Array Insn} {ro elf : ByteArray}
    (r : ElfReplay insns ro elf)
    (hTextPos : 0 < r.textChunk.bytes.size)
    (hTextAlign : r.textChunk.bytes.size % 8 = 0)
    (hBound : ro.size + r.textChunk.bytes.size + 512 < 2 ^ 64) :
    verifyCertifiedElfBytes elf r.textChunk.bytes ro = .ok () := by
  have h := verifyCertifiedElfBytes_assembled ro r.textChunk.bytes #[] rfl hTextPos hTextAlign hBound
  rw [← elfHeaderPrefix_eq, ← elfSectionSuffix_eq, ← r.hElf] at h
  exact h
/-- Construct `CertifiedImage` directly from an `ElfReplay` and ELF readback witness. -/
theorem ElfReplay.certifiedImage {insns : Array Insn} {ro elf : ByteArray} (r : ElfReplay insns ro elf)
    (hReadback : verifyCertifiedElfBytes elf r.textChunk.bytes ro = .ok ()) :
    CertifiedImage elf insns ro :=
  ⟨⟨{ bytes := r.textChunk.bytes, insnCount := r.textChunk.endPc }, assemble_of_replay r, hReadback⟩,
   ⟨{ bytes := r.textChunk.bytes, insnCount := r.textChunk.endPc }, emitElf_of_replay r⟩⟩
/-- Construct `ArtifactBinding` directly from an `ElfReplay`, readback witness, and `SHA256Trace`. -/
theorem ElfReplay.artifactBinding {insns : Array Insn} {rodata elfBytes expectedDigest : ByteArray}
    {expectedHex : String} (r : ElfReplay insns rodata elfBytes)
    (hReadback : verifyCertifiedElfBytes elfBytes r.textChunk.bytes rodata = .ok ())
    (shaTrace : SHA256Trace elfBytes expectedDigest) (hHex : CertificateSHA256.toHex expectedDigest = expectedHex) :
    ArtifactBinding ⟨elfBytes, expectedHex, r.textChunk.bytes⟩ insns rodata :=
  ⟨hHex.symm.trans (congrArg CertificateSHA256.toHex shaTrace.sound.symm), r.certifiedImage hReadback,
   { bytes := r.textChunk.bytes, insnCount := r.textChunk.endPc }, assemble_of_replay r, rfl, hReadback⟩
/-- Any byte array differing from a replayed ELF is rejected by `checkElfImage`. -/
theorem checkElfImage_eq_false_of_ne {insns : Array Insn} {rodata elfBytes badElf : ByteArray}
    (r : ElfReplay insns rodata elfBytes) (hne : elfBytes ≠ badElf) : checkElfImage badElf insns rodata = false := by
  cases hc : checkElfImage badElf insns rodata with
  | false => rfl
  | true =>
    obtain ⟨_, hBad⟩ := (checkElfImage_sound badElf insns rodata hc).serialized
    exact False.elim (hne (by cases (emitElf_of_replay r).symm.trans hBad
                              rfl))

end LeanSVM.Compiler.ElfReplay
