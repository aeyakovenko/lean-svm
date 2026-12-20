/-
  LeanSVM.SBPF.ElfReadback
  Standalone, compiler-validator-free sBPF v3 ELF64 readback checker (`verifyCertifiedElfBytes`).
  Factored out of `LeanSVM.Compiler.CertifyBase` so audited chain statements (`LeanSVM.Svm.Chain`)
  check ELF headers, loadable `.text`/`.rodata` segments, and section tables without importing
  compiler drivers, optimizers, spill checkers, or `CheckedArtifact` (`lean-svm#124`).
-/
import LeanSVM.Compiler.IR

set_option autoImplicit false

namespace LeanSVM.Compiler

/-- One `.rodata` table certificate entry `(roOff, byteLen, align)` is well formed for a pool of
    `rodataSize` bytes (`lean-svm#47`): element-width alignment (`1/2/4/8`), an `align`-aligned
    offset, a whole number of elements, a non-empty span, and the whole span inside the pool. -/
def checkRodataTable (rodataSize : Nat) (t : RodataTable) : Bool :=
  (t.align == 1 || t.align == 2 || t.align == 4 || t.align == 8) &&
  t.roOff.toNat % t.align == 0 &&
  t.byteLen % t.align == 0 &&
  decide (0 < t.byteLen) &&
  decide (t.roOff.toNat + t.byteLen ≤ rodataSize)

/-- Little-endian unsigned integer decode of `count` bytes from `bytes` starting at `offset`. -/
def elfReadLE (bytes : ByteArray) (offset count : Nat) : Nat :=
  (List.range count).foldl
    (fun value i => value + (bytes[offset + i]?.getD 0).toNat * 256 ^ i) 0

/-- Read back the strict sBPF v3 ELF profile produced by the certified compiler.
    Checks the executable segment and named `.text` section against the assembled instructions,
    and checks the read-only load segment against the certified program's constants. -/
def verifyCertifiedElfBytes (elf text rodata : ByteArray)
    (tables : Array RodataTable := #[]) : Except String Unit := do
  if !(tables.toList.all (checkRodataTable rodata.size)) then
    throw "read-only table certificate does not fit the certified rodata"
  let read := elfReadLE elf
  let hasRodata := rodata.size != 0
  let phCount := if hasRodata then 2 else 1
  let shCount := if hasRodata then 4 else 3
  let entry := 0x100000000
  let sectionTable := read 40 8
  let phEnd := 64 + 56 * phCount
  if elf.size < phEnd || read 0 8 != 0x00010102464c457f ||
      read 8 8 != 0 || read 16 2 != 3 || read 18 2 != 247 || read 20 4 != 1 ||
      read 24 8 != entry || read 32 8 != 64 || read 48 4 != 3 ||
      read 52 2 != 64 || read 54 2 != 56 || read 56 2 != phCount ||
      read 58 2 != 64 || read 60 2 != shCount || read 62 2 != shCount - 1 ||
      sectionTable < phEnd || sectionTable % 8 != 0 || sectionTable + 64 * shCount != elf.size then
    throw "invalid sBPF v3 ELF header or header table bounds"

  let checkSegment := fun offset flags fileOffset address size =>
    read offset 4 == 1 && read (offset + 4) 4 == flags &&
    read (offset + 8) 8 == fileOffset && read (offset + 16) 8 == address &&
    read (offset + 24) 8 == address && read (offset + 32) 8 == size &&
    read (offset + 40) 8 == size && read (offset + 48) 8 == 8
  let roSize := if hasRodata then (rodata.size + 15) / 8 * 8 else 0
  let textOffset := phEnd + roSize
  let textEnd := textOffset + text.size
  if text.size == 0 || text.size % 8 != 0 || textEnd > sectionTable ||
      !checkSegment (phEnd - 56) 1 textOffset entry text.size ||
      (elf.extract textOffset textEnd).data != text.data then
    throw "executable segment does not match certified sBPF text"
  if hasRodata then
    let roPrefix := elf.extract phEnd (phEnd + 8)
    let suffix := elf.extract (phEnd + 8 + rodata.size) textOffset
    if !checkSegment 64 4 phEnd 0 roSize ||
        (elf.extract (phEnd + 8) (phEnd + 8 + rodata.size)).data != rodata.data ||
        !(roPrefix.data.all (· == 0)) || !(suffix.data.all (· == 0)) then
      throw "read-only segment does not match certified rodata"

  let strings := sectionTable + 64 * (shCount - 1)
  let stringsOffset := read (strings + 24) 8
  let stringsSize := read (strings + 32) 8
  let textSection := strings - 64
  let textName := read textSection 4
  if read (strings + 4) 4 != 3 || stringsOffset < textEnd ||
      stringsOffset + stringsSize > sectionTable || textName + 6 > stringsSize ||
      (elf.extract (stringsOffset + textName) (stringsOffset + textName + 6)).data !=
        (".text".toUTF8.push 0).data ||
      read (textSection + 4) 4 != 1 || read (textSection + 8) 8 != 6 ||
      read (textSection + 16) 8 != entry || read (textSection + 24) 8 != textOffset ||
      read (textSection + 32) 8 != text.size || read (textSection + 48) 8 != 8 then
    throw "ELF text section does not match the executable segment"

/-! ### Universal sBPF v3 ELF Layout & Readback Theorem (`lean-svm#124`) -/

private def rbPushU16LE (buf : ByteArray) (v : UInt16) : ByteArray :=
  buf.push (v &&& 0xFF).toUInt8 |>.push ((v >>> 8) &&& 0xFF).toUInt8

private def rbPushU32LE (buf : ByteArray) (v : UInt32) : ByteArray :=
  buf
    |>.push (v &&& 0xFF).toUInt8
    |>.push ((v >>> 8) &&& 0xFF).toUInt8
    |>.push ((v >>> 16) &&& 0xFF).toUInt8
    |>.push ((v >>> 24) &&& 0xFF).toUInt8

private def rbPushU64LE (buf : ByteArray) (v : UInt64) : ByteArray :=
  rbPushU32LE (rbPushU32LE buf v.toUInt32) (v >>> 32).toUInt32

private def rbAlignUp (n align : Nat) : Nat :=
  if align <= 1 then n else ((n + align - 1) / align) * align

private def rbPadBytes (curSize targetSize : Nat) : ByteArray :=
  if curSize < targetSize then ByteArray.mk (Array.replicate (targetSize - curSize) 0) else ByteArray.empty

private def rbPushEhdr (buf : ByteArray) (eMachine : UInt16) (eEntry ePhoff eShoff : UInt64)
    (eFlags : UInt32) (ePhnum eShnum eShstrndx : UInt16) : ByteArray :=
  let b := buf
    |>.push 0x7f |>.push 0x45 |>.push 0x4c |>.push 0x46
    |>.push 2 |>.push 1 |>.push 1 |>.push 0
    |>.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0
  let b := rbPushU16LE b 3
  let b := rbPushU16LE b eMachine
  let b := rbPushU32LE b 1
  let b := rbPushU64LE b eEntry
  let b := rbPushU64LE b ePhoff
  let b := rbPushU64LE b eShoff
  let b := rbPushU32LE b eFlags
  let b := rbPushU16LE b 64
  let b := rbPushU16LE b 56
  let b := rbPushU16LE b ePhnum
  let b := rbPushU16LE b 64
  let b := rbPushU16LE b eShnum
  rbPushU16LE b eShstrndx

private def rbPushPhdr (buf : ByteArray) (pType pFlags : UInt32) (o va pa fs ms al : UInt64) : ByteArray :=
  rbPushU64LE (rbPushU64LE (rbPushU64LE (rbPushU64LE (rbPushU64LE (rbPushU64LE
    (rbPushU32LE (rbPushU32LE buf pType) pFlags) o) va) pa) fs) ms) al

private def rbPushShdr (buf : ByteArray) (n t : UInt32) (f ad o s : UInt64) (l i : UInt32) (al es : UInt64) :
    ByteArray :=
  rbPushU64LE (rbPushU64LE (rbPushU32LE (rbPushU32LE (rbPushU64LE (rbPushU64LE (rbPushU64LE (rbPushU64LE
    (rbPushU32LE (rbPushU32LE buf n) t) f) ad) o) s) l) i) al) es

private def rbShstrtabBytes (hasRo : Bool) : ByteArray :=
  if hasRo then ⟨#[0, 46, 114, 111, 100, 97, 116, 97, 0, 46, 116, 101, 120, 116, 0,
    46, 115, 104, 115, 116, 114, 116, 97, 98, 0]⟩
  else ⟨#[0, 46, 116, 101, 120, 116, 0, 46, 115, 104, 115, 116, 114, 116, 97, 98, 0]⟩

private def rbRodataPadded (rodata : ByteArray) : ByteArray :=
  if rodata.size > 0 then
    let p := ByteArray.mk (Array.replicate 8 0) ++ rodata
    if p.size < rbAlignUp p.size 8 then
      p ++ ByteArray.mk (Array.replicate (rbAlignUp p.size 8 - p.size) 0)
    else p
  else ByteArray.empty

/-- Deterministic sBPF v3 ELF64 prefix (`Ehdr`, `PT_LOAD` program headers, and optional padded `.rodata`)
    preceding the raw `.text` bytes. Definitionally equal to `ElfReplay.elfHeaderPrefix`. -/
def elfHeaderPrefix (rodata : ByteArray) (textSize : Nat) : ByteArray :=
  let hasRo := rodata.size > 0
  let roPad := rbRodataPadded rodata
  let textOff : Nat := (if hasRo then 176 else 120) + roPad.size
  let shoff := rbAlignUp (rbAlignUp (textOff + textSize) 8 + (rbShstrtabBytes hasRo).size) 8
  let b := rbPushEhdr ByteArray.empty 247 0x100000000 64 shoff.toUInt64 3
    (if hasRo then 2 else 1) (if hasRo then 4 else 3) (if hasRo then 3 else 2)
  let b := if hasRo then rbPushPhdr b 1 4 176 0 0 roPad.size.toUInt64 roPad.size.toUInt64 8 else b
  let b := rbPushPhdr b 1 1 textOff.toUInt64 0x100000000 0x100000000 textSize.toUInt64 textSize.toUInt64 8
  if hasRo then b ++ roPad else b

/-- Deterministic sBPF v3 ELF64 suffix (alignment padding, `.shstrtab`, and `Elf64_Shdr` table)
    following the raw `.text` bytes. Definitionally equal to `ElfReplay.elfSectionSuffix`. -/
def elfSectionSuffix (rodata : ByteArray) (textSize : Nat) : ByteArray :=
  let hasRo := rodata.size > 0
  let roPad := rbRodataPadded rodata
  let textOff : Nat := (if hasRo then 176 else 120) + roPad.size
  let shstr := rbShstrtabBytes hasRo
  let shstrOff := rbAlignUp (textOff + textSize) 8
  let b := rbPadBytes (textOff + textSize) shstrOff ++ shstr ++
    rbPadBytes (shstrOff + shstr.size) (rbAlignUp (shstrOff + shstr.size) 8)
  let b := rbPushShdr b 0 0 0 0 0 0 0 0 0 0
  let b := if hasRo then rbPushShdr b 1 1 2 0 176 roPad.size.toUInt64 0 0 8 0 else b
  let b := rbPushShdr b (if hasRo then 9 else 1) 1 6 0x100000000 textOff.toUInt64 textSize.toUInt64 0 0 8 0
  rbPushShdr b (if hasRo then 15 else 7) 3 0 0 shstrOff.toUInt64 shstr.size.toUInt64 0 0 1 0

private theorem ba_app_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) :=
  ByteArray.ext (by simp [ByteArray.data_append, Array.append_assoc])

private theorem ba_empty_app (b : ByteArray) : ByteArray.empty ++ b = b :=
  ByteArray.ext (by simp)

private theorem ba_app_empty (a : ByteArray) : a ++ ByteArray.empty = a :=
  ByteArray.ext (by simp)

private theorem ba_app_push (a b : ByteArray) (x : UInt8) : (a ++ b).push x = a ++ b.push x :=
  ByteArray.ext (by rw [ByteArray.data_push, ByteArray.data_append, ByteArray.data_append,
    ByteArray.data_push, Array.append_push])

private theorem rbPushU16LE_app (a b : ByteArray) (v : UInt16) :
    rbPushU16LE (a ++ b) v = a ++ rbPushU16LE b v := by
  simp only [rbPushU16LE, ba_app_push]

private theorem rbPushU32LE_app (a b : ByteArray) (v : UInt32) :
    rbPushU32LE (a ++ b) v = a ++ rbPushU32LE b v := by
  simp only [rbPushU32LE, ba_app_push]

private theorem rbPushU64LE_app (a b : ByteArray) (v : UInt64) :
    rbPushU64LE (a ++ b) v = a ++ rbPushU64LE b v := by
  simp only [rbPushU64LE, rbPushU32LE_app]

private theorem rbPushU16LE_eq_app (a : ByteArray) (v : UInt16) :
    rbPushU16LE a v = a ++ rbPushU16LE ByteArray.empty v := by
  rw [← rbPushU16LE_app, ba_app_empty]

private theorem rbPushU32LE_eq_app (a : ByteArray) (v : UInt32) :
    rbPushU32LE a v = a ++ rbPushU32LE ByteArray.empty v := by
  rw [← rbPushU32LE_app, ba_app_empty]

private theorem rbPushU64LE_eq_app (a : ByteArray) (v : UInt64) :
    rbPushU64LE a v = a ++ rbPushU64LE ByteArray.empty v := by
  rw [← rbPushU64LE_app, ba_app_empty]

private theorem rbPushPhdr_app (a b : ByteArray) (pt pf : UInt32) (o va pa fs ms al : UInt64) :
    rbPushPhdr (a ++ b) pt pf o va pa fs ms al = a ++ rbPushPhdr b pt pf o va pa fs ms al := by
  simp only [rbPushPhdr, rbPushU32LE_app, rbPushU64LE_app]

private theorem rbPushPhdr_eq_app (a : ByteArray) (pt pf : UInt32) (o va pa fs ms al : UInt64) :
    rbPushPhdr a pt pf o va pa fs ms al = a ++ rbPushPhdr ByteArray.empty pt pf o va pa fs ms al := by
  rw [← rbPushPhdr_app, ba_app_empty]

private theorem rbPushShdr_app (a b : ByteArray) (n t : UInt32) (f ad o s : UInt64)
    (l i : UInt32) (al es : UInt64) :
    rbPushShdr (a ++ b) n t f ad o s l i al es = a ++ rbPushShdr b n t f ad o s l i al es := by
  simp only [rbPushShdr, rbPushU32LE_app, rbPushU64LE_app]

private theorem rbPushShdr_eq_app (a : ByteArray) (n t : UInt32) (f ad o s : UInt64)
    (l i : UInt32) (al es : UInt64) :
    rbPushShdr a n t f ad o s l i al es = a ++ rbPushShdr ByteArray.empty n t f ad o s l i al es := by
  rw [← rbPushShdr_app, ba_app_empty]

private theorem rbPushEhdr_size (buf : ByteArray) (em : UInt16) (en po so : UInt64)
    (fl : UInt32) (ph sh ss : UInt16) :
    (rbPushEhdr buf em en po so fl ph sh ss).size = buf.size + 64 := by
  simp only [rbPushEhdr, rbPushU16LE, rbPushU32LE, rbPushU64LE, ByteArray.size_push]

private theorem rbPushPhdr_size (buf : ByteArray) (pt pf : UInt32) (o va pa fs ms al : UInt64) :
    (rbPushPhdr buf pt pf o va pa fs ms al).size = buf.size + 56 := by
  simp only [rbPushPhdr, rbPushU32LE, rbPushU64LE, ByteArray.size_push]

private theorem rbPushShdr_size (buf : ByteArray) (n t : UInt32) (f ad o s : UInt64)
    (l i : UInt32) (al es : UInt64) :
    (rbPushShdr buf n t f ad o s l i al es).size = buf.size + 64 := by
  simp only [rbPushShdr, rbPushU32LE, rbPushU64LE, ByteArray.size_push]

private theorem ba_getElem?_eq_data (b : ByteArray) (i : Nat) : b[i]? = b.data[i]? := by
  by_cases h : i < b.size
  · have h' : i < b.data.size := h
    rw [getElem?_pos b i h, getElem?_pos b.data i h']
    rfl
  · have h' : ¬ i < b.data.size := h
    rw [getElem?_neg b i h, getElem?_neg b.data i h']

private theorem ba_getElem?_append_left {a b : ByteArray} {i : Nat} (hi : i < a.size) :
    (a ++ b)[i]? = a[i]? := by
  rw [ba_getElem?_eq_data, ba_getElem?_eq_data, ByteArray.data_append]
  exact Array.getElem?_append_left hi

private theorem ba_getElem?_append_right {a b : ByteArray} {i : Nat} :
    (a ++ b)[a.size + i]? = b[i]? := by
  rw [ba_getElem?_eq_data, ba_getElem?_eq_data, ByteArray.data_append]
  have hSz : a.size = a.data.size := rfl
  rw [hSz, Array.getElem?_append_right (Nat.le_add_right a.data.size i), Nat.add_sub_cancel_left]

private theorem elfReadLE_append_left {a b : ByteArray} {off count : Nat} (h : off + count ≤ a.size) :
    elfReadLE (a ++ b) off count = elfReadLE a off count := by
  unfold elfReadLE
  induction count with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_cons, List.foldl_nil, ih (by omega), ba_getElem?_append_left (by omega)]

private theorem elfReadLE_append_right {a b : ByteArray} {off count : Nat} :
    elfReadLE (a ++ b) (a.size + off) count = elfReadLE b off count := by
  unfold elfReadLE
  induction count with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_cons, List.foldl_nil, ih, Nat.add_assoc, ba_getElem?_append_right]

private theorem elfReadLE_mid {a b c : ByteArray} {off count : Nat} (h : off + count ≤ b.size) :
    elfReadLE (a ++ b ++ c) (a.size + off) count = elfReadLE b off count := by
  rw [ba_app_assoc, elfReadLE_append_right, elfReadLE_append_left h]

private theorem ba_extract_append_mid (a b c : ByteArray) :
    ((a ++ b ++ c).extract a.size (a.size + b.size)).data = b.data := by
  have hLen : ((a ++ b ++ c).extract a.size (a.size + b.size)).size = b.size := by
    simp only [ByteArray.size_extract, ByteArray.size_append]
    omega
  apply Array.ext
  · exact hLen
  · intro i h1 h2
    have h1' : i < ((a ++ b ++ c).extract a.size (a.size + b.size)).size := h1
    have h2' : i < b.size := h2
    change ((a ++ b ++ c).extract a.size (a.size + b.size))[i]'h1' = b[i]'h2'
    rw [ByteArray.getElem_extract]
    have hIdx : (a ++ b ++ c)[a.size + i]? = b[i]? := by
      rw [ba_app_assoc, ba_getElem?_append_right, ba_getElem?_append_left h2']
    have hBound : a.size + i < (a ++ b ++ c).size := by
      simp only [ByteArray.size_append]
      omega
    have hL : (a ++ b ++ c)[a.size + i]? = some ((a ++ b ++ c)[a.size + i]'hBound) :=
      getElem?_pos (a ++ b ++ c) (a.size + i) hBound
    have hR : b[i]? = some (b[i]'h2') := getElem?_pos b i h2'
    exact Option.some.inj (hL.symm.trans (hIdx.trans hR))

private theorem elfReadLE_u16 (v : UInt16) :
    elfReadLE (rbPushU16LE ByteArray.empty v) 0 2 = v.toNat := by
  simp only [elfReadLE, List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Nat.add_zero, Nat.pow_zero, Nat.mul_one, Nat.pow_one]
  have hData : (rbPushU16LE ByteArray.empty v).data =
      #[(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8] := by
    simp [rbPushU16LE, ByteArray.data_push, ByteArray.data_empty]
  have h0 : (rbPushU16LE ByteArray.empty v)[0]? = some (v &&& 0xFF).toUInt8 := by
    rw [ba_getElem?_eq_data, hData]
    rfl
  have h1 : (rbPushU16LE ByteArray.empty v)[1]? = some ((v >>> 8) &&& 0xFF).toUInt8 := by
    rw [ba_getElem?_eq_data, hData]
    rfl
  rw [h0, h1]
  dsimp only [Option.getD]
  have hv : v.toNat < 2 ^ 16 := v.toNat_lt
  have hb0 : ((v &&& 0xFF).toUInt8).toNat = v.toNat % 256 := by
    rw [UInt16.toNat_toUInt8, UInt16.toNat_and, show (0xFF : UInt16).toNat = 255 from rfl,
      Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod]
  have hb1 : (((v >>> 8) &&& 0xFF).toUInt8).toNat = v.toNat / 256 := by
    rw [UInt16.toNat_toUInt8, UInt16.toNat_and, UInt16.toNat_shiftRight,
      show (0xFF : UInt16).toNat = 255 from rfl, show (8 : UInt16).toNat % 16 = 8 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]
  rw [hb0, hb1, Nat.zero_add, Nat.mul_comm, Nat.add_comm]
  exact Nat.div_add_mod v.toNat 256

private theorem elfReadLE_add (b : ByteArray) (off a c : Nat) :
    elfReadLE b off (a + c) = elfReadLE b off a + elfReadLE b (off + a) c * 256 ^ a := by
  induction c with
  | zero => simp [elfReadLE]
  | succ k ih =>
    have hStep : ∀ n, elfReadLE b off (n + 1) =
        elfReadLE b off n + (b[off + n]?.getD 0).toNat * 256 ^ n := fun n => by
      simp only [elfReadLE, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hStep2 : elfReadLE b (off + a) (k + 1) =
        elfReadLE b (off + a) k + (b[off + a + k]?.getD 0).toNat * 256 ^ k := by
      simp only [elfReadLE, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← Nat.add_assoc, hStep (a + k), ih, hStep2, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add,
      Nat.add_comm k a, Nat.add_assoc, Nat.add_assoc off a k]

private theorem elfReadLE_u32 (v : UInt32) :
    elfReadLE (rbPushU32LE ByteArray.empty v) 0 4 = v.toNat := by
  have hb0 : (v.toUInt16 &&& 0xFF).toUInt8 = (v &&& 0xFF).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [UInt16.toNat_toUInt8, UInt16.toNat_and, UInt32.toNat_toUInt16,
      show (0xFF : UInt16).toNat = 255 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod,
      UInt32.toNat_toUInt8, UInt32.toNat_and, show (0xFF : UInt32).toNat = 255 from rfl,
      Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod,
      show (2 ^ 16 : Nat) = 256 * 256 from rfl, Nat.mod_mul_left_mod]
  have hb1 : ((v.toUInt16 >>> 8) &&& 0xFF).toUInt8 = ((v >>> 8) &&& 0xFF).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [UInt16.toNat_toUInt8, UInt16.toNat_and, UInt16.toNat_shiftRight, UInt32.toNat_toUInt16,
      show (0xFF : UInt16).toNat = 255 from rfl, show (8 : UInt16).toNat % 16 = 8 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod,
      UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
      show (0xFF : UInt32).toNat = 255 from rfl, show (8 : UInt32).toNat % 32 = 8 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod]
    have h1 : v.toNat % (256 * 256) / 256 = (v.toNat / 256) % 256 := by omega
    simpa only [show (2 ^ 16 : Nat) = 256 * 256 from rfl, show (2 ^ 8 : Nat) = 256 from rfl, h1] using
      (Nat.mod_mod (v.toNat / 256) 256)
  have hb2 : (((v >>> 16).toUInt16) &&& 0xFF).toUInt8 = ((v >>> 16) &&& 0xFF).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [UInt16.toNat_toUInt8, UInt16.toNat_and, UInt32.toNat_toUInt16,
      show (0xFF : UInt16).toNat = 255 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod,
      UInt32.toNat_toUInt8, UInt32.toNat_and, show (0xFF : UInt32).toNat = 255 from rfl,
      Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod,
      show (2 ^ 16 : Nat) = 256 * 256 from rfl, Nat.mod_mul_left_mod]
  have hb3 : ((((v >>> 16).toUInt16) >>> 8) &&& 0xFF).toUInt8 = ((v >>> 24) &&& 0xFF).toUInt8 := by
    apply UInt8.toNat_inj.mp
    have hv : v.toNat < 2 ^ 32 := v.toNat_lt
    have hDivLt : v.toNat / 2 ^ 16 < 2 ^ 16 := Nat.div_lt_of_lt_mul (show v.toNat < 2 ^ 16 * 2 ^ 16 from hv)
    rw [UInt16.toNat_toUInt8, UInt16.toNat_and, UInt16.toNat_shiftRight, UInt32.toNat_toUInt16,
      UInt32.toNat_shiftRight, show (0xFF : UInt16).toNat = 255 from rfl,
      show (8 : UInt16).toNat % 16 = 8 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod,
      UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
      show (0xFF : UInt32).toNat = 255 from rfl, show (24 : UInt32).toNat % 32 = 24 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod,
      Nat.mod_eq_of_lt hDivLt, Nat.div_div_eq_div_mul, show 2 ^ 16 * 2 ^ 8 = 2 ^ 24 from rfl]
  have hSplit : rbPushU32LE ByteArray.empty v =
      rbPushU16LE ByteArray.empty v.toUInt16 ++ rbPushU16LE ByteArray.empty (v >>> 16).toUInt16 := by
    apply ByteArray.ext
    simp only [rbPushU32LE, rbPushU16LE, ByteArray.data_append, ByteArray.data_push, ByteArray.data_empty,
      hb0, hb1, hb2, hb3]
    rfl
  rw [hSplit, show (4 : Nat) = 2 + 2 from rfl, elfReadLE_add, Nat.zero_add]
  have hSz : (rbPushU16LE ByteArray.empty v.toUInt16).size = 2 := by
    simp only [rbPushU16LE, ByteArray.size_push, ByteArray.size_empty]
  have hR : elfReadLE (rbPushU16LE ByteArray.empty v.toUInt16 ++
      rbPushU16LE ByteArray.empty (v >>> 16).toUInt16) 2 2 =
      elfReadLE (rbPushU16LE ByteArray.empty (v >>> 16).toUInt16) 0 2 := by
    simpa only [hSz, Nat.add_zero] using
      elfReadLE_append_right (a := rbPushU16LE ByteArray.empty v.toUInt16)
        (b := rbPushU16LE ByteArray.empty (v >>> 16).toUInt16) (off := 0) (count := 2)
  rw [elfReadLE_append_left (by omega), hR, elfReadLE_u16, elfReadLE_u16]
  have hv : v.toNat < 2 ^ 32 := v.toNat_lt
  have hLo : v.toUInt16.toNat = v.toNat % 2 ^ 16 := UInt32.toNat_toUInt16 v
  have hHi : (v >>> 16).toUInt16.toNat = v.toNat / 2 ^ 16 := by
    rw [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight, show (16 : UInt32).toNat % 32 = 16 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (show v.toNat < 2 ^ 16 * 2 ^ 16 from hv))]
  rw [hLo, hHi, show (256 : Nat) ^ 2 = 2 ^ 16 from rfl, Nat.mul_comm, Nat.add_comm]
  exact Nat.div_add_mod v.toNat (2 ^ 16)

private theorem elfReadLE_u64 (v : UInt64) :
    elfReadLE (rbPushU64LE ByteArray.empty v) 0 8 = v.toNat := by
  have hSplit : rbPushU64LE ByteArray.empty v =
      rbPushU32LE ByteArray.empty v.toUInt32 ++ rbPushU32LE ByteArray.empty (v >>> 32).toUInt32 := by
    simp only [rbPushU64LE]
    rw [rbPushU32LE_eq_app]
  rw [hSplit, show (8 : Nat) = 4 + 4 from rfl, elfReadLE_add, Nat.zero_add]
  have hSz : (rbPushU32LE ByteArray.empty v.toUInt32).size = 4 := by
    simp only [rbPushU32LE, ByteArray.size_push, ByteArray.size_empty]
  have hR : elfReadLE (rbPushU32LE ByteArray.empty v.toUInt32 ++
      rbPushU32LE ByteArray.empty (v >>> 32).toUInt32) 4 4 =
      elfReadLE (rbPushU32LE ByteArray.empty (v >>> 32).toUInt32) 0 4 := by
    simpa only [hSz, Nat.add_zero] using
      elfReadLE_append_right (a := rbPushU32LE ByteArray.empty v.toUInt32)
        (b := rbPushU32LE ByteArray.empty (v >>> 32).toUInt32) (off := 0) (count := 4)
  rw [elfReadLE_append_left (by omega), hR, elfReadLE_u32, elfReadLE_u32]
  have hv : v.toNat < 2 ^ 64 := v.toNat_lt
  have hLo : v.toUInt32.toNat = v.toNat % 2 ^ 32 := UInt64.toNat_toUInt32 v
  have hHi : (v >>> 32).toUInt32.toNat = v.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  have hp4 : (256 : Nat) ^ 4 = 2 ^ 32 := rfl
  have hdm := Nat.div_add_mod v.toNat (2 ^ 32)
  rw [hLo, hHi, hp4]
  omega

private theorem elfReadLE_push_u16 (a c : ByteArray) (v : UInt16) :
    elfReadLE (rbPushU16LE a v ++ c) a.size 2 = v.toNat := by
  have hSz : (rbPushU16LE ByteArray.empty v).size = 2 := by
    simp only [rbPushU16LE, ByteArray.size_push, ByteArray.size_empty]
  rw [rbPushU16LE_eq_app, show a.size = a.size + 0 from rfl, elfReadLE_mid (by omega)]
  exact elfReadLE_u16 v

private theorem elfReadLE_push_u32 (a c : ByteArray) (v : UInt32) :
    elfReadLE (rbPushU32LE a v ++ c) a.size 4 = v.toNat := by
  have hSz : (rbPushU32LE ByteArray.empty v).size = 4 := by
    simp only [rbPushU32LE, ByteArray.size_push, ByteArray.size_empty]
  rw [rbPushU32LE_eq_app, show a.size = a.size + 0 from rfl, elfReadLE_mid (by omega)]
  exact elfReadLE_u32 v

private theorem elfReadLE_push_u64 (a c : ByteArray) (v : UInt64) :
    elfReadLE (rbPushU64LE a v ++ c) a.size 8 = v.toNat := by
  have hSz : (rbPushU64LE ByteArray.empty v).size = 8 := by
    simp only [rbPushU64LE, rbPushU32LE, ByteArray.size_push, ByteArray.size_empty]
  rw [rbPushU64LE_eq_app, show a.size = a.size + 0 from rfl, elfReadLE_mid (by omega)]
  exact elfReadLE_u64 v

private theorem elfReadLE_push_u16_left {a : ByteArray} {v : UInt16} {off count : Nat}
    (h : off + count ≤ a.size) :
    elfReadLE (rbPushU16LE a v) off count = elfReadLE a off count := by
  rw [rbPushU16LE_eq_app, elfReadLE_append_left h]

private theorem elfReadLE_push_u32_left {a : ByteArray} {v : UInt32} {off count : Nat}
    (h : off + count ≤ a.size) :
    elfReadLE (rbPushU32LE a v) off count = elfReadLE a off count := by
  rw [rbPushU32LE_eq_app, elfReadLE_append_left h]

private theorem elfReadLE_push_u64_left {a : ByteArray} {v : UInt64} {off count : Nat}
    (h : off + count ≤ a.size) :
    elfReadLE (rbPushU64LE a v) off count = elfReadLE a off count := by
  rw [rbPushU64LE_eq_app, elfReadLE_append_left h]

private theorem elfReadLE_push_u16_le {a : ByteArray} {v : UInt16} {off count sz : Nat}
    (hSz : a.size = sz) (h : off + count ≤ sz) :
    elfReadLE (rbPushU16LE a v) off count = elfReadLE a off count :=
  elfReadLE_push_u16_left (hSz ▸ h)

private theorem elfReadLE_push_u32_le {a : ByteArray} {v : UInt32} {off count sz : Nat}
    (hSz : a.size = sz) (h : off + count ≤ sz) :
    elfReadLE (rbPushU32LE a v) off count = elfReadLE a off count :=
  elfReadLE_push_u32_left (hSz ▸ h)

private theorem elfReadLE_push_u64_le {a : ByteArray} {v : UInt64} {off count sz : Nat}
    (hSz : a.size = sz) (h : off + count ≤ sz) :
    elfReadLE (rbPushU64LE a v) off count = elfReadLE a off count :=
  elfReadLE_push_u64_left (hSz ▸ h)

private theorem rbPushU16LE_size (b : ByteArray) (v : UInt16) : (rbPushU16LE b v).size = b.size + 2 := by
  simp only [rbPushU16LE, ByteArray.size_push]

private theorem rbPushU32LE_size (b : ByteArray) (v : UInt32) : (rbPushU32LE b v).size = b.size + 4 := by
  simp only [rbPushU32LE, ByteArray.size_push]

private theorem rbPushU64LE_size (b : ByteArray) (v : UInt64) : (rbPushU64LE b v).size = b.size + 8 := by
  simp only [rbPushU64LE, rbPushU32LE_size]

private theorem elfReadLE_push_u16_at {a : ByteArray} {v : UInt16} {sz : Nat} (hSz : a.size = sz) :
    elfReadLE (rbPushU16LE a v) sz 2 = v.toNat := by
  rw [← hSz, ← ba_app_empty (rbPushU16LE a v)]
  exact elfReadLE_push_u16 a ByteArray.empty v

private theorem elfReadLE_push_u32_at {a : ByteArray} {v : UInt32} {sz : Nat} (hSz : a.size = sz) :
    elfReadLE (rbPushU32LE a v) sz 4 = v.toNat := by
  rw [← hSz, ← ba_app_empty (rbPushU32LE a v)]
  exact elfReadLE_push_u32 a ByteArray.empty v

private theorem elfReadLE_push_u64_at {a : ByteArray} {v : UInt64} {sz : Nat} (hSz : a.size = sz) :
    elfReadLE (rbPushU64LE a v) sz 8 = v.toNat := by
  rw [← hSz, ← ba_app_empty (rbPushU64LE a v)]
  exact elfReadLE_push_u64 a ByteArray.empty v

private theorem elfReadLE_ehdr_fields (b0 : ByteArray) (s0 : b0.size = 16)
    (hId0 : elfReadLE b0 0 8 = 0x00010102464c457f) (hId8 : elfReadLE b0 8 8 = 0)
    (shoff : UInt64) (phnum shnum shstrndx : UInt16) :
    let e := rbPushU16LE (rbPushU16LE (rbPushU16LE (rbPushU16LE (rbPushU16LE (rbPushU16LE
      (rbPushU32LE (rbPushU64LE (rbPushU64LE (rbPushU64LE (rbPushU32LE (rbPushU16LE
        (rbPushU16LE b0 3) 247) 1) 0x100000000) 64) shoff) 3) 64) 56) phnum) 64) shnum) shstrndx
    elfReadLE e 0 8 = 0x00010102464c457f ∧ elfReadLE e 8 8 = 0 ∧
    elfReadLE e 16 2 = 3 ∧ elfReadLE e 18 2 = 247 ∧ elfReadLE e 20 4 = 1 ∧
    elfReadLE e 24 8 = 0x100000000 ∧ elfReadLE e 32 8 = 64 ∧ elfReadLE e 40 8 = shoff.toNat ∧
    elfReadLE e 48 4 = 3 ∧ elfReadLE e 52 2 = 64 ∧ elfReadLE e 54 2 = 56 ∧
    elfReadLE e 56 2 = phnum.toNat ∧ elfReadLE e 58 2 = 64 ∧
    elfReadLE e 60 2 = shnum.toNat ∧ elfReadLE e 62 2 = shstrndx.toNat := by
  dsimp only
  let b1 := rbPushU16LE b0 3
  let b2 := rbPushU16LE b1 247
  let b3 := rbPushU32LE b2 1
  let b4 := rbPushU64LE b3 0x100000000
  let b5 := rbPushU64LE b4 64
  let b6 := rbPushU64LE b5 shoff
  let b7 := rbPushU32LE b6 3
  let b8 := rbPushU16LE b7 64
  let b9 := rbPushU16LE b8 56
  let b10 := rbPushU16LE b9 phnum
  let b11 := rbPushU16LE b10 64
  let b12 := rbPushU16LE b11 shnum
  have s1 : b1.size = 18 := by rw [rbPushU16LE_size, s0]
  have s2 : b2.size = 20 := by rw [rbPushU16LE_size, s1]
  have s3 : b3.size = 24 := by rw [rbPushU32LE_size, s2]
  have s4 : b4.size = 32 := by rw [rbPushU64LE_size, s3]
  have s5 : b5.size = 40 := by rw [rbPushU64LE_size, s4]
  have s6 : b6.size = 48 := by rw [rbPushU64LE_size, s5]
  have s7 : b7.size = 52 := by rw [rbPushU32LE_size, s6]
  have s8 : b8.size = 54 := by rw [rbPushU16LE_size, s7]
  have s9 : b9.size = 56 := by rw [rbPushU16LE_size, s8]
  have s10 : b10.size = 58 := by rw [rbPushU16LE_size, s9]
  have s11 : b11.size = 60 := by rw [rbPushU16LE_size, s10]
  have s12 : b12.size = 62 := by rw [rbPushU16LE_size, s11]
  have drop : ∀ {off cnt : Nat}, off + cnt ≤ 40 →
      elfReadLE (rbPushU16LE b12 shstrndx) off cnt = elfReadLE b5 off cnt := fun {off cnt} h => by
    rw [elfReadLE_push_u16_le s12 (by omega), elfReadLE_push_u16_le s11 (by omega),
      elfReadLE_push_u16_le s10 (by omega), elfReadLE_push_u16_le s9 (by omega),
      elfReadLE_push_u16_le s8 (by omega), elfReadLE_push_u16_le s7 (by omega),
      elfReadLE_push_u32_le s6 (by omega), elfReadLE_push_u64_le s5 (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [drop (by decide), elfReadLE_push_u64_le s4 (by decide), elfReadLE_push_u64_le s3 (by decide),
      elfReadLE_push_u32_le s2 (by decide), elfReadLE_push_u16_le s1 (by decide),
      elfReadLE_push_u16_le s0 (by decide)]
    exact hId0
  · rw [drop (by decide), elfReadLE_push_u64_le s4 (by decide), elfReadLE_push_u64_le s3 (by decide),
      elfReadLE_push_u32_le s2 (by decide), elfReadLE_push_u16_le s1 (by decide),
      elfReadLE_push_u16_le s0 (by decide)]
    exact hId8
  · rw [drop (by decide), elfReadLE_push_u64_le s4 (by decide), elfReadLE_push_u64_le s3 (by decide),
      elfReadLE_push_u32_le s2 (by decide), elfReadLE_push_u16_le s1 (by decide), elfReadLE_push_u16_at s0]
    rfl
  · rw [drop (by decide), elfReadLE_push_u64_le s4 (by decide), elfReadLE_push_u64_le s3 (by decide),
      elfReadLE_push_u32_le s2 (by decide), elfReadLE_push_u16_at s1]
    rfl
  · rw [drop (by decide), elfReadLE_push_u64_le s4 (by decide), elfReadLE_push_u64_le s3 (by decide),
      elfReadLE_push_u32_at s2]
    rfl
  · rw [drop (by decide), elfReadLE_push_u64_le s4 (by decide), elfReadLE_push_u64_at s3]
    rfl
  · rw [drop (by decide), elfReadLE_push_u64_at s4]
    rfl
  · rw [elfReadLE_push_u16_le s12 (by decide), elfReadLE_push_u16_le s11 (by decide),
      elfReadLE_push_u16_le s10 (by decide), elfReadLE_push_u16_le s9 (by decide),
      elfReadLE_push_u16_le s8 (by decide), elfReadLE_push_u16_le s7 (by decide),
      elfReadLE_push_u32_le s6 (by decide)]
    exact elfReadLE_push_u64_at s5
  · rw [elfReadLE_push_u16_le s12 (by decide), elfReadLE_push_u16_le s11 (by decide),
      elfReadLE_push_u16_le s10 (by decide), elfReadLE_push_u16_le s9 (by decide),
      elfReadLE_push_u16_le s8 (by decide), elfReadLE_push_u16_le s7 (by decide), elfReadLE_push_u32_at s6]
    rfl
  · rw [elfReadLE_push_u16_le s12 (by decide), elfReadLE_push_u16_le s11 (by decide),
      elfReadLE_push_u16_le s10 (by decide), elfReadLE_push_u16_le s9 (by decide),
      elfReadLE_push_u16_le s8 (by decide), elfReadLE_push_u16_at s7]
    rfl
  · rw [elfReadLE_push_u16_le s12 (by decide), elfReadLE_push_u16_le s11 (by decide),
      elfReadLE_push_u16_le s10 (by decide), elfReadLE_push_u16_le s9 (by decide), elfReadLE_push_u16_at s8]
    rfl
  · rw [elfReadLE_push_u16_le s12 (by decide), elfReadLE_push_u16_le s11 (by decide),
      elfReadLE_push_u16_le s10 (by decide)]
    exact elfReadLE_push_u16_at s9
  · rw [elfReadLE_push_u16_le s12 (by decide), elfReadLE_push_u16_le s11 (by decide), elfReadLE_push_u16_at s10]
    rfl
  · rw [elfReadLE_push_u16_le s12 (by decide)]
    exact elfReadLE_push_u16_at s11
  · exact elfReadLE_push_u16_at s12

private theorem elfReadLE_ehdr (shoff : UInt64) (phnum shnum shstrndx : UInt16) :
    let e := rbPushEhdr ByteArray.empty 247 0x100000000 64 shoff 3 phnum shnum shstrndx
    elfReadLE e 0 8 = 0x00010102464c457f ∧
    elfReadLE e 8 8 = 0 ∧
    elfReadLE e 16 2 = 3 ∧
    elfReadLE e 18 2 = 247 ∧
    elfReadLE e 20 4 = 1 ∧
    elfReadLE e 24 8 = 0x100000000 ∧
    elfReadLE e 32 8 = 64 ∧
    elfReadLE e 40 8 = shoff.toNat ∧
    elfReadLE e 48 4 = 3 ∧
    elfReadLE e 52 2 = 64 ∧
    elfReadLE e 54 2 = 56 ∧
    elfReadLE e 56 2 = phnum.toNat ∧
    elfReadLE e 58 2 = 64 ∧
    elfReadLE e 60 2 = shnum.toNat ∧
    elfReadLE e 62 2 = shstrndx.toNat := by
  have hb0Eq : (ByteArray.empty
      |>.push 0x7f |>.push 0x45 |>.push 0x4c |>.push 0x46
      |>.push 2 |>.push 1 |>.push 1 |>.push 0
      |>.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0 |>.push 0) =
      ⟨#[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ := ByteArray.ext rfl
  have hId0 : elfReadLE ⟨#[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ 0 8 =
      0x00010102464c457f := by
    simp only [elfReadLE, List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    rfl
  have hId8 : elfReadLE ⟨#[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ 8 8 = 0 := by
    simp only [elfReadLE, List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    rfl
  dsimp only [rbPushEhdr]
  rw [hb0Eq]
  exact elfReadLE_ehdr_fields _ rfl hId0 hId8 shoff phnum shnum shstrndx

private theorem elfReadLE_phdr (pt pf : UInt32) (o va pa fs ms al : UInt64) :
    let p := rbPushPhdr ByteArray.empty pt pf o va pa fs ms al
    elfReadLE p 0 4 = pt.toNat ∧
    elfReadLE p 4 4 = pf.toNat ∧
    elfReadLE p 8 8 = o.toNat ∧
    elfReadLE p 16 8 = va.toNat ∧
    elfReadLE p 24 8 = pa.toNat ∧
    elfReadLE p 32 8 = fs.toNat ∧
    elfReadLE p 40 8 = ms.toNat ∧
    elfReadLE p 48 8 = al.toNat := by
  dsimp only [rbPushPhdr]
  let p1 := rbPushU32LE ByteArray.empty pt
  let p2 := rbPushU32LE p1 pf
  let p3 := rbPushU64LE p2 o
  let p4 := rbPushU64LE p3 va
  let p5 := rbPushU64LE p4 pa
  let p6 := rbPushU64LE p5 fs
  let p7 := rbPushU64LE p6 ms
  have s1 : p1.size = 4 := by rw [rbPushU32LE_size, ByteArray.size_empty]
  have s2 : p2.size = 8 := by rw [rbPushU32LE_size, s1]
  have s3 : p3.size = 16 := by rw [rbPushU64LE_size, s2]
  have s4 : p4.size = 24 := by rw [rbPushU64LE_size, s3]
  have s5 : p5.size = 32 := by rw [rbPushU64LE_size, s4]
  have s6 : p6.size = 40 := by rw [rbPushU64LE_size, s5]
  have s7 : p7.size = 48 := by rw [rbPushU64LE_size, s6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [elfReadLE_push_u64_le s7 (by decide), elfReadLE_push_u64_le s6 (by decide),
      elfReadLE_push_u64_le s5 (by decide), elfReadLE_push_u64_le s4 (by decide),
      elfReadLE_push_u64_le s3 (by decide), elfReadLE_push_u64_le s2 (by decide),
      elfReadLE_push_u32_le s1 (by decide)]
    exact elfReadLE_u32 pt
  · rw [elfReadLE_push_u64_le s7 (by decide), elfReadLE_push_u64_le s6 (by decide),
      elfReadLE_push_u64_le s5 (by decide), elfReadLE_push_u64_le s4 (by decide),
      elfReadLE_push_u64_le s3 (by decide), elfReadLE_push_u64_le s2 (by decide)]
    exact elfReadLE_push_u32_at s1
  · rw [elfReadLE_push_u64_le s7 (by decide), elfReadLE_push_u64_le s6 (by decide),
      elfReadLE_push_u64_le s5 (by decide), elfReadLE_push_u64_le s4 (by decide),
      elfReadLE_push_u64_le s3 (by decide)]
    exact elfReadLE_push_u64_at s2
  · rw [elfReadLE_push_u64_le s7 (by decide), elfReadLE_push_u64_le s6 (by decide),
      elfReadLE_push_u64_le s5 (by decide), elfReadLE_push_u64_le s4 (by decide)]
    exact elfReadLE_push_u64_at s3
  · rw [elfReadLE_push_u64_le s7 (by decide), elfReadLE_push_u64_le s6 (by decide),
      elfReadLE_push_u64_le s5 (by decide)]
    exact elfReadLE_push_u64_at s4
  · rw [elfReadLE_push_u64_le s7 (by decide), elfReadLE_push_u64_le s6 (by decide)]
    exact elfReadLE_push_u64_at s5
  · rw [elfReadLE_push_u64_le s7 (by decide)]
    exact elfReadLE_push_u64_at s6
  · exact elfReadLE_push_u64_at s7

private theorem elfReadLE_shdr (n t : UInt32) (f ad o s : UInt64) (l i : UInt32) (al es : UInt64) :
    let h := rbPushShdr ByteArray.empty n t f ad o s l i al es
    elfReadLE h 0 4 = n.toNat ∧
    elfReadLE h 4 4 = t.toNat ∧
    elfReadLE h 8 8 = f.toNat ∧
    elfReadLE h 16 8 = ad.toNat ∧
    elfReadLE h 24 8 = o.toNat ∧
    elfReadLE h 32 8 = s.toNat ∧
    elfReadLE h 48 8 = al.toNat := by
  dsimp only [rbPushShdr]
  let q1 := rbPushU32LE ByteArray.empty n
  let q2 := rbPushU32LE q1 t
  let q3 := rbPushU64LE q2 f
  let q4 := rbPushU64LE q3 ad
  let q5 := rbPushU64LE q4 o
  let q6 := rbPushU64LE q5 s
  let q7 := rbPushU32LE q6 l
  let q8 := rbPushU32LE q7 i
  let q9 := rbPushU64LE q8 al
  have s1 : q1.size = 4 := by rw [rbPushU32LE_size, ByteArray.size_empty]
  have s2 : q2.size = 8 := by rw [rbPushU32LE_size, s1]
  have s3 : q3.size = 16 := by rw [rbPushU64LE_size, s2]
  have s4 : q4.size = 24 := by rw [rbPushU64LE_size, s3]
  have s5 : q5.size = 32 := by rw [rbPushU64LE_size, s4]
  have s6 : q6.size = 40 := by rw [rbPushU64LE_size, s5]
  have s7 : q7.size = 44 := by rw [rbPushU32LE_size, s6]
  have s8 : q8.size = 48 := by rw [rbPushU32LE_size, s7]
  have s9 : q9.size = 56 := by rw [rbPushU64LE_size, s8]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [elfReadLE_push_u64_le s9 (by decide), elfReadLE_push_u64_le s8 (by decide),
      elfReadLE_push_u32_le s7 (by decide), elfReadLE_push_u32_le s6 (by decide),
      elfReadLE_push_u64_le s5 (by decide), elfReadLE_push_u64_le s4 (by decide),
      elfReadLE_push_u64_le s3 (by decide), elfReadLE_push_u64_le s2 (by decide),
      elfReadLE_push_u32_le s1 (by decide)]
    exact elfReadLE_u32 n
  · rw [elfReadLE_push_u64_le s9 (by decide), elfReadLE_push_u64_le s8 (by decide),
      elfReadLE_push_u32_le s7 (by decide), elfReadLE_push_u32_le s6 (by decide),
      elfReadLE_push_u64_le s5 (by decide), elfReadLE_push_u64_le s4 (by decide),
      elfReadLE_push_u64_le s3 (by decide), elfReadLE_push_u64_le s2 (by decide)]
    exact elfReadLE_push_u32_at s1
  · rw [elfReadLE_push_u64_le s9 (by decide), elfReadLE_push_u64_le s8 (by decide),
      elfReadLE_push_u32_le s7 (by decide), elfReadLE_push_u32_le s6 (by decide),
      elfReadLE_push_u64_le s5 (by decide), elfReadLE_push_u64_le s4 (by decide),
      elfReadLE_push_u64_le s3 (by decide)]
    exact elfReadLE_push_u64_at s2
  · rw [elfReadLE_push_u64_le s9 (by decide), elfReadLE_push_u64_le s8 (by decide),
      elfReadLE_push_u32_le s7 (by decide), elfReadLE_push_u32_le s6 (by decide),
      elfReadLE_push_u64_le s5 (by decide), elfReadLE_push_u64_le s4 (by decide)]
    exact elfReadLE_push_u64_at s3
  · rw [elfReadLE_push_u64_le s9 (by decide), elfReadLE_push_u64_le s8 (by decide),
      elfReadLE_push_u32_le s7 (by decide), elfReadLE_push_u32_le s6 (by decide),
      elfReadLE_push_u64_le s5 (by decide)]
    exact elfReadLE_push_u64_at s4
  · rw [elfReadLE_push_u64_le s9 (by decide), elfReadLE_push_u64_le s8 (by decide),
      elfReadLE_push_u32_le s7 (by decide), elfReadLE_push_u32_le s6 (by decide)]
    exact elfReadLE_push_u64_at s5
  · rw [elfReadLE_push_u64_le s9 (by decide)]
    exact elfReadLE_push_u64_at s8

private theorem replicate_zero_all (n : Nat) :
    (Array.replicate n (0 : UInt8)).all (· == 0) = true := by
  rw [Array.all_eq_true]
  intro i hi
  simp

private theorem rbRodataPadded_size {rodata : ByteArray} (hPos : 0 < rodata.size) :
    (rbRodataPadded rodata).size = (rodata.size + 15) / 8 * 8 := by
  have hGt : rodata.size > 0 := hPos
  have hRep : ∀ n : Nat, (ByteArray.mk (Array.replicate n 0)).size = n := fun _ => Array.size_replicate
  have hpSz : (ByteArray.mk (Array.replicate 8 0) ++ rodata).size = 8 + rodata.size := by
    rw [ByteArray.size_append, hRep 8]
  unfold rbRodataPadded
  simp only [hGt, ↓reduceIte, rbAlignUp, show ¬ (8 ≤ 1) by decide, hpSz]
  split
  · rw [ByteArray.size_append, hpSz, hRep]
    omega
  · rw [hpSz]
    omega

private theorem rbRodataPadded_decomp {rodata : ByteArray} (hPos : 0 < rodata.size) :
    rbRodataPadded rodata =
      ByteArray.mk (Array.replicate 8 0) ++ rodata ++
        ByteArray.mk (Array.replicate ((rodata.size + 15) / 8 * 8 - (8 + rodata.size)) 0) := by
  have hGt : rodata.size > 0 := hPos
  have hpSz : (ByteArray.mk (Array.replicate 8 0) ++ rodata).size = 8 + rodata.size := by
    rw [ByteArray.size_append]
    exact congrArg (· + rodata.size) Array.size_replicate
  unfold rbRodataPadded
  simp only [hGt, ↓reduceIte, rbAlignUp, show ¬ (8 ≤ 1) by decide, hpSz]
  have hEq : (8 + rodata.size + 8 - 1) / 8 * 8 = (rodata.size + 15) / 8 * 8 := by omega
  rw [hEq]
  split
  · rfl
  · rename_i hGe
    have hZ : (rodata.size + 15) / 8 * 8 - (8 + rodata.size) = 0 := by omega
    rw [hZ]
    exact (ba_app_empty _).symm

private theorem verify_hasRo_core (elf text rodata : ByteArray) (tables : Array RodataTable)
    (roSize textOff textEnd shoff : Nat)
    (hTables : tables.toList.all (checkRodataTable rodata.size) = true)
    (hRoPos : 0 < rodata.size) (hTextPos : 0 < text.size) (hTextAlign : text.size % 8 = 0)
    (hRoSizeEq : roSize = (rodata.size + 15) / 8 * 8)
    (hTextOffEq : textOff = 176 + roSize)
    (hTextEndEq : textEnd = textOff + text.size)
    (hShoffEq : shoff = textEnd + 32)
    (hElfSz : elf.size = shoff + 256)
    (hEh : elfReadLE elf 0 8 = 0x00010102464c457f ∧ elfReadLE elf 8 8 = 0 ∧
      elfReadLE elf 16 2 = 3 ∧ elfReadLE elf 18 2 = 247 ∧ elfReadLE elf 20 4 = 1 ∧
      elfReadLE elf 24 8 = 0x100000000 ∧ elfReadLE elf 32 8 = 64 ∧ elfReadLE elf 40 8 = shoff ∧
      elfReadLE elf 48 4 = 3 ∧ elfReadLE elf 52 2 = 64 ∧ elfReadLE elf 54 2 = 56 ∧
      elfReadLE elf 56 2 = 2 ∧ elfReadLE elf 58 2 = 64 ∧ elfReadLE elf 60 2 = 4 ∧
      elfReadLE elf 62 2 = 3)
    (hPR : elfReadLE elf 64 4 = 1 ∧ elfReadLE elf 68 4 = 4 ∧ elfReadLE elf 72 8 = 176 ∧
      elfReadLE elf 80 8 = 0 ∧ elfReadLE elf 88 8 = 0 ∧ elfReadLE elf 96 8 = roSize ∧
      elfReadLE elf 104 8 = roSize ∧ elfReadLE elf 112 8 = 8)
    (hPT : elfReadLE elf 120 4 = 1 ∧ elfReadLE elf 124 4 = 1 ∧ elfReadLE elf 128 8 = textOff ∧
      elfReadLE elf 136 8 = 0x100000000 ∧ elfReadLE elf 144 8 = 0x100000000 ∧
      elfReadLE elf 152 8 = text.size ∧ elfReadLE elf 160 8 = text.size ∧ elfReadLE elf 168 8 = 8)
    (hST : elfReadLE elf (shoff + 128) 4 = 9 ∧ elfReadLE elf (shoff + 128 + 4) 4 = 1 ∧
      elfReadLE elf (shoff + 128 + 8) 8 = 6 ∧ elfReadLE elf (shoff + 128 + 16) 8 = 0x100000000 ∧
      elfReadLE elf (shoff + 128 + 24) 8 = textOff ∧ elfReadLE elf (shoff + 128 + 32) 8 = text.size ∧
      elfReadLE elf (shoff + 128 + 48) 8 = 8)
    (hSS : elfReadLE elf (shoff + 192 + 4) 4 = 3 ∧ elfReadLE elf (shoff + 192 + 24) 8 = textEnd ∧
      elfReadLE elf (shoff + 192 + 32) 8 = 25)
    (hExtText : (elf.extract textOff textEnd).data = text.data)
    (hExtRo : (elf.extract 184 (184 + rodata.size)).data = rodata.data)
    (hExtRoPre : (elf.extract 176 184).data.all (· == 0) = true)
    (hExtRoSuf : (elf.extract (184 + rodata.size) textOff).data.all (· == 0) = true)
    (hExtName : (elf.extract (textEnd + 9) (textEnd + 9 + 6)).data = (".text".toUTF8.push 0).data) :
    verifyCertifiedElfBytes elf text rodata tables = .ok () := by
  have hRoNe : (rodata.size != 0) = true := by
    simp only [bne_iff_ne, ne_eq]
    omega
  have hShoffMod : shoff % 8 = 0 := by omega
  have hShoffGe : decide (shoff < 176) = false := decide_eq_false (by omega)
  have hElfLt : decide (shoff + 256 < 176) = false := decide_eq_false (by omega)
  have hTextNe0 : (text.size == 0) = false := beq_false_of_ne (by omega)
  have hTextGt : decide (textEnd > shoff) = false := decide_eq_false (by omega)
  have hEndLt : decide (textEnd < textEnd) = false := decide_eq_false (Nat.lt_irrefl _)
  have hStrEnd : decide (textEnd + 25 > shoff) = false := decide_eq_false (by omega)
  have hNameFit : decide (9 + 6 > 25) = false := by decide
  have hSub64 : shoff + 192 - 64 = shoff + 128 := by omega
  unfold verifyCertifiedElfBytes
  simp only [hTables, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hRoNe,
    hEh.2.2.2.2.2.2.2.1,
    show 64 + 56 * 2 = 176 from rfl, show 64 * 4 = 256 from rfl, show 4 - 1 = 3 from rfl,
    show 176 - 56 = 120 from rfl, show 176 + 8 = 184 from rfl, show 64 * 3 = 192 from rfl,
    hSub64, ← hRoSizeEq, ← hTextOffEq, ← hTextEndEq]
  simp only [show 64 + 4 = 68 from rfl, show 64 + 8 = 72 from rfl, show 64 + 16 = 80 from rfl,
    show 64 + 24 = 88 from rfl, show 64 + 32 = 96 from rfl, show 64 + 40 = 104 from rfl,
    show 64 + 48 = 112 from rfl, show 120 + 4 = 124 from rfl, show 120 + 8 = 128 from rfl,
    show 120 + 16 = 136 from rfl, show 120 + 24 = 144 from rfl, show 120 + 32 = 152 from rfl,
    show 120 + 40 = 160 from rfl, show 120 + 48 = 168 from rfl,
    hEh.1, hEh.2.1, hEh.2.2.1, hEh.2.2.2.1, hEh.2.2.2.2.1, hEh.2.2.2.2.2.1,
    hEh.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.2.2.1,
    hEh.2.2.2.2.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hEh.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hPR.1, hPR.2.1, hPR.2.2.1, hPR.2.2.2.1, hPR.2.2.2.2.1, hPR.2.2.2.2.2.1,
    hPR.2.2.2.2.2.2.1, hPR.2.2.2.2.2.2.2,
    hPT.1, hPT.2.1, hPT.2.2.1, hPT.2.2.2.1, hPT.2.2.2.2.1, hPT.2.2.2.2.2.1,
    hPT.2.2.2.2.2.2.1, hPT.2.2.2.2.2.2.2,
    hST.1, hST.2.1, hST.2.2.1, hST.2.2.2.1, hST.2.2.2.2.1, hST.2.2.2.2.2.1, hST.2.2.2.2.2.2,
    hSS.1, hSS.2.1, hSS.2.2,
    hElfSz, hElfLt, hShoffMod, hShoffGe, hTextNe0, hTextAlign, hTextGt, hEndLt, hStrEnd, hNameFit,
    hExtText, hExtRo, hExtRoPre, hExtRoSuf, hExtName,
    beq_self_eq_true, bne_self_eq_false, Bool.true_and, Bool.or_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]

private theorem verify_noRo_core (elf text rodata : ByteArray) (tables : Array RodataTable)
    (textEnd shoff : Nat)
    (hTables : tables.toList.all (checkRodataTable rodata.size) = true)
    (hRoZ : rodata.size = 0) (hTextPos : 0 < text.size) (hTextAlign : text.size % 8 = 0)
    (hTextEndEq : textEnd = 120 + text.size)
    (hShoffEq : shoff = textEnd + 24)
    (hElfSz : elf.size = shoff + 192)
    (hEh : elfReadLE elf 0 8 = 0x00010102464c457f ∧ elfReadLE elf 8 8 = 0 ∧
      elfReadLE elf 16 2 = 3 ∧ elfReadLE elf 18 2 = 247 ∧ elfReadLE elf 20 4 = 1 ∧
      elfReadLE elf 24 8 = 0x100000000 ∧ elfReadLE elf 32 8 = 64 ∧ elfReadLE elf 40 8 = shoff ∧
      elfReadLE elf 48 4 = 3 ∧ elfReadLE elf 52 2 = 64 ∧ elfReadLE elf 54 2 = 56 ∧
      elfReadLE elf 56 2 = 1 ∧ elfReadLE elf 58 2 = 64 ∧ elfReadLE elf 60 2 = 3 ∧
      elfReadLE elf 62 2 = 2)
    (hPT : elfReadLE elf 64 4 = 1 ∧ elfReadLE elf 68 4 = 1 ∧ elfReadLE elf 72 8 = 120 ∧
      elfReadLE elf 80 8 = 0x100000000 ∧ elfReadLE elf 88 8 = 0x100000000 ∧
      elfReadLE elf 96 8 = text.size ∧ elfReadLE elf 104 8 = text.size ∧ elfReadLE elf 112 8 = 8)
    (hST : elfReadLE elf (shoff + 64) 4 = 1 ∧ elfReadLE elf (shoff + 64 + 4) 4 = 1 ∧
      elfReadLE elf (shoff + 64 + 8) 8 = 6 ∧ elfReadLE elf (shoff + 64 + 16) 8 = 0x100000000 ∧
      elfReadLE elf (shoff + 64 + 24) 8 = 120 ∧ elfReadLE elf (shoff + 64 + 32) 8 = text.size ∧
      elfReadLE elf (shoff + 64 + 48) 8 = 8)
    (hSS : elfReadLE elf (shoff + 128 + 4) 4 = 3 ∧ elfReadLE elf (shoff + 128 + 24) 8 = textEnd ∧
      elfReadLE elf (shoff + 128 + 32) 8 = 17)
    (hExtText : (elf.extract 120 textEnd).data = text.data)
    (hExtName : (elf.extract (textEnd + 1) (textEnd + 1 + 6)).data = (".text".toUTF8.push 0).data) :
    verifyCertifiedElfBytes elf text rodata tables = .ok () := by
  have hRoNe : (rodata.size != 0) = false := by simp [hRoZ]
  have hShoffMod : shoff % 8 = 0 := by omega
  have hShoffGe : decide (shoff < 120) = false := decide_eq_false (by omega)
  have hElfLt : decide (shoff + 192 < 120) = false := decide_eq_false (by omega)
  have hTextNe0 : (text.size == 0) = false := beq_false_of_ne (by omega)
  have hTextGt : decide (textEnd > shoff) = false := decide_eq_false (by omega)
  have hEndLt : decide (textEnd < textEnd) = false := decide_eq_false (Nat.lt_irrefl _)
  have hStrEnd : decide (textEnd + 17 > shoff) = false := decide_eq_false (by omega)
  have hNameFit : decide (1 + 6 > 17) = false := by decide
  have hSub64 : shoff + 128 - 64 = shoff + 64 := by omega
  unfold verifyCertifiedElfBytes
  simp only [hTables, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hRoNe,
    hEh.2.2.2.2.2.2.2.1,
    show 64 + 56 * 1 = 120 from rfl, show 64 * 3 = 192 from rfl, show 3 - 1 = 2 from rfl,
    show 120 - 56 = 64 from rfl, show 64 * 2 = 128 from rfl,
    hSub64, ← hTextEndEq]
  simp only [show 64 + 4 = 68 from rfl, show 64 + 8 = 72 from rfl, show 64 + 16 = 80 from rfl,
    show 64 + 24 = 88 from rfl, show 64 + 32 = 96 from rfl, show 64 + 40 = 104 from rfl,
    show 64 + 48 = 112 from rfl,
    hEh.1, hEh.2.1, hEh.2.2.1, hEh.2.2.2.1, hEh.2.2.2.2.1, hEh.2.2.2.2.2.1,
    hEh.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.2.2.1,
    hEh.2.2.2.2.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hEh.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hEh.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hPT.1, hPT.2.1, hPT.2.2.1, hPT.2.2.2.1, hPT.2.2.2.2.1, hPT.2.2.2.2.2.1,
    hPT.2.2.2.2.2.2.1, hPT.2.2.2.2.2.2.2,
    hST.1, hST.2.1, hST.2.2.1, hST.2.2.2.1, hST.2.2.2.2.1, hST.2.2.2.2.2.1, hST.2.2.2.2.2.2,
    hSS.1, hSS.2.1, hSS.2.2,
    hElfSz, hElfLt, hShoffMod, hShoffGe, hTextNe0, hTextAlign, hTextGt, hEndLt, hStrEnd, hNameFit,
    hExtText, hExtName,
    beq_self_eq_true, bne_self_eq_false, Bool.true_and, Bool.or_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]

/-- **Universal ELF Readback Theorem (`verifyCertifiedElfBytes_assembled`)**:
    Proves `verifyCertifiedElfBytes` ONCE for every non-empty 8-byte-aligned `.text` and arbitrary
    `.rodata` (within 64-bit ELF bounds), completely eliminating per-program kernel evaluation of
    `verifyCertifiedElfBytes` (`lean-svm#124` §1a / §2.5). -/
theorem verifyCertifiedElfBytes_assembled (rodata text : ByteArray)
    (tables : Array RodataTable := #[])
    (hTables : tables.toList.all (checkRodataTable rodata.size) = true)
    (hTextPos : 0 < text.size)
    (hTextAlign : text.size % 8 = 0)
    (hBound : rodata.size + text.size + 512 < 2 ^ 64) :
    verifyCertifiedElfBytes
      (elfHeaderPrefix rodata text.size ++ text ++ elfSectionSuffix rodata text.size)
      text rodata tables = .ok () := by
  have hModU64 : ∀ n : Nat, n < 2 ^ 64 → n.toUInt64.toNat = n := fun n hn => by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
  by_cases hRo : rodata.size > 0
  · let roSize := (rodata.size + 15) / 8 * 8
    let textOff := 176 + roSize
    let textEnd := textOff + text.size
    let shoff := textEnd + 32
    have hRoSz : (rbRodataPadded rodata).size = roSize := rbRodataPadded_size hRo
    have hAlignEnd : rbAlignUp textEnd 8 = textEnd := by
      simp only [rbAlignUp, show ¬ (8 ≤ 1) by decide, ↓reduceIte]
      omega
    have hAlignShoff : rbAlignUp (textEnd + 25) 8 = shoff := by
      simp only [rbAlignUp, show ¬ (8 ≤ 1) by decide, ↓reduceIte, shoff]
      omega
    have hPad1 : rbPadBytes textEnd (rbAlignUp textEnd 8) = ByteArray.empty := by
      simp only [hAlignEnd, rbPadBytes, Nat.lt_irrefl, ↓reduceIte]
    have hPad2 : rbPadBytes (textEnd + 25) (rbAlignUp (textEnd + 25) 8) =
        ByteArray.mk (Array.replicate 7 0) := by
      simp only [hAlignShoff, rbPadBytes, shoff, show textEnd + 25 < textEnd + 32 by omega, ↓reduceIte,
        show textEnd + 32 - (textEnd + 25) = 7 by omega]
    have hEh := elfReadLE_ehdr shoff.toUInt64 2 4 3
    have hPR := elfReadLE_phdr 1 4 176 0 0 roSize.toUInt64 roSize.toUInt64 8
    have hPT := elfReadLE_phdr 1 1 textOff.toUInt64 0x100000000 0x100000000
      text.size.toUInt64 text.size.toUInt64 8
    have hST := elfReadLE_shdr 9 1 6 0x100000000 textOff.toUInt64 text.size.toUInt64 0 0 8 0
    have hSS := elfReadLE_shdr 15 3 0 0 textEnd.toUInt64 (25 : Nat).toUInt64 0 0 1 0
    have hEhSz : (rbPushEhdr ByteArray.empty 247 0x100000000 64 shoff.toUInt64 3 2 4 3).size = 64 :=
      rbPushEhdr_size ByteArray.empty 247 0x100000000 64 shoff.toUInt64 3 2 4 3
    have hPhRoSz : (rbPushPhdr ByteArray.empty 1 4 176 0 0 roSize.toUInt64 roSize.toUInt64 8).size = 56 :=
      rbPushPhdr_size ByteArray.empty 1 4 176 0 0 roSize.toUInt64 roSize.toUInt64 8
    have hPhTxSz : (rbPushPhdr ByteArray.empty 1 1 textOff.toUInt64 0x100000000 0x100000000
        text.size.toUInt64 text.size.toUInt64 8).size = 56 :=
      rbPushPhdr_size ByteArray.empty 1 1 textOff.toUInt64 0x100000000 0x100000000
        text.size.toUInt64 text.size.toUInt64 8
    have hSh0Sz : (rbPushShdr ByteArray.empty 0 0 0 0 0 0 0 0 0 0).size = 64 :=
      rbPushShdr_size ByteArray.empty 0 0 0 0 0 0 0 0 0 0
    have hShRoSz : (rbPushShdr ByteArray.empty 1 1 2 0 176 roSize.toUInt64 0 0 8 0).size = 64 :=
      rbPushShdr_size ByteArray.empty 1 1 2 0 176 roSize.toUInt64 0 0 8 0
    have hShTxSz : (rbPushShdr ByteArray.empty 9 1 6 0x100000000 textOff.toUInt64 text.size.toUInt64
        0 0 8 0).size = 64 :=
      rbPushShdr_size ByteArray.empty 9 1 6 0x100000000 textOff.toUInt64 text.size.toUInt64 0 0 8 0
    have hShStrSz : (rbPushShdr ByteArray.empty 15 3 0 0 textEnd.toUInt64 (25 : Nat).toUInt64
        0 0 1 0).size = 64 :=
      rbPushShdr_size ByteArray.empty 15 3 0 0 textEnd.toUInt64 (25 : Nat).toUInt64 0 0 1 0
    have hPreEq : elfHeaderPrefix rodata text.size =
        rbPushEhdr ByteArray.empty 247 0x100000000 64 shoff.toUInt64 3 2 4 3 ++
        rbPushPhdr ByteArray.empty 1 4 176 0 0 roSize.toUInt64 roSize.toUInt64 8 ++
        rbPushPhdr ByteArray.empty 1 1 textOff.toUInt64 0x100000000 0x100000000
          text.size.toUInt64 text.size.toUInt64 8 ++ rbRodataPadded rodata := by
      have hShStrLen : (rbShstrtabBytes true).size = 25 := rfl
      unfold elfHeaderPrefix
      simp only [hRo, decide_true, ↓reduceIte, hRoSz, hShStrLen]
      rw [show 176 + roSize + text.size = textEnd from rfl, hAlignEnd, hAlignShoff,
        rbPushPhdr_eq_app, rbPushPhdr_eq_app]
    have hSufEq : elfSectionSuffix rodata text.size =
        rbShstrtabBytes true ++ ByteArray.mk (Array.replicate 7 0) ++
        rbPushShdr ByteArray.empty 0 0 0 0 0 0 0 0 0 0 ++
        rbPushShdr ByteArray.empty 1 1 2 0 176 roSize.toUInt64 0 0 8 0 ++
        rbPushShdr ByteArray.empty 9 1 6 0x100000000 textOff.toUInt64 text.size.toUInt64 0 0 8 0 ++
        rbPushShdr ByteArray.empty 15 3 0 0 textEnd.toUInt64 (25 : Nat).toUInt64 0 0 1 0 := by
      have hShStrLen : (rbShstrtabBytes true).size = 25 := rfl
      unfold elfSectionSuffix
      simp only [hRo, decide_true, ↓reduceIte, hRoSz, hShStrLen]
      rw [show 176 + roSize + text.size = textEnd from rfl, hPad1, ba_empty_app, hAlignEnd, hPad2,
        rbPushShdr_eq_app, rbPushShdr_eq_app, rbPushShdr_eq_app, rbPushShdr_eq_app]
    have hShstrSz : (rbShstrtabBytes true).size = 25 := rfl
    have hPad7Sz : (ByteArray.mk (Array.replicate 7 0)).size = 7 := rfl
    have hRoDec := rbRodataPadded_decomp hRo
    generalize rbPushEhdr ByteArray.empty 247 0x100000000 64 shoff.toUInt64 3 2 4 3 = ehdr at hEh hEhSz hPreEq
    generalize rbPushPhdr ByteArray.empty 1 4 176 0 0 roSize.toUInt64 roSize.toUInt64 8 = phRo at hPR hPhRoSz hPreEq
    generalize rbPushPhdr ByteArray.empty 1 1 textOff.toUInt64 0x100000000 0x100000000
        text.size.toUInt64 text.size.toUInt64 8 = phTx at hPT hPhTxSz hPreEq
    generalize rbPushShdr ByteArray.empty 0 0 0 0 0 0 0 0 0 0 = sh0 at hSh0Sz hSufEq
    generalize rbPushShdr ByteArray.empty 1 1 2 0 176 roSize.toUInt64 0 0 8 0 = shRo at hShRoSz hSufEq
    generalize rbPushShdr ByteArray.empty 9 1 6 0x100000000 textOff.toUInt64 text.size.toUInt64
        0 0 8 0 = shTx at hST hShTxSz hSufEq
    generalize rbPushShdr ByteArray.empty 15 3 0 0 textEnd.toUInt64 (25 : Nat).toUInt64
        0 0 1 0 = shStr at hSS hShStrSz hSufEq
    generalize rbRodataPadded rodata = roPad at hRoSz hPreEq hRoDec
    generalize elfHeaderPrefix rodata text.size = pre at hPreEq ⊢
    generalize elfSectionSuffix rodata text.size = suf at hSufEq ⊢
    have hPreSz : pre.size = textOff := by
      rw [hPreEq]
      simp only [ByteArray.size_append, hEhSz, hPhRoSz, hPhTxSz, hRoSz, textOff]
    have hSufSz : suf.size = 288 := by
      rw [hSufEq]
      simp only [ByteArray.size_append, hShstrSz, hPad7Sz, hSh0Sz, hShRoSz, hShTxSz, hShStrSz]
    have hElfSz : (pre ++ text ++ suf).size = shoff + 256 := by
      simp only [ByteArray.size_append, hPreSz, hSufSz, shoff, textEnd]
    have hReadEhdr : ∀ off cnt, off + cnt ≤ 64 →
        elfReadLE (pre ++ text ++ suf) off cnt = elfReadLE ehdr off cnt := fun off cnt hc => by
      have hDec : pre ++ text ++ suf = ehdr ++ (phRo ++ phTx ++ roPad ++ text ++ suf) := by
        simp only [hPreEq, ba_app_assoc]
      rw [hDec, elfReadLE_append_left (by omega)]
    have hReadPhRo : ∀ off cnt, off + cnt ≤ 56 →
        elfReadLE (pre ++ text ++ suf) (64 + off) cnt = elfReadLE phRo off cnt := fun off cnt hc => by
      have hDec : pre ++ text ++ suf = ehdr ++ phRo ++ (phTx ++ roPad ++ text ++ suf) := by
        simp only [hPreEq, ba_app_assoc]
      rw [hDec, ← hEhSz, elfReadLE_mid (by omega)]
    have hReadPhTx : ∀ off cnt, off + cnt ≤ 56 →
        elfReadLE (pre ++ text ++ suf) (120 + off) cnt = elfReadLE phTx off cnt := fun off cnt hc => by
      have hDec : pre ++ text ++ suf = (ehdr ++ phRo) ++ phTx ++ (roPad ++ text ++ suf) := by
        simp only [hPreEq, ba_app_assoc]
      have hL : (ehdr ++ phRo).size = 120 := by simp [ByteArray.size_append, hEhSz, hPhRoSz]
      rw [hDec, ← hL, elfReadLE_mid (by omega)]
    have hReadShTx : ∀ off cnt, off + cnt ≤ 64 →
        elfReadLE (pre ++ text ++ suf) (shoff + 128 + off) cnt = elfReadLE shTx off cnt := fun off cnt hc => by
      let lhs := pre ++ text ++ rbShstrtabBytes true ++ ByteArray.mk (Array.replicate 7 0) ++ sh0 ++ shRo
      have hDec : pre ++ text ++ suf = lhs ++ shTx ++ shStr := by
        simp only [hSufEq, lhs, ba_app_assoc]
      have hL : lhs.size = shoff + 128 := by
        simp only [lhs, ByteArray.size_append, hPreSz, hShstrSz, hPad7Sz, hSh0Sz, hShRoSz, shoff, textEnd]
      rw [hDec, ← hL, elfReadLE_mid (by omega)]
    have hReadShStr : ∀ off cnt, off + cnt ≤ 64 →
        elfReadLE (pre ++ text ++ suf) (shoff + 192 + off) cnt = elfReadLE shStr off cnt := fun off cnt hc => by
      let lhs := pre ++ text ++ rbShstrtabBytes true ++ ByteArray.mk (Array.replicate 7 0) ++ sh0 ++ shRo ++ shTx
      have hDec : pre ++ text ++ suf = lhs ++ shStr := by
        simp only [hSufEq, lhs, ba_app_assoc]
      have hL : lhs.size = shoff + 192 := by
        simp only [lhs, ByteArray.size_append, hPreSz, hShstrSz, hPad7Sz, hSh0Sz, hShRoSz, hShTxSz, shoff, textEnd]
      rw [hDec, ← hL, elfReadLE_append_right]
    have hShoffNat : shoff.toUInt64.toNat = shoff := hModU64 shoff (by omega)
    have hRoSzNat : roSize.toUInt64.toNat = roSize := hModU64 roSize (by omega)
    have hTextOffNat : textOff.toUInt64.toNat = textOff := hModU64 textOff (by omega)
    have hTextSzNat : text.size.toUInt64.toNat = text.size := hModU64 text.size (by omega)
    have hTextEndNat : textEnd.toUInt64.toNat = textEnd := hModU64 textEnd (by omega)
    have hExtText : ((pre ++ text ++ suf).extract textOff textEnd).data = text.data := by
      have hEq : textOff + text.size = textEnd := rfl
      rw [← hEq, ← hPreSz]
      exact ba_extract_append_mid pre text suf
    let roZero8 := ByteArray.mk (Array.replicate 8 0)
    let roTail := ByteArray.mk (Array.replicate (roSize - (8 + rodata.size)) 0)
    have hRoZeroSz : roZero8.size = 8 := rfl
    have hRoTailSz : roTail.size = roSize - (8 + rodata.size) := Array.size_replicate
    have hPreHdrSz : (ehdr ++ phRo ++ phTx).size = 176 := by
      simp [ByteArray.size_append, hEhSz, hPhRoSz, hPhTxSz]
    have hExtRoPre : ((pre ++ text ++ suf).extract 176 184).data.all (· == 0) = true := by
      have hDec : pre ++ text ++ suf = (ehdr ++ phRo ++ phTx) ++ roZero8 ++ (rodata ++ roTail ++ text ++ suf) := by
        simp only [hPreEq, hRoDec, roZero8, roTail, roSize, ba_app_assoc]
      rw [hDec, show (184 : Nat) = 176 + 8 from rfl, ← hPreHdrSz, ← hRoZeroSz, ba_extract_append_mid]
      exact replicate_zero_all 8
    have hExtRo : ((pre ++ text ++ suf).extract 184 (184 + rodata.size)).data = rodata.data := by
      have hDec : pre ++ text ++ suf = (ehdr ++ phRo ++ phTx ++ roZero8) ++ rodata ++ (roTail ++ text ++ suf) := by
        simp only [hPreEq, hRoDec, roZero8, roTail, roSize, ba_app_assoc]
      have hL : (ehdr ++ phRo ++ phTx ++ roZero8).size = 184 := by
        simp [ByteArray.size_append, hPreHdrSz, hRoZeroSz]
      rw [hDec, ← hL]
      exact ba_extract_append_mid _ _ _
    have hExtRoSuf : ((pre ++ text ++ suf).extract (184 + rodata.size) textOff).data.all (· == 0) = true := by
      have hDec : pre ++ text ++ suf = (ehdr ++ phRo ++ phTx ++ roZero8 ++ rodata) ++ roTail ++ (text ++ suf) := by
        simp only [hPreEq, hRoDec, roZero8, roTail, roSize, ba_app_assoc]
      have hL : (ehdr ++ phRo ++ phTx ++ roZero8 ++ rodata).size = 184 + rodata.size := by
        simp [ByteArray.size_append, hPreHdrSz, hRoZeroSz]
      have hEnd : (ehdr ++ phRo ++ phTx ++ roZero8 ++ rodata).size + roTail.size = textOff := by
        rw [hL, hRoTailSz]
        omega
      rw [hDec, ← hEnd, ← hL, ba_extract_append_mid]
      exact replicate_zero_all _
    have hExtName : ((pre ++ text ++ suf).extract (textEnd + 9) (textEnd + 9 + 6)).data =
        (".text".toUTF8.push 0).data := by
      let shPre : ByteArray := ⟨#[0, 46, 114, 111, 100, 97, 116, 97, 0]⟩
      let shMid : ByteArray := ⟨#[46, 116, 101, 120, 116, 0]⟩
      let shPost : ByteArray := ⟨#[46, 115, 104, 115, 116, 114, 116, 97, 98, 0]⟩
      have hShDec : rbShstrtabBytes true = shPre ++ shMid ++ shPost := ByteArray.ext (by decide)
      have hDec : pre ++ text ++ suf = (pre ++ text ++ shPre) ++ shMid ++
          (shPost ++ ByteArray.mk (Array.replicate 7 0) ++ sh0 ++ shRo ++ shTx ++ shStr) := by
        simp only [hSufEq, hShDec, ba_app_assoc]
      have hShPreSz : shPre.size = 9 := rfl
      have hL : (pre ++ text ++ shPre).size = textEnd + 9 := by
        simp only [ByteArray.size_append, hPreSz, textEnd, hShPreSz]
      have hM : shMid.size = 6 := rfl
      rw [hDec, ← hM, ← hL, ba_extract_append_mid]
      rfl
    refine verify_hasRo_core (pre ++ text ++ suf) text rodata tables roSize textOff textEnd shoff
      hTables hRo hTextPos hTextAlign rfl rfl rfl rfl hElfSz
      ⟨(hReadEhdr 0 8 (by decide)).trans hEh.1,
       (hReadEhdr 8 8 (by decide)).trans hEh.2.1,
       (hReadEhdr 16 2 (by decide)).trans hEh.2.2.1,
       (hReadEhdr 18 2 (by decide)).trans hEh.2.2.2.1,
       (hReadEhdr 20 4 (by decide)).trans hEh.2.2.2.2.1,
       (hReadEhdr 24 8 (by decide)).trans hEh.2.2.2.2.2.1,
       (hReadEhdr 32 8 (by decide)).trans hEh.2.2.2.2.2.2.1,
       (hReadEhdr 40 8 (by decide)).trans (hEh.2.2.2.2.2.2.2.1.trans hShoffNat),
       (hReadEhdr 48 4 (by decide)).trans hEh.2.2.2.2.2.2.2.2.1,
       (hReadEhdr 52 2 (by decide)).trans hEh.2.2.2.2.2.2.2.2.2.1,
       (hReadEhdr 54 2 (by decide)).trans hEh.2.2.2.2.2.2.2.2.2.2.1,
       (hReadEhdr 56 2 (by decide)).trans hEh.2.2.2.2.2.2.2.2.2.2.2.1,
       (hReadEhdr 58 2 (by decide)).trans hEh.2.2.2.2.2.2.2.2.2.2.2.2.1,
       (hReadEhdr 60 2 (by decide)).trans hEh.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       (hReadEhdr 62 2 (by decide)).trans hEh.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      ⟨(hReadPhRo 0 4 (by decide)).trans hPR.1,
       (hReadPhRo 4 4 (by decide)).trans hPR.2.1,
       (hReadPhRo 8 8 (by decide)).trans hPR.2.2.1,
       (hReadPhRo 16 8 (by decide)).trans hPR.2.2.2.1,
       (hReadPhRo 24 8 (by decide)).trans hPR.2.2.2.2.1,
       (hReadPhRo 32 8 (by decide)).trans (hPR.2.2.2.2.2.1.trans hRoSzNat),
       (hReadPhRo 40 8 (by decide)).trans (hPR.2.2.2.2.2.2.1.trans hRoSzNat),
       (hReadPhRo 48 8 (by decide)).trans hPR.2.2.2.2.2.2.2⟩
      ⟨(hReadPhTx 0 4 (by decide)).trans hPT.1,
       (hReadPhTx 4 4 (by decide)).trans hPT.2.1,
       (hReadPhTx 8 8 (by decide)).trans (hPT.2.2.1.trans hTextOffNat),
       (hReadPhTx 16 8 (by decide)).trans hPT.2.2.2.1,
       (hReadPhTx 24 8 (by decide)).trans hPT.2.2.2.2.1,
       (hReadPhTx 32 8 (by decide)).trans (hPT.2.2.2.2.2.1.trans hTextSzNat),
       (hReadPhTx 40 8 (by decide)).trans (hPT.2.2.2.2.2.2.1.trans hTextSzNat),
       (hReadPhTx 48 8 (by decide)).trans hPT.2.2.2.2.2.2.2⟩
      ⟨(hReadShTx 0 4 (by decide)).trans hST.1,
       (hReadShTx 4 4 (by decide)).trans hST.2.1,
       (hReadShTx 8 8 (by decide)).trans hST.2.2.1,
       (hReadShTx 16 8 (by decide)).trans hST.2.2.2.1,
       (hReadShTx 24 8 (by decide)).trans (hST.2.2.2.2.1.trans hTextOffNat),
       (hReadShTx 32 8 (by decide)).trans (hST.2.2.2.2.2.1.trans hTextSzNat),
       (hReadShTx 48 8 (by decide)).trans hST.2.2.2.2.2.2⟩
      ⟨(hReadShStr 4 4 (by decide)).trans hSS.2.1,
       (hReadShStr 24 8 (by decide)).trans (hSS.2.2.2.2.1.trans hTextEndNat),
       (hReadShStr 32 8 (by decide)).trans hSS.2.2.2.2.2.1⟩
      hExtText hExtRo hExtRoPre hExtRoSuf hExtName
  · have hRoZ : rodata.size = 0 := Nat.eq_zero_of_not_pos hRo
    let textEnd := 120 + text.size
    let shoff := textEnd + 24
    have hAlignEnd : rbAlignUp textEnd 8 = textEnd := by
      simp only [rbAlignUp, show ¬ (8 ≤ 1) by decide, ↓reduceIte, textEnd]
      omega
    have hAlignShoff : rbAlignUp (textEnd + 17) 8 = shoff := by
      simp only [rbAlignUp, show ¬ (8 ≤ 1) by decide, ↓reduceIte, shoff]
      omega
    have hPad1 : rbPadBytes textEnd (rbAlignUp textEnd 8) = ByteArray.empty := by
      simp only [hAlignEnd, rbPadBytes, Nat.lt_irrefl, ↓reduceIte]
    have hPad2 : rbPadBytes (textEnd + 17) (rbAlignUp (textEnd + 17) 8) =
        ByteArray.mk (Array.replicate 7 0) := by
      simp only [hAlignShoff, rbPadBytes, shoff, show textEnd + 17 < textEnd + 24 by omega, ↓reduceIte,
        show textEnd + 24 - (textEnd + 17) = 7 by omega]
    have hEh := elfReadLE_ehdr shoff.toUInt64 1 3 2
    have hPT := elfReadLE_phdr 1 1 (120 : Nat).toUInt64 0x100000000 0x100000000
      text.size.toUInt64 text.size.toUInt64 8
    have hST := elfReadLE_shdr 1 1 6 0x100000000 (120 : Nat).toUInt64 text.size.toUInt64 0 0 8 0
    have hSS := elfReadLE_shdr 7 3 0 0 textEnd.toUInt64 (17 : Nat).toUInt64 0 0 1 0
    have hEhSz : (rbPushEhdr ByteArray.empty 247 0x100000000 64 shoff.toUInt64 3 1 3 2).size = 64 :=
      rbPushEhdr_size ByteArray.empty 247 0x100000000 64 shoff.toUInt64 3 1 3 2
    have hPhTxSz : (rbPushPhdr ByteArray.empty 1 1 (120 : Nat).toUInt64 0x100000000 0x100000000
        text.size.toUInt64 text.size.toUInt64 8).size = 56 :=
      rbPushPhdr_size ByteArray.empty 1 1 (120 : Nat).toUInt64 0x100000000 0x100000000
        text.size.toUInt64 text.size.toUInt64 8
    have hSh0Sz : (rbPushShdr ByteArray.empty 0 0 0 0 0 0 0 0 0 0).size = 64 :=
      rbPushShdr_size ByteArray.empty 0 0 0 0 0 0 0 0 0 0
    have hShTxSz : (rbPushShdr ByteArray.empty 1 1 6 0x100000000 (120 : Nat).toUInt64 text.size.toUInt64
        0 0 8 0).size = 64 :=
      rbPushShdr_size ByteArray.empty 1 1 6 0x100000000 (120 : Nat).toUInt64 text.size.toUInt64 0 0 8 0
    have hShStrSz : (rbPushShdr ByteArray.empty 7 3 0 0 textEnd.toUInt64 (17 : Nat).toUInt64
        0 0 1 0).size = 64 :=
      rbPushShdr_size ByteArray.empty 7 3 0 0 textEnd.toUInt64 (17 : Nat).toUInt64 0 0 1 0
    have hPreEq : elfHeaderPrefix rodata text.size =
        rbPushEhdr ByteArray.empty 247 0x100000000 64 shoff.toUInt64 3 1 3 2 ++
        rbPushPhdr ByteArray.empty 1 1 (120 : Nat).toUInt64 0x100000000 0x100000000
          text.size.toUInt64 text.size.toUInt64 8 := by
      have hShStrLen : (rbShstrtabBytes false).size = 17 := rfl
      unfold elfHeaderPrefix
      simp only [rbRodataPadded, hRo, decide_false, ↓reduceIte, ByteArray.size_empty, Nat.add_zero, hShStrLen]
      rw [show 120 + text.size = textEnd from rfl, hAlignEnd, hAlignShoff, rbPushPhdr_eq_app]
    have hSufEq : elfSectionSuffix rodata text.size =
        rbShstrtabBytes false ++ ByteArray.mk (Array.replicate 7 0) ++
        rbPushShdr ByteArray.empty 0 0 0 0 0 0 0 0 0 0 ++
        rbPushShdr ByteArray.empty 1 1 6 0x100000000 (120 : Nat).toUInt64 text.size.toUInt64 0 0 8 0 ++
        rbPushShdr ByteArray.empty 7 3 0 0 textEnd.toUInt64 (17 : Nat).toUInt64 0 0 1 0 := by
      have hShStrLen : (rbShstrtabBytes false).size = 17 := rfl
      unfold elfSectionSuffix
      simp only [rbRodataPadded, hRo, decide_false, ↓reduceIte, ByteArray.size_empty, Nat.add_zero, hShStrLen]
      rw [show 120 + text.size = textEnd from rfl, hPad1, ba_empty_app, hAlignEnd, hPad2,
        rbPushShdr_eq_app, rbPushShdr_eq_app, rbPushShdr_eq_app]
    have hShstrSz : (rbShstrtabBytes false).size = 17 := rfl
    have hPad7Sz : (ByteArray.mk (Array.replicate 7 0)).size = 7 := rfl
    generalize rbPushEhdr ByteArray.empty 247 0x100000000 64 shoff.toUInt64 3 1 3 2 = ehdr at hEh hEhSz hPreEq
    generalize rbPushPhdr ByteArray.empty 1 1 (120 : Nat).toUInt64 0x100000000 0x100000000
        text.size.toUInt64 text.size.toUInt64 8 = phTx at hPT hPhTxSz hPreEq
    generalize rbPushShdr ByteArray.empty 0 0 0 0 0 0 0 0 0 0 = sh0 at hSh0Sz hSufEq
    generalize rbPushShdr ByteArray.empty 1 1 6 0x100000000 (120 : Nat).toUInt64 text.size.toUInt64
        0 0 8 0 = shTx at hST hShTxSz hSufEq
    generalize rbPushShdr ByteArray.empty 7 3 0 0 textEnd.toUInt64 (17 : Nat).toUInt64
        0 0 1 0 = shStr at hSS hShStrSz hSufEq
    generalize elfHeaderPrefix rodata text.size = pre at hPreEq ⊢
    generalize elfSectionSuffix rodata text.size = suf at hSufEq ⊢
    have hPreSz : pre.size = 120 := by
      rw [hPreEq]
      simp only [ByteArray.size_append, hEhSz, hPhTxSz]
    have hSufSz : suf.size = 216 := by
      rw [hSufEq]
      simp only [ByteArray.size_append, hShstrSz, hPad7Sz, hSh0Sz, hShTxSz, hShStrSz]
    have hElfSz : (pre ++ text ++ suf).size = shoff + 192 := by
      simp only [ByteArray.size_append, hPreSz, hSufSz, shoff, textEnd]
    have hReadEhdr : ∀ off cnt, off + cnt ≤ 64 →
        elfReadLE (pre ++ text ++ suf) off cnt = elfReadLE ehdr off cnt := fun off cnt hc => by
      have hDec : pre ++ text ++ suf = ehdr ++ (phTx ++ text ++ suf) := by
        simp only [hPreEq, ba_app_assoc]
      rw [hDec, elfReadLE_append_left (by omega)]
    have hReadPhTx : ∀ off cnt, off + cnt ≤ 56 →
        elfReadLE (pre ++ text ++ suf) (64 + off) cnt = elfReadLE phTx off cnt := fun off cnt hc => by
      have hDec : pre ++ text ++ suf = ehdr ++ phTx ++ (text ++ suf) := by
        simp only [hPreEq, ba_app_assoc]
      rw [hDec, ← hEhSz, elfReadLE_mid (by omega)]
    have hReadShTx : ∀ off cnt, off + cnt ≤ 64 →
        elfReadLE (pre ++ text ++ suf) (shoff + 64 + off) cnt = elfReadLE shTx off cnt := fun off cnt hc => by
      let lhs := pre ++ text ++ rbShstrtabBytes false ++ ByteArray.mk (Array.replicate 7 0) ++ sh0
      have hDec : pre ++ text ++ suf = lhs ++ shTx ++ shStr := by
        simp only [hSufEq, lhs, ba_app_assoc]
      have hL : lhs.size = shoff + 64 := by
        simp only [lhs, ByteArray.size_append, hPreSz, hShstrSz, hPad7Sz, hSh0Sz, shoff, textEnd]
      rw [hDec, ← hL, elfReadLE_mid (by omega)]
    have hReadShStr : ∀ off cnt, off + cnt ≤ 64 →
        elfReadLE (pre ++ text ++ suf) (shoff + 128 + off) cnt = elfReadLE shStr off cnt := fun off cnt hc => by
      let lhs := pre ++ text ++ rbShstrtabBytes false ++ ByteArray.mk (Array.replicate 7 0) ++ sh0 ++ shTx
      have hDec : pre ++ text ++ suf = lhs ++ shStr := by
        simp only [hSufEq, lhs, ba_app_assoc]
      have hL : lhs.size = shoff + 128 := by
        simp only [lhs, ByteArray.size_append, hPreSz, hShstrSz, hPad7Sz, hSh0Sz, hShTxSz, shoff, textEnd]
      rw [hDec, ← hL, elfReadLE_append_right]
    have hShoffNat : shoff.toUInt64.toNat = shoff := hModU64 shoff (by omega)
    have hTextSzNat : text.size.toUInt64.toNat = text.size := hModU64 text.size (by omega)
    have hTextEndNat : textEnd.toUInt64.toNat = textEnd := hModU64 textEnd (by omega)
    have hExtText : ((pre ++ text ++ suf).extract 120 textEnd).data = text.data := by
      have hEq : 120 + text.size = textEnd := rfl
      rw [← hEq, ← hPreSz]
      exact ba_extract_append_mid pre text suf
    have hExtName : ((pre ++ text ++ suf).extract (textEnd + 1) (textEnd + 1 + 6)).data =
        (".text".toUTF8.push 0).data := by
      let shPre : ByteArray := ⟨#[0]⟩
      let shMid : ByteArray := ⟨#[46, 116, 101, 120, 116, 0]⟩
      let shPost : ByteArray := ⟨#[46, 115, 104, 115, 116, 114, 116, 97, 98, 0]⟩
      have hShDec : rbShstrtabBytes false = shPre ++ shMid ++ shPost := ByteArray.ext (by decide)
      have hDec : pre ++ text ++ suf = (pre ++ text ++ shPre) ++ shMid ++
          (shPost ++ ByteArray.mk (Array.replicate 7 0) ++ sh0 ++ shTx ++ shStr) := by
        simp only [hSufEq, hShDec, ba_app_assoc]
      have hShPreSz : shPre.size = 1 := rfl
      have hL : (pre ++ text ++ shPre).size = textEnd + 1 := by
        simp only [ByteArray.size_append, hPreSz, textEnd, hShPreSz]
      have hM : shMid.size = 6 := rfl
      rw [hDec, ← hM, ← hL, ba_extract_append_mid]
      rfl
    refine verify_noRo_core (pre ++ text ++ suf) text rodata tables textEnd shoff
      hTables hRoZ hTextPos hTextAlign rfl rfl hElfSz
      ⟨(hReadEhdr 0 8 (by decide)).trans hEh.1,
       (hReadEhdr 8 8 (by decide)).trans hEh.2.1,
       (hReadEhdr 16 2 (by decide)).trans hEh.2.2.1,
       (hReadEhdr 18 2 (by decide)).trans hEh.2.2.2.1,
       (hReadEhdr 20 4 (by decide)).trans hEh.2.2.2.2.1,
       (hReadEhdr 24 8 (by decide)).trans hEh.2.2.2.2.2.1,
       (hReadEhdr 32 8 (by decide)).trans hEh.2.2.2.2.2.2.1,
       (hReadEhdr 40 8 (by decide)).trans (hEh.2.2.2.2.2.2.2.1.trans hShoffNat),
       (hReadEhdr 48 4 (by decide)).trans hEh.2.2.2.2.2.2.2.2.1,
       (hReadEhdr 52 2 (by decide)).trans hEh.2.2.2.2.2.2.2.2.2.1,
       (hReadEhdr 54 2 (by decide)).trans hEh.2.2.2.2.2.2.2.2.2.2.1,
       (hReadEhdr 56 2 (by decide)).trans hEh.2.2.2.2.2.2.2.2.2.2.2.1,
       (hReadEhdr 58 2 (by decide)).trans hEh.2.2.2.2.2.2.2.2.2.2.2.2.1,
       (hReadEhdr 60 2 (by decide)).trans hEh.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       (hReadEhdr 62 2 (by decide)).trans hEh.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      ⟨(hReadPhTx 0 4 (by decide)).trans hPT.1,
       (hReadPhTx 4 4 (by decide)).trans hPT.2.1,
       (hReadPhTx 8 8 (by decide)).trans hPT.2.2.1,
       (hReadPhTx 16 8 (by decide)).trans hPT.2.2.2.1,
       (hReadPhTx 24 8 (by decide)).trans hPT.2.2.2.2.1,
       (hReadPhTx 32 8 (by decide)).trans (hPT.2.2.2.2.2.1.trans hTextSzNat),
       (hReadPhTx 40 8 (by decide)).trans (hPT.2.2.2.2.2.2.1.trans hTextSzNat),
       (hReadPhTx 48 8 (by decide)).trans hPT.2.2.2.2.2.2.2⟩
      ⟨(hReadShTx 0 4 (by decide)).trans hST.1,
       (hReadShTx 4 4 (by decide)).trans hST.2.1,
       (hReadShTx 8 8 (by decide)).trans hST.2.2.1,
       (hReadShTx 16 8 (by decide)).trans hST.2.2.2.1,
       (hReadShTx 24 8 (by decide)).trans hST.2.2.2.2.1,
       (hReadShTx 32 8 (by decide)).trans (hST.2.2.2.2.2.1.trans hTextSzNat),
       (hReadShTx 48 8 (by decide)).trans hST.2.2.2.2.2.2⟩
      ⟨(hReadShStr 4 4 (by decide)).trans hSS.2.1,
       (hReadShStr 24 8 (by decide)).trans (hSS.2.2.2.2.1.trans hTextEndNat),
       (hReadShStr 32 8 (by decide)).trans hSS.2.2.2.2.2.1⟩
      hExtText hExtName

end LeanSVM.Compiler
