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

end LeanSVM.Compiler
