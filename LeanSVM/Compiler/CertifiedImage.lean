import LeanSVM.Compiler.CertifiedEmission
import LeanSVM.Verify.Hygiene

/-!
# Step 29: Certified ELF images

Bind the shipped bytes to the certified instruction stream and constant pool. The existing
assembler resolves labels and rodata addresses. The existing ELF readback checks the strict
sBPF v3 header, entrypoint, load segments, padding, and named text section. Finally, equality
with the complete builder output fixes every byte, including the rodata section header and
string table that the load-segment readback alone does not fully constrain.

This certificate concerns the compiler's ELF profile. It does not assert acceptance by an
external loader or execution semantics. No second ELF parser is introduced here.
-/

namespace LeanSVM.Compiler.CertifiedElf

open CertifiedEmission

/-- Exact image correspondence for the compiler's strict ELF profile.

`text` binds the executable segment and named `.text` section to the assembled instructions,
with the same rodata base address used by certified compilation.
The readback also fixes `e_entry = 0x100000000`, segment offsets, permissions, sizes, and the
non-empty rodata pool at virtual address eight, surrounded by the required zero padding.
`serialized` fixes the entire section layout and every byte to the real ELF builder output,
including `.rodata` section metadata. These are equations about the existing implementations,
independent of the Boolean validator below.
-/
structure CertifiedImage (elfBytes : ByteArray) (insns : Array SBPF.Insn)
    (rodata : ByteArray) : Prop where
  /-- A successfully assembled stream whose bytes pass the ELF readback. -/
  text : ∃ asm, SBPF.assemble insns (if rodata.size > 0 then 8 else 0) rodata.size = .ok asm ∧
    verifyCertifiedElfBytes elfBytes asm.bytes rodata = .ok ()
  /-- The complete image, including section headers, is exactly the builder output. -/
  serialized : ∃ asm, SBPF.emitElf insns rodata = .ok (elfBytes, asm)

/-- Pure, fail-closed image validation. Full byte equality supplements the existing load-segment
readback with exact section metadata, without duplicating any ELF parsing or offset arithmetic.
The explicit assembly check also rejects instruction streams that cannot be encoded.
-/
def checkElfImage (elfBytes : ByteArray) (insns : Array SBPF.Insn) (rodata : ByteArray) : Bool :=
  match SBPF.assemble insns (if rodata.size > 0 then 8 else 0) rodata.size with
  | .error _ => false
  | .ok asm =>
    match verifyCertifiedElfBytes elfBytes asm.bytes rodata with
    | .error _ => false
    | .ok () =>
      match SBPF.emitElf insns rodata with
      | .error _ => false
      | .ok (expected, _) => expected.data == elfBytes.data

/-- Validate the artifacts actually shipped by certified compilation. Validity flags and cached
pre-peephole fields are not substitutes for reading and comparing the ELF bytes.
-/
def checkCertifiedImage (r : CertifiedCompileResult) : Bool :=
  checkElfImage r.elfBytes r.insns r.optProg.rodata

/-- Every accepted byte array has exact assembly, readback, and serialization witnesses. -/
theorem checkElfImage_sound (elf : ByteArray) (insns : Array SBPF.Insn) (rodata : ByteArray)
    (h : checkElfImage elf insns rodata = true) : CertifiedImage elf insns rodata := by
  unfold checkElfImage at h
  cases ha : SBPF.assemble insns (if rodata.size > 0 then 8 else 0) rodata.size with
  | error err =>
    simp [ha] at h
  | ok asm =>
    simp only [ha] at h
    cases hv : verifyCertifiedElfBytes elf asm.bytes rodata with
    | error err =>
      simp [hv] at h
    | ok u =>
      cases u
      simp only [hv] at h
      cases he : SBPF.emitElf insns rodata with
      | error err =>
        simp [he] at h
      | ok pair =>
        rcases pair with ⟨expected, builtText⟩
        simp only [he] at h
        have heq : expected = elf := ByteArray.ext (beq_iff_eq.mp h)
        subst expected
        exact ⟨⟨asm, ha, hv⟩, ⟨builtText, he⟩⟩

/-- Acceptance certifies the final bytes and instructions, with the optimized constant pool. -/
theorem checkCertifiedImage_sound (r : CertifiedCompileResult)
    (h : checkCertifiedImage r = true) : CertifiedImage r.elfBytes r.insns r.optProg.rodata := by
  exact checkElfImage_sound _ _ _ h

/-- The validator accepts every image with exact assembly, readback and serialization witnesses. -/
theorem CertifiedImage.check {elf : ByteArray} {insns : Array SBPF.Insn} {rodata : ByteArray}
    (h : CertifiedImage elf insns rodata) : checkElfImage elf insns rodata = true := by
  obtain ⟨⟨_, assembly, readback⟩, _, serialized⟩ := h
  simp only [checkElfImage, assembly, readback, serialized, beq_self_eq_true]

end LeanSVM.Compiler.CertifiedElf
