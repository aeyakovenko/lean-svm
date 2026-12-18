import LeanSVM.Compiler.CertifiedImage

namespace LeanSVM.Compiler.CertifiedElf
open CertifiedEmission

/-! ## Concrete kernel-checked non-vacuity and mutation witnesses

The fixture uses the real assembler and ELF builder, two executable instructions, and a
non-empty constant pool. With two program headers, the padded rodata segment starts at 176,
its actual payload starts at 184, and text starts at 192. The header's entrypoint starts at 24.
Each mutation replaces just one byte in this same emitted image.
-/

/-- Return seven from a concrete two-instruction program. -/
def witnessInsns : Array SBPF.Insn := #[.alu64Imm .mov .r0 7, .exit]

/-- Three concrete constants exercise prefix and suffix padding in the ELF rodata segment. -/
def witnessRodata : ByteArray := ⟨#[11, 22, 33]⟩

/-- Extract the actual builder result. The theorem below rules out the error fallback. -/
def witnessElf : ByteArray :=
  match SBPF.emitElf witnessInsns witnessRodata with
  | .ok (elf, _) => elf
  | .error _ => ByteArray.empty

/-- The fixture really is emitted by the ELF builder, with the expected instruction bytes. -/
theorem witness_emitted :
    SBPF.emitElf witnessInsns witnessRodata =
      .ok (witnessElf, {
        bytes := ⟨#[0xb7, 0, 0, 0, 7, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩
        insnCount := 2 }) := by
  rfl

/-- Acceptance is inhabited by a real emitted ELF with non-empty rodata. -/
theorem witness_passes : checkElfImage witnessElf witnessInsns witnessRodata = true := by
  decide +kernel

/-- A concrete exact image certificate, obtained through validator soundness. -/
theorem witness_certified : CertifiedImage witnessElf witnessInsns witnessRodata := by
  exact checkElfImage_sound _ _ _ witness_passes

/-- Change the immediate's low byte from seven to eight inside `.text`. -/
def witnessTextMutation : ByteArray := witnessElf.set! 196 8

/-- Change the first actual constant from eleven to twelve inside the rodata load segment. -/
def witnessRodataMutation : ByteArray := witnessElf.set! 184 12

/-- Change the low byte of `e_entry` from zero to eight. -/
def witnessEntryMutation : ByteArray := witnessElf.set! 24 8

/-- Check the fixture offsets against its actual bytes, rather than assuming them in the tests. -/
theorem witness_offsets :
    witnessElf[192]? = some 0xb7 ∧ witnessElf[196]? = some 7 ∧
    witnessElf[184]? = some 11 ∧ witnessElf[24]? = some 0 ∧
    witnessRodata.size = 3 := by
  decide +kernel

/-- Each replacement changes a byte in bounds and preserves the complete image length. -/
theorem witness_mutations_change_bytes :
    witnessTextMutation[196]? = some 8 ∧
    witnessRodataMutation[184]? = some 12 ∧
    witnessEntryMutation[24]? = some 8 ∧
    witnessTextMutation.size = witnessElf.size ∧
    witnessRodataMutation.size = witnessElf.size ∧
    witnessEntryMutation.size = witnessElf.size := by
  decide +kernel

/-- A one-byte text corruption is rejected against the original instruction array. -/
theorem witness_text_rejected :
    checkElfImage witnessTextMutation witnessInsns witnessRodata = false := by
  decide +kernel

/-- A one-byte rodata corruption is rejected against the original constant pool. -/
theorem witness_rodata_rejected :
    checkElfImage witnessRodataMutation witnessInsns witnessRodata = false := by
  decide +kernel

/-- A one-byte entrypoint corruption is rejected even though code and constants are intact. -/
theorem witness_entry_rejected :
    checkElfImage witnessEntryMutation witnessInsns witnessRodata = false := by
  decide +kernel

end LeanSVM.Compiler.CertifiedElf

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertifiedElf."
