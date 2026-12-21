/- LeanSVM.Compiler.ElfReplay: Concrete multi-chunk ELF replay witnesses and hygiene audit. -/
import LeanSVM.Compiler.ElfReplayCore
import LeanSVM.Verify.Hygiene

set_option autoImplicit false
namespace LeanSVM.Compiler.ElfReplay
open LeanSVM LeanSVM.SBPF CertifiedElf CertifiedEmission CertifiedAdmissibility CertificateSHA256Chunks
/-! ### Concrete Kernel-Checked Multi-Chunk ELF Witness and Mutation Tests -/
def demoChunk1 : List Insn :=
  [.label "entry", .lddwRodata .r1 0, .lddw .r2 0x000000010000002a, .jccImm .eq .r2 0 "done", .callLocal "helper"]
def demoChunk2 : List Insn :=
  [.label "done", .exit, .label "helper", .alu64Imm .add .r0 7, .callSyscall "sol_blake3", .ja "done", .exit]
def demoInsns : Array Insn := (demoChunk1 ++ demoChunk2).toArray
def demoRodata : ByteArray := ⟨#[0x48, 0x69, 0x21]⟩
def demoLabels : LabelTableWitness :=
  LabelTableWitness.compose ⟨demoChunk1, [], 0, [("entry", 0)], 6, rfl⟩
    ⟨demoChunk2, [("entry", 0)], 6, [("helper", 7), ("done", 6), ("entry", 0)], 11, rfl⟩ rfl rfl
private def encBytes (lp : List (String × Nat)) (roBase : UInt64) (roSize pc : Nat) (xs : List Insn) : ByteArray :=
  match encodeSegment lp roBase roSize pc xs with | .ok (b, _) => b | .error _ => ByteArray.empty
def demoText : TextChunkWitness demoLabels.finalLabels 8 3 :=
  TextChunkWitness.compose ⟨demoChunk1, 0, 6, encBytes demoLabels.finalLabels 8 3 0 demoChunk1, rfl⟩
    ⟨demoChunk2, 6, 11, encBytes demoLabels.finalLabels 8 3 6 demoChunk2, rfl⟩ rfl
def demoElf : ByteArray :=
  elfHeaderPrefix demoRodata demoText.bytes.size ++ demoText.bytes ++ elfSectionSuffix demoRodata demoText.bytes.size
def demoReplay : ElfReplay demoInsns demoRodata demoElf := ⟨demoLabels, demoText, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem demo_readback : verifyCertifiedElfBytes demoElf demoText.bytes demoRodata = .ok () :=
  demoReplay.readback_universal (by decide) (by decide) (by decide)
theorem demo_certifiedImage : CertifiedImage demoElf demoInsns demoRodata := demoReplay.certifiedImage demo_readback
def demoShaChunk : SHA256Chunk :=
  ⟨Verify.sha256Pad demoElf.data.toList, (demoElf.data.toList.length + 72) / 64, Verify.sha256InitState,
   Verify.sha256CompressBlocks _ (Verify.sha256Pad demoElf.data.toList) Verify.sha256InitState,
   sha256Pad_length _, rfl⟩
theorem demo_artifactBinding :
    ArtifactBinding ⟨demoElf, CertificateSHA256.toHex (ByteArray.mk (Verify.sha256StateToBytes
      demoShaChunk.finalState).toArray), demoText.bytes⟩ demoInsns demoRodata :=
  demoReplay.artifactBinding demo_readback ⟨demoShaChunk, rfl, rfl, rfl⟩ rfl
private theorem ba_ne_at (i : Nat) {a b : ByteArray} (h : a[i]? ≠ b[i]?) : a ≠ b := fun e => h (congrArg (·[i]?) e)
theorem demo_mutations_rejected : checkElfImage (demoElf.set! 192 0xff) demoInsns demoRodata = false ∧
    checkElfImage (demoElf.set! 24 0x08) demoInsns demoRodata = false ∧
    checkElfImage (demoElf.set! 184 0x49) demoInsns demoRodata = false :=
  ⟨checkElfImage_eq_false_of_ne demoReplay (ba_ne_at 192 (by decide +kernel)),
   checkElfImage_eq_false_of_ne demoReplay (ba_ne_at 24 (by decide +kernel)),
   checkElfImage_eq_false_of_ne demoReplay (ba_ne_at 184 (by decide +kernel))⟩
example : True := by
  fail_if_success (have : demoElf[192]? = (demoElf.set! 192 0xff)[192]? := by decide +kernel)
  fail_if_success (have : demoElf[24]? = (demoElf.set! 24 0x08)[24]? := by decide +kernel)
  trivial
end LeanSVM.Compiler.ElfReplay
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ElfReplay.")
