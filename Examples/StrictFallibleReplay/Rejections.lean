import Examples.StrictFallibleReplay.Base

namespace Examples.StrictFallibleReplay

open LeanSVM LeanSVM.Compiler LowerSource LowerCertificate LowerABIEndToEnd

/-- Change only a helper's returned error tag, preserving its stored payload. -/
def wrongErrorTag : Program :=
  { evilResult.1 with helpers := (evilResult.1.helpers.toList.map fun f =>
      { f with blocks := (f.blocks.toList.map fun b =>
          { b with stmts := (b.stmts.toList.map fun stmt => match stmt with
              | .constImm r 1 =>
                if b.term == .ret r then .constImm r 2 else stmt
              | other => other).toArray }).toArray }).toArray }

/-- Move the caller's error reload away from the two-word result slot. -/
def wrongResultSlot : Program :=
  { evilResult.1 with entry.blocks := (evilResult.1.entry.blocks.toList.map fun b =>
      { b with stmts := (b.stmts.toList.map fun stmt => match stmt with
          | .loadStack .b8 r off => .loadStack .b8 r (Int16.ofInt (off.toInt - 8))
          | other => other).toArray }).toArray }

/-- Move a packed scalar word while keeping its value and the helper unchanged. -/
def wrongPackedSlot : Program :=
  { packedResult.1 with entry.blocks := (packedResult.1.entry.blocks.toList.map fun b =>
      { b with stmts := (b.stmts.toList.map fun stmt => match stmt with
          | .storeStack .b8 off r => .storeStack .b8 (Int16.ofInt (off.toInt - 8)) r
          | other => other).toArray }).toArray }

theorem error_tag_rejected :
    validateLowerProgramABI evilResult.2.monoProg evilResult.2.rodata
      wrongErrorTag evilResult.2.lowerCert = false := by decide +kernel

theorem result_slot_rejected :
    validateLowerProgramABI evilResult.2.monoProg evilResult.2.rodata
      wrongResultSlot evilResult.2.lowerCert = false := by decide +kernel

theorem packed_slot_rejected :
    validateLowerProgramABI packedResult.2.monoProg packedResult.2.rodata
      wrongPackedSlot packedResult.2.lowerCert = false := by decide +kernel

end Examples.StrictFallibleReplay
