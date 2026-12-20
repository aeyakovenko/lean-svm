import LeanSVM.SBPF.AssembleSound
import LeanSVM.Compiler.CertifyBase
import LeanSVM.Compiler.ExecutionContract
import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.CertifiedProgramAuto

/-!
# LeanSVM.Svm.Chain

Minimal statement-only compilation-chain interface (`lean-svm#124`).

Ties literal ELF/text/rodata byte arrays (`elfBytes`, `textBytes`, `rodataBytes`) directly to
`verifyCertifiedElfBytes`, `RuntimeInputContract`, `SolanaM` dispatch, and `RawMachineHalts`
(return code, `AccMemEq` account-memory agreement, trap-freedom, and determinism) without exposing
`CheckedArtifact` or compiler validator definitions in the audited statement surface.
-/

set_option autoImplicit false

namespace LeanSVM.Svm

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.SBPF.RawDecoder
open LeanSVM.SBPF.AssembleBridge
open LeanSVM.SBPF.AssembleSound
open LeanSVM.Compiler
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ExecutionContract
open LeanSVM.Verify
open LeanSVM.Verify.CertifiedProgramAuto

/-- Raw sBPF bytecode execution outcome: halts on `(textBytes, rodataBytes)` with return code `rc`,
    agrees with `post` on all account memory (`≥ ACC_MEM_LO`), never traps, and is deterministic. -/
def RawOutcome (textBytes rodataBytes : ByteArray) (x : Input)
    (rc : UInt64) (post : SvmState) : Prop :=
  ∃ z : Output,
    RawMachineHalts textBytes rodataBytes x z ∧
    z.retCode = rc ∧
    AccMemEq (machineSvmState z) post ∧
    (∀ n, (rawMachineRun textBytes rodataBytes n (initState x)).status ≠ .trapped) ∧
    (∀ z', RawMachineHalts textBytes rodataBytes x z' → z' = z)

/-- Compiler-validator-free compilation-chain refinement statement for a deployed sBPF v3 ELF.
    Connects literal `(elfBytes, textBytes, rodataBytes)` to `dispatch` over serialized transactions
    under `RuntimeInputContract`, `RodataMirror`, and an explicit machine-level `cpiTcb` boundary. -/
structure ChainRefines (elfBytes textBytes rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (dispatch : Ptr → SolanaM Unit) : Prop where
  elfValid : verifyCertifiedElfBytes elfBytes textBytes rodataBytes = .ok ()
  okRefines :
    ∀ (c : Chain) (progId : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (cpi : VerifyCpiHandler) (x : Input) (post : SvmState),
      let s := ExecutionContract.serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp
      RuntimeInputContract x s →
      x.initStackSp = sbpfInitStackSp →
      x.rodataBase = rodataBase →
      RodataMirror x.initMem rodataBase rodataBytes →
      cpiTcb cpi →
      dispatch ACC_MEM_LO s = .ok () post →
      RawOutcome textBytes rodataBytes x 0 post
  errRefines :
    ∀ (c : Chain) (progId : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (cpi : VerifyCpiHandler) (x : Input) (errCode : UInt64) (post : SvmState),
      let s := ExecutionContract.serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp
      RuntimeInputContract x s →
      x.initStackSp = sbpfInitStackSp →
      x.rodataBase = rodataBase →
      RodataMirror x.initMem rodataBase rodataBytes →
      cpiTcb cpi →
      dispatch ACC_MEM_LO s = .err errCode post →
      RawOutcome textBytes rodataBytes x errCode post

/-- Any halting `RawMachineHalts` execution is trap-free at every step prefix `n`. -/
theorem rawMachineHalts_no_trap {textBytes rodataBytes : ByteArray} {x : Input} {z : Output}
    (hHalt : RawMachineHalts textBytes rodataBytes x z) (n : Nat) :
    (rawMachineRun textBytes rodataBytes n (initState x)).status ≠ .trapped := by
  rcases hHalt with ⟨s0, sN, ⟨hs0, _⟩, ⟨fuel, hRun⟩, hSt, _, _, _⟩
  subst hs0
  intro hTrap
  by_cases hle : n ≤ fuel
  · have hEq : rawMachineRun textBytes rodataBytes fuel (initState x) =
        rawMachineRun textBytes rodataBytes n (initState x) := by
      have hNe : (rawMachineRun textBytes rodataBytes n (initState x)).status ≠ .running := by
        rw [hTrap]
        decide
      have hAdd := rawMachineRun_status_stable textBytes rodataBytes (initState x) n (fuel - n) hNe
      simpa [Nat.add_sub_of_le hle] using hAdd
    rw [hRun] at hEq
    have hContr : sN.status = .trapped := by rw [hEq, hTrap]
    rw [hSt] at hContr
    cases hContr
  · have hlt : fuel ≤ n := Nat.le_of_not_ge hle
    have hEq : rawMachineRun textBytes rodataBytes n (initState x) = sN := by
      have hNe : (rawMachineRun textBytes rodataBytes fuel (initState x)).status ≠ .running := by
        rw [hRun, hSt]
        decide
      have hAdd := rawMachineRun_status_stable textBytes rodataBytes (initState x) fuel (n - fuel) hNe
      simpa [Nat.add_sub_of_le hlt, hRun] using hAdd
    rw [hEq, hSt] at hTrap
    cases hTrap

/-- Transport a symbolic `MachineHalts` witness across `assemble_sound` into `RawOutcome`. -/
theorem RawOutcome.of_machineHalts {insns : Array Insn} {roBase : UInt64} {roSz : Nat}
    {asm : AssembledText} {rodataBytes : ByteArray} {x : Input} {z : Output}
    {rc : UInt64} {post : SvmState}
    (hAsm : assemble insns roBase roSz = .ok asm)
    (hUniq : uniqueLabels (labelNames insns.toList) = true)
    (hRegs : insns.toList.all insnRegsFit4 = true)
    (hCall32 : callOffsetsFitInt32 (collectLabelsFrom insns.toList [] 0).1 insns.toList 0 = true)
    (hSys : noSyscallCollision insns = true)
    (hRoBase : x.rodataBase = roBase)
    (hMach : MachineHalts insns rodataBytes x z)
    (hRet : z.retCode = rc)
    (hAcc : AccMemEq (machineSvmState z) post) :
    RawOutcome asm.bytes rodataBytes x rc post := by
  have hRaw : RawMachineHalts asm.bytes rodataBytes x z :=
    (assemble_sound insns roBase roSz asm hAsm hUniq hRegs hCall32 hSys
      rodataBytes x z hRoBase).mp hMach
  exact ⟨z, hRaw, hRet, hAcc, rawMachineHalts_no_trap hRaw,
    fun z' hz' => rawMachineHalts_deterministic asm.bytes rodataBytes x z' z hz' hRaw⟩

/-- Bridge lemma: assemble a `ChainRefines` certificate from `verifyCertifiedElfBytes`,
    well-formed assembled `.text`, and symbolic `MachineHalts` ok/err refinement witnesses
    (as discharged by `FullCursorReplayCertificate` / `CertifiedImage`). -/
theorem ChainRefines.of_assembledMachine {elfBytes rodataBytes : ByteArray}
    {insns : Array Insn} {roBase : UInt64} {roSz : Nat} {asm : AssembledText}
    {cpiTcb : VerifyCpiHandler → Prop} {dispatch : Ptr → SolanaM Unit}
    (hElf : verifyCertifiedElfBytes elfBytes asm.bytes rodataBytes = .ok ())
    (hAsm : assemble insns roBase roSz = .ok asm)
    (hUniq : uniqueLabels (labelNames insns.toList) = true)
    (hRegs : insns.toList.all insnRegsFit4 = true)
    (hCall32 : callOffsetsFitInt32 (collectLabelsFrom insns.toList [] 0).1 insns.toList 0 = true)
    (hSys : noSyscallCollision insns = true)
    (hOk :
      ∀ (c : Chain) (progId : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey)
        (ix : ByteArray) (cpi : VerifyCpiHandler) (x : Input) (post : SvmState),
        let s := ExecutionContract.serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp
        RuntimeInputContract x s →
        x.initStackSp = sbpfInitStackSp →
        x.rodataBase = roBase →
        RodataMirror x.initMem roBase rodataBytes →
        cpiTcb cpi →
        dispatch ACC_MEM_LO s = .ok () post →
        ∃ z : Output, MachineHalts insns rodataBytes x z ∧ z.retCode = 0 ∧
          AccMemEq (machineSvmState z) post)
    (hErr :
      ∀ (c : Chain) (progId : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey)
        (ix : ByteArray) (cpi : VerifyCpiHandler) (x : Input) (errCode : UInt64) (post : SvmState),
        let s := ExecutionContract.serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp
        RuntimeInputContract x s →
        x.initStackSp = sbpfInitStackSp →
        x.rodataBase = roBase →
        RodataMirror x.initMem roBase rodataBytes →
        cpiTcb cpi →
        dispatch ACC_MEM_LO s = .err errCode post →
        ∃ z : Output, MachineHalts insns rodataBytes x z ∧ z.retCode = errCode ∧
          AccMemEq (machineSvmState z) post) :
    ChainRefines elfBytes asm.bytes rodataBytes roBase cpiTcb dispatch where
  elfValid := hElf
  okRefines := fun c progId metas signers ix cpi x post hC hSp hRo hMir hTcb hDisp => by
    obtain ⟨z, hMach, hRet, hAcc⟩ := hOk c progId metas signers ix cpi x post hC hSp hRo hMir hTcb hDisp
    exact RawOutcome.of_machineHalts hAsm hUniq hRegs hCall32 hSys hRo hMach hRet hAcc
  errRefines := fun c progId metas signers ix cpi x errCode post hC hSp hRo hMir hTcb hDisp => by
    obtain ⟨z, hMach, hRet, hAcc⟩ := hErr c progId metas signers ix cpi x errCode post hC hSp hRo hMir hTcb hDisp
    exact RawOutcome.of_machineHalts hAsm hUniq hRegs hCall32 hSys hRo hMach hRet hAcc

end LeanSVM.Svm
