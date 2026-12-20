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

/-- Admissible serialized-transaction execution context shared by ok/err refinement statements. -/
def ChainExecSpec (rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (s : SvmState) (x : Input) : Prop :=
  ∃ (c : Chain) (progId : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (cpi : VerifyCpiHandler),
    s = ExecutionContract.serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp ∧
    RuntimeInputContract x s ∧
    x.initStackSp = sbpfInitStackSp ∧
    x.rodataBase = rodataBase ∧
    RodataMirror x.initMem rodataBase rodataBytes ∧
    cpiTcb cpi

/-- Compiler-validator-free compilation-chain refinement statement for a deployed sBPF v3 ELF.
    Connects literal `(elfBytes, textBytes, rodataBytes)` to `dispatch` over serialized transactions
    under `ChainExecSpec` (`RuntimeInputContract`, `RodataMirror`, and explicit `cpiTcb`). -/
structure ChainRefines (elfBytes textBytes rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (dispatch : Ptr → SolanaM Unit) : Prop where
  elfValid : verifyCertifiedElfBytes elfBytes textBytes rodataBytes = .ok ()
  okRefines :
    ∀ (s : SvmState) (x : Input) (post : SvmState),
      ChainExecSpec rodataBytes rodataBase cpiTcb s x →
      dispatch ACC_MEM_LO s = .ok () post →
      RawOutcome textBytes rodataBytes x 0 post
  errRefines :
    ∀ (s : SvmState) (x : Input) (errCode : UInt64) (post : SvmState),
      ChainExecSpec rodataBytes rodataBase cpiTcb s x →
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
      ∀ (s : SvmState) (x : Input) (post : SvmState),
        ChainExecSpec rodataBytes roBase cpiTcb s x →
        dispatch ACC_MEM_LO s = .ok () post →
        ∃ z : Output, MachineHalts insns rodataBytes x z ∧ z.retCode = 0 ∧
          AccMemEq (machineSvmState z) post)
    (hErr :
      ∀ (s : SvmState) (x : Input) (errCode : UInt64) (post : SvmState),
        ChainExecSpec rodataBytes roBase cpiTcb s x →
        dispatch ACC_MEM_LO s = .err errCode post →
        ∃ z : Output, MachineHalts insns rodataBytes x z ∧ z.retCode = errCode ∧
          AccMemEq (machineSvmState z) post) :
    ChainRefines elfBytes asm.bytes rodataBytes roBase cpiTcb dispatch where
  elfValid := hElf
  okRefines := fun s x post hExec hDisp => by
    have ⟨_, _, _, _, _, _, _, _, _, hRo, _, _⟩ := hExec
    obtain ⟨z, hMach, hRet, hAcc⟩ := hOk s x post hExec hDisp
    exact RawOutcome.of_machineHalts hAsm hUniq hRegs hCall32 hSys hRo hMach hRet hAcc
  errRefines := fun s x errCode post hExec hDisp => by
    have ⟨_, _, _, _, _, _, _, _, _, hRo, _, _⟩ := hExec
    obtain ⟨z, hMach, hRet, hAcc⟩ := hErr s x errCode post hExec hDisp
    exact RawOutcome.of_machineHalts hAsm hUniq hRegs hCall32 hSys hRo hMach hRet hAcc

/-! ### Non-Vacuity Witness (`ChainRefines` is Inhabited with Concrete `RawMachineHalts`) -/

private def trivialInsns : Array Insn :=
  #[.alu64Imm .mov .r0 0, .exit]

private def trivialEmit : ByteArray × AssembledText :=
  match emitElf trivialInsns ByteArray.empty with
  | .ok pair => pair
  | .error _ => (ByteArray.empty, ⟨ByteArray.empty, 0⟩)

private def trivialElf : ByteArray := trivialEmit.1
private def trivialAsm : AssembledText := trivialEmit.2

private theorem trivial_elfValid :
    verifyCertifiedElfBytes trivialElf trivialAsm.bytes ByteArray.empty = .ok () := by
  have h : (verifyCertifiedElfBytes trivialElf trivialAsm.bytes ByteArray.empty).isOk = true := by
    decide +kernel
  cases hr : verifyCertifiedElfBytes trivialElf trivialAsm.bytes ByteArray.empty with
  | ok u =>
    cases u
    rfl
  | error _ =>
    rw [hr] at h
    cases h

private theorem trivial_assemble :
    assemble trivialInsns 0 0 = .ok trivialAsm := by
  rfl

private theorem trivial_machineHalts (x : Input) :
    let z : Output := { retCode := 0, finalMem := x.initMem, finalHost := x.hostState }
    MachineHalts trivialInsns ByteArray.empty x z := by
  intro z
  have hMir : RodataMirror x.initMem x.rodataBase ByteArray.empty := by
    intro i hi
    simp at hi
  refine ⟨initState x,
    { (initState x) with
      pc := 1
      regs := fun r => if r == Reg.r0 then 0 else (initState x).regs r
      status := .halted },
    ⟨rfl, hMir⟩, ⟨2, ?_⟩, rfl, rfl, rfl, rfl⟩
  rfl

/-- Concrete non-vacuity witness: `ChainRefines` is genuinely inhabited for the trivial program
    `fun _ => pure ()` compiled to `mov64 r0, 0` followed by `exit` with a satisfiable `cpiTcb`
    and a concrete serialized transaction executing via `RawMachineHalts`. -/
theorem chainRefines_nonvacuous_witness (progId : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := ExecutionContract.serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId
      defaultCpiHandler sbpfInitStackSp
    let priv : UInt64 → Prop := fun addr => addr = sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 priv
    ChainRefines trivialElf trivialAsm.bytes ByteArray.empty 0 (fun _ => True)
      (fun _ => pure ()) ∧
    ChainExecSpec ByteArray.empty 0 (fun _ => True) s x ∧
    RawOutcome trivialAsm.bytes ByteArray.empty x 0 s := by
  intro emptyChain s priv x
  have hRef :
      ChainRefines trivialElf trivialAsm.bytes ByteArray.empty 0 (fun _ => True)
        (fun _ => pure ()) :=
    ChainRefines.of_assembledMachine trivial_elfValid trivial_assemble
      (by decide) (by decide) (by decide) (by decide)
      (fun s0 x0 post hExec hDisp => by
        obtain ⟨_, _, _, _, _, _, _, hC, _, _, _, _⟩ := hExec
        have hPost : post = s0 := by
          simp only [pure, SolanaM.pure] at hDisp
          injection hDisp with _ hEq
          exact hEq.symm
        subst hPost
        refine ⟨{ retCode := 0, finalMem := x0.initMem, finalHost := x0.hostState },
          trivial_machineHalts x0, rfl, fun addr _ => congrFun hC.inputRep.1 addr⟩)
      (fun _ _ _ _ _ hDisp => by
        simp only [pure, SolanaM.pure] at hDisp
        cases hDisp)
  have hRic : RuntimeInputContract x s :=
    RuntimeInputContract.of_serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId
      defaultCpiHandler sbpfInitStackSp 0 priv
      (by decide) (by decide) (fun _ hm => by cases hm) (by decide)
      (fun addr hP => by
        rw [hP]
        decide)
  have hMir : RodataMirror x.initMem 0 ByteArray.empty := by
    intro i hi
    simp at hi
  have hExec : ChainExecSpec ByteArray.empty 0 (fun _ => True) s x :=
    ⟨emptyChain, progId, [], [], ByteArray.empty, defaultCpiHandler,
      rfl, hRic, rfl, rfl, hMir, trivial⟩
  exact ⟨hRef, hExec, hRef.okRefines s x s hExec rfl⟩

end LeanSVM.Svm
