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

/-- Overlay immutable `.rodata` bytes onto flat memory at `[rodataBase, rodataBase + rodataBytes.size)`,
    leaving all addresses outside that range (in particular all account memory `≥ ACC_MEM_LO` when
    `rodataBase.toNat + rodataBytes.size ≤ ACC_MEM_LO.toNat`) untouched. -/
def overlayRodata (rodataBase : UInt64) (rodataBytes : ByteArray)
    (mem : UInt64 → UInt8) (addr : UInt64) : UInt8 :=
  if rodataBase.toNat ≤ addr.toNat ∧ addr.toNat < rodataBase.toNat + rodataBytes.size then
    LowerProofs.rodataByte rodataBytes (addr.toNat - rodataBase.toNat)
  else
    mem addr

/-- Serialize a transaction with explicit CPI handler, initial stack pointer, and immutable
    `.rodata` bytes overlaid at `rodataBase`, so `RuntimeInputContract` (`InputRep`) and
    `RodataMirror` are simultaneously satisfiable for non-zero `.rodata` programs. -/
def serializeTxWithRodata (rodataBase : UInt64) (rodataBytes : ByteArray)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (cpi : VerifyCpiHandler)
    (initSp : UInt64) : SvmState :=
  let base := ExecutionContract.serializeTxWithCpiSp c metas signers ix progId cpi initSp
  { base with mem := overlayRodata rodataBase rodataBytes base.mem }

theorem overlayRodata_mirror (rodataBase : UInt64) (rodataBytes : ByteArray)
    (mem : UInt64 → UInt8)
    (hNoWrap : rodataBase.toNat + rodataBytes.size ≤ 2 ^ 64) :
    RodataMirror (overlayRodata rodataBase rodataBytes mem) rodataBase rodataBytes := by
  intro k hk
  have hkNat : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hAdd : (rodataBase + UInt64.ofNat k).toNat = rodataBase.toNat + k := by
    rw [UInt64.toNat_add, hkNat, Nat.mod_eq_of_lt (by omega)]
  unfold overlayRodata
  rw [hAdd]
  have hCond : rodataBase.toNat ≤ rodataBase.toNat + k ∧
      rodataBase.toNat + k < rodataBase.toNat + rodataBytes.size := by omega
  simp only [hCond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]

theorem overlayRodata_above_accLo (rodataBase : UInt64) (rodataBytes : ByteArray)
    (mem : UInt64 → UInt8)
    (hDisj : rodataBase.toNat + rodataBytes.size ≤ ACC_MEM_LO.toNat)
    {addr : UInt64} (hAcc : ACC_MEM_LO.toNat ≤ addr.toNat) :
    overlayRodata rodataBase rodataBytes mem addr = mem addr := by
  unfold overlayRodata
  have hNot : ¬ (rodataBase.toNat ≤ addr.toNat ∧
      addr.toNat < rodataBase.toNat + rodataBytes.size) := by omega
  simp only [hNot, ↓reduceIte]

private theorem readU8_eq_of_accMemEq {s1 s2 : SvmState}
    (hAcc : ∀ addr : UInt64, ACC_MEM_LO.toNat ≤ addr.toNat → s2.mem addr = s1.mem addr)
    {a : UInt64} (ha : ACC_MEM_LO.toNat ≤ a.toNat) :
    s2.readU8 a = s1.readU8 a :=
  hAcc a ha

private theorem readU32_eq_of_accMemEq {s1 s2 : SvmState}
    (hAcc : ∀ addr : UInt64, ACC_MEM_LO.toNat ≤ addr.toNat → s2.mem addr = s1.mem addr)
    {a : UInt64} (ha : ACC_MEM_LO.toNat ≤ a.toNat) (hWrap : a.toNat + 4 ≤ 2 ^ 64) :
    s2.readU32 a = s1.readU32 a := by
  have hStep : ∀ k : UInt64, k.toNat < 4 → ACC_MEM_LO.toNat ≤ (a + k).toNat := by
    intro k hk
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  have h0 : s2.mem a = s1.mem a := hAcc a ha
  have h1 : s2.mem (a + 1) = s1.mem (a + 1) := hAcc (a + 1) (hStep 1 (by decide))
  have h2 : s2.mem (a + 2) = s1.mem (a + 2) := hAcc (a + 2) (hStep 2 (by decide))
  have h3 : s2.mem (a + 3) = s1.mem (a + 3) := hAcc (a + 3) (hStep 3 (by decide))
  simp only [SvmState.readU32, h0, h1, h2, h3]

private theorem readU64_eq_of_accMemEq {s1 s2 : SvmState}
    (hAcc : ∀ addr : UInt64, ACC_MEM_LO.toNat ≤ addr.toNat → s2.mem addr = s1.mem addr)
    {a : UInt64} (ha : ACC_MEM_LO.toNat ≤ a.toNat) (hWrap : a.toNat + 8 ≤ 2 ^ 64) :
    s2.readU64 a = s1.readU64 a := by
  have ha4 : (a + 4).toNat = a.toNat + 4 := by
    have h4 : (4 : UInt64).toNat = 4 := rfl
    rw [UInt64.toNat_add, h4, Nat.mod_eq_of_lt (by omega)]
  have hLo := readU32_eq_of_accMemEq hAcc ha (by omega)
  have hHi := readU32_eq_of_accMemEq hAcc (a := a + 4) (by omega) (by omega)
  simp only [SvmState.readU64, hLo, hHi]

private theorem readPubkey_eq_of_accMemEq {s1 s2 : SvmState}
    (hAcc : ∀ addr : UInt64, ACC_MEM_LO.toNat ≤ addr.toNat → s2.mem addr = s1.mem addr)
    {a : UInt64} (ha : ACC_MEM_LO.toNat ≤ a.toNat) (hWrap : a.toNat + 32 ≤ 2 ^ 64) :
    readPubkey s2 a = readPubkey s1 a := by
  have hOff : ∀ k : UInt64, k.toNat + 8 ≤ 32 → (a + k).toNat = a.toNat + k.toNat := by
    intro k hk
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h0 := readU64_eq_of_accMemEq hAcc ha (by omega)
  have h8 : (a + 8).toNat = a.toNat + 8 := hOff 8 (by decide)
  have h16 : (a + 16).toNat = a.toNat + 16 := hOff 16 (by decide)
  have h24 : (a + 24).toNat = a.toNat + 24 := hOff 24 (by decide)
  have hw1 := readU64_eq_of_accMemEq hAcc (a := a + 8) (by omega) (by omega)
  have hw2 := readU64_eq_of_accMemEq hAcc (a := a + 16) (by omega) (by omega)
  have hw3 := readU64_eq_of_accMemEq hAcc (a := a + 24) (by omega) (by omega)
  simp only [readPubkey, h0, hw1, hw2, hw3]

private theorem validSerializedInput_of_accMemEq {s1 s2 : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hAcc : ∀ addr : UInt64, ACC_MEM_LO.toNat ≤ addr.toNat → s2.mem addr = s1.mem addr)
    (hv : ValidSerializedInput s1 input accs ixLen) :
    ValidSerializedInput s2 input accs ixLen := by
  have hInLo : ACC_MEM_LO.toNat ≤ input.toNat := hv.aboveAccLo
  have hNoWrap := hv.noWrap
  have hAfter : (afterAccsPtr input accs).toNat = input.toNat + 8 + totalAccsBytes accs := by
    simpa [afterAccsPtr, totalAccsBytes] using hv.accPtr_toNat (Nat.le_refl accs.length)
  refine
    { aboveAccLo := hv.aboveAccLo
      noWrap := hv.noWrap
      lenLt64 := hv.lenLt64
      numAccsEq := by
        rw [readU64_eq_of_accMemEq hAcc hInLo (by omega)]
        exact hv.numAccsEq
      slotsValid := fun k hk => ?_
      ixLenEq := by
        rw [readU64_eq_of_accMemEq hAcc (by omega) (by omega)]
        exact hv.ixLenEq }
  have hs := hv.slotsValid k hk
  have hp : (accPtr input accs k).toNat = input.toNat + 8 + accOffsetNat accs k :=
    hv.accPtr_toNat (Nat.le_of_lt hk)
  have hpLo : ACC_MEM_LO.toNat ≤ (accPtr input accs k).toNat := by omega
  have hStrideLe : accOffsetNat accs k + (accs[k]'hk).stride.toNat ≤ totalAccsBytes accs :=
    accOffsetNat_add_stride_le_total hk
  unfold ValidAccSlot at hs ⊢
  cases hDup : (accs[k]'hk).isDup with
  | true =>
    simp only [hDup, ↓reduceIte] at hs ⊢
    rw [readU8_eq_of_accMemEq hAcc hpLo]
    exact hs
  | false =>
    simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    have hStrideB := accStride_bounds (accs[k]'hk).dataLen hs.2.2.2.2.2.2.2.2
    have hStrideGe : 88 ≤ (accs[k]'hk).stride.toNat := by
      simp only [SerializedAccSpec.stride, hDup, Bool.false_eq_true, ↓reduceIte]
      omega
    have hp88 : (accPtr input accs k).toNat + 88 < 2 ^ 64 := by omega
    have hOff : ∀ off : UInt64, off.toNat ≤ 88 →
        (accPtr input accs k + off).toNat = (accPtr input accs k).toNat + off.toNat := by
      intro off hoff
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hSig : (accPtr input accs k + ABI.accIsSignerOffset).toNat =
        (accPtr input accs k).toNat + 1 := hOff ABI.accIsSignerOffset (by decide)
    have hWrt : (accPtr input accs k + ABI.accIsWritableOffset).toNat =
        (accPtr input accs k).toNat + 2 := hOff ABI.accIsWritableOffset (by decide)
    have hExe : (accPtr input accs k + ABI.accIsExecutableOffset).toNat =
        (accPtr input accs k).toNat + 3 := hOff ABI.accIsExecutableOffset (by decide)
    have hKey : (AccountView.keyPtr (accPtr input accs k)).toNat =
        (accPtr input accs k).toNat + 8 := hOff ABI.accKeyOffset (by decide)
    have hOwn : (AccountView.ownerPtr (accPtr input accs k)).toNat =
        (accPtr input accs k).toNat + 40 := hOff ABI.accOwnerOffset (by decide)
    have hLam : (accPtr input accs k + ABI.accLamportsOffset).toNat =
        (accPtr input accs k).toNat + 72 := hOff ABI.accLamportsOffset (by decide)
    have hDlen : (accPtr input accs k + ABI.accDataLenOffset).toNat =
        (accPtr input accs k).toNat + 80 := hOff ABI.accDataLenOffset (by decide)
    rw [readU8_eq_of_accMemEq hAcc hpLo,
      readU8_eq_of_accMemEq hAcc (by omega),
      readU8_eq_of_accMemEq hAcc (by omega),
      readU8_eq_of_accMemEq hAcc (by omega),
      readPubkey_eq_of_accMemEq hAcc (by omega) (by omega),
      readPubkey_eq_of_accMemEq hAcc (by omega) (by omega),
      readU64_eq_of_accMemEq hAcc (by omega) (by omega),
      readU64_eq_of_accMemEq hAcc (by omega) (by omega)]
    exact hs

/-- Any serialized transaction from `serializeTxWithRodata` whose `.rodata` span lies strictly
    below `ACC_MEM_LO` satisfies `RuntimeInputContract` AND `RodataMirror` simultaneously. -/
theorem RuntimeInputContract.of_serializeTxWithRodata
    (rodataBase : UInt64) (rodataBytes : ByteArray)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (progId : Pubkey) (cpi : VerifyCpiHandler)
    (initSp : UInt64) (privateRegion : UInt64 → Prop)
    (hRoDisj : rodataBase.toNat + rodataBytes.size ≤ ACC_MEM_LO.toNat)
    (hSp : 0 < initSp.toNat ∧ initSp.toNat ≤ STACK_MEM_HI.toNat ∧ initSp.toNat % 8 = 0)
    (hMaxAccs : metas.length ≤ 255)
    (hDataSmall : ∀ m ∈ metas,
      (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hNoWrap :
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 <
        2 ^ 64)
    (hPriv : ∀ addr : UInt64, privateRegion addr → addr.toNat < ACC_MEM_LO.toNat) :
    let s := serializeTxWithRodata rodataBase rodataBytes c metas signers ix progId cpi initSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp rodataBase privateRegion
    RuntimeInputContract x s ∧ RodataMirror x.initMem rodataBase rodataBytes := by
  intro s x
  have hvBase := ExecutionContract.serializeTxWithCpiSp_valid_input
    c metas signers ix progId cpi initSp hMaxAccs hDataSmall hNoWrap
  have hAccEq : ∀ addr : UInt64, ACC_MEM_LO.toNat ≤ addr.toNat →
      s.mem addr = (ExecutionContract.serializeTxWithCpiSp c metas signers ix progId cpi initSp).mem addr :=
    fun addr hAcc => overlayRodata_above_accLo rodataBase rodataBytes _ hRoDisj hAcc
  have hv := validSerializedInput_of_accMemEq hAccEq hvBase
  have hAccLoLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  refine ⟨
    { inputRep := EntrypointSemantics.InputRep.ofSvmState ACC_MEM_LO s rodataBase privateRegion
      ptrEq := rfl
      stackGeometry := hSp
      observableAccounts := hPriv
      cleanReturnData := ⟨rfl, rfl, rfl⟩
      supportedHostOps := ExecutionContract.solanaSyscallSem_unsupported_none
      cpiBaselineNone := rfl
      callerOrigLensValid := ⟨txAccSpecs c metas signers, UInt64.ofNat ix.size, hv,
        fun k hk hNd => by
          have hPtr : x.ptr = ACC_MEM_LO := rfl
          have hLens : x.hostState.callerSlotOrigDataLens =
              origDataLensOfSpecs ACC_MEM_LO (txAccSpecs c metas signers) := rfl
          rw [hPtr, hLens, hv.origDataLensOfSpecs_accPtr hk hNd]
          rfl⟩ },
    overlayRodata_mirror rodataBase rodataBytes _ (by omega)⟩

/-- Admissible serialized-transaction execution context shared by ok/err refinement statements. -/
def ChainExecSpec (rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (s : SvmState) (x : Input) : Prop :=
  ∃ (c : Chain) (progId : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (cpi : VerifyCpiHandler),
    s = serializeTxWithRodata rodataBase rodataBytes c metas signers ix progId cpi sbpfInitStackSp ∧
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

private theorem trivial_machineHalts {rodataBytes : ByteArray} (x : Input)
    (hMir : RodataMirror x.initMem x.rodataBase rodataBytes) :
    let z : Output := { retCode := 0, finalMem := x.initMem, finalHost := x.hostState }
    MachineHalts trivialInsns rodataBytes x z := by
  intro z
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
    let s := serializeTxWithRodata 0 ByteArray.empty emptyChain [] [] ByteArray.empty progId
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
        obtain ⟨_, _, _, _, _, _, _, hC, _, hRo, hMir, _⟩ := hExec
        have hPost : post = s0 := by
          simp only [pure, SolanaM.pure] at hDisp
          injection hDisp with _ hEq
          exact hEq.symm
        subst hPost
        have hMirX : RodataMirror x0.initMem x0.rodataBase ByteArray.empty := by
          rw [hRo]
          exact hMir
        refine ⟨{ retCode := 0, finalMem := x0.initMem, finalHost := x0.hostState },
          trivial_machineHalts x0 hMirX, rfl, fun addr _ => congrFun hC.inputRep.1 addr⟩)
      (fun _ _ _ _ _ hDisp => by
        simp only [pure, SolanaM.pure] at hDisp
        cases hDisp)
  have ⟨hRic, hMir⟩ :=
    RuntimeInputContract.of_serializeTxWithRodata 0 ByteArray.empty emptyChain [] [] ByteArray.empty
      progId defaultCpiHandler sbpfInitStackSp priv
      (by decide) (by decide) (by decide) (fun _ hm => by cases hm) (by decide)
      (fun addr hP => by
        rw [hP]
        decide)
  have hExec : ChainExecSpec ByteArray.empty 0 (fun _ => True) s x :=
    ⟨emptyChain, progId, [], [], ByteArray.empty, defaultCpiHandler,
      rfl, hRic, rfl, rfl, hMir, trivial⟩
  exact ⟨hRef, hExec, hRef.okRefines s x s hExec rfl⟩

/-! ### Non-Zero `.rodata` Non-Vacuity Witness (`lean-svm#125` Part 1) -/

private def sampleRodataBytes : ByteArray := ⟨#[0x42, 0x01, 0xFF, 0x7A]⟩

private def sampleRodataEmit : ByteArray × AssembledText :=
  match emitElf trivialInsns sampleRodataBytes with
  | .ok pair => pair
  | .error _ => (ByteArray.empty, ⟨ByteArray.empty, 0⟩)

private def sampleRodataElf : ByteArray := sampleRodataEmit.1
private def sampleRodataAsm : AssembledText := sampleRodataEmit.2

private theorem sampleRodata_elfValid :
    verifyCertifiedElfBytes sampleRodataElf sampleRodataAsm.bytes sampleRodataBytes = .ok () := by
  have h :
      (verifyCertifiedElfBytes sampleRodataElf sampleRodataAsm.bytes sampleRodataBytes).isOk =
        true := by
    decide +kernel
  cases hr : verifyCertifiedElfBytes sampleRodataElf sampleRodataAsm.bytes sampleRodataBytes with
  | ok u =>
    cases u
    rfl
  | error _ =>
    rw [hr] at h
    cases h

private theorem sampleRodata_assemble :
    assemble trivialInsns 8 sampleRodataBytes.size = .ok sampleRodataAsm := by
  rfl

/-- Concrete non-zero `.rodata` non-vacuity witness (`lean-svm#125` Part 1):
    `ChainExecSpec` and `ChainRefines` are simultaneously inhabited for a program with non-empty,
    non-zero `.rodata` (`#[0x42, 0x01, 0xFF, 0x7A]` at `rodataBase = 8`), verifying
    `verifyCertifiedElfBytes`, `ChainExecSpec`, `RawOutcome` (`RawMachineHalts` with `retCode = 0`),
    and `x.initMem 8 = 0x42`. -/
theorem chainRefines_nonzero_rodata_witness (progId : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithRodata 8 sampleRodataBytes emptyChain [] [] ByteArray.empty progId
      defaultCpiHandler sbpfInitStackSp
    let priv : UInt64 → Prop := fun addr => addr = sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 8 priv
    let cpiTcb : VerifyCpiHandler → Prop := fun cpi => cpi = defaultCpiHandler
    verifyCertifiedElfBytes sampleRodataElf sampleRodataAsm.bytes sampleRodataBytes = .ok () ∧
    ChainRefines sampleRodataElf sampleRodataAsm.bytes sampleRodataBytes 8 cpiTcb
      (fun _ => pure ()) ∧
    ChainExecSpec sampleRodataBytes 8 cpiTcb s x ∧
    RawOutcome sampleRodataAsm.bytes sampleRodataBytes x 0 s ∧
    x.initMem 8 = 0x42 := by
  intro emptyChain s priv x cpiTcb
  have hRef :
      ChainRefines sampleRodataElf sampleRodataAsm.bytes sampleRodataBytes 8 cpiTcb
        (fun _ => pure ()) :=
    ChainRefines.of_assembledMachine sampleRodata_elfValid sampleRodata_assemble
      (by decide) (by decide) (by decide) (by decide)
      (fun s0 x0 post hExec hDisp => by
        obtain ⟨_, _, _, _, _, _, _, hC, _, hRo, hMir, _⟩ := hExec
        have hPost : post = s0 := by
          simp only [pure, SolanaM.pure] at hDisp
          injection hDisp with _ hEq
          exact hEq.symm
        subst hPost
        have hMirX : RodataMirror x0.initMem x0.rodataBase sampleRodataBytes := by
          rw [hRo]
          exact hMir
        refine ⟨{ retCode := 0, finalMem := x0.initMem, finalHost := x0.hostState },
          trivial_machineHalts x0 hMirX, rfl, fun addr _ => congrFun hC.inputRep.1 addr⟩)
      (fun _ _ _ _ _ hDisp => by
        simp only [pure, SolanaM.pure] at hDisp
        cases hDisp)
  have ⟨hRic, hMir⟩ :=
    RuntimeInputContract.of_serializeTxWithRodata 8 sampleRodataBytes emptyChain [] [] ByteArray.empty
      progId defaultCpiHandler sbpfInitStackSp priv
      (by decide) (by decide) (by decide) (fun _ hm => by cases hm) (by decide)
      (fun addr hP => by
        rw [hP]
        decide)
  have hExec : ChainExecSpec sampleRodataBytes 8 cpiTcb s x :=
    ⟨emptyChain, progId, [], [], ByteArray.empty, defaultCpiHandler,
      rfl, hRic, rfl, rfl, hMir, rfl⟩
  have hByte0 : x.initMem 8 = 0x42 := by
    have h0 : x.initMem (8 + UInt64.ofNat 0) = LowerProofs.rodataByte sampleRodataBytes 0 :=
      hMir 0 (by decide)
    exact h0.trans (by decide)
  exact ⟨sampleRodata_elfValid, hRef, hExec, hRef.okRefines s x s hExec rfl, hByte0⟩

end LeanSVM.Svm
