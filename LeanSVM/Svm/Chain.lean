import LeanSVM.SBPF.AssembleSound
import LeanSVM.SBPF.ElfReadback
import LeanSVM.Compiler.RuntimeContractCore
import LeanSVM.Verify.ChainExt

/-!
# LeanSVM.Svm.Chain

Minimal statement-only compilation-chain interface (`lean-svm#124`).

Ties literal ELF/text/rodata byte arrays (`elfBytes`, `textBytes`, `rodataBytes`) directly to
`verifyCertifiedElfBytes`, `RuntimeInputContract`, `SolanaM` dispatch, and `RawMachineHalts`
(return code, `AccMemEq` account-memory agreement, trap-freedom, and determinism) without exposing
compiler validator definitions in the audited statement surface.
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
  { base with mem := overlayRodata rodataBase rodataBytes base.mem, roMapped := roMappedAt rodataBase rodataBytes }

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

/-- The complete PF_R image in the initially zeroed low memory. The payload
    mirror alone says nothing about the leading eight bytes or trailing padding. -/
def SegmentMirror (mem : UInt64 → UInt8) (pool : ByteArray) : Prop :=
  RodataMirror mem 8 pool ∧
  ∀ a : UInt64, a.toNat < roMappedSize pool →
    (a.toNat < 8 ∨ 8 + pool.size ≤ a.toNat) → mem a = 0

theorem overlayRodata_segment (pool : ByteArray) (mem : UInt64 → UInt8)
    (small : 8 + pool.size ≤ 2 ^ 64)
    (zero : ∀ a : UInt64, a.toNat < roMappedSize pool → mem a = 0) :
    SegmentMirror (overlayRodata 8 pool mem) pool := by
  refine ⟨overlayRodata_mirror _ _ _ small, ?_⟩
  intro a low outside
  unfold overlayRodata
  have base : (8 : UInt64).toNat = 8 := rfl
  rw [ite_eq_right (by omega)]
  exact zero a low

/-- The transaction serializer supplies the zero prefix and padding, even when the
    account bytes happen to contain other data. -/
theorem serializeTx_segment (pool : ByteArray) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (cpi : VerifyCpiHandler)
    (sp : UInt64) (small : 8 + pool.size ≤ STACK_MEM_LO.toNat) :
    SegmentMirror (serializeTxWithRodata 8 pool c metas signers ix progId cpi sp).mem pool := by
  have space : STACK_MEM_LO.toNat + 16 ≤ ACC_MEM_LO.toNat := by decide
  have maxAddr : ACC_MEM_LO.toNat ≤ 2^64 := by decide
  refine overlayRodata_segment pool (serializeMem c metas signers ix progId) (by omega) ?_
  intro a low
  unfold serializeMem
  unfold roMappedSize at low
  exact ite_eq_left (by split at low <;> omega)


theorem overlayRodata_above_accLo (rodataBase : UInt64) (rodataBytes : ByteArray)
    (mem : UInt64 → UInt8)
    (hDisj : rodataBase.toNat + rodataBytes.size ≤ ACC_MEM_LO.toNat)
    {addr : UInt64} (hAcc : ACC_MEM_LO.toNat ≤ addr.toNat) :
    overlayRodata rodataBase rodataBytes mem addr = mem addr := by
  unfold overlayRodata
  have hNot : ¬ (rodataBase.toNat ≤ addr.toNat ∧
      addr.toNat < rodataBase.toNat + rodataBytes.size) := by omega
  simp only [hNot, ↓reduceIte]

/-- `ValidSerializedInput` only depends on account memory (`≥ ACC_MEM_LO`). -/
theorem validSerializedInput_of_accMemEq {s1 s2 : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hAcc : AccMemEq s2 s1)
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
        rw [hAcc.readU64 hInLo (by omega)]
        exact hv.numAccsEq
      slotsValid := fun k hk => ?_
      ixLenEq := by
        rw [hAcc.readU64 (by omega) (by omega)]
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
    rw [hAcc.readU8 hpLo]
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
    rw [hAcc.readU8 hpLo,
      hAcc.readU8 (by omega),
      hAcc.readU8 (by omega),
      hAcc.readU8 (by omega),
      hAcc.readPubkey (by omega) (by omega),
      hAcc.readPubkey (by omega) (by omega),
      hAcc.readU64 (by omega) (by omega),
      hAcc.readU64 (by omega) (by omega)]
    exact hs

/-- Any serialized transaction from `serializeTxWithRodata` whose `.rodata` span lies
    below the stack satisfies `RuntimeInputContract` AND `RodataMirror` simultaneously. -/
theorem RuntimeInputContract.of_serializeTxWithRodata
    (rodataBase : UInt64) (rodataBytes : ByteArray)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (progId : Pubkey) (cpi : VerifyCpiHandler)
    (privateRegion : UInt64 → Prop)
    (hRoLow : rodataBase.toNat + rodataBytes.size ≤ STACK_MEM_LO.toNat)
    (hMaxAccs : metas.length ≤ 255)
    (hDataSmall : ∀ m ∈ metas,
      (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hNoWrap :
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 <
        2 ^ 64)
    (hPriv : ∀ addr : UInt64, privateRegion addr → addr.toNat < ACC_MEM_LO.toNat) :
    let s := serializeTxWithRodata rodataBase rodataBytes c metas signers ix progId cpi STACK_MEM_HI
    let x := Input.ofSvmState ACC_MEM_LO s sbpfInitStackSp rodataBase privateRegion
    RuntimeInputContract x s ∧ RodataMirror x.initMem rodataBase rodataBytes := by
  intro s x
  have hRoDisj : rodataBase.toNat + rodataBytes.size ≤ ACC_MEM_LO.toNat :=
    Nat.le_trans hRoLow (by decide)
  have hZero : LeanSVM.Compiler.Proofs.loadBytes s.mem stackCell .b8 = 0 := by
    refine (LeanSVM.Compiler.ProgramRefinement.loadBytes_eq_of_mem_agree _
      (serializeMem c metas signers ix progId) _ .b8 fun k hk => ?_).trans
      (ExecutionContract.loadBytes_serializeMem_stackCell _ _ _ _ _)
    change k < 8 at hk
    have hc : stackCell.toNat = 8590196728 := by decide
    have hlo : STACK_MEM_LO.toNat = 8589934592 := rfl
    have at_ : (stackCell + UInt64.ofNat k).toNat = 8590196728 + k := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := k) (by omega),
        Nat.mod_eq_of_lt (by omega), hc]
    change overlayRodata _ _ _ _ = _
    unfold overlayRodata
    rw [ite_eq_right (by omega)]
    rfl
  have hvBase := ExecutionContract.serializeTxWithCpiSp_valid_input
    c metas signers ix progId cpi STACK_MEM_HI hMaxAccs hDataSmall hNoWrap
  have hAccEq : ∀ addr : UInt64, ACC_MEM_LO.toNat ≤ addr.toNat →
      s.mem addr = (ExecutionContract.serializeTxWithCpiSp c metas signers ix progId cpi STACK_MEM_HI).mem addr :=
    fun addr hAcc => overlayRodata_above_accLo rodataBase rodataBytes _ hRoDisj hAcc
  have hv := validSerializedInput_of_accMemEq hAccEq hvBase
  have hAccLoLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  refine ⟨
    { inputRep := EntrypointSemantics.InputRep.ofSvmState ACC_MEM_LO s rodataBase privateRegion
      ptrEq := rfl
      stackGeometry := sbpfInitStackSp_geometry
      observableAccounts := hPriv
      cleanReturnData := ⟨rfl, rfl, rfl⟩
      supportedHostOps := ExecutionContract.solanaSyscallSem_unsupported_none
      cpiBaselineNone := rfl
      stackZero := hZero
      modelStackStart := rfl
      callerSlotsValid := ⟨txAccSpecs c metas signers, UInt64.ofNat ix.size, hv, rfl⟩ },
    overlayRodata_mirror rodataBase rodataBytes _ (by omega)⟩

/-- Admissible serialized-transaction execution context shared by ok/err refinement statements. -/
def ChainExecSpec (rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (s : SvmState) (x : Input) : Prop :=
  ∃ (c : Chain) (progId : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (cpi : VerifyCpiHandler),
    s = serializeTxWithRodata rodataBase rodataBytes c metas signers ix progId cpi STACK_MEM_HI ∧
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

/-! ### Non-Vacuity Witnesses (`ChainRefines` with Empty and Non-Zero `.rodata`) -/

private def trivialInsns : Array Insn :=
  #[.alu64Imm .mov .r0 0, .exit]

private def emitTrivial (rodataBytes : ByteArray) : ByteArray × AssembledText :=
  match emitElf trivialInsns rodataBytes with
  | .ok pair => pair
  | .error _ => (ByteArray.empty, ⟨ByteArray.empty, 0⟩)

private theorem eq_ok_unit_of_isOk {ε : Type} {r : Except ε Unit} (h : r.isOk = true) :
    r = .ok () := by
  cases r with
  | ok u =>
    cases u
    rfl
  | error _ => cases h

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

private theorem trivial_chain_witness
    {rodataBase : UInt64} {rodataBytes elfBytes : ByteArray} {asm : AssembledText}
    {cpiTcb : VerifyCpiHandler → Prop} (progId : Pubkey)
    (hElf : verifyCertifiedElfBytes elfBytes asm.bytes rodataBytes = .ok ())
    (hAsm : assemble trivialInsns rodataBase rodataBytes.size = .ok asm)
    (hRoDisj : rodataBase.toNat + rodataBytes.size ≤ STACK_MEM_LO.toNat)
    (hCpi : cpiTcb defaultCpiHandler) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithRodata rodataBase rodataBytes emptyChain [] [] ByteArray.empty progId
      defaultCpiHandler STACK_MEM_HI
    let priv : UInt64 → Prop := fun addr => addr = sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s sbpfInitStackSp rodataBase priv
    ChainRefines elfBytes asm.bytes rodataBytes rodataBase cpiTcb (fun _ => pure ()) ∧
    ChainExecSpec rodataBytes rodataBase cpiTcb s x ∧
    RawOutcome asm.bytes rodataBytes x 0 s ∧
    RodataMirror x.initMem rodataBase rodataBytes := by
  intro emptyChain s priv x
  have hRef :
      ChainRefines elfBytes asm.bytes rodataBytes rodataBase cpiTcb (fun _ => pure ()) :=
    ChainRefines.of_assembledMachine hElf hAsm
      (by decide) (by decide) (by decide) (by decide)
      (fun s0 x0 post hExec hDisp => by
        obtain ⟨_, _, _, _, _, _, _, hC, _, hRo, hMir, _⟩ := hExec
        have hPost : post = s0 := by
          simp only [pure, SolanaM.pure] at hDisp
          injection hDisp with _ hEq
          exact hEq.symm
        subst hPost
        have hMirX : RodataMirror x0.initMem x0.rodataBase rodataBytes := by
          rw [hRo]
          exact hMir
        refine ⟨{ retCode := 0, finalMem := x0.initMem, finalHost := x0.hostState },
          trivial_machineHalts x0 hMirX, rfl, fun addr _ => congrFun hC.inputRep.1 addr⟩)
      (fun _ _ _ _ _ hDisp => by
        simp only [pure, SolanaM.pure] at hDisp
        cases hDisp)
  have ⟨hRic, hMir⟩ :=
    RuntimeInputContract.of_serializeTxWithRodata rodataBase rodataBytes emptyChain [] []
      ByteArray.empty progId defaultCpiHandler priv hRoDisj
      (by decide) (fun _ hm => by cases hm) (by decide)
      (fun addr hP => by
        rw [hP]
        decide)
  have hExec : ChainExecSpec rodataBytes rodataBase cpiTcb s x :=
    ⟨emptyChain, progId, [], [], ByteArray.empty, defaultCpiHandler,
      rfl, hRic, rfl, rfl, hMir, hCpi⟩
  exact ⟨hRef, hExec, hRef.okRefines s x s hExec rfl, hMir⟩

private def trivialEmit : ByteArray × AssembledText := emitTrivial ByteArray.empty
private def trivialElf : ByteArray := trivialEmit.1
private def trivialAsm : AssembledText := trivialEmit.2

private theorem trivial_elfValid :
    verifyCertifiedElfBytes trivialElf trivialAsm.bytes ByteArray.empty = .ok () :=
  eq_ok_unit_of_isOk (by decide +kernel)

/-- Concrete non-vacuity witness: `ChainRefines` is genuinely inhabited for the trivial program
    `fun _ => pure ()` compiled to `mov64 r0, 0` followed by `exit` with a satisfiable `cpiTcb`
    and a concrete serialized transaction executing via `RawMachineHalts`. -/
theorem chainRefines_nonvacuous_witness (progId : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithRodata 0 ByteArray.empty emptyChain [] [] ByteArray.empty progId
      defaultCpiHandler STACK_MEM_HI
    let priv : UInt64 → Prop := fun addr => addr = sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s sbpfInitStackSp 0 priv
    ChainRefines trivialElf trivialAsm.bytes ByteArray.empty 0 (fun _ => True)
      (fun _ => pure ()) ∧
    ChainExecSpec ByteArray.empty 0 (fun _ => True) s x ∧
    RawOutcome trivialAsm.bytes ByteArray.empty x 0 s := by
  have ⟨hRef, hExec, hOut, _⟩ :=
    trivial_chain_witness (rodataBase := 0) (cpiTcb := fun _ => True)
      progId trivial_elfValid rfl (by decide) trivial
  exact ⟨hRef, hExec, hOut⟩

private def sampleRodataBytes : ByteArray := ⟨#[0x42, 0x01, 0xFF, 0x7A]⟩
private def sampleRodataEmit : ByteArray × AssembledText := emitTrivial sampleRodataBytes
private def sampleRodataElf : ByteArray := sampleRodataEmit.1
private def sampleRodataAsm : AssembledText := sampleRodataEmit.2

private theorem sampleRodata_elfValid :
    verifyCertifiedElfBytes sampleRodataElf sampleRodataAsm.bytes sampleRodataBytes = .ok () :=
  eq_ok_unit_of_isOk (by decide +kernel)

/-- Concrete non-zero `.rodata` non-vacuity witness (`lean-svm#125` Part 1):
    `ChainExecSpec` and `ChainRefines` are simultaneously inhabited for a program with non-empty,
    non-zero `.rodata` (`#[0x42, 0x01, 0xFF, 0x7A]` at `rodataBase = 8`), verifying
    `verifyCertifiedElfBytes`, `ChainExecSpec`, `RawOutcome` (`RawMachineHalts` with `retCode = 0`),
    and `x.initMem 8 = 0x42`. -/
theorem chainRefines_nonzero_rodata_witness (progId : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithRodata 8 sampleRodataBytes emptyChain [] [] ByteArray.empty progId
      defaultCpiHandler STACK_MEM_HI
    let priv : UInt64 → Prop := fun addr => addr = sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s sbpfInitStackSp 8 priv
    let cpiTcb : VerifyCpiHandler → Prop := fun cpi => cpi = defaultCpiHandler
    verifyCertifiedElfBytes sampleRodataElf sampleRodataAsm.bytes sampleRodataBytes = .ok () ∧
    ChainRefines sampleRodataElf sampleRodataAsm.bytes sampleRodataBytes 8 cpiTcb
      (fun _ => pure ()) ∧
    ChainExecSpec sampleRodataBytes 8 cpiTcb s x ∧
    RawOutcome sampleRodataAsm.bytes sampleRodataBytes x 0 s ∧
    x.initMem 8 = 0x42 := by
  have ⟨hRef, hExec, hOut, hMir⟩ :=
    trivial_chain_witness (rodataBase := 8) (cpiTcb := fun cpi => cpi = defaultCpiHandler)
      progId sampleRodata_elfValid rfl (by decide) rfl
  exact ⟨sampleRodata_elfValid, hRef, hExec, hOut, (hMir 0 (by decide)).trans (by decide)⟩

end LeanSVM.Svm
