import LeanSVM.Svm.Chain
import LeanSVM.Verify.CalleeLink

/-!
# LeanSVM.Svm.ChainCallee

CPI-callee entry for the compilation-chain statement (`lean-svm#172`), companion to
`LeanSVM.Svm.Chain` (which covers top-level transaction entry only).

The callee's input is the account list serialized by `marshalCpiCalleeStateWith` from the caller's
memory and `CpiInvocation`: signer and writable privileges are inherited from the caller, and
`cpiBaselineMem` is the marshaled memory. The result is the callee's return code and account
memory (`RawOutcome`), which `RawOutcome.commit_eq` carries into the caller's writeback
`commitCpiCalleeWritable`.

Not provided here: the context's state is `serializeCalleeWithRodata _ _ cs` (entry stack pointer
`sbpfInitStackSp`, `.rodata` overlaid), while `calleeLinkedCpiHandler` runs its `calleeEntry` on
`cs` itself. A composition over that handler (`lean-svm#170`) must still relate the two source runs.

`LeanSVM.Svm.Checker` does not list this module among those an `Audit` module may import.
-/

set_option autoImplicit false

namespace LeanSVM.Svm

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.SBPF.RawDecoder
open LeanSVM.SBPF.AssembleBridge
open LeanSVM.SBPF.AssembleSound
open LeanSVM.Compiler
open LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ExecutionContract
open LeanSVM.Verify

/-- `RuntimeInputContract` without `cpiBaselineNone`: the input domain of a CPI callee, whose
    `cpiBaselineMem` is `some` snapshot of its marshaled memory. -/
structure CalleeInputContract (x : Input) (s : SvmState) : Prop where
  inputRep : InputRep x s
  ptrEq : x.ptr = ACC_MEM_LO
  stackGeometry :
    0 < x.initStackSp.toNat ∧ x.initStackSp.toNat ≤ STACK_MEM_HI.toNat ∧ x.initStackSp.toNat % 8 = 0
  observableAccounts : ∀ addr : UInt64, x.privateRegion addr → addr.toNat < ACC_MEM_LO.toNat
  cleanReturnData : s.returnData = [] ∧ s.returnDataProgramId = [] ∧ s.cpiTrace = []
  supportedHostOps :
    ∀ sym : String, sym ∉ supportedHostSyscalls →
      ∀ args mem md, CompileProofs.solanaSyscallSem.call sym args mem md = none
  /-- The model's `stackAlloc` starts at the top of the stack region. -/
  modelStackStart : s.stackSp = STACK_MEM_HI
  callerSlotsValid :
    ∃ specs ixLen, ValidSerializedInput s x.ptr specs ixLen ∧
      x.hostState.callerSlots = callerSlotsOfSpecs x.ptr specs

/-- Every top-level input is also admissible for the weaker callee contract. -/
theorem CalleeInputContract.of_runtime {x : Input} {s : SvmState} (h : RuntimeInputContract x s) :
    CalleeInputContract x s :=
  ⟨h.inputRep, h.ptrEq, h.stackGeometry, h.observableAccounts, h.cleanReturnData,
    h.supportedHostOps, h.modelStackStart, h.callerSlotsValid⟩

theorem CalleeInputContract.with_privateRegion {x : Input} {s : SvmState}
    (h : CalleeInputContract x s) (priv : UInt64 → Prop)
    (hPriv : ∀ addr : UInt64, priv addr → addr.toNat < ACC_MEM_LO.toNat) :
    CalleeInputContract { x with privateRegion := priv } s :=
  ⟨h.inputRep.with_privateRegion priv, h.ptrEq, h.stackGeometry, hPriv, h.cleanReturnData,
    h.supportedHostOps, h.modelStackStart, h.callerSlotsValid⟩

/-- A marshaled callee state at the model's stack start with `.rodata` overlaid. -/
def serializeCalleeWithRodata (rodataBase : UInt64) (rodataBytes : ByteArray)
    (cs : SvmState) : SvmState :=
  { cs with mem := overlayRodata rodataBase rodataBytes cs.mem, stackSp := STACK_MEM_HI,
            roMapped := roMappedAt rodataBase rodataBytes }

/-- The marshaler zeroes low memory before the callee's own pool is installed. -/
theorem serializeCallee_segment (pool : ByteArray) (id : Pubkey) (mem : UInt64 → UInt8)
    (inv : CpiInvocation) (inner : VerifyCpiHandler) (linked : List (List UInt8)) (cs : SvmState)
    (marshal : marshalCpiCalleeStateWith id mem inv inner linked = some cs)
    (small : 8 + pool.size ≤ STACK_MEM_LO.toNat) :
    SegmentMirror (serializeCalleeWithRodata 8 pool cs).mem pool := by
  have space : STACK_MEM_LO.toNat + 16 ≤ ACC_MEM_LO.toNat := by decide
  have maxAddr : ACC_MEM_LO.toNat ≤ 2^64 := by decide
  unfold marshalCpiCalleeStateWith at marshal
  split at marshal
  · cases marshal
    refine overlayRodata_segment pool (marshalCpiCalleeMem id mem inv) (by omega) ?_
    intro a low
    unfold marshalCpiCalleeMem
    unfold roMappedSize at low
    exact ite_eq_left (by split at low <;> omega)
  · contradiction

/-- Admissible CPI-callee execution context: `s` is the marshaled account list of the CPI
    `(callerMem, inv)` targeting `calleeId`, and `cpiTcb` constrains the callee's own handler. -/
def CalleeChainExecSpec (rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (s : SvmState) (x : Input) : Prop :=
  ∃ (calleeId : Pubkey) (callerMem : UInt64 → UInt8) (inv : CpiInvocation)
    (inner : VerifyCpiHandler) (linked : List (List UInt8)) (cs : SvmState),
    marshalCpiCalleeStateWith calleeId callerMem inv inner linked = some cs ∧
    s = serializeCalleeWithRodata rodataBase rodataBytes cs ∧
    CalleeInputContract x s ∧
    x.initStackSp = sbpfInitStackSp ∧
    x.rodataBase = rodataBase ∧
    RodataMirror x.initMem rodataBase rodataBytes ∧
    cpiTcb inner

/-- Compilation-chain refinement of a deployed sBPF v3 ELF when entered through CPI. -/
structure CalleeChainRefines (elfBytes textBytes rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (dispatch : Ptr → SolanaM Unit) : Prop where
  elfValid : verifyCertifiedElfBytes elfBytes textBytes rodataBytes = .ok ()
  okRefines :
    ∀ (s : SvmState) (x : Input) (post : SvmState),
      CalleeChainExecSpec rodataBytes rodataBase cpiTcb s x →
      dispatch ACC_MEM_LO s = .ok () post →
      RawOutcome textBytes rodataBytes x 0 post
  errRefines :
    ∀ (s : SvmState) (x : Input) (errCode : UInt64) (post : SvmState),
      CalleeChainExecSpec rodataBytes rodataBase cpiTcb s x →
      dispatch ACC_MEM_LO s = .err errCode post →
      RawOutcome textBytes rodataBytes x errCode post

/-- Both entry paths of one ELF against one source `dispatch`. -/
structure ChainRefinesWithCallee (elfBytes textBytes rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (dispatch : Ptr → SolanaM Unit) : Prop where
  top : ChainRefines elfBytes textBytes rodataBytes rodataBase cpiTcb dispatch
  callee : CalleeChainRefines elfBytes textBytes rodataBytes rodataBase cpiTcb dispatch

/-- Callee analogue of `ChainRefines.of_assembledMachine`. -/
theorem CalleeChainRefines.of_assembledMachine {elfBytes rodataBytes : ByteArray}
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
        CalleeChainExecSpec rodataBytes roBase cpiTcb s x →
        dispatch ACC_MEM_LO s = .ok () post →
        ∃ z : Output, MachineHalts insns rodataBytes x z ∧ z.retCode = 0 ∧
          AccMemEq (machineSvmState z) post)
    (hErr :
      ∀ (s : SvmState) (x : Input) (errCode : UInt64) (post : SvmState),
        CalleeChainExecSpec rodataBytes roBase cpiTcb s x →
        dispatch ACC_MEM_LO s = .err errCode post →
        ∃ z : Output, MachineHalts insns rodataBytes x z ∧ z.retCode = errCode ∧
          AccMemEq (machineSvmState z) post) :
    CalleeChainRefines elfBytes asm.bytes rodataBytes roBase cpiTcb dispatch where
  elfValid := hElf
  okRefines := fun s x post hExec hDisp => by
    have ⟨_, _, _, _, _, _, _, _, _, _, hRo, _, _⟩ := hExec
    obtain ⟨z, hMach, hRet, hAcc⟩ := hOk s x post hExec hDisp
    exact RawOutcome.of_machineHalts hAsm hUniq hRegs hCall32 hSys hRo hMach hRet hAcc
  errRefines := fun s x errCode post hExec hDisp => by
    have ⟨_, _, _, _, _, _, _, _, _, _, hRo, _, _⟩ := hExec
    obtain ⟨z, hMach, hRet, hAcc⟩ := hErr s x errCode post hExec hDisp
    exact RawOutcome.of_machineHalts hAsm hUniq hRegs hCall32 hSys hRo hMach hRet hAcc

/-- Every successfully marshaled callee yields an admissible context, so `CalleeChainExecSpec`
    is inhabited whenever the caller's CPI passes Agave serialization bounds. -/
theorem CalleeChainExecSpec.of_marshal
    {rodataBase : UInt64} {rodataBytes : ByteArray} {cpiTcb : VerifyCpiHandler → Prop}
    {calleeId : Pubkey} {callerMem : UInt64 → UInt8} {inv : CpiInvocation}
    {inner : VerifyCpiHandler} {linked : List (List UInt8)} {cs : SvmState}
    (hMar : marshalCpiCalleeStateWith calleeId callerMem inv inner linked = some cs)
    (hRoDisj : rodataBase.toNat + rodataBytes.size ≤ ACC_MEM_LO.toNat)
    (hCpi : cpiTcb inner) (priv : UInt64 → Prop)
    (hPriv : ∀ addr : UInt64, priv addr → addr.toNat < ACC_MEM_LO.toNat) :
    let s := serializeCalleeWithRodata rodataBase rodataBytes cs
    CalleeChainExecSpec rodataBytes rodataBase cpiTcb s
      (Input.ofSvmState ACC_MEM_LO s sbpfInitStackSp rodataBase priv) := by
  intro s
  have hFields : cs.returnData = [] ∧ cs.returnDataProgramId = [] ∧ cs.cpiTrace = [] ∧
      cs.callerSlots =
        callerSlotsOfSpecs ACC_MEM_LO (cpiCalleeAccSpecs callerMem inv) := by
    have h := hMar
    unfold marshalCpiCalleeStateWith at h
    cases hb : cpiCalleeMarshalBoundsBool callerMem inv with
    | false => simp [hb] at h
    | true =>
      simp only [hb, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl, rfl⟩
  have hv : ValidSerializedInput s ACC_MEM_LO (cpiCalleeAccSpecs callerMem inv) inv.dataLen :=
    validSerializedInput_of_accMemEq (s1 := cs) (s2 := s)
      (fun _ hAcc => overlayRodata_above_accLo rodataBase rodataBytes _ hRoDisj hAcc)
      (marshalCpiCalleeState_valid_input hMar)
  have hAccLoLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  refine ⟨calleeId, callerMem, inv, inner, linked, cs, hMar, rfl, ?_, rfl, rfl,
    overlayRodata_mirror rodataBase rodataBytes _ (by omega), hCpi⟩
  exact
    { inputRep := InputRep.ofSvmState ACC_MEM_LO s rodataBase priv
      ptrEq := rfl
      stackGeometry := sbpfInitStackSp_geometry
      observableAccounts := hPriv
      cleanReturnData := ⟨hFields.1, hFields.2.1, hFields.2.2.1⟩
      supportedHostOps := solanaSyscallSem_unsupported_none
      modelStackStart := rfl
      callerSlotsValid := ⟨_, _, hv, hFields.2.2.2⟩ }

/-! ### Caller-side writeback transport -/

private theorem memPatchRange_src_congr {base m1 m2 : UInt64 → UInt8} {dst src : UInt64}
    {len : Nat} (h : ∀ i, i < len → m1 (src + UInt64.ofNat i) = m2 (src + UInt64.ofNat i)) :
    memPatchRange base m1 dst src len = memPatchRange base m2 dst src len := by
  funext a
  unfold memPatchRange
  by_cases hIn : dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + len
  · simp only [hIn, and_self, ↓reduceIte]
    exact h _ (by omega)
  · simp only [hIn, ↓reduceIte]

private theorem commitOneCpiAccount_congr {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {s1 s2 : SvmState} (hEq : AccMemEq s1 s2) {slot : Ptr} {info : CpiAccountInfo}
    (hLo : ACC_MEM_LO.toNat ≤ slot.toNat)
    (hHi : slot.toNat + 88 + commitDataRoom info < 2 ^ 64) (cur : UInt64 → UInt8) :
    commitOneCpiAccount origMem inv s1 slot info cur =
      commitOneCpiAccount origMem inv s2 slot info cur := by
  have hOff : ∀ off : UInt64, off.toNat ≤ 88 → (slot + off).toNat = slot.toNat + off.toNat :=
    fun off hoff => u64_add_toNat_noWrap (by omega)
  have hPatch : ∀ (base : UInt64 → UInt8) (dst src : UInt64) (len : Nat),
      ACC_MEM_LO.toNat ≤ src.toNat → src.toNat + len < 2 ^ 64 →
      memPatchRange base s1.mem dst src len = memPatchRange base s2.mem dst src len :=
    fun base dst src len hS hW => memPatchRange_src_congr fun i hi => by
      have hAdd : (src + UInt64.ofNat i).toNat = src.toNat + i :=
        u64_add_ofNat_toNat_noWrap (by omega)
      exact hEq _ (by omega)
  have h40 : (slot + ABI.accOwnerOffset).toNat = slot.toNat + 40 := hOff _ (by decide)
  have h72 : (slot + ABI.accLamportsOffset).toNat = slot.toNat + 72 := hOff _ (by decide)
  have h80 : (slot + ABI.accDataLenOffset).toNat = slot.toNat + 80 := hOff _ (by decide)
  have h88 : (AccountView.dataPtr slot).toNat = slot.toNat + 88 := hOff ABI.accDataOffset (by decide)
  have hLam : s1.readU64 (slot + ABI.accLamportsOffset) =
      s2.readU64 (slot + ABI.accLamportsOffset) := hEq.readU64 (by omega) (by omega)
  have hRoom : info.dataLen.toNat ≤ commitDataRoom info := by unfold commitDataRoom; omega
  have hNew : s1.readU64 (slot + ABI.accDataLenOffset) =
      s2.readU64 (slot + ABI.accDataLenOffset) := hEq.readU64 (by omega) (by omega)
  have hCopy : commitCopyLen s1 slot info = commitCopyLen s2 slot info := by
    unfold commitCopyLen; rw [hNew]
  have hLe := commitCopyLen_le_room s2 slot info
  unfold commitOneCpiAccount
  dsimp only
  simp only [hLam, hCopy, hPatch _ _ (slot + ABI.accOwnerOffset) 32 (by omega) (by omega),
    hPatch _ _ (slot + ABI.accDataLenOffset) 8 (by omega) (by omega),
    hPatch _ _ (AccountView.dataPtr slot) (commitCopyLen s2 slot info) (by omega) (by omega)]

private theorem commitGo_congr {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {s1 s2 : SvmState} (hEq : AccMemEq s1 s2) (all : List SerializedAccSpec) :
    ∀ (infos : List CpiAccountInfo) (specs : List SerializedAccSpec) (idx : Nat)
      (cur : UInt64 → UInt8),
      (∀ k info spec, infos[k]? = some info → specs[k]? = some spec → spec.isDup = false →
        ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO all (idx + k)).toNat ∧
        (accPtr ACC_MEM_LO all (idx + k)).toNat + 88 + commitDataRoom info < 2 ^ 64) →
      commitCpiCalleeWritableGo origMem inv all s1 idx infos specs cur =
        commitCpiCalleeWritableGo origMem inv all s2 idx infos specs cur := by
  intro infos
  induction infos with
  | nil =>
    intro specs idx cur _
    rfl
  | cons info rest ih =>
    intro specs idx cur hFit
    cases specs with
    | nil => rfl
    | cons spec srest =>
      have hTail : ∀ k i sp, rest[k]? = some i → srest[k]? = some sp → sp.isDup = false →
          ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO all (idx + 1 + k)).toNat ∧
          (accPtr ACC_MEM_LO all (idx + 1 + k)).toNat + 88 + commitDataRoom i < 2 ^ 64 :=
        fun k i sp hi hsp hd => by
          rw [show idx + 1 + k = idx + (k + 1) by omega]
          exact hFit (k + 1) i sp hi hsp hd
      unfold commitCpiCalleeWritableGo
      cases hDup : spec.isDup with
      | true =>
        simp only [↓reduceIte]
        exact ih srest (idx + 1) _ hTail
      | false =>
        have h0 := hFit 0 info spec rfl rfl hDup
        rw [Nat.add_zero] at h0
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [commitOneCpiAccount_congr hEq h0.1 h0.2]
        exact ih srest (idx + 1) _ hTail

private theorem calleeSpecs_dataLen (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    ∀ (infos : List CpiAccountInfo) (seen : List Pubkey) (k : Nat) (info : CpiAccountInfo)
      (spec : SerializedAccSpec), infos[k]? = some info →
      (cpiCalleeAccSpecsAux mem inv seen infos)[k]? = some spec → spec.isDup = false →
      spec.dataLen = info.dataLen := by
  intro infos
  induction infos with
  | nil =>
    intro _ k _ _ h
    simp at h
  | cons head rest ih =>
    intro seen k info spec hi hs hd
    unfold cpiCalleeAccSpecsAux at hs
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hs
      subst hi
      cases hf : findKeyIdx (cpiInfoKey mem head) seen.reverse with
      | some j =>
        simp only [hf] at hs
        subst hs
        cases hd
      | none =>
        simp only [hf] at hs
        subst hs
        rfl
    | succ k =>
      simp only [List.getElem?_cons_succ] at hi hs
      exact ih _ k info spec hi hs hd

/-- **Callee side of the caller's CPI writeback**: final callee states that agree on account
    memory commit identical bytes back into the caller, so the machine's `RawOutcome` state can
    replace the source `post` in `commitCpiCalleeWritable`. -/
theorem commitCpiCalleeWritable_congr
    {calleeId : Pubkey} {callerMem : UInt64 → UInt8} {inv : CpiInvocation}
    {inner : VerifyCpiHandler} {linked : List (List UInt8)} {cs s1 s2 : SvmState}
    (hMar : marshalCpiCalleeStateWith calleeId callerMem inv inner linked = some cs)
    (hEq : AccMemEq s1 s2) :
    commitCpiCalleeWritable callerMem inv s1 = commitCpiCalleeWritable callerMem inv s2 := by
  have hB := (marshalCpiCalleeStateWith_elim hMar).1
  have hv := marshalCpiCalleeState_valid_input hMar
  unfold commitCpiCalleeWritable
  cases hRes : resolveCpiInfos callerMem inv with
  | none => rfl
  | some resolved =>
    have hSpecs : cpiCalleeAccSpecs callerMem inv = cpiCalleeAccSpecsOf callerMem inv resolved := by
      unfold cpiCalleeAccSpecs
      rw [hRes]
    simp only [CpiCalleeMarshalBounds, hRes] at hB
    obtain ⟨_, hSmall, hNoWrap⟩ := hB
    rw [hSpecs] at hv hNoWrap
    dsimp only
    refine commitGo_congr hEq _ _ _ _ _ fun k info spec hi hs hd => ?_
    rw [Nat.zero_add]
    obtain ⟨hk, hGet⟩ := List.getElem?_eq_some_iff.mp hs
    have hLen : spec.dataLen = info.dataLen :=
      calleeSpecs_dataLen callerMem inv resolved [] k info spec hi hs hd
    have hPtr := hv.accPtr_toNat (Nat.le_of_lt hk)
    have hTot := accOffsetNat_add_stride_le_total hk
    have hStride := (accStride_bounds info.dataLen (hSmall info (List.mem_of_getElem? hi))).1
    have hStrideEq : ((cpiCalleeAccSpecsOf callerMem inv resolved)[k]'hk).stride =
        (info.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      rw [hGet]
      simp only [SerializedAccSpec.stride, hd, Bool.false_eq_true, ↓reduceIte, hLen]
    rw [hStrideEq] at hTot
    unfold commitDataRoom
    have room : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
    omega

/-- The machine's final account memory drives the caller's writeback exactly as the source
    callee's `post` does. -/
theorem RawOutcome.commit_eq
    {textBytes rodataBytes : ByteArray} {x : Input} {rc : UInt64} {post : SvmState}
    {calleeId : Pubkey} {callerMem : UInt64 → UInt8} {inv : CpiInvocation}
    {inner : VerifyCpiHandler} {linked : List (List UInt8)} {cs : SvmState}
    (hMar : marshalCpiCalleeStateWith calleeId callerMem inv inner linked = some cs)
    (hOut : RawOutcome textBytes rodataBytes x rc post) :
    ∃ z : Output, RawMachineHalts textBytes rodataBytes x z ∧ z.retCode = rc ∧
      commitCpiCalleeWritable callerMem inv (machineSvmState z) =
        commitCpiCalleeWritable callerMem inv post := by
  obtain ⟨z, hHalt, hRc, hAcc, _, _⟩ := hOut
  exact ⟨z, hHalt, hRc, commitCpiCalleeWritable_congr hMar hAcc⟩

end LeanSVM.Svm
