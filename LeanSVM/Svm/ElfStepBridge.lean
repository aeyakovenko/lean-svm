import LeanSVM.Svm.ElfStepProof
import LeanSVM.Svm.ElfStepReadback
import LeanSVM.Compiler.EndToEndRefusal
import LeanSVM.Compiler.CpiInvokeSafe

/-!
# `CertifiedElf` from a compiler certificate (`lean-svm#173`)

From a compiler certificate and its front-end record, with `StartIndependent`, which is free for programs without
`.rodata` (`certifiedElf_of_noRodata`).
The same proof as `FullCursorReplayCertificate.toChainRefines_of_tcb`, started on the model's own state, for every
handler of calls that sees only the call, and keeping the calls that the certificate proves.
-/

set_option autoImplicit false

namespace LeanSVM.Svm

open LeanSVM LeanSVM.SBPF LeanSVM.SBPF.AssembleSound LeanSVM.Compiler LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ExecutionContract LeanSVM.Verify
open LeanSVM.Compiler.EndToEndRefusal LeanSVM.Compiler.LowerRefusal LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.StrictElfDischargeCursor
open LeanSVM.Compiler.HostSafeCert LeanSVM.Compiler.CpiSafe

/-- The model's start as the ELF has it: `.rodata` in memory. -/
def elfStart (rodataBase : UInt64) (rodata : ByteArray) (s : SvmState) : SvmState :=
  { s with mem := overlayRodata rodataBase rodata s.mem, roMapped := roMappedAt rodataBase rodata }

private theorem elfStart_toMeta (rodataBase : UInt64) (rodata : ByteArray) (s : SvmState) :
    (elfStart rodataBase rodata s).toMeta = { s.toMeta with roMapped := roMappedAt rodataBase rodata } := rfl

private theorem elfStart_stackSp (rodataBase : UInt64) (rodata : ByteArray) (s : SvmState) :
    (elfStart rodataBase rodata s).stackSp = s.stackSp := rfl

/-- Two runs end alike: both refuse, or both succeed with the same account memory and calls. -/
def SameResult : SvmStep Unit → SvmStep Unit → Prop
  | .ok _ a, .ok _ b => AccMemEq a b ∧ a.cpiCalls = b.cpiCalls
  | .err _ _, .err _ _ => True
  | _, _ => False

/-- `.rodata` being in memory changes neither whether the program succeeds nor, on success, its account memory and
calls (the codes of two errors are not compared). The one fact about the program that the certificate does not give
yet. -/
def StartIndependent (rodataBase : UInt64) (rodata : ByteArray) (entry : Ptr → SolanaM Unit) : Prop :=
  ∀ c metas signers data progId cpi linked returns, SolanaFacts progId cpi linked returns c metas signers data →
    SameResult (entry ACC_MEM_LO (instrStart c metas signers data progId cpi linked returns))
      (entry ACC_MEM_LO (elfStart rodataBase rodata (instrStart c metas signers data progId cpi linked returns)))

/-! ## The padding of the read-only segment -/

private theorem rodataByte_padded {r p : ByteArray} {n : Nat} (h : p.data = r.data ++ Array.replicate n 0) (i : Nat) :
    LowerProofs.rodataByte p i = LowerProofs.rodataByte r i := by
  unfold LowerProofs.rodataByte
  rw [h]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.getElem?_replicate]
  split
  · rfl
  · next above =>
    rw [Array.getElem?_eq_none (by omega)]
    split
    all_goals rfl

/-- Where memory is zero, mapping the zeros after `.rodata` changes nothing. -/
private theorem overlayRodata_padded {r p : ByteArray} {n : Nat} (h : p.data = r.data ++ Array.replicate n 0)
    (base : UInt64) (mem : UInt64 → UInt8) (zero : ∀ a : UInt64, a.toNat < base.toNat + p.size → mem a = 0) :
    overlayRodata base p mem = overlayRodata base r mem := by
  have size : p.size = r.size + n := by
    change p.data.size = r.data.size + n
    rw [h]
    simp
  funext a
  unfold overlayRodata
  by_cases here : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + r.size
  · rw [ite_eq_left here, ite_eq_left ⟨here.1, by omega⟩, rodataByte_padded h]
  · rw [ite_eq_right here]
    split
    · next padded =>
      rw [rodataByte_padded h, zero a padded.2]
      unfold LowerProofs.rodataByte
      have past : r.data.size ≤ a.toNat - base.toNat := by
        change r.size ≤ _
        omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none past]
      rfl
    · rfl

private theorem rawMachineRun_rodata (text r r' : ByteArray) (n : Nat) (s : MachineState) :
    rawMachineRun text r n s = rawMachineRun text r' n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold rawMachineRun
    rw [ih]
    rfl

private theorem rawMachineHalts_rodata {text r r' : ByteArray} {x : Input} {y : Output}
    (mirror : RodataMirror x.initMem x.rodataBase r') (h : RawMachineHalts text r x y) :
    RawMachineHalts text r' x y := by
  obtain ⟨s0, sN, hIn, ⟨fuel, run⟩, out⟩ := h
  exact ⟨s0, sN, ⟨hIn.1, mirror⟩, ⟨fuel, (rawMachineRun_rodata _ _ _ _ _).trans run⟩, out⟩

private theorem instrStart_below (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (data : ByteArray)
    (progId : Pubkey) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)) (a : UInt64)
    (below : a.toNat < ACC_MEM_LO.toNat) : (instrStart c metas signers data progId cpi linked returns).mem a = 0 := by
  change serializeMem c metas signers data progId a = 0
  unfold serializeMem
  exact ite_eq_left below

/-- Where the certificate puts `.rodata`. -/
def certRodataBase (c : FullCursorReplayCertificate) : UInt64 :=
  if c.optReplay.optProg.rodata.size > 0 then 8 else 0

/-- `elfInput` as the certificate has it, without the zeros that pad `.rodata`. -/
private def certInput (c : FullCursorReplayCertificate) (s : SvmState) : Input :=
  { ptr := ACC_MEM_LO
    initMem := overlayRodata (certRodataBase c) c.optReplay.optProg.rodata s.mem
    initStackSp := sbpfInitStackSp
    rodataBase := certRodataBase c
    hostState := { s.toMeta with roMapped := roMappedAt (certRodataBase c) c.optReplay.optProg.rodata } }

theorem certifiedElf_of_certificate (c : FullCursorReplayCertificate) (entry : Ptr → SolanaM Unit)
    (hAsm : c.checkAsmBridge = true) (hExt : checkExternNodes c.lowerReplay.ctx = true)
    (tcb : NamedFrontendTcb c entry)
    (calls : NoInvoke c ∨ Calls c entry)
    (independent : StartIndependent (certRodataBase c) c.optReplay.optProg.rodata entry) :
    CertifiedElf c.elfBytes entry := by
  simp only [FullCursorReplayCertificate.checkAsmBridge, Bool.and_eq_true, decide_eq_true_eq] at hAsm
  have roBound : (certRodataBase c).toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat := hAsm.2
  have run : ∀ c₀ metas signers data progId cpi linked returns,
      SolanaFacts progId cpi linked returns c₀ metas signers data → ∀ (rc : UInt64) (post : SvmState),
      let s := elfStart (certRodataBase c) c.optReplay.optProg.rodata
        (instrStart c₀ metas signers data progId cpi linked returns)
      let x := certInput c (instrStart c₀ metas signers data progId cpi linked returns)
      RuntimeInputContract x s ∧ (SolanaM.runEntry (entry ACC_MEM_LO) s = (rc, post) →
        (∃ z, RawMachineHalts c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata x z ∧ z.retCode = rc ∧
          AccMemEq (machineSvmState z) post ∧ z.finalHost.cpiCalls = post.cpiCalls) ∨
        (rc ≠ 0 ∧ ∀ z, ¬ RawMachineHalts c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata x z)) := by
    intro c₀ metas signers data progId cpi linked returns solana rc post s x
    have above : AccMemEq s (serializeTx c₀ metas signers data progId) := fun addr high =>
      overlayRodata_above_accLo _ _ _ (Nat.le_trans roBound (by decide)) high
    have valid : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c₀ metas signers) (UInt64.ofNat data.size) :=
      validSerializedInput_of_accMemEq above (serializeTx_valid_input c₀ metas signers data progId
        solana.bounds.1 solana.bounds.2.1 solana.bounds.2.2)
    have contract : RuntimeInputContract x s :=
      { inputRep := ⟨rfl, (elfStart_toMeta _ _ _).symm⟩
        ptrEq := rfl
        stackGeometry := sbpfInitStackSp_geometry
        observableAccounts := fun _ h => h.elim
        cleanReturnData := ⟨rfl, rfl, rfl⟩
        supportedHostOps := solanaSyscallSem_unsupported_none
        cpiBaselineNone := rfl
        stackZero := by
          refine (Compiler.ProgramRefinement.loadBytes_eq_of_mem_agree _ (serializeMem c₀ metas signers data progId)
            _ .b8 fun k hk => ?_).trans (Compiler.ExecutionContract.loadBytes_serializeMem_stackCell _ _ _ _ _)
          change k < 8 at hk
          have hc : stackCell.toNat = 8590196728 := by decide
          have hlo : STACK_MEM_LO.toNat = 8589934592 := rfl
          have at_ : (stackCell + UInt64.ofNat k).toNat = 8590196728 + k := by
            rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := k) (by omega),
              Nat.mod_eq_of_lt (by omega), hc]
          change overlayRodata _ _ (serializeMem c₀ metas signers data progId) _ = _
          unfold overlayRodata
          rw [ite_eq_right (by omega)]
        modelStackStart := (elfStart_stackSp _ _ _).trans rfl
        callerSlotsValid := ⟨_, _, valid, rfl⟩ }
    refine ⟨contract, fun entryRun => ?_⟩
    let priv := cursorSpillPriv c.optReplay.optProg c.frame c.machineReplay sbpfInitStackSp
    let x' : Input := { x with privateRegion := priv }
    have contract' : RuntimeInputContract x' s := contract.with_privateRegion priv c.cursorSpillPriv_below_acc
    have mirror : RodataMirror x.initMem (certRodataBase c) c.optReplay.optProg.rodata := by
      refine overlayRodata_mirror _ _ _ ?_
      have : STACK_MEM_LO.toNat ≤ 2 ^ 64 := by decide
      omega
    have respects := solana.seesOnlyTheCall (Compiler.LowerStackCell.CellByte true) fun a cell => by
      have low : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
      have := cell.2.2
      omega
    have input : CursorRuntimeInput c x' :=
      { spEq := rfl
        privEq := rfl
        rodata := mirror
        roBound := roBound
        cpiPriv := solana.seesOnlyTheCall priv c.cursorSpillPriv_below_acc
        cellCalls := cellCalls_of_certificate c entry tcb hExt calls x' s contract' rfl mirror roBound respects }
    have entryRun' : SolanaM.runEntry (entry x'.ptr) s = (rc, post) := entryRun
    have contractAbi := StrictElfDischarge.runtimeInputContract_abiObservation contract'
    have ha := c.toRuntimeAdmissibility contract' input (invokeSafe_of_certificate c entry tcb hExt calls x' s contract' rfl mirror roBound respects rfl)
    have clean := c.clean_of_contract contract' input
    have start := LowerStackCell.stackStart_of contract'.inputRep.2 contract'.modelStackStart
    have assembled := fun z => assemble_sound _ _ _
      { bytes := c.elfReplay.textChunk.bytes, insnCount := c.elfReplay.textChunk.endPc }
      (ElfReplay.assemble_of_replay c.elfReplay) hAsm.1.1.1.1 hAsm.1.1.1.2 hAsm.1.1.2 hAsm.1.2
      c.optReplay.optProg.rodata x z rfl
    rcases tcb.sourceCorrespondence (abiObservationInput x') s contractAbi.inputRep ⟨contractAbi, rfl⟩
        rc post entryRun' with source | ⟨nonzero, refused⟩
    · obtain ⟨z, halts, code, host, mem, _, _⟩ := c.machineHalts_of_admissible ha clean start contract'.stackZero source
      have halts' : MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z := by
        obtain ⟨s0, sN, hIn, hRun, hOut⟩ := halts
        exact ⟨s0, sN, hIn, hRun, hOut⟩
      exact .inl ⟨z, (assembled z).mp halts', code, mem, congrArg (fun h => h.cpiCalls) host⟩
    · refine .inr ⟨nonzero, fun z raw => ?_⟩
      have halts := (assembled z).mpr raw
      refine noMachineHalts_of_sourceRefuses c ha clean start contract'.stackZero hExt refused z ?_
      obtain ⟨s0, sN, hIn, hRun, hOut⟩ := halts
      exact ⟨s0, sN, hIn, hRun, hOut⟩
  -- The file maps the zeros that pad `.rodata` too, which changes nothing.
  have loads := elfLoads c.elfBytes _ _ c.hReadback
  obtain ⟨pad, padded⟩ := loads.padded
  have baseEq : elfRodataBase c.elfBytes = certRodataBase c := by
    have size : (elfRodata c.elfBytes).size = c.optReplay.optProg.rodata.size + pad := by
      change (elfRodata c.elfBytes).data.size = c.optReplay.optProg.rodata.data.size + pad
      rw [padded]
      simp
    unfold elfRodataBase certRodataBase
    by_cases none : c.optReplay.optProg.rodata.size = 0
    · rw [loads.empty none, none]
      rfl
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  have sameRuns : ∀ c₀ metas signers data progId cpi linked returns z,
      let s := instrStart c₀ metas signers data progId cpi linked returns
      (RawMachineHalts (elfText c.elfBytes) (elfRodata c.elfBytes) (elfInput c.elfBytes s) z ↔
        RawMachineHalts c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata (certInput c s) z) := by
    intro c₀ metas signers data progId cpi linked returns z s
    have zero : ∀ a : UInt64,
        a.toNat < (certRodataBase c).toNat + (elfRodata c.elfBytes).size → s.mem a = 0 := by
      intro a low
      refine instrStart_below _ _ _ _ _ _ _ _ a ?_
      have size : (elfRodata c.elfBytes).size = c.optReplay.optProg.rodata.size + pad := by
        change (elfRodata c.elfBytes).data.size = c.optReplay.optProg.rodata.data.size + pad
        rw [padded]
        simp
      have small := loads.short
      have : STACK_MEM_LO.toNat + 16 ≤ ACC_MEM_LO.toNat := by decide
      omega
    have same : elfInput c.elfBytes s = certInput c s := by
      unfold elfInput certInput
      rw [baseEq, overlayRodata_padded padded _ _ zero]
      simp only [roMappedAt, loads.mapped]
    have mirrorElf : RodataMirror (certInput c s).initMem (certRodataBase c) (elfRodata c.elfBytes) := by
      have h : (certInput c s).initMem = overlayRodata (certRodataBase c) (elfRodata c.elfBytes) s.mem :=
        (overlayRodata_padded padded _ _ zero).symm
      rw [h]
      refine overlayRodata_mirror _ _ _ ?_
      have : (certRodataBase c).toNat ≤ 8 := by
        unfold certRodataBase
        split
        all_goals decide
      have short := loads.short
      have : STACK_MEM_LO.toNat + 16 ≤ 2 ^ 63 := by decide
      omega
    have mirrorCert : RodataMirror (certInput c s).initMem (certRodataBase c) c.optReplay.optProg.rodata := by
      refine overlayRodata_mirror _ _ _ ?_
      have : STACK_MEM_LO.toNat ≤ 2 ^ 64 := by decide
      omega
    rw [same, loads.text]
    exact ⟨rawMachineHalts_rodata mirrorCert, rawMachineHalts_rodata mirrorElf⟩
  refine ⟨(congrArg (verifyCertifiedElfBytes c.elfBytes · (elfRodata c.elfBytes)) loads.text).trans loads.accepted,
    ?_, ?_⟩
  · intro c₀ metas signers data progId cpi linked returns post solana source
    have same := independent c₀ metas signers data progId cpi linked returns solana
    rw [source] at same
    cases there : entry ACC_MEM_LO (elfStart (certRodataBase c) c.optReplay.optProg.rodata
        (instrStart c₀ metas signers data progId cpi linked returns)) with
    | err code p =>
      rw [there] at same
      exact same.elim
    | ok u p =>
      rw [there] at same
      rcases (run _ _ _ _ _ _ _ _ solana 0 p).2 (by
        unfold SolanaM.runEntry
        rw [there]) with ⟨z, halts, rc, mem, calls⟩ | ⟨nonzero, _⟩
      · exact ⟨z, (sameRuns _ _ _ _ _ _ _ _ _).mpr halts, rc, mem.trans same.1.symm, calls.trans same.2.symm⟩
      · exact absurd rfl nonzero
  · intro c₀ metas signers data progId cpi linked returns code post z solana source elfHalts
    have halts := (sameRuns _ _ _ _ _ _ _ _ _).mp elfHalts
    have same := independent c₀ metas signers data progId cpi linked returns solana
    rw [source] at same
    cases there : entry ACC_MEM_LO (elfStart (certRodataBase c) c.optReplay.optProg.rodata
        (instrStart c₀ metas signers data progId cpi linked returns)) with
    | ok u p =>
      rw [there] at same
      exact same.elim
    | err code' p =>
      have nonzero := tcb.errNonZero _ _ code' p (run _ _ _ _ _ _ _ _ solana 0 p).1 rfl there
      rcases (run _ _ _ _ _ _ _ _ solana code' p).2 (by
        unfold SolanaM.runEntry
        simp only [there, beq_false_of_ne nonzero, Bool.false_eq_true, ↓reduceIte]) with
        ⟨z', halts', rc, _, _⟩ | ⟨_, none⟩
      · rw [rawMachineHalts_deterministic _ _ _ _ _ halts halts', rc]
        exact nonzero
      · exact (none z halts).elim

/-- What `certify --kernel-proof` states for a program without `.rodata`. -/
theorem certifiedElf_of_noRodata (c : FullCursorReplayCertificate) (entry : Ptr → SolanaM Unit)
    (hAsm : c.checkAsmBridge = true) (hExt : checkExternNodes c.lowerReplay.ctx = true)
    (hNoRo : c.optReplay.optProg.rodata.data.size = 0) (tcb : NamedFrontendTcb c entry)
    (calls : NoInvoke c ∨ Calls c entry) :
    CertifiedElf c.elfBytes entry := by
  refine certifiedElf_of_certificate c entry hAsm hExt tcb calls ?_
  have empty : c.optReplay.optProg.rodata = ByteArray.empty := ByteArray.ext (Array.eq_empty_of_size_eq_zero hNoRo)
  have base : certRodataBase c = 0 := by
    unfold certRodataBase
    rw [empty]
    rfl
  intro c₀ metas signers data progId cpi linked returns _
  have same : ∀ s : SvmState, s.roMapped = 0 → elfStart 0 ByteArray.empty s = s := fun s hz => by
    have mem : overlayRodata 0 ByteArray.empty s.mem = s.mem := funext fun addr => by simp [overlayRodata]
    unfold elfStart
    rw [mem, show roMappedAt 0 ByteArray.empty = s.roMapped from hz.symm]
  rw [base, empty, same (instrStart c₀ metas signers data progId cpi linked returns) rfl]
  cases entry ACC_MEM_LO (instrStart c₀ metas signers data progId cpi linked returns) with
  | ok u post => exact ⟨fun _ _ => rfl, rfl⟩
  | err e post => trivial

/-- The handler that the model starts with sees only the call. -/
theorem defaultCpiHandler_sees_only_the_call : SeesOnlyTheCall defaultCpiHandler (fun _ _ => none) :=
  fun priv _ => RuntimeCpiPrivacy.defaultCpiHandler_respects_private priv

end LeanSVM.Svm

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.certifiedElf_of_certificate"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.certifiedElf_of_noRodata"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.defaultCpiHandler_sees_only_the_call"
