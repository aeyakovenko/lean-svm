import LeanSVM.Svm.ElfStepProof
import LeanSVM.Compiler.StrictElfDischargeCursor

/-!
# `ElfMatches` for the bytes of a certified ELF (`lean-svm#173`)

From a compiler certificate and its front-end record, with one more fact about the program (`StartIndependent`).
The same proof as `FullCursorReplayCertificate.toChainRefines_of_tcb`, started on the model's own state, for every
handler of calls that sees only the call, and keeping the calls that the certificate proves.
-/

set_option autoImplicit false

namespace LeanSVM.Svm

open LeanSVM LeanSVM.SBPF LeanSVM.SBPF.AssembleSound LeanSVM.Compiler LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ExecutionContract LeanSVM.Verify
open LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.StrictElfDischargeCursor LeanSVM.Compiler.LowerReachEndToEnd

/-- Where the certificate puts `.rodata`. -/
def certRodataBase (c : FullCursorReplayCertificate) : UInt64 :=
  if c.optReplay.optProg.rodata.size > 0 then 8 else 0

theorem elfMatches_of_certificate (c : FullCursorReplayCertificate) (entry : Ptr → SolanaM Unit)
    (hAsm : c.checkAsmBridge = true) (tcb : NamedFrontendTcb c entry)
    (independent : StartIndependent (certRodataBase c) c.optReplay.optProg.rodata entry) :
    verifyCertifiedElfBytes c.elfBytes c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata = .ok () ∧
      ElfMatches c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata (certRodataBase c) entry := by
  refine ⟨c.hReadback, ?_⟩
  simp only [FullCursorReplayCertificate.checkAsmBridge, Bool.and_eq_true, decide_eq_true_eq] at hAsm
  have roBound : (certRodataBase c).toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat := hAsm.2
  have run : ∀ c₀ metas signers data progId cpi linked returns,
      SolanaFacts progId cpi linked returns c₀ metas signers data → ∀ (rc : UInt64) (post : SvmState),
      let s := elfStart (certRodataBase c) c.optReplay.optProg.rodata
        (instrStart c₀ metas signers data progId cpi linked returns)
      let x := elfInput (certRodataBase c) c.optReplay.optProg.rodata
        (instrStart c₀ metas signers data progId cpi linked returns)
      RuntimeInputContract x s ∧ (SolanaM.runEntry (entry ACC_MEM_LO) s = (rc, post) →
        ∃ z, RawMachineHalts c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata x z ∧ z.retCode = rc ∧
          AccMemEq (machineSvmState z) post ∧ z.finalHost.cpiCalls = post.cpiCalls) := by
    intro c₀ metas signers data progId cpi linked returns solana rc post s x
    have above : AccMemEq s (serializeTx c₀ metas signers data progId) := fun addr high =>
      overlayRodata_above_accLo _ _ _ (Nat.le_trans roBound (by decide)) high
    have valid : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c₀ metas signers) (UInt64.ofNat data.size) :=
      validSerializedInput_of_accMemEq above (serializeTx_valid_input c₀ metas signers data progId
        solana.bounds.1 solana.bounds.2.1 solana.bounds.2.2)
    have contract : RuntimeInputContract x s :=
      { inputRep := ⟨rfl, rfl, rfl⟩
        ptrEq := rfl
        stackGeometry := sbpfInitStackSp_geometry
        observableAccounts := fun _ h => h.elim
        cleanReturnData := ⟨rfl, rfl, rfl⟩
        supportedHostOps := solanaSyscallSem_unsupported_none
        cpiBaselineNone := rfl
        callerOrigLensValid := ⟨_, _, valid, fun k hk hNd => by
          have lens : x.hostState.callerSlotOrigDataLens =
              origDataLensOfSpecs ACC_MEM_LO (txAccSpecs c₀ metas signers) := rfl
          have ptr : x.ptr = ACC_MEM_LO := rfl
          rw [ptr, lens, valid.origDataLensOfSpecs_accPtr hk hNd]
          rfl⟩ }
    refine ⟨contract, fun entryRun => ?_⟩
    let priv := cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay sbpfInitStackSp
    let x' : Input := { x with privateRegion := priv }
    have contract' : RuntimeInputContract x' s := contract.with_privateRegion priv c.cursorSpillPriv_below_acc
    have mirror : RodataMirror x.initMem (certRodataBase c) c.optReplay.optProg.rodata := by
      refine overlayRodata_mirror _ _ _ ?_
      have : STACK_MEM_LO.toNat ≤ 2 ^ 64 := by decide
      omega
    have input : CursorRuntimeInput c x' :=
      { spEq := rfl
        privEq := rfl
        rodata := mirror
        roBound := roBound
        cpiPriv := solana.seesOnlyTheCall priv c.cursorSpillPriv_below_acc }
    have entryRun' : SolanaM.runEntry (entry x'.ptr) s = (rc, post) := entryRun
    obtain ⟨z, halts, code, host, mem, _, _⟩ :=
      c.machineHalts_of_runEntry_cert (fun _ _ h => h.1)
        (fun _ _ h => ⟨StrictElfDischarge.runtimeInputContract_abiObservation h.1, h.2⟩)
        entry tcb.sourceCorrespondence ⟨contract', rfl⟩ input
        (tcb.toCursorObligationsCert (StrictElfDischarge.runtimeInputContract_abiObservation contract') rfl) entryRun'
    have halts' : MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z := by
      obtain ⟨s0, sN, hIn, hRun, hOut⟩ := halts
      exact ⟨s0, sN, hIn, hRun, hOut⟩
    have raw : RawMachineHalts c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata x z :=
      (assemble_sound _ _ _ { bytes := c.elfReplay.textChunk.bytes, insnCount := c.elfReplay.textChunk.endPc }
        (ElfReplay.assemble_of_replay c.elfReplay) hAsm.1.1.1.1 hAsm.1.1.1.2 hAsm.1.1.2 hAsm.1.2
        _ x z rfl).mp halts'
    exact ⟨z, raw, code, mem, congrArg (fun h => h.cpiCalls) host⟩
  constructor
  · intro c₀ metas signers data progId cpi linked returns post solana source
    have same := independent c₀ metas signers data progId cpi linked returns solana.bounds
    rw [source] at same
    cases there : entry ACC_MEM_LO (elfStart (certRodataBase c) c.optReplay.optProg.rodata
        (instrStart c₀ metas signers data progId cpi linked returns)) with
    | err code p =>
      rw [there] at same
      exact same.elim
    | ok u p =>
      rw [there] at same
      obtain ⟨z, halts, rc, mem, calls⟩ := (run _ _ _ _ _ _ _ _ solana 0 p).2 (by
        unfold SolanaM.runEntry
        rw [there])
      exact ⟨z, halts, rc, mem.trans same.1.symm, calls.trans same.2.symm⟩
  · intro c₀ metas signers data progId cpi linked returns code post z solana source halts
    have same := independent c₀ metas signers data progId cpi linked returns solana.bounds
    rw [source] at same
    cases there : entry ACC_MEM_LO (elfStart (certRodataBase c) c.optReplay.optProg.rodata
        (instrStart c₀ metas signers data progId cpi linked returns)) with
    | ok u p =>
      rw [there] at same
      exact same.elim
    | err code' p =>
      have nonzero := tcb.errNonZero _ _ code' p (run _ _ _ _ _ _ _ _ solana 0 p).1 rfl there
      obtain ⟨z', halts', rc, _, _⟩ := (run _ _ _ _ _ _ _ _ solana code' p).2 (by
        unfold SolanaM.runEntry
        simp only [there, beq_false_of_ne nonzero, Bool.false_eq_true, ↓reduceIte])
      rw [rawMachineHalts_deterministic _ _ _ _ _ halts halts', rc]
      exact nonzero

/-! ## `StartIndependent` for programs that do not use the stack cursor, without `.rodata` -/

/-- The result of a run, with the stack cursor set to `sp`. -/
def moveSp {α : Type} (sp : UInt64) : SvmStep α → SvmStep α
  | .ok a t => .ok a { t with stackSp := sp }
  | .err code t => .err code { t with stackSp := sp }

/-- `m` neither reads nor moves the stack cursor. -/
def StackBlind {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (sp : UInt64), m { s with stackSp := sp } = moveSp sp (m s)

namespace StackBlind
variable {α β : Type}

theorem pure (a : α) : StackBlind (Pure.pure a : SolanaM α) := fun _ _ => rfl
theorem fail (code : UInt64) : StackBlind (SolanaM.fail code : SolanaM α) := fun _ _ => rfl
theorem load (p : Ptr) : StackBlind (rawLoadU64 p) := fun _ _ => rfl
theorem store (p : Ptr) (v : UInt64) : StackBlind (rawStoreU64 p v) := fun s sp => by
  simp only [rawStoreU64, moveSp, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]

theorem bind {m : SolanaM α} {f : α → SolanaM β} (hm : StackBlind m) (hf : ∀ a, StackBlind (f a)) :
    StackBlind (m >>= f) := by
  intro s sp
  change SolanaM.bind m f _ = moveSp sp (SolanaM.bind m f s)
  unfold SolanaM.bind
  rw [hm s sp]
  cases m s with
  | ok a t => exact hf a t sp
  | err code t => rfl

theorem ite {c : Prop} [Decidable c] {m n : SolanaM α} (hm : StackBlind m) (hn : StackBlind n) :
    StackBlind (if c then m else n) := by
  split
  · exact hm
  · exact hn

end StackBlind

theorem startIndependent_of_stackBlind {entry : Ptr → SolanaM Unit} (blind : StackBlind (entry ACC_MEM_LO)) :
    StartIndependent 0 ByteArray.empty entry := by
  intro c metas signers data progId cpi linked returns _
  have nothing : ∀ s : SvmState, elfStart 0 ByteArray.empty s = { s with stackSp := sbpfInitStackSp } := by
    intro s
    have mem : overlayRodata 0 ByteArray.empty s.mem = s.mem := by
      funext a
      have none : ¬ ((0 : UInt64).toNat ≤ a.toNat ∧ a.toNat < (0 : UInt64).toNat + ByteArray.empty.size) := by
        simp
      simp only [overlayRodata, none, ↓reduceIte]
    simp only [elfStart, mem]
  rw [nothing, blind (instrStart c metas signers data progId cpi linked returns) sbpfInitStackSp]
  cases entry ACC_MEM_LO (instrStart c metas signers data progId cpi linked returns) with
  | ok u t =>
    simp only [moveSp, SameResult]
    exact ⟨fun _ _ => rfl, trivial⟩
  | err code t => simp only [moveSp, SameResult]

/-- The handler that the model starts with sees only the call. -/
theorem defaultCpiHandler_sees_only_the_call : SeesOnlyTheCall defaultCpiHandler (fun _ _ => none) :=
  fun priv _ => RuntimeCpiPrivacy.defaultCpiHandler_respects_private priv

end LeanSVM.Svm

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.elfMatches_of_certificate"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.startIndependent_of_stackBlind"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.defaultCpiHandler_sees_only_the_call"
