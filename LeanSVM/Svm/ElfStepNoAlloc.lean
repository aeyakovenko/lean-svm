import LeanSVM.Compiler.StartShiftNoAlloc

/-!
# `StartIndependent` from the compiler's own two facts, for programs without stack buffers (`lean-svm#173`)

Source correspondence at any start (which `SafeEntry` gives), the certificate's correspondence at the machine's
start, and the syntactic `checkStartFree`. Nothing is said about the program.
-/

set_option autoImplicit false

namespace LeanSVM.Svm

open LeanSVM LeanSVM.Compiler LeanSVM.Verify LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.StrictElfDischargeCursor LeanSVM.Compiler.FrontendDischarge
open LeanSVM.Compiler.StartShiftNoAlloc LeanSVM.Compiler.StrictElfDischarge LeanSVM.Compiler.LowerRefusal

theorem startIndependent_of_noAlloc (c : FullCursorReplayCertificate) (entry : Ptr → SolanaM Unit)
    (tcb : NamedFrontendTcb c entry)
    (corr : SourceCorrespondenceOrRefusesOn RuntimeInputContract entry c.lowerReplay.monoProg c.lowerReplay.rodata)
    (check : checkStartFree c.lowerReplay.monoProg = true) (never : NeverErr0 (entry ACC_MEM_LO)) :
    StartIndependent 0 ByteArray.empty entry := by
  intro c₀ metas signers data progId cpi linked returns solana
  have same : (elfStart 0 ByteArray.empty (instrStart c₀ metas signers data progId cpi linked returns)) =
      { instrStart c₀ metas signers data progId cpi linked returns with stackSp := sbpfInitStackSp } := by
    have mem : ∀ mem : UInt64 → UInt8, overlayRodata 0 ByteArray.empty mem = mem := fun mem => by
      funext addr
      simp [overlayRodata]
    simp only [elfStart, mem]
  rw [same]
  have valid : ValidSerializedInput (instrStart c₀ metas signers data progId cpi linked returns) ACC_MEM_LO
      (txAccSpecs c₀ metas signers) (UInt64.ofNat data.size) :=
    validSerializedInput_of_accMemEq (s1 := serializeTx c₀ metas signers data progId) (fun _ _ => rfl)
      (serializeTx_valid_input c₀ metas signers data progId solana.bounds.1 solana.bounds.2.1 solana.bounds.2.2)
  have contract : ∀ sp : UInt64, (0 < sp.toNat ∧ sp.toNat ≤ STACK_MEM_HI.toNat ∧ sp.toNat % 8 = 0) →
      let s := { instrStart c₀ metas signers data progId cpi linked returns with stackSp := sp }
      let x : Input := { ptr := ACC_MEM_LO, initMem := s.mem, initStackSp := sp, hostState := s.toMeta }
      RuntimeInputContract x s := by
    intro sp geometry s x
    have valid' : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c₀ metas signers) (UInt64.ofNat data.size) :=
      validSerializedInput_of_accMemEq (s1 := instrStart c₀ metas signers data progId cpi linked returns)
        (fun _ _ => rfl) valid
    exact
      { inputRep := ⟨rfl, rfl, rfl⟩
        ptrEq := rfl
        stackGeometry := geometry
        observableAccounts := fun _ h => h.elim
        cleanReturnData := ⟨rfl, rfl, rfl⟩
        supportedHostOps := solanaSyscallSem_unsupported_none
        cpiBaselineNone := rfl
        stackZero := Compiler.ExecutionContract.loadBytes_serializeMem_stackCell _ _ _ _ _
        callerOrigLensValid := ⟨_, _, valid', fun k hk hNd => by
          have lens : x.hostState.callerSlotOrigDataLens =
              origDataLensOfSpecs ACC_MEM_LO (txAccSpecs c₀ metas signers) := rfl
          have ptr : x.ptr = ACC_MEM_LO := rfl
          rw [ptr, lens, valid'.origDataLensOfSpecs_accPtr hk hNd]
          rfl⟩ }
  have hi := contract STACK_MEM_HI (by decide)
  have lo := contract sbpfInitStackSp sbpfInitStackSp_geometry
  have start : (instrStart c₀ metas signers data progId cpi linked returns) =
      { instrStart c₀ metas signers data progId cpi linked returns with stackSp := STACK_MEM_HI } := rfl
  rw [← start] at hi
  dsimp only at hi lo
  have ok0 : ∀ (s : SvmState) (u : Unit) (post : SvmState), entry ACC_MEM_LO s = .ok u post →
      SolanaM.runEntry (entry ACC_MEM_LO) s = (0, post) := by
    intro s u post res
    unfold SolanaM.runEntry
    rw [res]
  have errE : ∀ (s : SvmState) (e : UInt64) (post : SvmState), entry ACC_MEM_LO s = .err e post →
      SolanaM.runEntry (entry ACC_MEM_LO) s = (e, post) := by
    intro s e post res
    unfold SolanaM.runEntry
    simp only [res, beq_false_of_ne (never _ _ _ res), Bool.false_eq_true, ↓reduceIte]
  cases resHi : entry ACC_MEM_LO (instrStart c₀ metas signers data progId cpi linked returns) with
  | ok u sHi =>
    have okHi := corr _ _ hi.inputRep hi 0 sHi (ok0 _ _ _ resHi)
    obtain ⟨yHi, haltHi, repHi⟩ := okHi.resolve_right fun r => r.1 rfl
    have moved := halts_move check _ sbpfInitStackSp sbpfInitStackSp haltHi
    cases resLo : entry ACC_MEM_LO
        { instrStart c₀ metas signers data progId cpi linked returns with stackSp := sbpfInitStackSp } with
    | ok v sLo =>
      have okLo := tcb.sourceCorrespondence _ _ lo.inputRep ⟨lo, rfl⟩ 0 sLo (ok0 _ _ _ resLo)
      obtain ⟨yLo, haltLo, repLo⟩ := okLo.resolve_right fun r => r.1 rfl
      have eq := monoHalts_deterministic moved haltLo
      subst eq
      have host : { sHi.toMeta with stackSp := sbpfInitStackSp } = sLo.toMeta := by
        rw [← repHi.2.1]
        exact repLo.2.1
      exact ⟨fun a _ => (repHi.2.2 a (fun h => h.elim)).symm.trans (repLo.2.2 a (fun h => h.elim)),
        congrArg (fun h => h.cpiCalls) host⟩
    | err e sLo =>
      have nz : e ≠ 0 := never _ _ _ resLo
      rcases tcb.sourceCorrespondence _ _ lo.inputRep ⟨lo, rfl⟩ e sLo (errE _ _ _ resLo) with
        ⟨yLo, haltLo, repLo⟩ | ⟨_, refused⟩
      · have eq := monoHalts_deterministic moved haltLo
        subst eq
        exact (nz (repLo.1.symm.trans repHi.1)).elim
      · exact (not_sourceRefuses_of_monoHalts moved refused).elim
  | err e sHi =>
    have nz : e ≠ 0 := never _ _ _ resHi
    cases resLo : entry ACC_MEM_LO
        { instrStart c₀ metas signers data progId cpi linked returns with stackSp := sbpfInitStackSp } with
    | ok v sLo =>
      have okLo := tcb.sourceCorrespondence _ _ lo.inputRep ⟨lo, rfl⟩ 0 sLo (ok0 _ _ _ resLo)
      obtain ⟨yLo, haltLo, repLo⟩ := okLo.resolve_right fun r => r.1 rfl
      have moved := halts_move check _ STACK_MEM_HI STACK_MEM_HI haltLo
      rcases corr _ _ hi.inputRep hi e sHi (errE _ _ _ resHi) with ⟨yHi, haltHi, repHi⟩ | ⟨_, refused⟩
      · have eq := monoHalts_deterministic moved haltHi
        subst eq
        exact (nz (repHi.1.symm.trans repLo.1)).elim
      · exact (not_sourceRefuses_of_monoHalts moved refused).elim
    | err e' sLo => trivial

/-- What `certify --kernel-proof` states for a program without stack buffers and without `.rodata`. -/
theorem certifiedElf_of_noAlloc (c : FullCursorReplayCertificate) (entry : Ptr → SolanaM Unit)
    (hAsm : c.checkAsmBridge = true) (hExt : checkExternNodes c.lowerReplay.ctx = true)
    (hNoRo : c.optReplay.optProg.rodata.data.size = 0)
    (tcb : NamedFrontendTcb c entry)
    (corr : SourceCorrespondenceOrRefusesOn RuntimeInputContract entry c.lowerReplay.monoProg c.lowerReplay.rodata)
    (check : checkStartFree c.lowerReplay.monoProg = true) (never : NeverErr0 (entry ACC_MEM_LO)) :
    CertifiedElf c.elfBytes entry := by
  have empty : ∀ b : ByteArray, b.data.size = 0 → b = ByteArray.empty := fun _ h =>
    ByteArray.ext (Array.eq_empty_of_size_eq_zero h)
  refine certifiedElf_of_certificate c entry hAsm hExt tcb ?_
  have base : certRodataBase c = 0 := by
    unfold certRodataBase
    rw [empty _ hNoRo]
    rfl
  rw [base, empty _ hNoRo]
  exact startIndependent_of_noAlloc c entry tcb corr check never

end LeanSVM.Svm

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.startIndependent_of_noAlloc"

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.certifiedElf_of_noAlloc"
