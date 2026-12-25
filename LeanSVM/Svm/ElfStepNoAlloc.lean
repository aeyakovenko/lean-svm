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
open LeanSVM.Compiler.StartShiftNoAlloc LeanSVM.Compiler.StrictElfDischarge

theorem startIndependent_of_noAlloc (c : FullCursorReplayCertificate) (entry : Ptr → SolanaM Unit)
    (tcb : NamedFrontendTcb c entry)
    (corr : SourceCorrespondenceOn RuntimeInputContract entry c.lowerReplay.monoProg c.lowerReplay.rodata)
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
  cases runHi : SolanaM.runEntry (entry ACC_MEM_LO)
      (instrStart c₀ metas signers data progId cpi linked returns) with
  | mk codeHi postHi =>
    cases runLo : SolanaM.runEntry (entry ACC_MEM_LO)
        { instrStart c₀ metas signers data progId cpi linked returns with stackSp := sbpfInitStackSp } with
    | mk codeLo postLo =>
      obtain ⟨yHi, haltHi, repHi⟩ := corr _ _ hi.inputRep hi codeHi postHi runHi
      obtain ⟨yLo, haltLo, repLo⟩ := tcb.sourceCorrespondence _ _ lo.inputRep ⟨lo, rfl⟩ codeLo postLo runLo
      have moved := halts_move check _ sbpfInitStackSp sbpfInitStackSp haltHi
      have eq := monoHalts_deterministic moved haltLo
      subst eq
      have code : codeHi = codeLo := repHi.1.symm.trans repLo.1
      have host : { postHi.toMeta with stackSp := sbpfInitStackSp } = postLo.toMeta := by
        rw [← repHi.2.1]
        exact repLo.2.1
      have calls : postHi.cpiCalls = postLo.cpiCalls := congrArg (fun h => h.cpiCalls) host
      have mem : AccMemEq postHi postLo := fun a _ =>
        (repHi.2.2 a (fun h => h.elim)).symm.trans (repLo.2.2 a (fun h => h.elim))
      unfold SolanaM.runEntry at runHi runLo
      cases resHi : entry ACC_MEM_LO (instrStart c₀ metas signers data progId cpi linked returns) with
      | ok u sHi =>
        cases resLo : entry ACC_MEM_LO
            { instrStart c₀ metas signers data progId cpi linked returns with stackSp := sbpfInitStackSp } with
        | ok v sLo =>
          rw [resHi] at runHi
          rw [resLo] at runLo
          cases runHi
          cases runLo
          exact ⟨mem, calls⟩
        | err e sLo =>
          rw [resHi] at runHi
          rw [resLo] at runLo
          cases runHi
          cases runLo
          have nz : e ≠ 0 := never _ _ _ resLo
          simp only [beq_false_of_ne nz, Bool.false_eq_true, ↓reduceIte] at code
          exact (nz code.symm).elim
      | err e sHi =>
        have nzHi : e ≠ 0 := never _ _ _ resHi
        rw [resHi] at runHi
        simp only [beq_false_of_ne nzHi, Bool.false_eq_true, ↓reduceIte] at runHi
        cases runHi
        cases resLo : entry ACC_MEM_LO
            { instrStart c₀ metas signers data progId cpi linked returns with stackSp := sbpfInitStackSp } with
        | ok v sLo =>
          rw [resLo] at runLo
          cases runLo
          exact (nzHi code).elim
        | err e' sLo =>
          have nzLo : e' ≠ 0 := never _ _ _ resLo
          rw [resLo] at runLo
          simp only [beq_false_of_ne nzLo, Bool.false_eq_true, ↓reduceIte] at runLo
          cases runLo
          exact code

/-- What `certify --kernel-proof` states for a program without stack buffers and without `.rodata`. -/
theorem certifiedElf_of_noAlloc (c : FullCursorReplayCertificate) (entry : Ptr → SolanaM Unit)
    (hAsm : c.checkAsmBridge = true) (hNoRo : c.optReplay.optProg.rodata.data.size = 0)
    (tcb : NamedFrontendTcb c entry)
    (corr : SourceCorrespondenceOn RuntimeInputContract entry c.lowerReplay.monoProg c.lowerReplay.rodata)
    (check : checkStartFree c.lowerReplay.monoProg = true) (never : NeverErr0 (entry ACC_MEM_LO)) :
    CertifiedElf c.elfBytes entry := by
  have empty : ∀ b : ByteArray, b.data.size = 0 → b = ByteArray.empty := fun _ h =>
    ByteArray.ext (Array.eq_empty_of_size_eq_zero h)
  refine certifiedElf_of_certificate c entry hAsm tcb ?_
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
