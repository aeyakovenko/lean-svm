/- A certified program with a refusing path, with every premise of `CertifiedElf` proved (lean-svm#173).
   `scripts/check-certify-kernel.sh` dumps the certificate `Cert_refusing` and compiles this file.
   The hand proof `corr` goes, and this becomes a plain `certify --kernel-proof` run, once the generator proves
   `SourceCorrespondenceOrRefusesOn`. -/
import Cert_refusing
import LeanSVM.Svm.ElfStepNoAlloc

set_option autoImplicit false

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.StrictElfDischargeCursor Cert_refusing
open LeanSVM.Svm.CertSyscallProg LeanSVM.Compiler.EntrypointSemantics LeanSVM.Compiler.LowerSource

theorem corr : SourceCorrespondenceOrRefusesOn RuntimeInputContract refusingReturnDataEntry monoProg monoRodata := by
  intro x s hi hP code post run
  obtain ⟨px, mem, sp, pr, ro, host⟩ := x
  obtain ⟨hmem, hsp, hhost⟩ := hi
  have ptr : px = ACC_MEM_LO := hP.ptrEq
  subst hmem hsp hhost ptr
  dsimp only [SolanaM.runEntry, refusingReturnDataEntry, rawLoadU64, setReturnData, Bind.bind, SolanaM.bind] at run
  cases first : (s.readU64 ACC_MEM_LO == 0)
  case true =>
    have ok : sysSetReturnData (ACC_MEM_LO + 96) 8 s = .ok ()
        { s with returnData := s.readBytes (ACC_MEM_LO + 96) 8, returnDataProgramId := s.callerProgramId } := rfl
    simp only [first, ↓reduceIte, ok] at run
    cases run
    refine .inl ⟨⟨0, s.mem, { s.toMeta with
      returnData := s.readBytes (ACC_MEM_LO + 96) 8, returnDataProgramId := s.callerProgramId }⟩, ?_,
      OutputRep.of_exact rfl rfl rfl⟩
    have zero : s.readU64 ACC_MEM_LO = 0 := by simpa using first
    have load : Proofs.loadBytes s.mem ACC_MEM_LO SBPF.MemSize.b8 = 0 :=
      (CompileProofs.svmState_readU64_eq_loadBytes s ACC_MEM_LO).symm.trans zero
    refine .step (.letVal rfl) (.step (.letVal rfl) (.step (.casesTake rfl) (.step (.letVal rfl) ?_)))
    refine .step (.letVal rfl) ?_
    dsimp only
    rw [load]
    refine .step (.casesTake rfl) (.step (.letVal rfl) (.step (.letVal rfl) (.step (.letVal rfl) ?_)))
    refine .step (.letVal rfl) (.step (.letVal rfl) (.step (.retTop rfl) (.refl _)))
  case false =>
    have refused : sysSetReturnData (ACC_MEM_LO + 96) 2000 s = .err Err.invalidInstructionData s := rfl
    simp only [first, Bool.false_eq_true, ↓reduceIte, refused] at run
    cases run
    have load : (Proofs.loadBytes s.mem ACC_MEM_LO SBPF.MemSize.b8 == 0) = false :=
      (congrArg (· == 0) (CompileProofs.svmState_readU64_eq_loadBytes s ACC_MEM_LO)).symm.trans first
    have mask : ∀ w : UInt64, w &&& 18446744073709551615 = w := fun w =>
      UInt64.toBitVec_inj.mp (BitVec.and_allOnes (x := w.toBitVec))
    have take : ∀ e : MonoEnv, e.vars 6 = some (.scalar (boolW false)) →
        casesTarget e 6 [(0, [], src_5), (1, [], src_11)] none = some (e, src_5) := fun e h => by
      unfold casesTarget
      rw [h]
      rfl
    have other : ∀ w : UInt64, (w == 0) = false →
        boolW (w &&& 18446744073709551615 == 0 &&& 18446744073709551615) =
          boolW false := fun w h => by rw [mask, mask, h]
    refine .inr ⟨by decide, _, _, _, _, _, _, _,
      .step (.letVal rfl) (.step (.letVal rfl) (.step (.casesTake rfl) (.step (.letVal rfl) (.step (.letVal rfl)
        (.step (.casesTake (take _ (congrArg (some ∘ MonoVal.scalar) (other _ load))))
          (.step (.letVal rfl) (.step (.letVal rfl) (.step (.letVal rfl) (.refl _))))))))), rfl⟩

theorem neverErr0 : FrontendDischarge.NeverErr0 (refusingReturnDataEntry ACC_MEM_LO) := by
  svm_never_err0 [refusingReturnDataEntry]

theorem frontendTcb : NamedFrontendTcb fullCert refusingReturnDataEntry where
  sourceCorrespondence := fun x s hi hP => corr x s hi hP.1
  monoTrackable h := absurd h (by decide +kernel)
  srcBumpReady h := absurd h (by decide +kernel)
  boundaryAddrs h := absurd h (by decide +kernel)
  extraSyscalls h := absurd h (by decide +kernel)
  errNonZero _ s code post _ _ h := neverErr0 s code post h

/-- No premise is left: on the bytes of the ELF, the refusing path has no successful run. -/
theorem certifiedElf_refusing : LeanSVM.Svm.CertifiedElf fullCert.elfBytes refusingReturnDataEntry :=
  LeanSVM.Svm.certifiedElf_of_noAlloc fullCert refusingReturnDataEntry (by decide +kernel) (by decide +kernel)
    (by decide +kernel) frontendTcb corr (by decide +kernel) neverErr0

#print axioms certifiedElf_refusing
