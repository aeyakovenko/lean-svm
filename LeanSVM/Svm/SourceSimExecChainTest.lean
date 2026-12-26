/-
  LeanSVM.Svm.SourceSimExecChainTest (`lean-svm#127`):
  `svm_safe_exec` on the two certified compiled programs: `miniMatcherEntry` (branches, join
  points, a self-recursive helper) and `helperCertFixtureEntry` (helper call). Both
  `NamedFrontendTcb` field `sourceCorrespondence` comes out of each proof.
-/
import LeanSVM.Compiler.SourceSimExecTac
import LeanSVM.Svm.RealBytesChainTest
import LeanSVM.Svm.CertDumpHelperTest
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Svm.SourceSimExecChainTest

open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics ExecutionContract
open LowerObservation StrictElfDischargeCursor SourceSimKit SourceSimExec
open LeanSVM.Svm.RealBytesChainProg LeanSVM.Svm.RealBytesChainData

private abbrev Dom (x : Input) (s : SvmState) : Prop :=
  RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp

/-- The source correspondence field of `NamedFrontendTcb c f`. -/
private abbrev Frontend (c : FullCursorReplayCertificate) (f : Ptr → SolanaM Unit) : Prop :=
  SourceCorrespondenceOn Dom f c.lowerReplay.monoProg c.lowerReplay.rodata

/-! ## 1. A Self-Recursive Helper -/

private def accumCode : MonoCode := (monoProg.decls.getLast (by decide)).body

private theorem accum_loop_aux (n : Nat) :
    ∀ (rem acc : UInt64) (dst : MonoVar) (body : MonoCode) (e0 : MonoEnv) (k : MonoKont)
      (mc : MonoMach), rem.toNat = n →
    SafePath monoProg monoRodata
      (.running accumCode ((MonoEnv.empty.bind 0 (.scalar rem)).bind 1 (.scalar acc))
        (.call dst body e0 :: k) mc)
      (.running body (e0.bind dst (.scalar (accumLegs rem acc))) k mc) := by
  refine Nat.strongRecOn n ?_
  intro n ih rem acc dst body e0 k mc hN
  by_cases h : rem = 0
  · rw [show accumLegs rem acc = acc by
      rw [accumLegs, dite_eq_left_iff.mpr (fun hz => absurd h hz)]]
    unfold accumCode
    svm_safe_exec []
  · rw [show accumLegs rem acc = accumLegs (rem - 1) (acc + 10) by
      rw [accumLegs, dite_eq_right (fun hz => absurd hz h)]]
    have hLt : (rem - 1).toNat < n := by
      have hNe : rem.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp hz)
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hN]
      omega
    have hRec := fun dst body e0 k mc => ih _ hLt (rem - 1) (acc + 10) dst body e0 k mc rfl
    unfold accumCode at hRec ⊢
    svm_safe_exec [] using [hRec _ _ _ _ _]

private theorem accum_loop (rem acc : UInt64) (dst : MonoVar) (body : MonoCode) (e0 : MonoEnv)
    (k : MonoKont) (mc : MonoMach) :
    SafePath monoProg monoRodata
      (.running accumCode ((MonoEnv.empty.bind 0 (.scalar rem)).bind 1 (.scalar acc))
        (.call dst body e0 :: k) mc)
      (.running body (e0.bind dst (.scalar (accumLegs rem acc))) k mc) :=
  accum_loop_aux _ rem acc dst body e0 k mc rfl

/-! ## 2. `miniMatcherEntry` (616-Byte Certified ELF) -/

theorem miniMatcher_safe :
    SafeEntry monoProg monoRodata 0 (monoProg.decls.head (by decide)).body (fun _ => True)
      miniMatcherEntry := by
  svm_safe_exec [miniMatcherEntry] using [accum_loop _ _ _ _ _ _ _]

theorem miniMatcher_frontend : Frontend RealBytesChainTest.fullCert miniMatcherEntry :=
  miniMatcher_safe.sourceCorrespondence rfl (fun _ _ h => h.1.ptrEq) (fun _ _ _ _ => trivial)

/-- The generated obligations are accepted by the consumer: it replaces the hand-written
field of `NamedFrontendTcb` and reach `ChainRefines` for the literal ELF bytes. -/
theorem miniMatcher_chainRefines :
    LeanSVM.Svm.ChainRefines RealBytesChainTest.fullCert.elfBytes
      RealBytesChainTest.fullCert.elfReplay.textChunk.bytes
      RealBytesChainTest.fullCert.optReplay.optProg.rodata 0 (fun cpi => cpi = defaultCpiHandler)
      miniMatcherEntry :=
  RealBytesChainTest.chainRefines_of_tcb
    { RealBytesChainTest.miniMatcher_frontendTcb with
      sourceCorrespondence := miniMatcher_frontend.orRefuses }
    fun x s h hs => miniMatcher_frontend.never_refuses x s h.inputRep ⟨h, hs⟩

/-! ## 3. `helperCertFixtureEntry` (Certified Helper Call) -/

theorem helperFixture_safe :
    SafeEntry CertDumpHelperTest.monoProg CertDumpHelperTest.monoRodata 0
      (CertDumpHelperTest.monoProg.decls.head (by decide)).body (fun _ => True)
      helperCertFixtureEntry := by
  svm_safe_exec [helperCertFixtureEntry, helperAddTen]

theorem helperFixture_frontend : Frontend CertDumpHelperTest.fullCert helperCertFixtureEntry :=
  helperFixture_safe.sourceCorrespondence rfl (fun _ _ h => h.1.ptrEq) (fun _ _ _ _ => trivial)

end LeanSVM.Svm.SourceSimExecChainTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.SourceSimExecChainTest."
