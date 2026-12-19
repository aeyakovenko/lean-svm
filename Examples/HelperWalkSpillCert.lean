/- Examples.HelperWalkSpillCert (`#110`): kernel-checked `checkSpillProgFrame` + universal
   `RuntimeAdmissibility` over the REAL compiled `optProg` of `Examples.HelperWalkReplay`
   (`shapeADirectEntrypoint`, `shapeAEntrypoint`, `shapeBEntrypoint`, `shapeBClockEntrypoint`),
   using `SpillCertSynth.synthSpillProgCert`. -/
import Examples.HelperWalkReplay
import LeanSVM.Compiler.SpillCertSynth
import LeanSVM.Compiler.ReplaySpills
import LeanSVM.Compiler.StrictElfDischarge
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace Examples.HelperWalkSpillCert

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LowerObservation ProgramRefinement ExecutionContract RuntimeFrameSafety
open RuntimeHostSafety SpillReachability SpillCertSynth StrictElfDischarge CertifiedAdmissibility

deriving instance Lean.ToExpr for RuntimeFrameSafety.FrameLayoutCert

structure CompiledSpillFixture where
  optProg : Program
  layout : FrameLayoutCert
  entryCert : FuncCert
  helperCerts : List FuncCert

deriving instance Lean.ToExpr for CompiledSpillFixture

open Lean Elab Term in
elab "compiled_spill_fixture " decl:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo decl
  let env ← getEnv
  match compileEntrypointCertifiedStrict env name with
  | .error msg => throwError "strict compile failed for {name}: {msg}"
  | .ok res =>
      let layout := ReplayLayout.inferFrame res.rawProg
      let fx : CompiledSpillFixture := ⟨res.optProg, layout, res.entryCert, res.helperCerts⟩
      return toExpr fx

def shapeADirectFixture : CompiledSpillFixture :=
  compiled_spill_fixture Examples.HelperWalkReplay.shapeADirectEntrypoint

def shapeAFixture : CompiledSpillFixture :=
  compiled_spill_fixture Examples.HelperWalkReplay.shapeAEntrypoint

def shapeBFixture : CompiledSpillFixture :=
  compiled_spill_fixture Examples.HelperWalkReplay.shapeBEntrypoint

def shapeBClockFixture : CompiledSpillFixture :=
  compiled_spill_fixture Examples.HelperWalkReplay.shapeBClockEntrypoint

def synthCheck (fx : CompiledSpillFixture) : Bool :=
  let cert := synthSpillProgCert fx.optProg (sbpfInitStackSp.toNat : Int) fx.layout.maxDepth true
  checkFrameLayout fx.layout fx.optProg &&
  checkCertFrames fx.layout fx.entryCert fx.helperCerts &&
  checkSpillProgFrame fx.layout fx.entryCert fx.helperCerts
    (sbpfInitStackSp.toNat : Int) cert fx.optProg

theorem shapeADirect_synth_check : synthCheck shapeADirectFixture = true := by decide +kernel
theorem shapeA_synth_check : synthCheck shapeAFixture = true := by decide +kernel
theorem shapeB_synth_check : synthCheck shapeBFixture = true := by decide +kernel
theorem shapeBClock_synth_check : synthCheck shapeBClockFixture = true := by decide +kernel

private theorem runtimeAdmissibility_of_noSyscall_fixture (fx : CompiledSpillFixture)
    (hSynth : synthCheck fx = true)
    (hNoSys : hasNoSyscalls fx.optProg = true)
    (hRoEmpty : fx.optProg.rodata.size = 0)
    (p0 : VReg) (hParams : fx.optProg.entry.params = #[p0])
    {x : Input} {s : SvmState}
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = frameSpillPrivate fx.optProg fx.layout fx.entryCert fx.helperCerts x.initStackSp)
    (hRo : x.rodataBase.toNat + fx.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate
      (frameSpillPrivate fx.optProg fx.layout fx.entryCert fx.helperCerts x.initStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler) :
    RuntimeAdmissibility fx.optProg fx.entryCert fx.helperCerts x := by
  unfold synthCheck at hSynth
  simp only [Bool.and_eq_true] at hSynth
  exact runtimeAdmissibility_of_frameSpill hSynth.1.1 hSynth.1.2 hSynth.2 hParams
    (synthSpillProgCert_entry_calleeEntry fx.optProg p0 hParams _ _ _)
    hContract hSp hPriv (fun _ hk => absurd (hRoEmpty ▸ hk) (Nat.not_lt_zero _)) hRo hCpiPriv
    (noSyscalls_preservesRodata hNoSys) (noSyscalls_hostContract_priv _ hNoSys x)

/-- Universal `RuntimeAdmissibility` for real compiled `shapeADirectEntrypoint` (`entry -> fn_0_`). -/
theorem shapeADirect_runtimeAdmissibility {x : Input} {s : SvmState}
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = frameSpillPrivate shapeADirectFixture.optProg shapeADirectFixture.layout
      shapeADirectFixture.entryCert shapeADirectFixture.helperCerts x.initStackSp)
    (hRo : x.rodataBase.toNat + shapeADirectFixture.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate
      (frameSpillPrivate shapeADirectFixture.optProg shapeADirectFixture.layout
        shapeADirectFixture.entryCert shapeADirectFixture.helperCerts x.initStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler) :
    RuntimeAdmissibility shapeADirectFixture.optProg shapeADirectFixture.entryCert
      shapeADirectFixture.helperCerts x :=
  runtimeAdmissibility_of_noSyscall_fixture shapeADirectFixture shapeADirect_synth_check
    (by decide) rfl 0 rfl hContract hSp hPriv hRo hCpiPriv

/-- Universal `RuntimeAdmissibility` for real compiled `shapeAEntrypoint` (`entry -> fn_0_ -> fn_1_`). -/
theorem shapeA_runtimeAdmissibility {x : Input} {s : SvmState}
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = frameSpillPrivate shapeAFixture.optProg shapeAFixture.layout
      shapeAFixture.entryCert shapeAFixture.helperCerts x.initStackSp)
    (hRo : x.rodataBase.toNat + shapeAFixture.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate
      (frameSpillPrivate shapeAFixture.optProg shapeAFixture.layout
        shapeAFixture.entryCert shapeAFixture.helperCerts x.initStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler) :
    RuntimeAdmissibility shapeAFixture.optProg shapeAFixture.entryCert shapeAFixture.helperCerts x :=
  runtimeAdmissibility_of_noSyscall_fixture shapeAFixture shapeA_synth_check
    (by decide) rfl 0 rfl hContract hSp hPriv hRo hCpiPriv

/-- Universal `RuntimeAdmissibility` for real compiled `shapeBEntrypoint` (`entry -> fn_0_ -> fn_1_`). -/
theorem shapeB_runtimeAdmissibility {x : Input} {s : SvmState}
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = frameSpillPrivate shapeBFixture.optProg shapeBFixture.layout
      shapeBFixture.entryCert shapeBFixture.helperCerts x.initStackSp)
    (hRo : x.rodataBase.toNat + shapeBFixture.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate
      (frameSpillPrivate shapeBFixture.optProg shapeBFixture.layout
        shapeBFixture.entryCert shapeBFixture.helperCerts x.initStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler) :
    RuntimeAdmissibility shapeBFixture.optProg shapeBFixture.entryCert shapeBFixture.helperCerts x :=
  runtimeAdmissibility_of_noSyscall_fixture shapeBFixture shapeB_synth_check
    (by decide) rfl 0 rfl hContract hSp hPriv hRo hCpiPriv

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.HelperWalkSpillCert."

end Examples.HelperWalkSpillCert
