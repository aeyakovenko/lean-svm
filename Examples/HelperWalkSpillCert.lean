/- Examples.HelperWalkSpillCert (`#110`): kernel-checked `checkSpillProgFrame` + universal
   `RuntimeAdmissibility` over the REAL compiled `optProg` of `Examples.HelperWalkReplay`
   (`shapeADirectEntrypoint`, `shapeAEntrypoint`, `shapeBEntrypoint`, `shapeBClockEntrypoint`),
   using `SpillCertSynth.synthSpillProgCert`. -/
import Examples.HelperWalkReplay
import LeanSVM.Compiler.SpillCertSynth
import LeanSVM.Compiler.ReplaySpills
import LeanSVM.Compiler.StrictElfDischarge
import LeanSVM.Compiler.MachineReplayFast
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace Examples.HelperWalkSpillCert

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LowerObservation LowerProofs ProgramRefinement ProgramMachine ProgramBlockRefinement
open ExecutionContract RuntimeFrameSafety RuntimeHostSafety
open SpillReachability SpillCertSynth StrictElfDischarge CertifiedAdmissibility
open MachineReplay MachineReplayFast

deriving instance Lean.ToExpr for RuntimeFrameSafety.FrameLayoutCert
deriving instance Lean.ToExpr for MachineReplayFast.FuncCertSpec

structure CompiledSpillFixture where
  optProg : Program
  layout : FrameLayoutCert
  insns : Array Insn
  entrySpec : FuncCertSpec
  helperSpecs : List FuncCertSpec

def CompiledSpillFixture.entryCert (fx : CompiledSpillFixture) : FuncCert :=
  fx.entrySpec.toFuncCert

def CompiledSpillFixture.helperCerts (fx : CompiledSpillFixture) : List FuncCert :=
  fx.helperSpecs.map FuncCertSpec.toFuncCert

deriving instance Lean.ToExpr for CompiledSpillFixture

open Lean Elab Term in
elab "compiled_spill_fixture " decl:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo decl
  let env ← getEnv
  match compileEntrypointCertifiedStrict env name with
  | .error msg => throwError "strict compile failed for {name}: {msg}"
  | .ok res =>
      let layout := ReplayLayout.inferFrame res.rawProg
      let fx : CompiledSpillFixture :=
        ⟨res.optProg, layout, res.insns, FuncCertSpec.ofFuncCert res.entryCert,
          res.helperCerts.map FuncCertSpec.ofFuncCert⟩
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

private theorem shapeBClock_priv_empty (sp : UInt64) (a : Ptr) :
    ¬ frameSpillPrivate shapeBClockFixture.optProg shapeBClockFixture.layout
        shapeBClockFixture.entryCert shapeBClockFixture.helperCerts sp a := by
  rintro ⟨d, hc, u, ⟨_, _, hHc⟩, hSpill⟩
  have hBaseEq : fcBase hc = fcTotal hc := by
    cases u with
    | zero =>
        simp only [nodeCerts, List.mem_singleton] at hHc
        subst hHc
        decide
    | succ i =>
        have hMem : hc ∈ shapeBClockFixture.helperCerts := by
          dsimp only [nodeCerts] at hHc
          split at hHc
          · exact (List.mem_filter.mp hHc).1
          · exact nomatch hHc
        simp only [CompiledSpillFixture.helperCerts, List.mem_map] at hMem
        obtain ⟨hs, hsMem, rfl⟩ := hMem
        rcases List.mem_cons.mp hsMem with rfl | hMem2
        · decide
        · rcases List.mem_cons.mp hMem2 with rfl | hMem3
          · decide
          · exact nomatch hMem3
  obtain ⟨_, hLo, hHi⟩ := hSpill
  omega

private theorem shapeBClock_syscalls_only_clock_or_log
    (f : Func) (fc : FuncCert) (d : Nat) (saved : List (UInt64 × Nat × Nat)) (D : Ptr → Prop)
    (dst : Option VReg) (sym : String) (args : Array VReg) (ss : List Stmt) (ir : IRState)
    (env : Host) {x : Input}
    (hReach : ReachD shapeBClockFixture.optProg shapeBClockFixture.entryCert
      shapeBClockFixture.helperCerts x f fc d saved D (.stmts (.syscall dst sym args :: ss)) ir env) :
    sym = "sol_get_clock_sysvar" ∨ sym = "sol_log_64_" := by
  have hAll : (shapeBClockFixture.optProg.entry :: shapeBClockFixture.optProg.helpers.toList).all
      (fun fn => fn.blocks.toList.all fun b => b.stmts.toList.all fun s =>
        match s with
        | .syscall _ nm _ => nm == "sol_get_clock_sysvar" || nm == "sol_log_64_"
        | _ => true) = true := by
    decide +kernel
  obtain ⟨hfMem, b, hbMem, hSub⟩ := (reach_to_irReach hReach.toReach).loc_in_prog
  simp only [List.all_eq_true] at hAll
  have hOk := hAll f hfMem b hbMem (.syscall dst sym args) (hSub _ (List.mem_cons_self ..))
  simpa only [Bool.or_eq_true, beq_iff_eq] using hOk

/-- Universal `RuntimeAdmissibility` for real compiled `shapeBClockEntrypoint`
    (`entry -> fn_0_ -> fn_1_` + `sol_get_clock_sysvar` + `sol_log_64_`, 40B stack frame). -/
theorem shapeBClock_runtimeAdmissibility {x : Input} {s : SvmState}
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = frameSpillPrivate shapeBClockFixture.optProg shapeBClockFixture.layout
      shapeBClockFixture.entryCert shapeBClockFixture.helperCerts x.initStackSp)
    (hRo : x.rodataBase.toNat + shapeBClockFixture.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate
      (frameSpillPrivate shapeBClockFixture.optProg shapeBClockFixture.layout
        shapeBClockFixture.entryCert shapeBClockFixture.helperCerts x.initStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler) :
    RuntimeAdmissibility shapeBClockFixture.optProg shapeBClockFixture.entryCert
      shapeBClockFixture.helperCerts x := by
  have hSynth := shapeBClock_synth_check
  unfold synthCheck at hSynth
  simp only [Bool.and_eq_true] at hSynth
  refine runtimeAdmissibility_of_frameSpill hSynth.1.1 hSynth.1.2 hSynth.2 rfl
    (synthSpillProgCert_entry_calleeEntry shapeBClockFixture.optProg 0 rfl _ _ _)
    hContract hSp hPriv (fun _ hk => absurd hk (Nat.not_lt_zero _)) hRo hCpiPriv ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ k hk
    exact absurd hk (Nat.not_lt_zero _)
  · intro f fc d saved dst sym args ss D ir env hReach hAct hSub machMem _ _
    rcases shapeBClock_syscalls_only_clock_or_log f fc d saved D dst sym args ss ir env hReach with
      rfl | rfl
    · intro _ hLt _
      refine ⟨by
        have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
        omega, fun addr _ hA => shapeBClock_priv_empty x.initStackSp addr (hSub addr (hAct addr hA))⟩
    · trivial

/-! ### Kernel-Checked `MachineReplay` via `MachineReplayFast` (`shapeADirectEntrypoint`) -/

private theorem shapeADirect_cfg_fast :
    checkProgramCFGFast shapeADirectFixture.optProg = true := by
  decide +kernel

private theorem shapeADirect_entry_fast :
    shapeADirectFixture.entrySpec.checkFast
      shapeADirectFixture.optProg shapeADirectFixture.insns
      shapeADirectFixture.optProg.entry 0 = true := by
  decide +kernel

def shapeADirectEntryReplay : FunctionReplay :=
  shapeADirectFixture.entrySpec.toFunctionReplay
    shapeADirectFixture.optProg shapeADirectFixture.insns
    shapeADirectFixture.optProg.entry 0 shapeADirect_entry_fast

private theorem shapeADirect_helper0_fast :
    (shapeADirectFixture.helperSpecs[0]!).checkFast
      shapeADirectFixture.optProg shapeADirectFixture.insns
      shapeADirectFixture.optProg.helpers[0]!
      shapeADirectFixture.entrySpec.codeL.size = true := by
  decide +kernel

def shapeADirectHelper0Replay : FunctionReplay :=
  (shapeADirectFixture.helperSpecs[0]!).toFunctionReplay
    shapeADirectFixture.optProg shapeADirectFixture.insns
    shapeADirectFixture.optProg.helpers[0]!
    shapeADirectFixture.entrySpec.codeL.size shapeADirect_helper0_fast

/-- Complete kernel-checked `MachineReplay` for real compiled `shapeADirectEntrypoint` (`entry -> fn_0_`). -/
def shapeADirectMachineReplay : MachineReplay where
  prog := shapeADirectFixture.optProg
  whole := shapeADirectFixture.insns
  entryReplay := shapeADirectEntryReplay
  helperReplays := [shapeADirectHelper0Replay]
  hProgramCFG := checkProgramCFG_of_fast _ shapeADirect_cfg_fast
  hEntryIsEntry := by decide +kernel
  hEntryProg := rfl
  hEntryWhole := rfl
  hEntryFunc := rfl
  hEntryOffset := rfl
  hHelpersFunc := rfl
  hHelpersChain := by
    change HelperReplayChain shapeADirectFixture.optProg shapeADirectFixture.insns
      [shapeADirectHelper0Replay]
      (generateFuncCodeWithAlloc shapeADirectFixture.entrySpec.toFuncCert.func
        shapeADirectFixture.entrySpec.toFuncCert.alloc).size
    rw [shapeADirectFixture.entrySpec.code_eq_codeL]
    exact helperReplayChain_cons_of_L
      (shapeADirectFixture.helperSpecs[0]!).locs.reverse
      (shapeADirectFixture.helperSpecs[0]!).locs_get?
      rfl rfl (by decide +kernel) rfl (by decide +kernel) trivial
  hWhole := by
    have hEq := certifiedInsns_eq_foldl_L shapeADirectFixture.optProg
      shapeADirectEntryReplay shapeADirectFixture.entrySpec.locs.reverse
      shapeADirectFixture.entrySpec.locs_get?
      [(shapeADirectHelper0Replay, (shapeADirectFixture.helperSpecs[0]!).locs.reverse)]
      (fun p hp => by
        rcases List.mem_singleton.mp hp with rfl
        exact (shapeADirectFixture.helperSpecs[0]!).locs_get?)
      rfl rfl
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at hEq ⊢
    rw [hEq]
    decide +kernel

/-- Kernel-checked `validateMachineProgram = true` for real compiled `shapeADirectEntrypoint`. -/
theorem shapeADirect_validateMachineProgram :
    ProgramEndToEnd.validateMachineProgram shapeADirectFixture.optProg
      shapeADirectFixture.entryCert shapeADirectFixture.helperCerts = true := by
  have h := shapeADirectMachineReplay.validateMachineProgram
  exact h

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.HelperWalkSpillCert."

end Examples.HelperWalkSpillCert
