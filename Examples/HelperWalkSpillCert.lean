/- Examples.HelperWalkSpillCert (`#110`): kernel-checked `checkSpillProgFrame` + universal
   `RuntimeAdmissibility` over the REAL compiled `optProg` of `Examples.HelperWalkReplay`
   (`shapeADirectEntrypoint`, `shapeAEntrypoint`, `shapeBEntrypoint`, `shapeBClockEntrypoint`),
   using `SpillCertSynth.synthSpillProgCert`. -/
import Examples.HelperWalkReplay
import LeanSVM.Compiler.SpillCertSynth
import LeanSVM.Compiler.ReplaySpills
import LeanSVM.Compiler.StrictElfDischargeCursor
import LeanSVM.Compiler.MachineReplayFast
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace Examples.HelperWalkSpillCert

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LowerObservation LowerProofs ProgramRefinement ProgramMachine ProgramBlockRefinement
open ExecutionContract RuntimeFrameSafety RuntimeHostSafety
open SpillReachability SpillCertSynth StrictElfDischarge StrictElfDischargeCursor CertifiedAdmissibility
open LowerProgramReplay LowerFactsReplay OptimizeReplay MachineReplay MachineReplayFast
open ElfReplay CertificateSHA256 CertificateSHA256Chunks LowerReachEndToEnd
open LowerCertificate LowerIRBridge LowerHelperABI LowerABIEndToEnd LowerNarrowMask

deriving instance Lean.ToExpr for RuntimeFrameSafety.FrameLayoutCert
deriving instance Lean.ToExpr for MachineReplayFast.FuncCertSpec

structure CompiledSpillFixture where
  monoProg : LowerSource.MonoProgram
  rodata : LowerSemantics.MonoRodata
  rawProg : Program
  lowerCert : LowerCertificate.LowerCert
  optProg : Program
  optCert : OptimizeProofs.OptProgramCert
  layout : FrameLayoutCert
  insns : Array Insn
  elfBytes : ByteArray
  entrySpec : FuncCertSpec
  helperSpecs : List FuncCertSpec

def CompiledSpillFixture.entryCert (fx : CompiledSpillFixture) : FuncCert :=
  fx.entrySpec.toFuncCert

def CompiledSpillFixture.helperCerts (fx : CompiledSpillFixture) : List FuncCert :=
  fx.helperSpecs.map FuncCertSpec.toFuncCert

def CompiledSpillFixture.lowerCtx (fx : CompiledSpillFixture) : LowerCertificate.LowerCtx :=
  ⟨fx.monoProg, fx.rodata, fx.rawProg, fx.lowerCert⟩

deriving instance Lean.ToExpr for CompiledSpillFixture

open Lean Elab Term in
elab "compiled_spill_fixture " decl:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo decl
  let env ← getEnv
  match compileEntrypointCertifiedStrict env name with
  | .error msg => throwError "strict compile failed for {name}: {msg}"
  | .ok res =>
      match res.lowerEvidence? with
      | none => throwError "missing lowerEvidence for {name}"
      | some ev =>
          let layout := ReplayLayout.inferFrame res.rawProg
          let fx : CompiledSpillFixture :=
            ⟨ev.monoProg, ev.rodata, res.rawProg, ev.lowerCert, res.optProg, res.optCert, layout,
              res.insns, res.elfBytes, FuncCertSpec.ofFuncCert res.entryCert,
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

/-! ### Shared Builders for Kernel-Checked `FullCursorReplayCertificate` -/

private theorem readback_of_isOk {elf text ro : ByteArray}
    (h : (verifyCertifiedElfBytes elf text ro).isOk = true) :
    verifyCertifiedElfBytes elf text ro = .ok () := by
  cases hr : verifyCertifiedElfBytes elf text ro with
  | ok u =>
    cases u
    rfl
  | error _ =>
    exact Bool.noConfusion (hr ▸ h)

private def mkSingleChunkElfReplay (insns : Array Insn) (rodata elfBytes : ByteArray)
    (textBytes : ByteArray) (endPc : Nat)
    (hEnc : encodeSegment (collectLabels insns.toList).1
      (if rodata.size > 0 then 8 else 0) rodata.size 0 insns.toList = .ok (textBytes, endPc))
    (hElf : elfBytes = elfHeaderPrefix rodata textBytes.size ++ textBytes ++
      elfSectionSuffix rodata textBytes.size) :
    ElfReplay insns rodata elfBytes :=
  let lbls : LabelTableWitness :=
    ⟨insns.toList, [], 0, (collectLabels insns.toList).1, (collectLabels insns.toList).2, rfl⟩
  let txt : TextChunkWitness lbls.finalLabels (if rodata.size > 0 then 8 else 0) rodata.size :=
    ⟨insns.toList, 0, endPc, textBytes, hEnc⟩
  ⟨lbls, txt, rfl, rfl, rfl, rfl, rfl, hElf⟩

private def mkShaChunk (elfBytes : ByteArray) : SHA256Chunk :=
  ⟨Verify.sha256Pad elfBytes.data.toList, (elfBytes.data.toList.length + 72) / 64,
    Verify.sha256InitState,
    Verify.sha256CompressBlocks _ (Verify.sha256Pad elfBytes.data.toList) Verify.sha256InitState,
    sha256Pad_length _, rfl⟩

private def mkFullCursorCertOfFixture (fx : CompiledSpillFixture) (expectedSize : Nat)
    (hSize : fx.elfBytes.size = expectedSize)
    (hSynth : synthCheck fx = true)
    (hNoSys : hasNoSyscalls fx.optProg = true)
    (hNoSysDirect : noSyscallsProg fx.optProg = true)
    (hParams : fx.optProg.entry.params = #[0])
    (lowerReplay : LowerProgramReplay .cursorScratch)
    (hLowerCtx : lowerReplay.ctx = fx.lowerCtx)
    (hRegFacts : lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts lowerReplay.target)
    (hNarrowFacts : lowerReplay.narrowFacts.cert = LowerNarrowMask.computeNarrowFacts lowerReplay.target)
    (optReplay : OptProgramReplay)
    (hOptRaw : optReplay.rawProg = lowerReplay.target)
    (hOptProg : optReplay.optProg = fx.optProg)
    (machReplay : MachineReplay)
    (hMachProg : machReplay.prog = optReplay.optProg)
    (hMachEntry : machReplay.entryReplay.fc = fx.entryCert)
    (hMachHelpers : machReplay.helperReplays.map (·.fc) = fx.helperCerts)
    (elfReplay : ElfReplay machReplay.whole optReplay.optProg.rodata fx.elfBytes)
    (hReadback : verifyCertifiedElfBytes fx.elfBytes elfReplay.textChunk.bytes
      optReplay.optProg.rodata = .ok ())
    (hBundle : checkCursorReplayBundle (ReplayLayout.inferCursor fx.lowerCtx fx.layout) fx.lowerCtx = true) :
    FullCursorReplayCertificate :=
  let shaChunk := mkShaChunk fx.elfBytes
  let dig := ByteArray.mk (Verify.sha256StateToBytes shaChunk.finalState).toArray
  let scert := synthSpillProgCert fx.optProg (sbpfInitStackSp.toNat : Int) fx.layout.maxDepth true
  have hS : checkFrameLayout fx.layout fx.optProg = true ∧
      checkCertFrames fx.layout fx.entryCert fx.helperCerts = true ∧
      checkSpillProgFrame fx.layout fx.entryCert fx.helperCerts (sbpfInitStackSp.toNat : Int)
        scert fx.optProg = true := by
    unfold synthCheck at hSynth
    simp only [Bool.and_eq_true] at hSynth
    exact ⟨hSynth.1.1, hSynth.1.2, hSynth.2⟩
  { lowerReplay := lowerReplay,
    hRegFacts := hRegFacts,
    hNarrowFacts := hNarrowFacts,
    optReplay := optReplay,
    hOptLink := hOptRaw,
    machineReplay := machReplay,
    hMachLink := hMachProg,
    elfBytes := fx.elfBytes,
    elfReplay := elfReplay,
    hReadback := hReadback,
    elfSha256 := dig,
    shaTrace := ⟨shaChunk, rfl, rfl, rfl⟩,
    expectedSize := expectedSize,
    expectedSha256Hex := CertificateSHA256.toHex dig,
    hSize := hSize,
    hHex := rfl,
    cursorBundle := ReplayLayout.inferCursor fx.lowerCtx fx.layout,
    hCursorBundle := by
      rw [hLowerCtx]
      exact hBundle,
    hFrameLayout := by
      rw [hOptProg]
      exact hS.1,
    hCertFrames := by
      rw [hMachEntry, hMachHelpers]
      exact hS.2.1,
    spillCert := scert,
    hSpillProgFrame := by
      rw [hMachEntry, hMachHelpers, hOptProg]
      exact hS.2.2,
    entryParam := 0,
    hSpillEntryParams := by
      rw [hOptProg]
      exact hParams,
    hSpillEntryEnv := synthSpillProgCert_entry_calleeEntry fx.optProg 0 hParams _ _ _,
    syscallPreservesRodata := fun _ _ _ _ _ => by
      rw [hOptProg]
      exact noSyscalls_preservesRodata hNoSys,
    hostSafe := fun x _ _ _ _ _ => by
      rw [hOptProg]
      exact noSyscalls_hostContract_priv _ hNoSysDirect x }

private def cursorNodePred (fx : CompiledSpillFixture) : LowerNode → Bool :=
  replayNodePred .cursorScratch
    (buildABITables ⟨fx.monoProg, fx.rodata, fx.rawProg, fx.lowerCert⟩)
    (helperOutSummaries fx.rawProg (LowerNarrowMask.computeNarrowFacts fx.rawProg))
    (LowerRegFacts.computeRegFacts fx.rawProg)
    (LowerNarrowMask.computeNarrowFacts fx.rawProg)
    ⟨fx.monoProg, fx.rodata, fx.rawProg, fx.lowerCert⟩

private def mkLowerReplayCursor (fx : CompiledSpillFixture)
    (hReg : LowerRegFacts.checkRegFacts fx.rawProg (LowerRegFacts.computeRegFacts fx.rawProg) = true)
    (hNar : LowerNarrowMask.checkNarrowFacts fx.rawProg (LowerNarrowMask.computeNarrowFacts fx.rawProg) = true)
    (hMono : LowerSource.checkMonoProgram fx.monoProg = true)
    (hCFG : checkProgramCFGFast fx.rawProg = true)
    (hCertProg : OptimizeProofs.certifyLoweredProg fx.rawProg = true)
    (hRodata : checkRodataCert fx.rawProg fx.rawProg.rodataTables = true)
    (hKinds : checkFunctionKinds fx.rawProg = true)
    (hRoot : checkRootBindingABI fx.monoProg fx.rodata fx.rawProg fx.lowerCert = true)
    (hLinks : checkNodeLinksABI ⟨fx.monoProg, fx.rodata, fx.rawProg, fx.lowerCert⟩ = true)
    (hEntry : (funcNodes fx.lowerCert none).all (cursorNodePred fx) = true)
    (helperReplays : List (LowerFunctionReplay fx.lowerCert (cursorNodePred fx)))
    (hCov : checkNodeCoverage fx.lowerCert (none :: helperReplays.map (·.label?)) = true) :
    LowerProgramReplay .cursorScratch where
  monoProg := fx.monoProg
  rodata := fx.rodata
  target := fx.rawProg
  cert := fx.lowerCert
  regFacts := ⟨LowerRegFacts.computeRegFacts fx.rawProg, hReg⟩
  narrowFacts := ⟨LowerNarrowMask.computeNarrowFacts fx.rawProg, hNar⟩
  hMono := hMono
  hCFG := checkProgramCFG_of_fast _ hCFG
  hCertProg := hCertProg
  hRodata := hRodata
  hKinds := hKinds
  hRoot := hRoot
  hLinks := hLinks
  entryReplay := ⟨none, hEntry⟩
  helperReplays := helperReplays
  hEntryLabel := rfl
  hCoverage := hCov

private theorem mkLowerReplayCursor_ctx (fx : CompiledSpillFixture)
    (hReg hNar hMono hCFG hCertProg hRodata hKinds hRoot hLinks hEntry helperReplays hCov) :
    (mkLowerReplayCursor fx hReg hNar hMono hCFG hCertProg hRodata hKinds hRoot hLinks
      hEntry helperReplays hCov).ctx = fx.lowerCtx := rfl

private theorem mkLowerReplayCursor_regFacts (fx : CompiledSpillFixture)
    (hReg hNar hMono hCFG hCertProg hRodata hKinds hRoot hLinks hEntry helperReplays hCov) :
    (mkLowerReplayCursor fx hReg hNar hMono hCFG hCertProg hRodata hKinds hRoot hLinks
      hEntry helperReplays hCov).regFacts.cert =
      LowerRegFacts.computeRegFacts
        (mkLowerReplayCursor fx hReg hNar hMono hCFG hCertProg hRodata hKinds hRoot hLinks
          hEntry helperReplays hCov).target := rfl

private theorem mkLowerReplayCursor_narrowFacts (fx : CompiledSpillFixture)
    (hReg hNar hMono hCFG hCertProg hRodata hKinds hRoot hLinks hEntry helperReplays hCov) :
    (mkLowerReplayCursor fx hReg hNar hMono hCFG hCertProg hRodata hKinds hRoot hLinks
      hEntry helperReplays hCov).narrowFacts.cert =
      LowerNarrowMask.computeNarrowFacts
        (mkLowerReplayCursor fx hReg hNar hMono hCFG hCertProg hRodata hKinds hRoot hLinks
          hEntry helperReplays hCov).target := rfl

/-! ### Full Kernel-Checked `FullCursorReplayCertificate` for `shapeADirectEntrypoint` (`entry -> fn_0_`, 552B) -/

private theorem shapeADirect_regFacts_ok :
    LowerRegFacts.checkRegFacts shapeADirectFixture.rawProg
      (LowerRegFacts.computeRegFacts shapeADirectFixture.rawProg) = true := by
  decide +kernel

private theorem shapeADirect_narrowFacts_ok :
    LowerNarrowMask.checkNarrowFacts shapeADirectFixture.rawProg
      (LowerNarrowMask.computeNarrowFacts shapeADirectFixture.rawProg) = true := by
  decide +kernel

private theorem shapeADirect_lower_mono :
    LowerSource.checkMonoProgram shapeADirectFixture.monoProg = true := by
  decide +kernel

private theorem shapeADirect_lower_cfg :
    checkProgramCFGFast shapeADirectFixture.rawProg = true := by
  decide +kernel

private theorem shapeADirect_lower_certProg :
    OptimizeProofs.certifyLoweredProg shapeADirectFixture.rawProg = true := by
  decide +kernel

private theorem shapeADirect_lower_rodata :
    checkRodataCert shapeADirectFixture.rawProg
      shapeADirectFixture.rawProg.rodataTables = true := by
  decide +kernel

private theorem shapeADirect_lower_kinds :
    checkFunctionKinds shapeADirectFixture.rawProg = true := by
  decide +kernel

private theorem shapeADirect_lower_root :
    checkRootBindingABI shapeADirectFixture.monoProg shapeADirectFixture.rodata
      shapeADirectFixture.rawProg shapeADirectFixture.lowerCert = true := by
  decide +kernel

private theorem shapeADirect_lower_links :
    checkNodeLinksABI shapeADirectFixture.lowerCtx = true := by
  decide +kernel

private theorem shapeADirect_lower_entry :
    (funcNodes shapeADirectFixture.lowerCert none).all
      (cursorNodePred shapeADirectFixture) = true := by
  decide +kernel

private theorem shapeADirect_lower_h0 :
    (funcNodes shapeADirectFixture.lowerCert (some "fn_0_")).all
      (cursorNodePred shapeADirectFixture) = true := by
  decide +kernel

private theorem shapeADirect_lower_cov :
    checkNodeCoverage shapeADirectFixture.lowerCert [none, some "fn_0_"] = true := by
  decide +kernel

private def shapeADirectLowerReplay : LowerProgramReplay .cursorScratch :=
  mkLowerReplayCursor shapeADirectFixture
    shapeADirect_regFacts_ok shapeADirect_narrowFacts_ok shapeADirect_lower_mono
    shapeADirect_lower_cfg shapeADirect_lower_certProg shapeADirect_lower_rodata
    shapeADirect_lower_kinds shapeADirect_lower_root shapeADirect_lower_links
    shapeADirect_lower_entry [⟨some "fn_0_", shapeADirect_lower_h0⟩] shapeADirect_lower_cov

private theorem shapeADirect_opt_entry :
    OptimizeProofs.validateFuncOptTrace shapeADirectFixture.rawProg.entry
      shapeADirectFixture.optProg.entry shapeADirectFixture.optCert.entryTrace = true := by
  decide +kernel

private theorem shapeADirect_opt_h0 :
    OptimizeProofs.validateFuncOptTrace shapeADirectFixture.rawProg.helpers[0]!
      shapeADirectFixture.optCert.optHelpers[0]! shapeADirectFixture.optCert.helperTraces[0]! = true := by
  decide +kernel

private theorem shapeADirect_opt_pruned :
    checkPrunedHelpers shapeADirectFixture.optProg.helpers
      (removeDeadHelpers { shapeADirectFixture.rawProg with
        entry := shapeADirectFixture.optProg.entry,
        helpers := shapeADirectFixture.optCert.optHelpers }).helpers = true := by
  decide +kernel

private def shapeADirectOptReplay : OptProgramReplay where
  rawProg := shapeADirectFixture.rawProg
  optProg := shapeADirectFixture.optProg
  cert := shapeADirectFixture.optCert
  entryReplay := FunctionOptReplay.ofTrace shapeADirectFixture.rawProg.entry
    shapeADirectFixture.optProg.entry shapeADirectFixture.optCert.entryTrace rfl shapeADirect_opt_entry
  helperReplays := [FunctionOptReplay.ofTrace shapeADirectFixture.rawProg.helpers[0]!
    shapeADirectFixture.optCert.optHelpers[0]! shapeADirectFixture.optCert.helperTraces[0]!
    rfl shapeADirect_opt_h0]
  hEntryRaw := rfl
  hEntryOpt := rfl
  hEntryTrace := rfl
  hHelpersRaw := rfl
  hHelpersOpt := rfl
  hHelperTraces := rfl
  hPruned := shapeADirect_opt_pruned
  hRodata := rfl

private def shapeADirectTextRes : ByteArray × Nat :=
  match encodeSegment (collectLabels shapeADirectFixture.insns.toList).1
      (if shapeADirectFixture.optProg.rodata.size > 0 then 8 else 0)
      shapeADirectFixture.optProg.rodata.size 0 shapeADirectFixture.insns.toList with
  | .ok p => p
  | .error _ => (ByteArray.empty, 0)

private theorem shapeADirect_elf_enc :
    encodeSegment (collectLabels shapeADirectFixture.insns.toList).1
      (if shapeADirectFixture.optProg.rodata.size > 0 then 8 else 0)
      shapeADirectFixture.optProg.rodata.size 0 shapeADirectFixture.insns.toList =
      .ok (shapeADirectTextRes.1, shapeADirectTextRes.2) := by
  decide +kernel

private theorem shapeADirect_elf_eq :
    shapeADirectFixture.elfBytes =
      elfHeaderPrefix shapeADirectFixture.optProg.rodata shapeADirectTextRes.1.size ++
        shapeADirectTextRes.1 ++
        elfSectionSuffix shapeADirectFixture.optProg.rodata shapeADirectTextRes.1.size := by
  decide +kernel

private def shapeADirectElfReplay :
    ElfReplay shapeADirectFixture.insns shapeADirectFixture.optProg.rodata
      shapeADirectFixture.elfBytes :=
  mkSingleChunkElfReplay shapeADirectFixture.insns shapeADirectFixture.optProg.rodata
    shapeADirectFixture.elfBytes shapeADirectTextRes.1 shapeADirectTextRes.2
    shapeADirect_elf_enc shapeADirect_elf_eq

private theorem shapeADirect_readback :
    verifyCertifiedElfBytes shapeADirectFixture.elfBytes shapeADirectElfReplay.textChunk.bytes
      shapeADirectFixture.optProg.rodata = .ok () :=
  readback_of_isOk (by decide +kernel)

private theorem shapeADirect_bundle_ok :
    checkCursorReplayBundle
      (ReplayLayout.inferCursor shapeADirectFixture.lowerCtx shapeADirectFixture.layout)
      shapeADirectFixture.lowerCtx = true := by
  decide +kernel

private theorem shapeADirect_noSys : hasNoSyscalls shapeADirectFixture.optProg = true := by
  decide +kernel

private theorem shapeADirect_noSysDirect : noSyscallsProg shapeADirectFixture.optProg = true := by
  decide +kernel

private theorem shapeADirect_elf_size : shapeADirectFixture.elfBytes.size = 552 := by
  decide +kernel

/-- Complete kernel-checked `FullCursorReplayCertificate` for real compiled
    `Examples.HelperWalkReplay.shapeADirectEntrypoint` (`entry -> fn_0_`, depth 1, 552B ELF). -/
def shapeADirectFullCursorCert : FullCursorReplayCertificate :=
  mkFullCursorCertOfFixture shapeADirectFixture 552 shapeADirect_elf_size
    shapeADirect_synth_check shapeADirect_noSys shapeADirect_noSysDirect rfl
    shapeADirectLowerReplay
    (mkLowerReplayCursor_ctx ..)
    (mkLowerReplayCursor_regFacts ..)
    (mkLowerReplayCursor_narrowFacts ..)
    shapeADirectOptReplay rfl rfl
    shapeADirectMachineReplay rfl rfl rfl
    shapeADirectElfReplay shapeADirect_readback shapeADirect_bundle_ok

/-- Non-vacuous kernel-checked artifact binding & size (`552` B) for `shapeADirectEntrypoint`. -/
theorem shapeADirect_fullCursor_size_and_binding :
    shapeADirectFullCursorCert.expectedSize = 552 ∧
    ArtifactBinding
      ⟨shapeADirectFullCursorCert.elfBytes, shapeADirectFullCursorCert.expectedSha256Hex,
        shapeADirectFullCursorCert.elfReplay.textChunk.bytes⟩
      shapeADirectFullCursorCert.machineReplay.whole
      shapeADirectFullCursorCert.optReplay.optProg.rodata :=
  ⟨rfl, shapeADirectFullCursorCert.toArtifactBinding⟩

/-! ### Full Kernel-Checked `FullCursorReplayCertificate` for `shapeBEntrypoint` (`entry -> fn_0_ -> fn_1_`, 584B) -/

private theorem shapeB_cfg_fast :
    checkProgramCFGFast shapeBFixture.optProg = true := by
  decide +kernel

private theorem shapeB_entry_fast :
    shapeBFixture.entrySpec.checkFast
      shapeBFixture.optProg shapeBFixture.insns
      shapeBFixture.optProg.entry 0 = true := by
  decide +kernel

def shapeBEntryReplay : FunctionReplay :=
  shapeBFixture.entrySpec.toFunctionReplay
    shapeBFixture.optProg shapeBFixture.insns
    shapeBFixture.optProg.entry 0 shapeB_entry_fast

private theorem shapeB_helper0_fast :
    (shapeBFixture.helperSpecs[0]!).checkFast
      shapeBFixture.optProg shapeBFixture.insns
      shapeBFixture.optProg.helpers[0]!
      shapeBFixture.entrySpec.codeL.size = true := by
  decide +kernel

def shapeBHelper0Replay : FunctionReplay :=
  (shapeBFixture.helperSpecs[0]!).toFunctionReplay
    shapeBFixture.optProg shapeBFixture.insns
    shapeBFixture.optProg.helpers[0]!
    shapeBFixture.entrySpec.codeL.size shapeB_helper0_fast

private theorem shapeB_helper1_fast :
    (shapeBFixture.helperSpecs[1]!).checkFast
      shapeBFixture.optProg shapeBFixture.insns
      shapeBFixture.optProg.helpers[1]!
      (shapeBFixture.entrySpec.codeL.size + (shapeBFixture.helperSpecs[0]!).codeL.size) = true := by
  decide +kernel

def shapeBHelper1Replay : FunctionReplay :=
  (shapeBFixture.helperSpecs[1]!).toFunctionReplay
    shapeBFixture.optProg shapeBFixture.insns
    shapeBFixture.optProg.helpers[1]!
    (shapeBFixture.entrySpec.codeL.size + (shapeBFixture.helperSpecs[0]!).codeL.size)
    shapeB_helper1_fast

/-- Complete kernel-checked `MachineReplay` for real compiled `shapeBEntrypoint` (`entry -> fn_0_ -> fn_1_`). -/
def shapeBMachineReplay : MachineReplay where
  prog := shapeBFixture.optProg
  whole := shapeBFixture.insns
  entryReplay := shapeBEntryReplay
  helperReplays := [shapeBHelper0Replay, shapeBHelper1Replay]
  hProgramCFG := checkProgramCFG_of_fast _ shapeB_cfg_fast
  hEntryIsEntry := by decide +kernel
  hEntryProg := rfl
  hEntryWhole := rfl
  hEntryFunc := rfl
  hEntryOffset := rfl
  hHelpersFunc := rfl
  hHelpersChain := by
    change HelperReplayChain shapeBFixture.optProg shapeBFixture.insns
      [shapeBHelper0Replay, shapeBHelper1Replay]
      (generateFuncCodeWithAlloc shapeBFixture.entrySpec.toFuncCert.func
        shapeBFixture.entrySpec.toFuncCert.alloc).size
    rw [shapeBFixture.entrySpec.code_eq_codeL]
    exact helperReplayChain_cons_of_L
      (shapeBFixture.helperSpecs[0]!).locs.reverse
      (shapeBFixture.helperSpecs[0]!).locs_get?
      rfl rfl (by decide +kernel) rfl (by decide +kernel)
      (helperReplayChain_cons_of_L
        (shapeBFixture.helperSpecs[1]!).locs.reverse
        (shapeBFixture.helperSpecs[1]!).locs_get?
        rfl rfl (by decide +kernel) rfl (by decide +kernel) trivial)
  hWhole := by
    have hEq := certifiedInsns_eq_foldl_L shapeBFixture.optProg
      shapeBEntryReplay shapeBFixture.entrySpec.locs.reverse
      shapeBFixture.entrySpec.locs_get?
      [(shapeBHelper0Replay, (shapeBFixture.helperSpecs[0]!).locs.reverse),
       (shapeBHelper1Replay, (shapeBFixture.helperSpecs[1]!).locs.reverse)]
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp2
        · exact (shapeBFixture.helperSpecs[0]!).locs_get?
        · rcases List.mem_singleton.mp hp2 with rfl
          exact (shapeBFixture.helperSpecs[1]!).locs_get?)
      rfl rfl
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] at hEq ⊢
    rw [hEq]
    decide +kernel

/-- Kernel-checked `validateMachineProgram = true` for real compiled `shapeBEntrypoint`. -/
theorem shapeB_validateMachineProgram :
    ProgramEndToEnd.validateMachineProgram shapeBFixture.optProg
      shapeBFixture.entryCert shapeBFixture.helperCerts = true :=
  shapeBMachineReplay.validateMachineProgram

private theorem shapeB_regFacts_ok :
    LowerRegFacts.checkRegFacts shapeBFixture.rawProg
      (LowerRegFacts.computeRegFacts shapeBFixture.rawProg) = true := by
  decide +kernel

private theorem shapeB_narrowFacts_ok :
    LowerNarrowMask.checkNarrowFacts shapeBFixture.rawProg
      (LowerNarrowMask.computeNarrowFacts shapeBFixture.rawProg) = true := by
  decide +kernel

private theorem shapeB_lower_mono :
    LowerSource.checkMonoProgram shapeBFixture.monoProg = true := by
  decide +kernel

private theorem shapeB_lower_cfg :
    checkProgramCFGFast shapeBFixture.rawProg = true := by
  decide +kernel

private theorem shapeB_lower_certProg :
    OptimizeProofs.certifyLoweredProg shapeBFixture.rawProg = true := by
  decide +kernel

private theorem shapeB_lower_rodata :
    checkRodataCert shapeBFixture.rawProg
      shapeBFixture.rawProg.rodataTables = true := by
  decide +kernel

private theorem shapeB_lower_kinds :
    checkFunctionKinds shapeBFixture.rawProg = true := by
  decide +kernel

private theorem shapeB_lower_root :
    checkRootBindingABI shapeBFixture.monoProg shapeBFixture.rodata
      shapeBFixture.rawProg shapeBFixture.lowerCert = true := by
  decide +kernel

private theorem shapeB_lower_links :
    checkNodeLinksABI shapeBFixture.lowerCtx = true := by
  decide +kernel

private theorem shapeB_lower_entry :
    (funcNodes shapeBFixture.lowerCert none).all
      (cursorNodePred shapeBFixture) = true := by
  decide +kernel

private theorem shapeB_lower_h0 :
    (funcNodes shapeBFixture.lowerCert (some "fn_0_")).all
      (cursorNodePred shapeBFixture) = true := by
  decide +kernel

private theorem shapeB_lower_h1 :
    (funcNodes shapeBFixture.lowerCert (some "fn_1_")).all
      (cursorNodePred shapeBFixture) = true := by
  decide +kernel

private theorem shapeB_lower_cov :
    checkNodeCoverage shapeBFixture.lowerCert [none, some "fn_0_", some "fn_1_"] = true := by
  decide +kernel

private def shapeBLowerReplay : LowerProgramReplay .cursorScratch :=
  mkLowerReplayCursor shapeBFixture
    shapeB_regFacts_ok shapeB_narrowFacts_ok shapeB_lower_mono
    shapeB_lower_cfg shapeB_lower_certProg shapeB_lower_rodata
    shapeB_lower_kinds shapeB_lower_root shapeB_lower_links
    shapeB_lower_entry
    [⟨some "fn_0_", shapeB_lower_h0⟩, ⟨some "fn_1_", shapeB_lower_h1⟩]
    shapeB_lower_cov

private theorem shapeB_opt_entry :
    OptimizeProofs.validateFuncOptTrace shapeBFixture.rawProg.entry
      shapeBFixture.optProg.entry shapeBFixture.optCert.entryTrace = true := by
  decide +kernel

private theorem shapeB_opt_h0 :
    OptimizeProofs.validateFuncOptTrace shapeBFixture.rawProg.helpers[0]!
      shapeBFixture.optCert.optHelpers[0]! shapeBFixture.optCert.helperTraces[0]! = true := by
  decide +kernel

private theorem shapeB_opt_h1 :
    OptimizeProofs.validateFuncOptTrace shapeBFixture.rawProg.helpers[1]!
      shapeBFixture.optCert.optHelpers[1]! shapeBFixture.optCert.helperTraces[1]! = true := by
  decide +kernel

private theorem shapeB_opt_pruned :
    checkPrunedHelpers shapeBFixture.optProg.helpers
      (removeDeadHelpers { shapeBFixture.rawProg with
        entry := shapeBFixture.optProg.entry,
        helpers := shapeBFixture.optCert.optHelpers }).helpers = true := by
  decide +kernel

private def shapeBOptReplay : OptProgramReplay where
  rawProg := shapeBFixture.rawProg
  optProg := shapeBFixture.optProg
  cert := shapeBFixture.optCert
  entryReplay := FunctionOptReplay.ofTrace shapeBFixture.rawProg.entry
    shapeBFixture.optProg.entry shapeBFixture.optCert.entryTrace rfl shapeB_opt_entry
  helperReplays :=
    [FunctionOptReplay.ofTrace shapeBFixture.rawProg.helpers[0]!
      shapeBFixture.optCert.optHelpers[0]! shapeBFixture.optCert.helperTraces[0]!
      rfl shapeB_opt_h0,
     FunctionOptReplay.ofTrace shapeBFixture.rawProg.helpers[1]!
      shapeBFixture.optCert.optHelpers[1]! shapeBFixture.optCert.helperTraces[1]!
      rfl shapeB_opt_h1]
  hEntryRaw := rfl
  hEntryOpt := rfl
  hEntryTrace := rfl
  hHelpersRaw := rfl
  hHelpersOpt := rfl
  hHelperTraces := rfl
  hPruned := shapeB_opt_pruned
  hRodata := rfl

private def shapeBTextRes : ByteArray × Nat :=
  match encodeSegment (collectLabels shapeBFixture.insns.toList).1
      (if shapeBFixture.optProg.rodata.size > 0 then 8 else 0)
      shapeBFixture.optProg.rodata.size 0 shapeBFixture.insns.toList with
  | .ok p => p
  | .error _ => (ByteArray.empty, 0)

private theorem shapeB_elf_enc :
    encodeSegment (collectLabels shapeBFixture.insns.toList).1
      (if shapeBFixture.optProg.rodata.size > 0 then 8 else 0)
      shapeBFixture.optProg.rodata.size 0 shapeBFixture.insns.toList =
      .ok (shapeBTextRes.1, shapeBTextRes.2) := by
  decide +kernel

private theorem shapeB_elf_eq :
    shapeBFixture.elfBytes =
      elfHeaderPrefix shapeBFixture.optProg.rodata shapeBTextRes.1.size ++
        shapeBTextRes.1 ++
        elfSectionSuffix shapeBFixture.optProg.rodata shapeBTextRes.1.size := by
  decide +kernel

private def shapeBElfReplay :
    ElfReplay shapeBFixture.insns shapeBFixture.optProg.rodata shapeBFixture.elfBytes :=
  mkSingleChunkElfReplay shapeBFixture.insns shapeBFixture.optProg.rodata
    shapeBFixture.elfBytes shapeBTextRes.1 shapeBTextRes.2
    shapeB_elf_enc shapeB_elf_eq

private theorem shapeB_readback :
    verifyCertifiedElfBytes shapeBFixture.elfBytes shapeBElfReplay.textChunk.bytes
      shapeBFixture.optProg.rodata = .ok () :=
  readback_of_isOk (by decide +kernel)

private theorem shapeB_bundle_ok :
    checkCursorReplayBundle
      (ReplayLayout.inferCursor shapeBFixture.lowerCtx shapeBFixture.layout)
      shapeBFixture.lowerCtx = true := by
  decide +kernel

private theorem shapeB_noSys : hasNoSyscalls shapeBFixture.optProg = true := by
  decide +kernel

private theorem shapeB_noSysDirect : noSyscallsProg shapeBFixture.optProg = true := by
  decide +kernel

private theorem shapeB_elf_size : shapeBFixture.elfBytes.size = 584 := by
  decide +kernel

/-- Complete kernel-checked `FullCursorReplayCertificate` for real compiled
    `Examples.HelperWalkReplay.shapeBEntrypoint` (`entry -> fn_0_ -> fn_1_`, depth 2, 584B ELF). -/
def shapeBFullCursorCert : FullCursorReplayCertificate :=
  mkFullCursorCertOfFixture shapeBFixture 584 shapeB_elf_size
    shapeB_synth_check shapeB_noSys shapeB_noSysDirect rfl
    shapeBLowerReplay
    (mkLowerReplayCursor_ctx ..)
    (mkLowerReplayCursor_regFacts ..)
    (mkLowerReplayCursor_narrowFacts ..)
    shapeBOptReplay rfl rfl
    shapeBMachineReplay rfl rfl rfl
    shapeBElfReplay shapeB_readback shapeB_bundle_ok

/-- Non-vacuous kernel-checked artifact binding & size (`584` B) for `shapeBEntrypoint`. -/
theorem shapeB_fullCursor_size_and_binding :
    shapeBFullCursorCert.expectedSize = 584 ∧
    ArtifactBinding
      ⟨shapeBFullCursorCert.elfBytes, shapeBFullCursorCert.expectedSha256Hex,
        shapeBFullCursorCert.elfReplay.textChunk.bytes⟩
      shapeBFullCursorCert.machineReplay.whole
      shapeBFullCursorCert.optReplay.optProg.rodata :=
  ⟨rfl, shapeBFullCursorCert.toArtifactBinding⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.HelperWalkSpillCert."

end Examples.HelperWalkSpillCert
