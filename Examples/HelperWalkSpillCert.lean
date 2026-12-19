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
open LowerObservation LowerProofs ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement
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

/-! ### Shared Fixture-Parameterized Builders for `MachineReplay` & `FullCursorReplayCertificate` -/

private def checkMachineHelpers (prog : Program) (whole : Array Insn) :
    List FuncCertSpec → List Func → Nat → Bool
  | [], [], _ => true
  | hs :: hss, hf :: hfs, off =>
      hs.checkFast prog whole hf off &&
      !hf.isEntry &&
      decide (Proofs.findLabelIdx whole hf.labelPrefix = some off) &&
      checkMachineHelpers prog whole hss hfs (off + hs.codeL.size)
  | _, _, _ => false

private theorem checkMachineHelpers_cons {prog : Program} {whole : Array Insn}
    {hs : FuncCertSpec} {hss : List FuncCertSpec} {hf : Func} {hfs : List Func} {off : Nat}
    (h : checkMachineHelpers prog whole (hs :: hss) (hf :: hfs) off = true) :
    hs.checkFast prog whole hf off = true ∧
    hf.isEntry = false ∧
    Proofs.findLabelIdx whole hf.labelPrefix = some off ∧
    checkMachineHelpers prog whole hss hfs (off + hs.codeL.size) = true := by
  have h1 : hs.checkFast prog whole hf off = true ∧
      (!hf.isEntry) = true ∧
      decide (Proofs.findLabelIdx whole hf.labelPrefix = some off) = true ∧
      checkMachineHelpers prog whole hss hfs (off + hs.codeL.size) = true := by
    simpa only [checkMachineHelpers, Bool.and_eq_true, and_assoc] using h
  exact ⟨h1.1, by simpa only [Bool.not_eq_true'] using h1.2.1,
    of_decide_eq_true h1.2.2.1, h1.2.2.2⟩

private def buildMachineHelpers (prog : Program) (whole : Array Insn) :
    (hss : List FuncCertSpec) → (hfs : List Func) → (off : Nat) →
    checkMachineHelpers prog whole hss hfs off = true →
    List (FunctionReplay × List (VReg × Loc))
  | [], [], _, _ => []
  | hs :: hss, hf :: hfs, off, h =>
      let h1 := checkMachineHelpers_cons h
      (hs.toFunctionReplay prog whole hf off h1.1, hs.locs.reverse) ::
        buildMachineHelpers prog whole hss hfs (off + hs.codeL.size) h1.2.2.2
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h

private theorem buildMachineHelpers_props (prog : Program) (whole : Array Insn) :
    ∀ (hss : List FuncCertSpec) (hfs : List Func) (off : Nat)
      (h : checkMachineHelpers prog whole hss hfs off = true),
      let ps := buildMachineHelpers prog whole hss hfs off h
      (ps.map (·.1)).map (·.func) = hfs ∧
      (ps.map (·.1)).map (·.fc) = hss.map FuncCertSpec.toFuncCert ∧
      (∀ p ∈ ps, ∀ v, p.1.fc.alloc.locs.get? v = p.2.lookup v) ∧
      HelperReplayChain prog whole (ps.map (·.1)) off ∧
      (∀ init, ps.foldl
        (fun acc p => acc ++ generateFuncCodeL p.1.fc.func p.1.fc.alloc.orderedBlocks p.2) init =
        hss.foldl (fun acc hs => acc ++ hs.codeL) init)
  | [], [], _, _ => ⟨rfl, rfl, (fun _ hp => nomatch hp), trivial, (fun _ => rfl)⟩
  | hs :: hss, hf :: hfs, off, h => by
      have h1 := checkMachineHelpers_cons h
      obtain ⟨hFuncs, hFcs, hLocs, hChain, hFold⟩ :=
        buildMachineHelpers_props prog whole hss hfs (off + hs.codeL.size) h1.2.2.2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [buildMachineHelpers, List.map_cons]
        exact congrArg (hf :: ·) hFuncs
      · simp only [buildMachineHelpers, List.map_cons]
        exact congrArg (hs.toFuncCert :: ·) hFcs
      · intro p hp
        simp only [buildMachineHelpers, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hs.locs_get?
        · exact hLocs p hp'
      · simp only [buildMachineHelpers, List.map_cons]
        exact helperReplayChain_cons_of_L hs.locs.reverse hs.locs_get? rfl rfl
          h1.2.1 rfl h1.2.2.1 hChain
      · intro init
        simp only [buildMachineHelpers, List.foldl_cons]
        exact hFold (init ++ hs.codeL)
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h

private def checkMachineFixture (fx : CompiledSpillFixture) : Bool :=
  checkProgramCFGFast fx.optProg &&
  fx.optProg.entry.isEntry &&
  fx.entrySpec.checkFast fx.optProg fx.insns fx.optProg.entry 0 &&
  checkMachineHelpers fx.optProg fx.insns fx.helperSpecs fx.optProg.helpers.toList
    fx.entrySpec.codeL.size &&
  decide (fx.insns = fx.helperSpecs.foldl (fun acc hs => acc ++ hs.codeL) fx.entrySpec.codeL)

private def mkMachineReplayOfFixture (fx : CompiledSpillFixture)
    (hMach : checkMachineFixture fx = true) : MachineReplay :=
  have h1 : checkProgramCFGFast fx.optProg = true ∧
      fx.optProg.entry.isEntry = true ∧
      fx.entrySpec.checkFast fx.optProg fx.insns fx.optProg.entry 0 = true ∧
      checkMachineHelpers fx.optProg fx.insns fx.helperSpecs fx.optProg.helpers.toList
        fx.entrySpec.codeL.size = true ∧
      decide (fx.insns = fx.helperSpecs.foldl (fun acc hs => acc ++ hs.codeL) fx.entrySpec.codeL) =
        true := by
    simpa only [checkMachineFixture, Bool.and_eq_true, and_assoc] using hMach
  let entryR := fx.entrySpec.toFunctionReplay fx.optProg fx.insns fx.optProg.entry 0 h1.2.2.1
  let helperPairs := buildMachineHelpers fx.optProg fx.insns fx.helperSpecs fx.optProg.helpers.toList
    fx.entrySpec.codeL.size h1.2.2.2.1
  have hP := buildMachineHelpers_props fx.optProg fx.insns fx.helperSpecs fx.optProg.helpers.toList
    fx.entrySpec.codeL.size h1.2.2.2.1
  { prog := fx.optProg,
    whole := fx.insns,
    entryReplay := entryR,
    helperReplays := helperPairs.map (·.1),
    hProgramCFG := checkProgramCFG_of_fast _ h1.1,
    hEntryIsEntry := h1.2.1,
    hEntryProg := rfl,
    hEntryWhole := rfl,
    hEntryFunc := rfl,
    hEntryOffset := rfl,
    hHelpersFunc := hP.1,
    hHelpersChain := by
      change HelperReplayChain fx.optProg fx.insns (helperPairs.map (·.1))
        (generateFuncCodeWithAlloc fx.entrySpec.toFuncCert.func fx.entrySpec.toFuncCert.alloc).size
      rw [fx.entrySpec.code_eq_codeL]
      exact hP.2.2.2.1,
    hWhole := by
      have hEq := certifiedInsns_eq_foldl_L fx.optProg entryR fx.entrySpec.locs.reverse
        fx.entrySpec.locs_get? helperPairs hP.2.2.1 rfl hP.1
      rw [hEq, hP.2.2.2.2]
      exact of_decide_eq_true h1.2.2.2.2 }

private theorem mkMachineReplayOfFixture_helperCerts (fx : CompiledSpillFixture)
    (hMach : checkMachineFixture fx = true) :
    (mkMachineReplayOfFixture fx hMach).helperReplays.map (·.fc) = fx.helperCerts :=
  (buildMachineHelpers_props fx.optProg fx.insns fx.helperSpecs fx.optProg.helpers.toList
    fx.entrySpec.codeL.size _).2.1

private theorem validateMachineProgram_of_fixture (fx : CompiledSpillFixture)
    (hMach : checkMachineFixture fx = true) :
    ProgramEndToEnd.validateMachineProgram fx.optProg fx.entryCert fx.helperCerts = true := by
  have h := (mkMachineReplayOfFixture fx hMach).validateMachineProgram
  rwa [mkMachineReplayOfFixture_helperCerts] at h

private theorem readback_of_isOk {elf text ro : ByteArray}
    (h : (verifyCertifiedElfBytes elf text ro).isOk = true) :
    verifyCertifiedElfBytes elf text ro = .ok () := by
  cases hr : verifyCertifiedElfBytes elf text ro with
  | ok u =>
    cases u
    rfl
  | error _ =>
    exact Bool.noConfusion (hr ▸ h)

private def checkElfFixture (fx : CompiledSpillFixture) : Bool :=
  match encodeSegment (collectLabels fx.insns.toList).1
      (if fx.optProg.rodata.size > 0 then 8 else 0)
      fx.optProg.rodata.size 0 fx.insns.toList with
  | .ok (textBytes, _) =>
      decide (fx.elfBytes =
        elfHeaderPrefix fx.optProg.rodata textBytes.size ++ textBytes ++
        elfSectionSuffix fx.optProg.rodata textBytes.size) &&
      (verifyCertifiedElfBytes fx.elfBytes textBytes fx.optProg.rodata).isOk
  | .error _ => false

private def mkElfReplayAndReadback (fx : CompiledSpillFixture) (hElf : checkElfFixture fx = true) :
    { r : ElfReplay fx.insns fx.optProg.rodata fx.elfBytes //
      verifyCertifiedElfBytes fx.elfBytes r.textChunk.bytes fx.optProg.rodata = .ok () } := by
  unfold checkElfFixture at hElf
  cases hEnc : encodeSegment (collectLabels fx.insns.toList).1
      (if fx.optProg.rodata.size > 0 then 8 else 0)
      fx.optProg.rodata.size 0 fx.insns.toList with
  | error _ =>
      rw [hEnc] at hElf
      exact nomatch hElf
  | ok p =>
      rw [hEnc] at hElf
      have h1 : decide (fx.elfBytes =
          elfHeaderPrefix fx.optProg.rodata p.1.size ++ p.1 ++
          elfSectionSuffix fx.optProg.rodata p.1.size) = true ∧
          (verifyCertifiedElfBytes fx.elfBytes p.1 fx.optProg.rodata).isOk = true := by
        simpa only [Bool.and_eq_true] using hElf
      let lbls : LabelTableWitness :=
        ⟨fx.insns.toList, [], 0, (collectLabels fx.insns.toList).1,
          (collectLabels fx.insns.toList).2, rfl⟩
      let txt : TextChunkWitness lbls.finalLabels (if fx.optProg.rodata.size > 0 then 8 else 0)
          fx.optProg.rodata.size :=
        ⟨fx.insns.toList, 0, p.2, p.1, hEnc⟩
      exact ⟨⟨lbls, txt, rfl, rfl, rfl, rfl, rfl, of_decide_eq_true h1.1⟩, readback_of_isOk h1.2⟩

private def mkShaChunk (elfBytes : ByteArray) : SHA256Chunk :=
  ⟨Verify.sha256Pad elfBytes.data.toList, (elfBytes.data.toList.length + 72) / 64,
    Verify.sha256InitState,
    Verify.sha256CompressBlocks _ (Verify.sha256Pad elfBytes.data.toList) Verify.sha256InitState,
    sha256Pad_length _, rfl⟩

private def fixtureSha256 (fx : CompiledSpillFixture) : ByteArray :=
  ByteArray.mk (Verify.sha256StateToBytes (mkShaChunk fx.elfBytes).finalState).toArray

private def cursorNodePred (fx : CompiledSpillFixture) : LowerNode → Bool :=
  replayNodePred .cursorScratch
    (buildABITables ⟨fx.monoProg, fx.rodata, fx.rawProg, fx.lowerCert⟩)
    (helperOutSummaries fx.rawProg (LowerNarrowMask.computeNarrowFacts fx.rawProg))
    (LowerRegFacts.computeRegFacts fx.rawProg)
    (LowerNarrowMask.computeNarrowFacts fx.rawProg)
    ⟨fx.monoProg, fx.rodata, fx.rawProg, fx.lowerCert⟩

private def buildLowerHelpers (fx : CompiledSpillFixture) :
    (lbls : List String) →
    (lbls.all fun lbl => (funcNodes fx.lowerCert (some lbl)).all (cursorNodePred fx)) = true →
    List (LowerFunctionReplay fx.lowerCert (cursorNodePred fx))
  | [], _ => []
  | lbl :: rest, h =>
      have h1 : (funcNodes fx.lowerCert (some lbl)).all (cursorNodePred fx) = true ∧
          (rest.all fun l => (funcNodes fx.lowerCert (some l)).all (cursorNodePred fx)) = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using h
      ⟨some lbl, h1.1⟩ :: buildLowerHelpers fx rest h1.2

private theorem buildLowerHelpers_labels (fx : CompiledSpillFixture) :
    ∀ (lbls : List String)
      (h : (lbls.all fun lbl => (funcNodes fx.lowerCert (some lbl)).all (cursorNodePred fx)) = true),
      (buildLowerHelpers fx lbls h).map (·.label?) = lbls.map some
  | [], _ => rfl
  | lbl :: rest, h => by
      have h1 : (funcNodes fx.lowerCert (some lbl)).all (cursorNodePred fx) = true ∧
          (rest.all fun l => (funcNodes fx.lowerCert (some l)).all (cursorNodePred fx)) = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using h
      simp only [buildLowerHelpers, List.map_cons]
      exact congrArg (some lbl :: ·) (buildLowerHelpers_labels fx rest h1.2)

private def checkLowerFixture (fx : CompiledSpillFixture) (helperLabels : List String) : Bool :=
  LowerRegFacts.checkRegFacts fx.rawProg (LowerRegFacts.computeRegFacts fx.rawProg) &&
  LowerNarrowMask.checkNarrowFacts fx.rawProg (LowerNarrowMask.computeNarrowFacts fx.rawProg) &&
  LowerSource.checkMonoProgram fx.monoProg &&
  checkProgramCFGFast fx.rawProg &&
  OptimizeProofs.certifyLoweredProg fx.rawProg &&
  checkRodataCert fx.rawProg fx.rawProg.rodataTables &&
  checkFunctionKinds fx.rawProg &&
  checkRootBindingABI fx.monoProg fx.rodata fx.rawProg fx.lowerCert &&
  checkNodeLinksABI fx.lowerCtx &&
  (funcNodes fx.lowerCert none).all (cursorNodePred fx) &&
  helperLabels.all (fun lbl => (funcNodes fx.lowerCert (some lbl)).all (cursorNodePred fx)) &&
  checkNodeCoverage fx.lowerCert (none :: helperLabels.map some)

private def mkLowerReplayOfFixture (fx : CompiledSpillFixture) (helperLabels : List String)
    (hLower : checkLowerFixture fx helperLabels = true) : LowerProgramReplay .cursorScratch :=
  have h1 :
      LowerRegFacts.checkRegFacts fx.rawProg (LowerRegFacts.computeRegFacts fx.rawProg) = true ∧
      LowerNarrowMask.checkNarrowFacts fx.rawProg
        (LowerNarrowMask.computeNarrowFacts fx.rawProg) = true ∧
      LowerSource.checkMonoProgram fx.monoProg = true ∧
      checkProgramCFGFast fx.rawProg = true ∧
      OptimizeProofs.certifyLoweredProg fx.rawProg = true ∧
      checkRodataCert fx.rawProg fx.rawProg.rodataTables = true ∧
      checkFunctionKinds fx.rawProg = true ∧
      checkRootBindingABI fx.monoProg fx.rodata fx.rawProg fx.lowerCert = true ∧
      checkNodeLinksABI fx.lowerCtx = true ∧
      (funcNodes fx.lowerCert none).all (cursorNodePred fx) = true ∧
      helperLabels.all (fun lbl => (funcNodes fx.lowerCert (some lbl)).all (cursorNodePred fx)) =
        true ∧
      checkNodeCoverage fx.lowerCert (none :: helperLabels.map some) = true := by
    simpa only [checkLowerFixture, Bool.and_eq_true, and_assoc] using hLower
  { monoProg := fx.monoProg,
    rodata := fx.rodata,
    target := fx.rawProg,
    cert := fx.lowerCert,
    regFacts := ⟨LowerRegFacts.computeRegFacts fx.rawProg, h1.1⟩,
    narrowFacts := ⟨LowerNarrowMask.computeNarrowFacts fx.rawProg, h1.2.1⟩,
    hMono := h1.2.2.1,
    hCFG := checkProgramCFG_of_fast _ h1.2.2.2.1,
    hCertProg := h1.2.2.2.2.1,
    hRodata := h1.2.2.2.2.2.1,
    hKinds := h1.2.2.2.2.2.2.1,
    hRoot := h1.2.2.2.2.2.2.2.1,
    hLinks := h1.2.2.2.2.2.2.2.2.1,
    entryReplay := ⟨none, h1.2.2.2.2.2.2.2.2.2.1⟩,
    helperReplays := buildLowerHelpers fx helperLabels h1.2.2.2.2.2.2.2.2.2.2.1,
    hEntryLabel := rfl,
    hCoverage := by
      change checkNodeCoverage fx.lowerCert
        (none :: (buildLowerHelpers fx helperLabels h1.2.2.2.2.2.2.2.2.2.2.1).map (·.label?)) = true
      rw [buildLowerHelpers_labels]
      exact h1.2.2.2.2.2.2.2.2.2.2.2 }

private def checkOptHelpers :
    List Func → List Func → List (List (OptStep × OptimizeProofs.OptStepCert)) → Bool
  | [], [], [] => true
  | r :: rs, o :: os, t :: ts =>
      decide (r.stackAllocBytes = o.stackAllocBytes) &&
      OptimizeProofs.validateFuncOptTrace r o t &&
      checkOptHelpers rs os ts
  | _, _, _ => false

private def buildOptHelpers :
    (rs os : List Func) → (ts : List (List (OptStep × OptimizeProofs.OptStepCert))) →
    checkOptHelpers rs os ts = true → List FunctionOptReplay
  | [], [], [], _ => []
  | r :: rs, o :: os, t :: ts, h =>
      have h1 : decide (r.stackAllocBytes = o.stackAllocBytes) = true ∧
          OptimizeProofs.validateFuncOptTrace r o t = true ∧
          checkOptHelpers rs os ts = true := by
        simpa only [checkOptHelpers, Bool.and_eq_true, and_assoc] using h
      FunctionOptReplay.ofTrace r o t (of_decide_eq_true h1.1) h1.2.1 ::
        buildOptHelpers rs os ts h1.2.2
  | [], _ :: _, _, h => nomatch h
  | [], [], _ :: _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, [], h => nomatch h

private theorem buildOptHelpers_props :
    ∀ (rs os : List Func) (ts : List (List (OptStep × OptimizeProofs.OptStepCert)))
      (h : checkOptHelpers rs os ts = true),
      let hs := buildOptHelpers rs os ts h
      hs.map (·.fRaw) = rs ∧ hs.map (·.fOpt) = os ∧ hs.map (·.trace) = ts
  | [], [], [], _ => ⟨rfl, rfl, rfl⟩
  | r :: rs, o :: os, t :: ts, h => by
      have h1 : decide (r.stackAllocBytes = o.stackAllocBytes) = true ∧
          OptimizeProofs.validateFuncOptTrace r o t = true ∧
          checkOptHelpers rs os ts = true := by
        simpa only [checkOptHelpers, Bool.and_eq_true, and_assoc] using h
      obtain ⟨hR, hO, hT⟩ := buildOptHelpers_props rs os ts h1.2.2
      exact ⟨by simpa only [buildOptHelpers, List.map_cons, FunctionOptReplay.ofTrace] using
          congrArg (r :: ·) hR,
        by simpa only [buildOptHelpers, List.map_cons, FunctionOptReplay.ofTrace] using
          congrArg (o :: ·) hO,
        by simpa only [buildOptHelpers, List.map_cons, FunctionOptReplay.ofTrace] using
          congrArg (t :: ·) hT⟩
  | [], _ :: _, _, h => nomatch h
  | [], [], _ :: _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, [], h => nomatch h

private def checkOptFixture (fx : CompiledSpillFixture) : Bool :=
  decide (fx.rawProg.entry.stackAllocBytes = fx.optProg.entry.stackAllocBytes) &&
  OptimizeProofs.validateFuncOptTrace fx.rawProg.entry fx.optProg.entry fx.optCert.entryTrace &&
  checkOptHelpers fx.rawProg.helpers.toList fx.optCert.optHelpers.toList
    fx.optCert.helperTraces &&
  checkPrunedHelpers fx.optProg.helpers
    (removeDeadHelpers { fx.rawProg with
      entry := fx.optProg.entry,
      helpers := fx.optCert.optHelpers }).helpers &&
  decide (fx.rawProg.rodata.data = fx.optProg.rodata.data)

private def mkOptReplayOfFixture (fx : CompiledSpillFixture)
    (hOpt : checkOptFixture fx = true) : OptProgramReplay :=
  have h1 :
      decide (fx.rawProg.entry.stackAllocBytes = fx.optProg.entry.stackAllocBytes) = true ∧
      OptimizeProofs.validateFuncOptTrace fx.rawProg.entry fx.optProg.entry
        fx.optCert.entryTrace = true ∧
      checkOptHelpers fx.rawProg.helpers.toList fx.optCert.optHelpers.toList
        fx.optCert.helperTraces = true ∧
      checkPrunedHelpers fx.optProg.helpers
        (removeDeadHelpers { fx.rawProg with
          entry := fx.optProg.entry,
          helpers := fx.optCert.optHelpers }).helpers = true ∧
      decide (fx.rawProg.rodata.data = fx.optProg.rodata.data) = true := by
    simpa only [checkOptFixture, Bool.and_eq_true, and_assoc] using hOpt
  have hP := buildOptHelpers_props fx.rawProg.helpers.toList fx.optCert.optHelpers.toList
    fx.optCert.helperTraces h1.2.2.1
  { rawProg := fx.rawProg,
    optProg := fx.optProg,
    cert := fx.optCert,
    entryReplay := FunctionOptReplay.ofTrace fx.rawProg.entry fx.optProg.entry
      fx.optCert.entryTrace (of_decide_eq_true h1.1) h1.2.1,
    helperReplays := buildOptHelpers fx.rawProg.helpers.toList fx.optCert.optHelpers.toList
      fx.optCert.helperTraces h1.2.2.1,
    hEntryRaw := rfl,
    hEntryOpt := rfl,
    hEntryTrace := rfl,
    hHelpersRaw := hP.1,
    hHelpersOpt := hP.2.1,
    hHelperTraces := hP.2.2,
    hPruned := h1.2.2.2.1,
    hRodata := of_decide_eq_true h1.2.2.2.2 }

private def mkFullCursorCertOfFixture (fx : CompiledSpillFixture) (helperLabels : List String)
    (expectedSize : Nat) (expectedSha256Hex : String)
    (cursorBundle : CursorReplayBundle) (hFrameEq : cursorBundle.frame = fx.layout)
    (hMach : checkMachineFixture fx = true)
    (hLower : checkLowerFixture fx helperLabels = true)
    (hOpt : checkOptFixture fx = true)
    (hElf : checkElfFixture fx = true)
    (hSize : fx.elfBytes.size = expectedSize)
    (hHex : CertificateSHA256.toHex (fixtureSha256 fx) = expectedSha256Hex)
    (hSynth : synthCheck fx = true)
    (hParams : fx.optProg.entry.params = #[0])
    (hBundle : checkCursorReplayBundle cursorBundle fx.lowerCtx = true)
    (syscallPreservesRodata : ∀ (x : Input) (s : SvmState),
      RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      x.rodataBase.toNat + fx.optProg.rodata.size ≤ STACK_MEM_LO.toNat →
      SyscallPreservesRodata fx.optProg x)
    (hostSafe : ∀ (x : Input) (s : SvmState),
      RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      x.privateRegion = frameSpillPrivate fx.optProg fx.layout fx.entryCert fx.helperCerts
        x.initStackSp →
      HostRespectsPrivate
        (frameSpillPrivate fx.optProg fx.layout fx.entryCert fx.helperCerts x.initStackSp)
        x.hostState.cpiHandler x.hostState.cpiReturnDataHandler →
      HostSafePriv fx.optProg fx.entryCert fx.helperCerts
        (frameSpillPrivate fx.optProg fx.layout fx.entryCert fx.helperCerts x.initStackSp) x) :
    FullCursorReplayCertificate :=
  let lowerR := mkLowerReplayOfFixture fx helperLabels hLower
  let optR := mkOptReplayOfFixture fx hOpt
  let machR := mkMachineReplayOfFixture fx hMach
  let elfPair := mkElfReplayAndReadback fx hElf
  let shaChunk := mkShaChunk fx.elfBytes
  let scert := synthSpillProgCert fx.optProg (sbpfInitStackSp.toNat : Int) fx.layout.maxDepth true
  have hMachHelpers : machR.helperReplays.map (·.fc) = fx.helperCerts :=
    mkMachineReplayOfFixture_helperCerts fx hMach
  have hS : checkFrameLayout fx.layout fx.optProg = true ∧
      checkCertFrames fx.layout fx.entryCert fx.helperCerts = true ∧
      checkSpillProgFrame fx.layout fx.entryCert fx.helperCerts (sbpfInitStackSp.toNat : Int)
        scert fx.optProg = true := by
    unfold synthCheck at hSynth
    simp only [Bool.and_eq_true] at hSynth
    exact ⟨hSynth.1.1, hSynth.1.2, hSynth.2⟩
  { lowerReplay := lowerR,
    hRegFacts := rfl,
    hNarrowFacts := rfl,
    optReplay := optR,
    hOptLink := rfl,
    machineReplay := machR,
    hMachLink := rfl,
    elfBytes := fx.elfBytes,
    elfReplay := elfPair.1,
    hReadback := elfPair.2,
    elfSha256 := fixtureSha256 fx,
    shaTrace := ⟨shaChunk, rfl, rfl, rfl⟩,
    expectedSize := expectedSize,
    expectedSha256Hex := expectedSha256Hex,
    hSize := hSize,
    hHex := hHex,
    cursorBundle := cursorBundle,
    hCursorBundle := hBundle,
    hFrameLayout := by
      rw [hFrameEq]
      exact hS.1,
    hCertFrames := by
      rw [hFrameEq, hMachHelpers]
      exact hS.2.1,
    spillCert := scert,
    hSpillProgFrame := by
      rw [hFrameEq, hMachHelpers]
      exact hS.2.2,
    entryParam := 0,
    hSpillEntryParams := hParams,
    hSpillEntryEnv := synthSpillProgCert_entry_calleeEntry fx.optProg 0 hParams _ _ _,
    syscallPreservesRodata := syscallPreservesRodata,
    hostSafe := fun x s hC hSp hPriv hCpi => by
      have hOptProg : optR.optProg = fx.optProg := rfl
      have hMachEntry : machR.entryReplay.fc = fx.entryCert := rfl
      have hPrivEq : cursorSpillPriv optR.optProg cursorBundle.frame machR x.initStackSp =
          frameSpillPrivate fx.optProg fx.layout fx.entryCert fx.helperCerts x.initStackSp := by
        simp only [cursorSpillPriv, hOptProg, hFrameEq, hMachEntry, hMachHelpers]
      rw [hPrivEq] at hPriv hCpi ⊢
      rw [hOptProg, hMachEntry, hMachHelpers]
      exact hostSafe x s hC hSp hPriv hCpi }

private def mkNoSyscallFullCursorCert (fx : CompiledSpillFixture) (helperLabels : List String)
    (expectedSize : Nat) (expectedSha256Hex : String)
    (hMach : checkMachineFixture fx = true)
    (hLower : checkLowerFixture fx helperLabels = true)
    (hOpt : checkOptFixture fx = true)
    (hElf : checkElfFixture fx = true)
    (hSize : fx.elfBytes.size = expectedSize)
    (hHex : CertificateSHA256.toHex (fixtureSha256 fx) = expectedSha256Hex)
    (hSynth : synthCheck fx = true)
    (hNoSys : hasNoSyscalls fx.optProg = true)
    (hNoSysDirect : noSyscallsProg fx.optProg = true)
    (hParams : fx.optProg.entry.params = #[0])
    (hBundle : checkCursorReplayBundle
      (ReplayLayout.inferCursor fx.lowerCtx fx.layout) fx.lowerCtx = true) :
    FullCursorReplayCertificate :=
  mkFullCursorCertOfFixture fx helperLabels expectedSize expectedSha256Hex
    (ReplayLayout.inferCursor fx.lowerCtx fx.layout) rfl
    hMach hLower hOpt hElf hSize hHex hSynth hParams hBundle
    (fun _ _ _ _ _ => noSyscalls_preservesRodata hNoSys)
    (fun x _ _ _ _ _ => noSyscalls_hostContract_priv _ hNoSysDirect x)

/-! ### Full Kernel-Checked `FullCursorReplayCertificate` for `shapeADirectEntrypoint` (`entry -> fn_0_`, 552B) -/

private theorem shapeADirect_mach_ok : checkMachineFixture shapeADirectFixture = true := by
  decide +kernel

/-- Complete kernel-checked `MachineReplay` for real compiled `shapeADirectEntrypoint` (`entry -> fn_0_`). -/
def shapeADirectMachineReplay : MachineReplay :=
  mkMachineReplayOfFixture shapeADirectFixture shapeADirect_mach_ok

/-- Kernel-checked `validateMachineProgram = true` for real compiled `shapeADirectEntrypoint`. -/
theorem shapeADirect_validateMachineProgram :
    ProgramEndToEnd.validateMachineProgram shapeADirectFixture.optProg
      shapeADirectFixture.entryCert shapeADirectFixture.helperCerts = true :=
  validateMachineProgram_of_fixture shapeADirectFixture shapeADirect_mach_ok

/-- Independent pinned SHA-256 hex digest of the compiled 552B `shapeADirectEntrypoint` ELF. -/
def shapeADirectExpectedSha256 : String :=
  "14b37df03c6ad5dffae7e34d348ae4940e9333b62c6ec3364923d48eea5246e8"

private theorem shapeADirect_lower_ok :
    checkLowerFixture shapeADirectFixture ["fn_0_"] = true := by
  decide +kernel

private theorem shapeADirect_opt_ok : checkOptFixture shapeADirectFixture = true := by
  decide +kernel

private theorem shapeADirect_elf_ok : checkElfFixture shapeADirectFixture = true := by
  decide +kernel

private theorem shapeADirect_sha_ok :
    CertificateSHA256.toHex (fixtureSha256 shapeADirectFixture) = shapeADirectExpectedSha256 := by
  decide +kernel

private theorem shapeADirect_bundle_ok :
    checkCursorReplayBundle
      (ReplayLayout.inferCursor shapeADirectFixture.lowerCtx shapeADirectFixture.layout)
      shapeADirectFixture.lowerCtx = true := by
  decide +kernel

/-- Complete kernel-checked `FullCursorReplayCertificate` for real compiled
    `Examples.HelperWalkReplay.shapeADirectEntrypoint` (`entry -> fn_0_`, depth 1, 552B ELF). -/
def shapeADirectFullCursorCert : FullCursorReplayCertificate :=
  mkNoSyscallFullCursorCert shapeADirectFixture ["fn_0_"] 552 shapeADirectExpectedSha256
    shapeADirect_mach_ok shapeADirect_lower_ok shapeADirect_opt_ok shapeADirect_elf_ok
    (by decide +kernel) shapeADirect_sha_ok shapeADirect_synth_check
    (by decide +kernel) (by decide +kernel) rfl shapeADirect_bundle_ok

/-- Non-vacuous kernel-checked artifact binding, pinned SHA-256, & size (`552` B) for `shapeADirectEntrypoint`. -/
theorem shapeADirect_fullCursor_size_and_binding :
    shapeADirectFullCursorCert.expectedSize = 552 ∧
    shapeADirectFullCursorCert.expectedSha256Hex = shapeADirectExpectedSha256 ∧
    ArtifactBinding
      ⟨shapeADirectFullCursorCert.elfBytes, shapeADirectExpectedSha256,
        shapeADirectFullCursorCert.elfReplay.textChunk.bytes⟩
      shapeADirectFullCursorCert.machineReplay.whole
      shapeADirectFullCursorCert.optReplay.optProg.rodata :=
  ⟨rfl, rfl, shapeADirectFullCursorCert.toArtifactBinding⟩

/-! ### Full Kernel-Checked `FullCursorReplayCertificate` for `shapeBEntrypoint` (`entry -> fn_0_ -> fn_1_`, 584B) -/

private theorem shapeB_mach_ok : checkMachineFixture shapeBFixture = true := by
  decide +kernel

/-- Complete kernel-checked `MachineReplay` for real compiled `shapeBEntrypoint` (`entry -> fn_0_ -> fn_1_`). -/
def shapeBMachineReplay : MachineReplay :=
  mkMachineReplayOfFixture shapeBFixture shapeB_mach_ok

/-- Kernel-checked `validateMachineProgram = true` for real compiled `shapeBEntrypoint`. -/
theorem shapeB_validateMachineProgram :
    ProgramEndToEnd.validateMachineProgram shapeBFixture.optProg
      shapeBFixture.entryCert shapeBFixture.helperCerts = true :=
  validateMachineProgram_of_fixture shapeBFixture shapeB_mach_ok

/-- Independent pinned SHA-256 hex digest of the compiled 584B `shapeBEntrypoint` ELF. -/
def shapeBExpectedSha256 : String :=
  "6718752eb749e1a6574eb067fd7005912cb28e44167da2ac39e7cc1eaefe7070"

private theorem shapeB_lower_ok :
    checkLowerFixture shapeBFixture ["fn_0_", "fn_1_"] = true := by
  decide +kernel

private theorem shapeB_opt_ok : checkOptFixture shapeBFixture = true := by
  decide +kernel

private theorem shapeB_elf_ok : checkElfFixture shapeBFixture = true := by
  decide +kernel

private theorem shapeB_sha_ok :
    CertificateSHA256.toHex (fixtureSha256 shapeBFixture) = shapeBExpectedSha256 := by
  decide +kernel

private theorem shapeB_bundle_ok :
    checkCursorReplayBundle
      (ReplayLayout.inferCursor shapeBFixture.lowerCtx shapeBFixture.layout)
      shapeBFixture.lowerCtx = true := by
  decide +kernel

/-- Complete kernel-checked `FullCursorReplayCertificate` for real compiled
    `Examples.HelperWalkReplay.shapeBEntrypoint` (`entry -> fn_0_ -> fn_1_`, depth 2, 584B ELF). -/
def shapeBFullCursorCert : FullCursorReplayCertificate :=
  mkNoSyscallFullCursorCert shapeBFixture ["fn_0_", "fn_1_"] 584 shapeBExpectedSha256
    shapeB_mach_ok shapeB_lower_ok shapeB_opt_ok shapeB_elf_ok
    (by decide +kernel) shapeB_sha_ok shapeB_synth_check
    (by decide +kernel) (by decide +kernel) rfl shapeB_bundle_ok

/-- Non-vacuous kernel-checked artifact binding, pinned SHA-256, & size (`584` B) for `shapeBEntrypoint`. -/
theorem shapeB_fullCursor_size_and_binding :
    shapeBFullCursorCert.expectedSize = 584 ∧
    shapeBFullCursorCert.expectedSha256Hex = shapeBExpectedSha256 ∧
    ArtifactBinding
      ⟨shapeBFullCursorCert.elfBytes, shapeBExpectedSha256,
        shapeBFullCursorCert.elfReplay.textChunk.bytes⟩
      shapeBFullCursorCert.machineReplay.whole
      shapeBFullCursorCert.optReplay.optProg.rodata :=
  ⟨rfl, rfl, shapeBFullCursorCert.toArtifactBinding⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.HelperWalkSpillCert."

end Examples.HelperWalkSpillCert
