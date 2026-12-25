import LeanSVM.Compiler.CertifiedAdmissibilityCore
import LeanSVM.Compiler.CertifiedEndToEnd

namespace LeanSVM.Compiler.CertifiedAdmissibility

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerObservation LowerSource LowerSemantics EntrypointSemantics
open ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement
open ProgramCallRefinement LowerProofs CompileProofs Proofs CertifiedEmission
open LowerScratchObs CertifiedElf


/-- Two explicit byte opcodes: zero succeeds and one fails with seven.
The default branch fails with nine, distinguishing unknown opcodes.
-/
def dispatcher (p : Ptr) : SolanaM Unit := do
  let op ← rawLoadU8 p
  if op == 0 then pure ()
  else if op == 1 then SolanaM.fail 7
  else SolanaM.fail 9

def dispatcherModel (p : Ptr) (s : SvmState) : UInt64 × SvmState :=
  (if s.readU8 p == 0 then 0 else if s.readU8 p == 1 then 7 else 9, s)

def dispatcherMono : MonoProgram :=
  mkProg (.letBind 10 (.app `LeanSVM.rawLoadU8 [.var 0, .erased])
    (.cases 10 [(0, [11, 12],
      .cases 11 [(0, [], LowerEndToEnd.pairBody 0), (1, [], LowerEndToEnd.pairBody 7)]
        (some (LowerEndToEnd.pairBody 9)))] none))

theorem dispatcher_run (p : Ptr) (s : SvmState) :
    SolanaM.runEntry (dispatcher p) s = dispatcherModel p s := by
  by_cases h : s.readU8 p = 0
  · simp [dispatcher, dispatcherModel, SolanaM.runEntry,
      SolanaM.pure, pure, bind, SolanaM.bind, rawLoadU8, h]
  · by_cases h1 : s.readU8 p = 1
    all_goals simp [dispatcher, dispatcherModel, SolanaM.runEntry, SolanaM.fail,
      bind, SolanaM.bind, rawLoadU8, h, h1]

theorem dispatcher_mono_halts (x : Input) :
    MonoHalts dispatcherMono [] x
      ⟨if x.initMem x.ptr == 0 then 0 else if x.initMem x.ptr == 1 then 7 else 9,
        x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  let e := (((MonoEnv.empty.bind 0 (.scalar x.ptr)).bind 10
    (okVal (.scalar (x.initMem x.ptr).toUInt64))).bind 11
      (.scalar (x.initMem x.ptr).toUInt64)).bind 12 .erased
  by_cases h : x.initMem x.ptr = 0
  · simp only [h, beq_self_eq_true, ↓reduceIte]
    refine .step (.casesTake (e' := e) (b := LowerEndToEnd.pairBody 0) ?_) ?_
    · simp [casesTarget, selectAlt, MonoEnv.bind, loadBytes, h, bindAll, e]
    · refine .step (.letVal rfl) ?_
      refine .step (.letVal rfl) ?_
      exact .step (.retTop rfl) (.refl _)
  · have hn : (x.initMem x.ptr).toNat ≠ 0 := by
      intro he
      exact h (UInt8.toNat_inj.mp he)
    simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : x.initMem x.ptr = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte]
      refine .step (.casesTake (e' := e) (b := LowerEndToEnd.pairBody 7) ?_) ?_
      · simp [casesTarget, selectAlt, MonoEnv.bind, loadBytes, h1, bindAll, e]
      · refine .step (.letVal rfl) ?_
        refine .step (.letVal rfl) ?_
        exact .step (.retTop rfl) (.refl _)
    · have hn1 : (x.initMem x.ptr).toNat ≠ 1 := by
        intro he
        exact h1 (UInt8.toNat_inj.mp he)
      simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
      refine .step (.casesTake (e' := e) (b := LowerEndToEnd.pairBody 9) ?_) ?_
      · simp [casesTarget, selectAlt, MonoEnv.bind, loadBytes, UInt8.toNat_toUInt64,
          Ne.symm hn, Ne.symm hn1, e]
      · refine .step (.letVal rfl) ?_
        refine .step (.letVal rfl) ?_
        exact .step (.retTop rfl) (.refl _)

/-- Reusable pair-return bridge instantiated on all three dispatcher branches. -/
theorem dispatcher_correspondence : SourceCorrespondence dispatcher dispatcherMono [] := by
  apply sourceCorrespondence_of_runEntry dispatcherModel dispatcher_run
  intro x
  exact dispatcher_mono_halts x

theorem dispatcher_success (p : Ptr) (s : SvmState) (h : s.readU8 p = 0) :
    SolanaM.runEntry (dispatcher p) s = (0, s) := by
  simp [dispatcher_run, dispatcherModel, h]

theorem dispatcher_error (p : Ptr) (s : SvmState) (h : s.readU8 p = 1) :
    SolanaM.runEntry (dispatcher p) s = (7, s) := by
  simp [dispatcher_run, dispatcherModel, h]

theorem dispatcher_default (p : Ptr) (s : SvmState)
    (h0 : s.readU8 p ≠ 0) (h1 : s.readU8 p ≠ 1) :
    SolanaM.runEntry (dispatcher p) s = (9, s) := by
  simp [dispatcher_run, dispatcherModel, h0, h1]

theorem dispatcher_opcodes (s : SvmState) :
    SolanaM.runEntry (dispatcher ACC_MEM_LO) { s with mem := fun _ => 0 } =
      (0, { s with mem := fun _ => 0 }) ∧
    SolanaM.runEntry (dispatcher ACC_MEM_LO) { s with mem := fun _ => 1 } =
      (7, { s with mem := fun _ => 1 }) ∧
    SolanaM.runEntry (dispatcher ACC_MEM_LO) { s with mem := fun _ => 2 } =
      (9, { s with mem := fun _ => 2 }) :=
  ⟨dispatcher_success _ _ rfl, dispatcher_error _ _ rfl,
    dispatcher_default _ _ (by change (2 : UInt8) ≠ 0
                               decide) (by change (2 : UInt8) ≠ 1
                                           decide)⟩

theorem dispatcher_well_formed : MonoWF dispatcherMono :=
  checkMonoProgram_sound dispatcherMono (by decide)

open Lean Elab Term in
elab "admissibility_dispatcher_source" : term => do
  let env ← getEnv
  match LowerExtract.extractForLower env ``dispatcher with
  | .error msg => throwError "dispatcher extraction: {msg}"
  | .ok (m, _) => return toExpr m

/-- The production extractor's actual dispatcher AST, reified as ordinary Lean data.
No extractor correctness claim is trusted: the following theorem proves its execution.
-/
def extractedDispatcher : MonoProgram := admissibility_dispatcher_source

theorem byte_mask (b : UInt8) : b.toUInt64 &&& 255 = b.toUInt64 := by
  grind

/-- Symbolic execution of production extraction, including both `SvmStep` constructors.
The separate pair-return witness above covers the `runEntry` wrapper's `Prod.mk` ABI.
-/
theorem extracted_dispatcher_halts (x : Input) :
    MonoHalts extractedDispatcher [] x
      ⟨if x.initMem x.ptr == 0 then 0 else if x.initMem x.ptr == 1 then 7 else 9,
        x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  change MonoStepStar extractedDispatcher []
    (.running (.cases 6 _ _) _ _ _) _
  simp only [loadBytes, byte_mask]
  by_cases h : x.initMem x.ptr = 0
  · simp only [h, beq_self_eq_true, boolW, ↓reduceIte]
    refine .step (.casesTake rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    exact .step (.retTop rfl) (.refl _)
  · have hn : (x.initMem x.ptr).toUInt64 ≠ 0 := by
      intro he
      have hh := congrArg UInt64.toNat he
      rw [UInt8.toNat_toUInt64] at hh
      exact h (UInt8.toNat_inj.mp hh)
    have hc : ((x.initMem x.ptr).toUInt64 == (0 : UInt8).toUInt64) = false :=
      beq_eq_false_iff_ne.mpr hn
    simp only [beq_eq_false_iff_ne.mpr h, hc, boolW, Bool.false_eq_true, ↓reduceIte]
    refine .step (.casesTake rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    simp only [byte_mask]
    by_cases h1 : x.initMem x.ptr = 1
    · simp only [h1, beq_self_eq_true, boolW, ↓reduceIte]
      refine .step (.casesTake rfl) ?_
      refine .step (.letVal rfl) ?_
      refine .step (.letVal rfl) ?_
      exact .step (.retTop rfl) (.refl _)
    · have hn1 : (x.initMem x.ptr).toUInt64 ≠ (1 : UInt8).toUInt64 := by
        intro he
        have hh := congrArg UInt64.toNat he
        rw [UInt8.toNat_toUInt64, UInt8.toNat_toUInt64] at hh
        exact h1 (UInt8.toNat_inj.mp hh)
      simp only [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr hn1,
        boolW, Bool.false_eq_true, ↓reduceIte]
      refine .step (.casesTake rfl) ?_
      refine .step (.letVal rfl) ?_
      refine .step (.letVal rfl) ?_
      exact .step (.retTop rfl) (.refl _)

theorem extracted_dispatcher_correspondence : SourceCorrespondence dispatcher extractedDispatcher [] := by
  apply sourceCorrespondence_of_runEntry dispatcherModel dispatcher_run
  exact extracted_dispatcher_halts

/-- A nonzero error fixture, using the validated pair ABI rather than success-only code. -/
def errorProgram : Program := LowerEndToEnd.pairTarget 7

def errorCert : FuncCert :=
  { CertifiedEndToEnd.constantResult.entryCert with
    func := errorProgram.entry
    alloc := { CertifiedEndToEnd.constantResult.entryCert.alloc with
      orderedBlocks := errorProgram.entry.blocks
      locs := CertifiedEndToEnd.constantResult.entryCert.alloc.locs.insert 1 (.imm 7) } }

theorem error_machine_checked : validateMachineProgram errorProgram errorCert [] = true := by
  cbv

def errorBlock : Block := errorProgram.entry.blocks[0]!

def FlatLocation : Location → Prop
  | .block bid => bid = 0
  | .stmts ss => ss = [.constImm 1 7] ∨ ss = []

theorem error_reach {x f fc d saved loc ir env}
    (h : Reach errorProgram errorCert [] x f fc d saved loc ir env) :
    f = errorProgram.entry ∧ fc = errorCert ∧ d = 0 ∧ saved = [] ∧
      ir.stackPtr = x.initStackSp ∧ FlatLocation loc := by
  induction h with
  | entry => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | body hr hb ih =>
    obtain ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩ := ih
    change _ = 0 at hloc
    subst hloc
    change some errorBlock = _ at hb
    cases hb
    exact ⟨rfl, rfl, rfl, rfl, hsp, Or.inl rfl⟩
  | plain hr he ih =>
    obtain ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩ := ih
    rcases hloc with hloc | hloc
    · cases hloc
      cases he
      exact ⟨rfl, rfl, rfl, rfl, hsp, Or.inr rfl⟩
    · cases hloc
  | syscall hr he ih =>
    rcases ih.2.2.2.2.2 with hloc | hloc
    all_goals cases hloc
  | callee hr hf ha hc hn ih => cases hc
  | resume hr hf ha he ih =>
    rcases ih.2.2.2.2.2 with hloc | hloc
    all_goals cases hloc
  | calleeTagWord hr hf ha hc hn ih => cases hc
  | resumeTagWord hr hf ha he ih =>
    rcases ih.2.2.2.2.2 with hloc | hloc
    all_goals cases hloc
  | jump hr hb he hj ht ha ih =>
    obtain ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩ := ih
    change _ = 0 at hloc
    subst hloc
    change some errorBlock = _ at hb
    cases hb
    cases hj


def errorInput : Input where
  ptr := ACC_MEM_LO + 1
  initMem := fun _ => 42
  initStackSp := 0x200001000
  hostState := {}

theorem error_rodata_base :
    errorInput.rodataBase = 0 ∧ errorInput.rodataBase = elfRodataBase ByteArray.empty :=
  ⟨rfl, rfl⟩

def errorState : SvmState := SvmState.ofMemMeta errorInput.initMem errorInput.hostState

/-- Inhabited runtime obligations, proved over the actual reachability relation. -/
theorem error_runtime : RuntimeAdmissibility errorProgram errorCert [] errorInput := by
  apply RuntimeAdmissibility.ofGlobal
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro a _ hp
    exact hp
  · intro i hi
    change i < 0 at hi
    omega
  · intro f fc d saved loc ir env hr
    obtain ⟨rfl, rfl, rfl, rfl, hsp, _⟩ := error_reach hr
    refine ⟨?_, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hsp
    · decide
    · rw [hsp]
      decide
    · rw [hsp]
      decide
    · intro a ha
      exact False.elim (empty_spill ir.stackPtr a ha)
    · intro fr hf
      cases hf
  · intro f fc d saved stmt ss ir env hr
    obtain ⟨_, _, _, _, _, hloc⟩ := error_reach hr
    rcases hloc with hloc | hloc
    · cases hloc
      trivial
    · cases hloc
  · intro f fc d saved dst sym args ss ir env hr
    rcases (error_reach hr).2.2.2.2.2 with hloc | hloc
    all_goals cases hloc
  · decide +kernel

def errorEntry : Entrypoint := fun _ => SolanaM.fail 7

theorem error_correspondence : SourceCorrespondence errorEntry (LowerEndToEnd.pairSource 7) [] := by
  apply sourceCorrespondence_of_runEntry (fun _ s => (7, s))
  · intro ptr s
    rfl
  · intro x
    exact LowerEndToEnd.pair_halts 7 x

theorem error_optimizer_checked :
    OptimizeProofs.validateOptProgram errorProgram errorProgram
      { entryTrace := [], optHelpers := #[], helperTraces := [] } = true := by
  cbv

/-- The admissible input really halts with nonzero code seven, preserves every account byte
and host effect, and cannot trap at any prefix. All initial account bytes are nonzero.
-/
theorem error_outcome :
    ∃ z, MachineHalts (certifiedInsns errorProgram errorCert []) errorProgram.rodata errorInput z ∧
      z.retCode = 7 ∧ z.finalHost = errorState.toMeta ∧
      (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → z.finalMem a = errorState.mem a) ∧
      (∀ n, (machineRun (certifiedInsns errorProgram errorCert []) errorProgram.rodata n
        (initState errorInput)).status ≠ .trapped) := by
  obtain ⟨z, hz, hc, hh, hm, _⟩ := validated_fault_free_outcome error_correspondence
    LowerEndToEnd.pair_error_checked error_optimizer_checked error_machine_checked error_runtime
    (show InputRep errorInput errorState from ⟨rfl, rfl, rfl⟩) (show
      SolanaM.runEntry (errorEntry errorInput.ptr) errorState = (7, errorState) from rfl)
  exact ⟨z, hz, hc, hh, hm, machineHalts_fault_free hz⟩

theorem misaligned_rejected :
    ¬ RuntimeAdmissibility errorProgram errorCert [] { errorInput with initStackSp := 0x200001001 } := by
  intro h
  have ha := h.aligned
  change 1 = 0 at ha
  cases ha

theorem underflow_rejected :
    ¬ RuntimeAdmissibility errorProgram errorCert [] { errorInput with initStackSp := 0 } := by
  intro h
  have ha := h.stack_lo
  change 8589934592 ≤ 0 at ha
  omega

def errorInsns : Array SBPF.Insn :=
  #[.label "entrypoint", .alu64Imm .mov .r0 7, .exit]

theorem error_emission : certifiedInsns errorProgram errorCert [] = errorInsns := by
  cbv

def errorElf : ByteArray :=
  match SBPF.emitElf errorInsns errorProgram.rodata with
  | .ok (elf, _) => elf
  | .error _ => ByteArray.empty

theorem error_image_checked :
    checkElfImage errorElf (certifiedInsns errorProgram errorCert []) errorProgram.rodata = true := by
  rw [error_emission]
  decide +kernel

theorem error_loaded_artifact :
    ∃ a : LoadedArtifact, a.elfBytes = errorElf ∧
      ArtifactBinding a (certifiedInsns errorProgram errorCert []) errorProgram.rodata :=
  artifact_of_certifiedImage (checkElfImage_sound _ _ _ error_image_checked)


end LeanSVM.Compiler.CertifiedAdmissibility

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertifiedAdmissibility."


#print axioms LeanSVM.Compiler.CertifiedAdmissibility.validated_stackAlloc_runtime_observations
#print axioms LeanSVM.Compiler.CertifiedAdmissibility.strict_runtime_outcome_cursor
