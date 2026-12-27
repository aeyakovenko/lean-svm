import LeanSVM.Compiler.OptimizeEndToEnd
import LeanSVM.Verify.Hygiene

/-!
Scalable per-function optimizer validation replay (`LeanSVM.Compiler.OptimizeReplay`).

Decomposes `validateOptProgram` into per-function replay witnesses (`FunctionOptReplay`)
and program-level composition (`OptProgramReplay`) so each function and optimization pass
can be verified in its own kernel reduction and composed via `OptProgramReplay.validate`
without unfolding all functions simultaneously. Includes a concrete 3-function witness
and negative checks rejecting a corrupted optimization.
-/

namespace LeanSVM.Compiler.OptimizeReplay

open LeanSVM
open LeanSVM.Compiler
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.OptimizeProofs

/-! ### Per-Function Optimizer Replay (`FunctionOptReplay`) -/

/-- Per-function optimizer replay witness certifying `fRaw ->* fOpt` via `trace` with
    `stackAllocBytes` preserved. -/
structure FunctionOptReplay where
  fRaw : Func
  fOpt : Func
  trace : List (OptStep × OptStepCert)
  hStack : fRaw.stackAllocBytes = fOpt.stackAllocBytes
  hTrace : validateFuncOptTrace fRaw fOpt trace = true

/-- A valid `FunctionOptReplay` proves the individual function passes the optimizer
    validator predicate used by `validateOptProgram`. -/
theorem FunctionOptReplay.sound (r : FunctionOptReplay) :
    ((r.fRaw.stackAllocBytes == r.fOpt.stackAllocBytes) &&
      validateFuncOptTrace r.fRaw r.fOpt r.trace) = true := by
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨r.hStack, r.hTrace⟩

/-- Semantic equivalence for a single function directly from its `FunctionOptReplay`. -/
theorem FunctionOptReplay.semSound {σ : Type} (sys : IRSyscallSem σ)
    (hMemset : MemsetSyscallSpec sys) (r : FunctionOptReplay) :
    r.fRaw.labelPrefix = r.fOpt.labelPrefix ∧
    r.fRaw.params.size = r.fOpt.params.size ∧
    FuncSameProgEquiv sys r.fRaw r.fOpt :=
  validateFuncOptTrace_sound sys hMemset r.fRaw r.fOpt r.trace r.hTrace

/-- Empty-trace replay when `fRaw` and `fOpt` agree on params, blocks, labelPrefix,
    and stack allocation. -/
def FunctionOptReplay.nil (fRaw fOpt : Func)
    (hParams : fRaw.params = fOpt.params)
    (hBlocks : fRaw.blocks = fOpt.blocks)
    (hLbl : fRaw.labelPrefix = fOpt.labelPrefix)
    (hStack : fRaw.stackAllocBytes = fOpt.stackAllocBytes) : FunctionOptReplay where
  fRaw := fRaw
  fOpt := fOpt
  trace := []
  hStack := hStack
  hTrace := by
    unfold validateFuncOptTrace
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨hParams, hBlocks⟩, hLbl⟩

/-- Reflexive zero-step replay for an unchanged function (zero kernel reduction). -/
def FunctionOptReplay.refl (f : Func) : FunctionOptReplay :=
  FunctionOptReplay.nil f f rfl rfl rfl rfl

/-- Prepend one independently verified optimization step `(s, c)` onto an existing
    `FunctionOptReplay`, avoiding unfolding `rest.trace` in the same kernel reduction. -/
def FunctionOptReplay.cons (fRaw : Func) (s : OptStep) (c : OptStepCert)
    (rest : FunctionOptReplay)
    (hLink : s.after = rest.fRaw)
    (hParams : fRaw.params = s.before.params)
    (hBlocks : fRaw.blocks = s.before.blocks)
    (hLblRaw : fRaw.labelPrefix = s.before.labelPrefix)
    (hLblStep : s.before.labelPrefix = s.after.labelPrefix)
    (hStack : fRaw.stackAllocBytes = rest.fOpt.stackAllocBytes)
    (hStep : validateOptStepWithCert s c = true) : FunctionOptReplay where
  fRaw := fRaw
  fOpt := rest.fOpt
  trace := (s, c) :: rest.trace
  hStack := hStack
  hTrace := by
    unfold validateFuncOptTrace
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨hParams, hBlocks⟩, hLblRaw⟩, hLblStep⟩, hStep⟩, hLink ▸ rest.hTrace⟩

/-- Direct constructor when a function's full trace is validated in one step. -/
def FunctionOptReplay.ofTrace (fRaw fOpt : Func) (trace : List (OptStep × OptStepCert))
    (hStack : fRaw.stackAllocBytes = fOpt.stackAllocBytes)
    (hTrace : validateFuncOptTrace fRaw fOpt trace = true) : FunctionOptReplay where
  fRaw := fRaw
  fOpt := fOpt
  trace := trace
  hStack := hStack
  hTrace := hTrace

/-! ### Helper-List and Dead-Helper Composition Lemmas -/

/-- Composing a list of `FunctionOptReplay` witnesses validates the zipped helper list
    without unfolding any individual function's `validateFuncOptTrace`. -/
theorem all_helpers_validate_of_replays (replays : List FunctionOptReplay) :
    (List.zip
      ((replays.map (·.fRaw)).zip (replays.map (·.fOpt)))
      (replays.map (·.trace))).all
      (fun ((hRaw, hOpt), tr) =>
        (hRaw.stackAllocBytes == hOpt.stackAllocBytes) &&
        validateFuncOptTrace hRaw hOpt tr) = true := by
  induction replays with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons]
    rw [r.sound, ih]
    rfl

/-- Post-pruning helper agreement check factored out of `validateOptProgram`. -/
def checkPrunedHelpers (optHelpers prunedHelpers : Array Func) : Bool :=
  (optHelpers.size == prunedHelpers.size) &&
  (List.zip optHelpers.toList prunedHelpers.toList).all
    (fun (h1, h2) =>
      (h1.labelPrefix == h2.labelPrefix) &&
      decide (h1.params = h2.params) &&
      decide (h1.blocks = h2.blocks) &&
      (h1.stackAllocBytes == h2.stackAllocBytes))

private theorem checkPrunedHelpersList_refl (hs : List Func) :
    (List.zip hs hs).all
      (fun (h1, h2) =>
        (h1.labelPrefix == h2.labelPrefix) &&
        decide (h1.params = h2.params) &&
        decide (h1.blocks = h2.blocks) &&
        (h1.stackAllocBytes == h2.stackAllocBytes)) = true := by
  induction hs with
  | nil => rfl
  | cons h rest ih =>
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_self_eq_true,
      decide_true, true_and]
    exact ih

/-- Any helper array agrees with itself under `checkPrunedHelpers`. -/
theorem checkPrunedHelpers_refl (hs : Array Func) :
    checkPrunedHelpers hs hs = true := by
  unfold checkPrunedHelpers
  simp only [Bool.and_eq_true, beq_self_eq_true, true_and]
  exact checkPrunedHelpersList_refl hs.toList

/-- Helper-array equality immediately discharges `checkPrunedHelpers`. -/
theorem checkPrunedHelpers_of_eq {h1 h2 : Array Func} (h : h1 = h2) :
    checkPrunedHelpers h1 h2 = true := by
  subst h
  exact checkPrunedHelpers_refl h1

/-! ### Whole-Program Optimizer Replay (`OptProgramReplay`) -/

/-- Whole-program optimizer replay composing an entry `FunctionOptReplay`, per-helper
    `FunctionOptReplay` witnesses, and dead-helper pruning agreement. -/
structure OptProgramReplay where
  rawProg : Program
  optProg : Program
  cert : OptProgramCert
  entryReplay : FunctionOptReplay
  helperReplays : List FunctionOptReplay
  hEntryRaw : entryReplay.fRaw = rawProg.entry
  hEntryOpt : entryReplay.fOpt = optProg.entry
  hEntryTrace : entryReplay.trace = cert.entryTrace
  hHelpersRaw : helperReplays.map (·.fRaw) = rawProg.helpers.toList
  hHelpersOpt : helperReplays.map (·.fOpt) = cert.optHelpers.toList
  hHelperTraces : helperReplays.map (·.trace) = cert.helperTraces
  hPruned : checkPrunedHelpers optProg.helpers
    (removeDeadHelpers { rawProg with entry := optProg.entry, helpers := cert.optHelpers }).helpers = true
  hRodata : rawProg.rodata.data = optProg.rodata.data

/-- Composing per-function replays and the dead-helper pruning check proves
    `validateOptProgram = true` WITHOUT unfolding all functions simultaneously in one
    monolithic kernel reduction. -/
theorem OptProgramReplay.validate (r : OptProgramReplay) :
    validateOptProgram r.rawProg r.optProg r.cert = true := by
  have hEntryTraceValid : validateFuncOptTrace r.rawProg.entry r.optProg.entry r.cert.entryTrace = true := by
    rw [← r.hEntryRaw, ← r.hEntryOpt, ← r.hEntryTrace]
    exact r.entryReplay.hTrace
  have hEntryStack : r.rawProg.entry.stackAllocBytes = r.optProg.entry.stackAllocBytes := by
    rw [← r.hEntryRaw, ← r.hEntryOpt]
    exact r.entryReplay.hStack
  have hHelperSz : r.rawProg.helpers.size = r.cert.optHelpers.size := by
    have h1 : r.rawProg.helpers.toList.length = r.helperReplays.length := by
      rw [← r.hHelpersRaw, List.length_map]
    have h2 : r.cert.optHelpers.toList.length = r.helperReplays.length := by
      rw [← r.hHelpersOpt, List.length_map]
    simpa using h1.trans h2.symm
  have hTraceLen : r.cert.helperTraces.length = r.rawProg.helpers.size := by
    have h1 : r.cert.helperTraces.length = r.helperReplays.length := by
      rw [← r.hHelperTraces, List.length_map]
    have h2 : r.rawProg.helpers.toList.length = r.helperReplays.length := by
      rw [← r.hHelpersRaw, List.length_map]
    simpa using h1.trans h2.symm
  have hHelpersAll :
      (List.zip (r.rawProg.helpers.toList.zip r.cert.optHelpers.toList) r.cert.helperTraces).all
        (fun ((hRaw, hOpt), tr) =>
          (hRaw.stackAllocBytes == hOpt.stackAllocBytes) &&
          validateFuncOptTrace hRaw hOpt tr) = true := by
    rw [← r.hHelpersRaw, ← r.hHelpersOpt, ← r.hHelperTraces]
    exact all_helpers_validate_of_replays r.helperReplays
  have hPruned := r.hPruned
  unfold checkPrunedHelpers at hPruned
  simp only [Bool.and_eq_true, beq_iff_eq] at hPruned
  rcases hPruned with ⟨hPrunedSz, hPrunedAll⟩
  unfold validateOptProgram
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hHelperSz, hTraceLen⟩, hEntryTraceValid⟩, hHelpersAll⟩, ?_⟩, ?_⟩,
    hPrunedSz⟩, hPrunedAll⟩, r.hRodata⟩, hEntryStack⟩
  · rfl
  · rfl

/-- End-to-end semantic equivalence for any syscall semantics satisfying `MemsetSyscallSpec`. -/
theorem OptProgramReplay.sound {σ : Type} (sys : IRSyscallSem σ)
    (hMemset : MemsetSyscallSpec sys) (r : OptProgramReplay) :
    (∀ fuel inputPtr mem sp ro env rv mem' env',
      evalIRProg r.rawProg sys fuel inputPtr mem sp ro env = .halted rv mem' env' →
      ∃ fuel', evalIRProg r.optProg sys fuel' inputPtr mem sp ro env = .halted rv mem' env') ∧
    (∀ fuel inputPtr mem sp ro env rv mem' env',
      evalIRProg r.optProg sys fuel inputPtr mem sp ro env = .halted rv mem' env' →
      ∃ fuel', evalIRProg r.rawProg sys fuel' inputPtr mem sp ro env = .halted rv mem' env') ∧
    r.rawProg.rodata = r.optProg.rodata ∧
    r.rawProg.entry.stackAllocBytes = r.optProg.entry.stackAllocBytes :=
  validateOptProgram_sound sys hMemset r.rawProg r.optProg r.cert r.validate

/-! ### Concrete Multi-Function Kernel-Checked Replay Witness -/

/-- Entry function calling `live_helper` after a strength-reducible `mul64` by 4. -/
def witnessEntryRaw : Func :=
  { name := "replay_entry", labelPrefix := "replay_entry", params := #[0], nextVReg := 4,
    stackAllocBytes := 8,
    blocks := #[⟨0, #[],
      #[.constImm 1 4, .binOp .mul64 2 0 1, .call (some 3) "live_helper" #[2]], .ret 3⟩] }

def witnessEntryAfterFwd : Func :=
  { witnessEntryRaw with blocks := #[⟨0, #[],
      #[.constImm 1 4, .binImm .lsh64 2 0 2, .call (some 3) "live_helper" #[2]], .ret 3⟩] }

def witnessEntryAfterDce : Func :=
  { witnessEntryRaw with blocks := #[⟨0, #[],
      #[.binImm .lsh64 2 0 2, .call (some 3) "live_helper" #[2]], .ret 3⟩] }

/-- Live helper called by `replay_entry`, with a foldable `add64 x 0`. -/
def witnessLiveHelperRaw : Func :=
  { name := "live_helper", labelPrefix := "live_helper", isEntry := false, params := #[0],
    nextVReg := 3, stackAllocBytes := 0,
    blocks := #[⟨0, #[], #[.constImm 1 0, .binOp .add64 2 0 1], .ret 2⟩] }

def witnessLiveHelperAfterFwd : Func :=
  { witnessLiveHelperRaw with blocks := #[⟨0, #[], #[.constImm 1 0, .mov 2 0], .ret 2⟩] }

def witnessLiveHelperAfterDce : Func :=
  { witnessLiveHelperRaw with blocks := #[⟨0, #[], #[.mov 2 0], .ret 2⟩] }

/-- Unused helper pruned by `removeDeadHelpers`. -/
def witnessDeadHelper : Func :=
  { name := "dead_helper", labelPrefix := "dead_helper", isEntry := false, params := #[0],
    nextVReg := 2, stackAllocBytes := 0,
    blocks := #[⟨0, #[], #[.constImm 1 99], .ret 1⟩] }

def witnessEntryStep1 : OptStep :=
  { kind := .forwardOpt, before := witnessEntryRaw, after := witnessEntryAfterFwd }
def witnessEntryStep2 : OptStep :=
  { kind := .dce, before := witnessEntryAfterFwd, after := witnessEntryAfterDce }
def witnessLiveStep1 : OptStep :=
  { kind := .forwardOpt, before := witnessLiveHelperRaw, after := witnessLiveHelperAfterFwd }
def witnessLiveStep2 : OptStep :=
  { kind := .dce, before := witnessLiveHelperAfterFwd, after := witnessLiveHelperAfterDce }

theorem witnessEntryStep1_valid :
    validateOptStepWithCert witnessEntryStep1 (.forwardOpt [] [0]) = true := by decide

theorem witnessEntryStep2_valid :
    validateOptStepWithCert witnessEntryStep2 (.dce [0, 2, 3]) = true := by decide

def witnessEntryReplay : FunctionOptReplay :=
  FunctionOptReplay.cons witnessEntryRaw witnessEntryStep1 (.forwardOpt [] [0])
    (FunctionOptReplay.cons witnessEntryAfterFwd witnessEntryStep2 (.dce [0, 2, 3])
      (FunctionOptReplay.refl witnessEntryAfterDce)
      rfl rfl rfl rfl rfl rfl witnessEntryStep2_valid)
    rfl rfl rfl rfl rfl rfl witnessEntryStep1_valid

theorem witnessLiveStep1_valid :
    validateOptStepWithCert witnessLiveStep1 (.forwardOpt [] [0]) = true := by decide

theorem witnessLiveStep2_valid :
    validateOptStepWithCert witnessLiveStep2 (.dce [0, 2]) = true := by decide

def witnessLiveHelperReplay : FunctionOptReplay :=
  FunctionOptReplay.cons witnessLiveHelperRaw witnessLiveStep1 (.forwardOpt [] [0])
    (FunctionOptReplay.cons witnessLiveHelperAfterFwd witnessLiveStep2 (.dce [0, 2])
      (FunctionOptReplay.refl witnessLiveHelperAfterDce)
      rfl rfl rfl rfl rfl rfl witnessLiveStep2_valid)
    rfl rfl rfl rfl rfl rfl witnessLiveStep1_valid

def witnessRawProg : Program :=
  { entry := witnessEntryRaw, helpers := #[witnessLiveHelperRaw, witnessDeadHelper],
    rodata := ByteArray.empty }

def witnessOptProg : Program :=
  { entry := witnessEntryAfterDce, helpers := #[witnessLiveHelperAfterDce],
    rodata := ByteArray.empty }

def witnessOptCert : OptProgramCert :=
  { entryTrace := [(witnessEntryStep1, .forwardOpt [] [0]), (witnessEntryStep2, .dce [0, 2, 3])],
    optHelpers := #[witnessLiveHelperAfterDce, witnessDeadHelper],
    helperTraces := [[(witnessLiveStep1, .forwardOpt [] [0]), (witnessLiveStep2, .dce [0, 2])], []] }

/-- Dead-helper pruning agreement: `live_helper` survives while `dead_helper` is pruned. -/
theorem witness_prunedHelpers_valid :
    checkPrunedHelpers witnessOptProg.helpers
      (removeDeadHelpers
        { witnessRawProg with
          entry := witnessOptProg.entry
          helpers := witnessOptCert.optHelpers }).helpers = true :=
  checkPrunedHelpers_of_eq rfl

/-- Assembled multi-function `OptProgramReplay` witness. -/
def witnessProgramReplay : OptProgramReplay :=
  { rawProg := witnessRawProg, optProg := witnessOptProg, cert := witnessOptCert,
    entryReplay := witnessEntryReplay,
    helperReplays := [witnessLiveHelperReplay, FunctionOptReplay.refl witnessDeadHelper],
    hEntryRaw := rfl, hEntryOpt := rfl, hEntryTrace := rfl,
    hHelpersRaw := rfl, hHelpersOpt := rfl, hHelperTraces := rfl,
    hPruned := witness_prunedHelpers_valid, hRodata := rfl }

/-- Kernel-checked whole-program validation via `OptProgramReplay.validate` (no monolithic
    `decide` across all functions). -/
theorem witness_validateOptProgram :
    validateOptProgram witnessRawProg witnessOptProg witnessOptCert = true :=
  witnessProgramReplay.validate

/-- End-to-end concrete Solana semantic equivalence for the 3-function witness program. -/
theorem witness_solana_equiv :
    (∀ fuel inputPtr mem sp ro env rv mem' env',
      evalIRProg witnessRawProg CompileProofs.solanaSyscallSem fuel inputPtr mem sp ro env =
        .halted rv mem' env' →
      ∃ fuel', evalIRProg witnessOptProg CompileProofs.solanaSyscallSem fuel' inputPtr mem sp ro env =
        .halted rv mem' env') ∧
    (∀ fuel inputPtr mem sp ro env rv mem' env',
      evalIRProg witnessOptProg CompileProofs.solanaSyscallSem fuel inputPtr mem sp ro env =
        .halted rv mem' env' →
      ∃ fuel', evalIRProg witnessRawProg CompileProofs.solanaSyscallSem fuel' inputPtr mem sp ro env =
        .halted rv mem' env') ∧
    witnessRawProg.rodata = witnessOptProg.rodata ∧
    witnessRawProg.entry.stackAllocBytes = witnessOptProg.entry.stackAllocBytes :=
  witnessProgramReplay.sound CompileProofs.solanaSyscallSem solanaSyscallSem_memsetSpec

/-! ### Negative Kernel Checks (Corrupted Function Optimization Rejected) -/

/-- Corrupted optimization of `live_helper`: replaces `add64 v0 0` with `constImm 2 99`. -/
def corruptedLiveHelper : Func :=
  { witnessLiveHelperRaw with
    blocks := #[{ id := 0, params := #[], stmts := #[.constImm 1 0, .constImm 2 99], term := .ret 2 }] }

def corruptedLiveStep : OptStep :=
  { kind := .forwardOpt, before := witnessLiveHelperRaw, after := corruptedLiveHelper }

/-- Negative check: a corrupted function optimization step is rejected by the validator. -/
theorem negative_corrupted_step_rejected :
    validateOptStepWithCert corruptedLiveStep (.forwardOpt [] [0]) ≠ true := by
  decide

/-- Negative check: a corrupted per-function trace is rejected by `validateFuncOptTrace`. -/
theorem negative_corrupted_trace_rejected :
    validateFuncOptTrace witnessLiveHelperRaw corruptedLiveHelper
      [(corruptedLiveStep, .forwardOpt [] [0])] ≠ true := by
  decide

/-- Negative check: `decide` cannot certify the corrupted optimization step. -/
example : True := by
  fail_if_success
    (have _ : validateOptStepWithCert corruptedLiveStep (.forwardOpt [] [0]) = true := by decide)
  trivial

/-- Negative check: `decide` cannot certify a program containing the corrupted helper. -/
example : True := by
  let badCert : OptProgramCert :=
    { witnessOptCert with
      optHelpers := #[corruptedLiveHelper, witnessDeadHelper]
      helperTraces := [[(corruptedLiveStep, .forwardOpt [] [0])], []] }
  let badOpt : Program := { witnessOptProg with helpers := #[corruptedLiveHelper] }
  fail_if_success
    (have _ : validateOptProgram witnessRawProg badOpt badCert = true := by decide)
  trivial

end LeanSVM.Compiler.OptimizeReplay

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.OptimizeReplay.")
