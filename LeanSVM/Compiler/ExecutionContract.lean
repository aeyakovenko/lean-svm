/-
  LeanSVM.Compiler.ExecutionContract (Milestone M9, `#169` / `lean-svm#73`):
  `RuntimeInputContract`, three-way `ExecutionOutcome` (`.ok` / `.programError` / `.runtimeAbort`),
  domain-restricted `SourceCorrespondenceOn`, `TransactionRefinement`, `syscall_error_semantics`,
  and `rejected_transaction_atomic`. Strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/
import LeanSVM.Compiler.EntrypointSemantics
import LeanSVM.Compiler.RuntimeContractCore
import LeanSVM.Compiler.SourceRefuses
import LeanSVM.Verify.World
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.ExecutionContract

open LeanSVM LeanSVM.Verify
open LeanSVM.Compiler LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ProgramRefinement

/-! ## 1. Supported Host Operations & `RuntimeInputContract`
       (core definitions live in `LeanSVM.Compiler.RuntimeContractCore`) -/

/-- Updating `cpiReturnDataHandler` on an initial transaction state preserves `RuntimeInputContract`. -/
theorem RuntimeInputContract.with_cpiReturnDataHandler {x : Input} {s : SvmState}
    (h : RuntimeInputContract x s)
    (retH : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)) :
    let s' := { s with cpiReturnDataHandler := retH }
    let x' := { x with hostState := s'.toMeta }
    RuntimeInputContract x' s' := by
  intro s' x'
  obtain ⟨specsO, ixLenO, hvO, hOrigO⟩ := h.callerOrigLensValid
  have hvO' := validSerializedInput_of_mem_eq (s1 := s) (s2 := s') rfl hvO
  refine
    { inputRep := ⟨h.inputRep.1, rfl⟩
      ptrEq := h.ptrEq
      stackGeometry := h.stackGeometry
      observableAccounts := h.observableAccounts
      cleanReturnData := h.cleanReturnData
      supportedHostOps := h.supportedHostOps
      cpiBaselineNone := by
        have hEq : x'.hostState.cpiBaselineMem = x.hostState.cpiBaselineMem := by
          change s.cpiBaselineMem = x.hostState.cpiBaselineMem
          exact congrArg SvmMeta.cpiBaselineMem h.inputRep.2.symm
        rw [hEq]
        exact h.cpiBaselineNone
      stackZero := h.stackZero
      modelStackStart := h.modelStackStart
      callerOrigLensValid := ⟨specsO, ixLenO, hvO', fun k hk hNd => by
        have hEq : x'.hostState.callerSlotOrigDataLens = x.hostState.callerSlotOrigDataLens := by
          change s.callerSlotOrigDataLens = x.hostState.callerSlotOrigDataLens
          exact congrArg SvmMeta.callerSlotOrigDataLens h.inputRep.2.symm
        rw [hEq]
        exact hOrigO k hk hNd⟩ }

/-! ## 2. Three-Way `ExecutionOutcome` & `SourceCorrespondenceOn` -/

/-- Three-way execution outcome explicitly distinguishing normal success (`.ok`), ordinary
    nonzero program exit codes (`.programError`), and runtime traps / aborts (`.runtimeAbort`). -/
inductive ExecutionOutcome where
  | ok (post : SvmState)
  | programError (code : UInt64) (post : SvmState)
  | runtimeAbort

/-- Whether an `ExecutionOutcome` rejects the transaction (either program error or runtime abort). -/
def ExecutionOutcome.isRejected : ExecutionOutcome → Prop
  | .ok _ => False
  | .programError _ _ => True
  | .runtimeAbort => True

/-- Classify a `SolanaM Unit` step into `ExecutionOutcome`, normalizing error code `0` to
    `Err.customBase` exactly as `SolanaM.runEntry` does. -/
def outcomeOfSvmStep : SvmStep Unit → ExecutionOutcome
  | .ok () post => .ok post
  | .err code post =>
    .programError (if code == 0 then Err.customBase else code) post

/-- Normalized error codes produced by `outcomeOfSvmStep` are always nonzero. -/
theorem outcomeOfSvmStep_err_nonzero (code : UInt64) :
    (if code == 0 then Err.customBase else code) ≠ 0 := by
  by_cases h0 : code = 0
  · subst h0
    decide
  · have hBeq : (code == 0) = false := beq_false_of_ne h0
    rw [hBeq]
    exact h0

/-- IR evaluation outcome explicitly distinguishing normal halting (`.halted`), genuine
    runtime traps (`.trap`), and fuel exhaustion (`.outOfFuel`), so fuel exhaustion can
    never masquerade as a valid trap equivalence. -/
inductive IROutcome (σ : Type) where
  | halted (retVal : UInt64) (mem : UInt64 → UInt8) (env : σ)
  | trap
  | outOfFuel
  | haltedTagWord (tag word : UInt64) (mem : UInt64 → UInt8) (env : σ)

/-- Statement-list outcome distinguishing completion, genuine trap, and callee fuel exhaustion. -/
inductive IRStmtsOutcome (σ : Type) where
  | ok (irst : IRState) (env : σ)
  | trap
  | outOfFuel

/-- Fuel-distinguishing IR operational semantics matching `evalIRProgBlocks`, separating
    fuel exhaustion (`.outOfFuel`) from genuine runtime traps (`.trap`). -/
def evalIRProgWithFuel {σ : Type} (prog : Program) (sys : IRSyscallSem σ) (f : Func) :
    Nat → BlockId → IRState → σ → IROutcome σ
  | 0, _, _, _ => .outOfFuel
  | fuel + 1, bid, irst, env =>
    match findBlock? f.blocks.toList bid with
    | none => .trap
    | some blk =>
      match evalIRStmtsWithFuel prog sys fuel blk.stmts.toList irst env with
      | .trap => .trap
      | .outOfFuel => .outOfFuel
      | .ok irst1 env1 =>
        match LowerProofs.evalIRTerm blk.term irst1 with
        | .ret v => .halted v irst1.mem env1
        | .retTagWord t w => .haltedTagWord t w irst1.mem env1
        | .trap => .trap
        | .jump tgt args =>
          match findBlock? f.blocks.toList tgt with
          | none => .trap
          | some tb =>
            if args.size == tb.params.size then
              evalIRProgWithFuel prog sys f fuel tgt
                (LowerProofs.bindBlockParams tb.params args irst1) env1
            else .trap
where
  evalIRStmtsWithFuel {σ : Type} (prog : Program) (sys : IRSyscallSem σ) (fuel : Nat) :
      List Stmt → IRState → σ → IRStmtsOutcome σ
    | [], irst, env => .ok irst env
    | s :: rest, irst, env =>
      match s with
      | .syscall dst? sym args =>
        match sys.call sym (evalCallArgs irst args) irst.mem env with
        | none => .trap
        | some (rv, mem', env') =>
          let irst1 := irst.setMem mem'
          let irst2 := match dst? with | some d => irst1.setVReg d rv | none => irst1
          evalIRStmtsWithFuel prog sys fuel rest irst2 env'
      | .call dst? fnLabel args =>
        match findHelper? prog.helpers.toList fnLabel with
        | none => .trap
        | some hf =>
          if args.size == hf.params.size then
            let calleeSt := initFuncIRState hf (args.toList.map irst.vregs)
              irst.mem (irst.stackPtr + 4096) irst.rodataBase irst.rodataBytes
            match evalIRProgWithFuel prog sys hf fuel 0 calleeSt env with
            | .trap => .trap
            | .outOfFuel => .outOfFuel
            | .haltedTagWord .. => .trap
            | .halted rv mem' env' =>
              let irst1 := irst.setMem mem'
              let irst2 := match dst? with | some d => irst1.setVReg d rv | none => irst1
              evalIRStmtsWithFuel prog sys fuel rest irst2 env'
          else .trap
      | .callTagWord t w fnLabel args =>
        match findHelper? prog.helpers.toList fnLabel with
        | none => .trap
        | some hf =>
          if args.size == hf.params.size then
            let calleeSt := initFuncIRState hf (args.toList.map irst.vregs)
              irst.mem (irst.stackPtr + 4096) irst.rodataBase irst.rodataBytes
            match evalIRProgWithFuel prog sys hf fuel 0 calleeSt env with
            | .trap => .trap
            | .outOfFuel => .outOfFuel
            | .halted .. => .trap
            | .haltedTagWord a b mem' env' =>
              evalIRStmtsWithFuel prog sys fuel rest (((irst.setMem mem').setVReg t a).setVReg w b) env'
          else .trap
      | _ =>
        match LowerProofs.evalIRStmt s irst with
        | none => .trap
        | some irst1 => evalIRStmtsWithFuel prog sys fuel rest irst1 env

/-- Project `IROutcome` onto legacy `IRProgOutcome` (collapsing `.trap` and `.outOfFuel`
    to `.stuck`). -/
def IROutcome.toIRProgOutcome {σ : Type} : IROutcome σ → IRProgOutcome σ
  | .halted rv mem env => .halted rv mem env
  | .trap => .stuck
  | .outOfFuel => .stuck
  | .haltedTagWord t w mem env => .haltedTagWord t w mem env

/-- Classify a fuel-aware `IROutcome SvmMeta` into `Option ExecutionOutcome`:
    `.halted` maps to `some (.ok _)` or `some (.programError _ _)`, `.trap` maps to
    `some .runtimeAbort`, and `.outOfFuel` maps to `none` (never masquerading as a trap). -/
def outcomeOfIR : IROutcome SvmMeta → Option ExecutionOutcome
  | .halted rv mem host =>
    let post := SvmState.ofMemMeta mem host
    some (if rv == 0 then .ok post else .programError rv post)
  | .trap => some .runtimeAbort
  | .outOfFuel => none
  -- only a helper ends this way: `checkProgramCFG` refuses it in the entry
  | .haltedTagWord .. => none

/-- Fuel exhaustion always classifies to `none` and can never masquerade as `.runtimeAbort`. -/
theorem outcomeOfIR_outOfFuel_none : outcomeOfIR .outOfFuel = none := rfl

/-- Fuel exhaustion is strictly distinct from a genuine runtime abort. -/
theorem outcomeOfIR_outOfFuel_ne_abort : outcomeOfIR .outOfFuel ≠ some .runtimeAbort := by
  intro h
  cases h

/-- Genuine IR traps classify to `some .runtimeAbort`. -/
theorem outcomeOfIR_trap_eq : outcomeOfIR .trap = some .runtimeAbort := rfl

/-- Zero fuel always yields `.outOfFuel`, never `.trap` or `.runtimeAbort`. -/
theorem outcomeOfIR_fuel_zero (prog : Program) (f : Func) (bid : BlockId)
    (irst : IRState) (env : SvmMeta) :
    outcomeOfIR (evalIRProgWithFuel prog solanaSyscallSem f 0 bid irst env) = none := by
  simp [evalIRProgWithFuel, outcomeOfIR]

/-- Faithfulness: projecting `evalIRProgWithFuel` onto `IRProgOutcome` agrees identically
    with `ProgramRefinement.evalIRProgBlocks` for all programs, fuels, and states. -/
theorem evalIRProgWithFuel_to_IRProgOutcome {σ : Type} (prog : Program) (sys : IRSyscallSem σ) :
    ∀ (fuel : Nat) (f : Func) (bid : BlockId) (irst : IRState) (env : σ),
      (evalIRProgWithFuel prog sys f fuel bid irst env).toIRProgOutcome =
        evalIRProgBlocks prog sys f fuel bid irst env := by
  intro fuel
  induction fuel with
  | zero =>
    intro f bid irst env
    simp [evalIRProgWithFuel, evalIRProgBlocks, IROutcome.toIRProgOutcome]
  | succ fuel ih =>
    have hStmts :
        ∀ (ss : List Stmt) (irst : IRState) (env : σ),
          (match evalIRProgWithFuel.evalIRStmtsWithFuel prog sys fuel ss irst env with
            | .ok irst1 env1 => some (irst1, env1)
            | .trap => none
            | .outOfFuel => none) =
            evalIRProgBlocks.evalIRProgStmts prog sys fuel ss irst env := by
      intro ss
      induction ss with
      | nil =>
        intro irst env
        simp [evalIRProgWithFuel.evalIRStmtsWithFuel, evalIRProgStmts_nil]
      | cons s rest ihs =>
        intro irst env
        rw [evalIRProgStmts_cons_eq]
        cases s with
        | syscall dst? sym args =>
          simp only [evalIRProgWithFuel.evalIRStmtsWithFuel]
          cases sys.call sym (evalCallArgs irst args) irst.mem env with
          | none => rfl
          | some res => exact ihs _ _
        | call dst? fnLabel args =>
          simp only [evalIRProgWithFuel.evalIRStmtsWithFuel]
          cases findHelper? prog.helpers.toList fnLabel with
          | none => rfl
          | some hf =>
            dsimp only
            by_cases hAr : (args.size == hf.params.size) = true
            · simp only [hAr, ↓reduceIte]
              have hCallee := ih hf 0
                (initFuncIRState hf (args.toList.map irst.vregs)
                  irst.mem (irst.stackPtr + 4096) irst.rodataBase irst.rodataBytes) env
              cases hRes : evalIRProgWithFuel prog sys hf fuel 0
                  (initFuncIRState hf (args.toList.map irst.vregs)
                    irst.mem (irst.stackPtr + 4096) irst.rodataBase irst.rodataBytes) env with
              | trap =>
                rw [hRes] at hCallee
                dsimp only [IROutcome.toIRProgOutcome] at hCallee
                rw [← hCallee]
              | outOfFuel =>
                rw [hRes] at hCallee
                dsimp only [IROutcome.toIRProgOutcome] at hCallee
                rw [← hCallee]
              | halted rv mem' env' =>
                rw [hRes] at hCallee
                dsimp only [IROutcome.toIRProgOutcome] at hCallee
                rw [← hCallee]
                exact ihs _ _
              | haltedTagWord a b mem' env' =>
                rw [hRes] at hCallee
                dsimp only [IROutcome.toIRProgOutcome] at hCallee
                rw [← hCallee]
            · simp only [hAr, Bool.false_eq_true, ↓reduceIte]
        | callTagWord t w fnLabel args =>
          simp only [evalIRProgWithFuel.evalIRStmtsWithFuel]
          cases findHelper? prog.helpers.toList fnLabel with
          | none => rfl
          | some hf =>
            dsimp only
            by_cases hAr : (args.size == hf.params.size) = true
            · simp only [hAr, ↓reduceIte]
              have hCallee := ih hf 0
                (initFuncIRState hf (args.toList.map irst.vregs)
                  irst.mem (irst.stackPtr + 4096) irst.rodataBase irst.rodataBytes) env
              cases hRes : evalIRProgWithFuel prog sys hf fuel 0
                  (initFuncIRState hf (args.toList.map irst.vregs)
                    irst.mem (irst.stackPtr + 4096) irst.rodataBase irst.rodataBytes) env with
              | trap =>
                rw [hRes] at hCallee
                dsimp only [IROutcome.toIRProgOutcome] at hCallee
                rw [← hCallee]
              | outOfFuel =>
                rw [hRes] at hCallee
                dsimp only [IROutcome.toIRProgOutcome] at hCallee
                rw [← hCallee]
              | halted rv mem' env' =>
                rw [hRes] at hCallee
                dsimp only [IROutcome.toIRProgOutcome] at hCallee
                rw [← hCallee]
              | haltedTagWord a b mem' env' =>
                rw [hRes] at hCallee
                dsimp only [IROutcome.toIRProgOutcome] at hCallee
                rw [← hCallee]
                exact ihs _ _
            · simp only [hAr, Bool.false_eq_true, ↓reduceIte]
        | _ =>
          simp only [evalIRProgWithFuel.evalIRStmtsWithFuel]
          cases LowerProofs.evalIRStmt _ irst with
          | none => rfl
          | some irst1 => exact ihs irst1 env
    intro f bid irst env
    rw [evalIRProgWithFuel.eq_2, evalIRProgBlocks.eq_2]
    cases findBlock? f.blocks.toList bid with
    | none => rfl
    | some blk =>
      dsimp only
      have hs := hStmts blk.stmts.toList irst env
      cases hS : evalIRProgWithFuel.evalIRStmtsWithFuel prog sys fuel blk.stmts.toList irst env with
      | trap =>
        rw [hS] at hs
        dsimp only at hs
        rw [← hs]
        rfl
      | outOfFuel =>
        rw [hS] at hs
        dsimp only at hs
        rw [← hs]
        rfl
      | ok irst1 env1 =>
        rw [hS] at hs
        dsimp only at hs
        rw [← hs]
        dsimp only
        cases LowerProofs.evalIRTerm blk.term irst1 with
        | ret v => rfl
        | retTagWord t w => rfl
        | trap => rfl
        | jump tgt args =>
          dsimp only
          cases findBlock? f.blocks.toList tgt with
          | none => rfl
          | some tb =>
            dsimp only
            split
            · exact ih f tgt (LowerProofs.bindBlockParams tb.params args irst1) env1
            · rfl

/-- Whole-program trapping (runtime abort) of the Mono source operational semantics. -/
def MonoTraps (m : MonoProgram) (ro : MonoRodata) (x : Input) : Prop :=
  MonoStepStar m ro (MonoState.init m x) .trapped

/-- Observable `ExecutionOutcome` produced by a `MonoProgram` on input `x`. -/
def MonoOutcome (m : MonoProgram) (ro : MonoRodata) (x : Input) : ExecutionOutcome → Prop
  | .ok post => ∃ y, MonoHalts m ro x y ∧ OutputRep x y 0 post
  | .programError code post => code ≠ 0 ∧ ∃ y, MonoHalts m ro x y ∧ OutputRep x y code post
  | .runtimeAbort => MonoTraps m ro x

/-- Domain-restricted source correspondence preserving `EntrypointSemantics.SourceCorrespondence`
    untouched. -/
def SourceCorrespondenceOn (P : Input → SvmState → Prop)
    (dispatch : Entrypoint) (prog : MonoProgram) (rodata : MonoRodata) : Prop :=
  ∀ (x : Input) (s : SvmState), InputRep x s → P x s →
    ∀ (code : UInt64) (s' : SvmState),
      SolanaM.runEntry (dispatch x.ptr) s = (code, s') →
      ∃ y, MonoHalts prog rodata x y ∧ OutputRep x y code s'

/-- Source correspondence for programs whose calls can fail: a source run either is a halting
    `MonoProgram` run with the same output, or it ends with an error where the `MonoProgram` run meets
    a refused syscall (which on chain ends the transaction). The definition does not ask the two arms to
    exclude each other (they do, by `not_sourceRefuses_of_monoHalts`). -/
def SourceCorrespondenceOrRefusesOn (P : Input → SvmState → Prop)
    (dispatch : Entrypoint) (prog : MonoProgram) (rodata : MonoRodata) : Prop :=
  ∀ (x : Input) (s : SvmState), InputRep x s → P x s →
    ∀ (code : UInt64) (s' : SvmState),
      SolanaM.runEntry (dispatch x.ptr) s = (code, s') →
      (∃ y, MonoHalts prog rodata x y ∧ OutputRep x y code s') ∨
        (code ≠ 0 ∧ SourceRefuses prog rodata x)

theorem SourceCorrespondenceOn.orRefuses {P : Input → SvmState → Prop}
    {dispatch : Entrypoint} {prog : MonoProgram} {rodata : MonoRodata}
    (h : SourceCorrespondenceOn P dispatch prog rodata) :
    SourceCorrespondenceOrRefusesOn P dispatch prog rodata :=
  fun x s hRep hP code s' hRun => Or.inl (h x s hRep hP code s' hRun)

/-- Without refused syscalls on the domain, every source run is a halting `MonoProgram` run. -/
theorem SourceCorrespondenceOrRefusesOn.of_never {P : Input → SvmState → Prop}
    {dispatch : Entrypoint} {prog : MonoProgram} {rodata : MonoRodata}
    (h : SourceCorrespondenceOrRefusesOn P dispatch prog rodata)
    (never : ∀ x s, P x s → ¬ SourceRefuses prog rodata x) :
    SourceCorrespondenceOn P dispatch prog rodata :=
  fun x s hRep hP code s' hRun =>
    (h x s hRep hP code s' hRun).resolve_right fun r => never x s hP r.2

/-- A program whose source runs are all halting `MonoProgram` runs meets no refused syscall. -/
theorem SourceCorrespondenceOn.never_refuses {P : Input → SvmState → Prop}
    {dispatch : Entrypoint} {prog : MonoProgram} {rodata : MonoRodata}
    (h : SourceCorrespondenceOn P dispatch prog rodata) (x : Input) (s : SvmState)
    (hRep : InputRep x s) (hP : P x s) : ¬ SourceRefuses prog rodata x := by
  obtain ⟨_, halts, _⟩ := h x s hRep hP _ _ rfl
  exact not_sourceRefuses_of_monoHalts halts

/-- Global `SourceCorrespondence` implies `SourceCorrespondenceOn P` for any domain contract `P`. -/
theorem sourceCorrespondence_restrict {P : Input → SvmState → Prop}
    {dispatch : Entrypoint} {prog : MonoProgram} {rodata : MonoRodata}
    (h : SourceCorrespondence dispatch prog rodata) :
    SourceCorrespondenceOn P dispatch prog rodata :=
  fun x s hRep _ code s' hRun => h x s hRep code s' hRun

/-- With the vacuous contract `fun _ _ => True`, `SourceCorrespondenceOn` is equivalent to
    `SourceCorrespondence`. -/
theorem sourceCorrespondenceOn_true_iff
    {dispatch : Entrypoint} {prog : MonoProgram} {rodata : MonoRodata} :
    SourceCorrespondenceOn (fun _ _ => True) dispatch prog rodata ↔
      SourceCorrespondence dispatch prog rodata := by
  constructor
  · intro h x s hRep code s' hRun
    exact h x s hRep trivial code s' hRun
  · exact sourceCorrespondence_restrict

/-- Strengthening the input domain preserves `SourceCorrespondenceOn`. -/
theorem SourceCorrespondenceOn.mono {P1 P2 : Input → SvmState → Prop}
    {dispatch : Entrypoint} {prog : MonoProgram} {rodata : MonoRodata}
    (hImpl : ∀ x s, P2 x s → P1 x s)
    (hCorr : SourceCorrespondenceOn P1 dispatch prog rodata) :
    SourceCorrespondenceOn P2 dispatch prog rodata :=
  fun x s hRep hP2 code s' hRun => hCorr x s hRep (hImpl x s hP2) code s' hRun

/-- Compose domain-restricted source correspondence with source-to-IR refinement. -/
theorem SourceCorrespondenceOn.refine_ir {P : Input → SvmState → Prop}
    {dispatch : Entrypoint} {prog : MonoProgram} {rodata : MonoRodata} {p : Program}
    (hSource : SourceCorrespondenceOn P dispatch prog rodata)
    (hLower : LowerRefines prog rodata p)
    (x : Input) (s : SvmState) (code : UInt64) (s' : SvmState)
    (hInput : InputRep x s) (hDom : P x s)
    (hRun : SolanaM.runEntry (dispatch x.ptr) s = (code, s')) :
    ∃ z, IRHalts p x z ∧ OutputRep x z code s' := by
  obtain ⟨y, hMono, hRep⟩ := hSource x s hInput hDom code s' hRun
  obtain ⟨z, hIR, hObs⟩ := hLower x y hMono
  exact ⟨z, hIR, hRep.transport hObs⟩

/-! ## 3. Atomic Commit/Rollback, `TransactionRefinement`, & Syscall Error Semantics -/

/-- Apply an `ExecutionOutcome` to persistent `Chain` state using Agave's atomic rule:
    `.ok post` commits writable accounts via `commitTx`, while both `.programError` and
    `.runtimeAbort` roll back to `c` unchanged. -/
def applyOutcome (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) :
    ExecutionOutcome → Chain
  | .ok post => commitTx c metas signers post
  | .programError _ _ => c
  | .runtimeAbort => c

/-- Both ordinary nonzero program errors and runtime aborts leave `Chain` unchanged. -/
theorem rejected_transaction_atomic (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (o : ExecutionOutcome) (hRej : o.isRejected) :
    applyOutcome c metas signers o = c := by
  cases o with
  | ok _ => cases hRej
  | programError _ _ => rfl
  | runtimeAbort => rfl

/-- Applying `outcomeOfSvmStep` agrees identically with `World.executeChainTxn`. -/
theorem applyOutcome_eq_executeChainTxn (c : Chain) (progId : Pubkey) (dispatch : Entrypoint)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) :
    applyOutcome c metas signers
      (outcomeOfSvmStep (dispatch ACC_MEM_LO (serializeTx c metas signers ix progId))) =
      executeChainTxn c progId dispatch metas signers ix := by
  unfold applyOutcome outcomeOfSvmStep executeChainTxn
  dsimp only
  cases dispatch ACC_MEM_LO (serializeTx c metas signers ix progId) with
  | ok u sPost =>
    cases u
    rfl
  | err code sPost => rfl

/-- Transaction-boundary equivalence between two `ExecutionOutcome`s: either both succeed with
    the same post-state, or both reject (rolling back atomically). -/
def ExecutionOutcome.txEquiv : ExecutionOutcome → ExecutionOutcome → Prop
  | .ok s1, .ok s2 => s1 = s2
  | .programError _ _, .programError _ _ => True
  | .programError _ _, .runtimeAbort => True
  | .runtimeAbort, .programError _ _ => True
  | .runtimeAbort, .runtimeAbort => True
  | _, _ => False

/-- Transaction-equivalent outcomes always produce identical committed `Chain` states. -/
theorem ExecutionOutcome.txEquiv_applyOutcome
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    {o1 o2 : ExecutionOutcome} (h : ExecutionOutcome.txEquiv o1 o2) :
    applyOutcome c metas signers o1 = applyOutcome c metas signers o2 := by
  cases o1
  all_goals cases o2
  all_goals cases h
  all_goals rfl

/-- Transaction-level refinement linking `ExecutionOutcome` to Agave atomic commit/rollback
    (`commitTx` on `.ok`, unchanged `Chain` on `.programError` and `.runtimeAbort`). -/
def TransactionRefinement (progId : Pubkey) (dispatch : Entrypoint)
    (prog : MonoProgram) (rodata : MonoRodata) : Prop :=
  ∀ (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (x : Input),
    let sPre := serializeTx c metas signers ix progId
    RuntimeInputContract x sPre →
    ∃ tgtOut : ExecutionOutcome,
      MonoOutcome prog rodata x tgtOut ∧
      ExecutionOutcome.txEquiv tgtOut (outcomeOfSvmStep (dispatch ACC_MEM_LO sPre)) ∧
      applyOutcome c metas signers tgtOut = executeChainTxn c progId dispatch metas signers ix

/-- Any entrypoint satisfying `SourceCorrespondenceOn RuntimeInputContract` automatically
    satisfies `TransactionRefinement`. -/
theorem transactionRefinement_of_sourceCorrespondenceOn
    {progId : Pubkey} {dispatch : Entrypoint} {prog : MonoProgram} {rodata : MonoRodata}
    (hCorr : SourceCorrespondenceOn RuntimeInputContract dispatch prog rodata) :
    TransactionRefinement progId dispatch prog rodata := by
  intro c metas signers ix x sPre hContract
  have hPtr : x.ptr = ACC_MEM_LO := hContract.ptrEq
  cases hStep : dispatch ACC_MEM_LO sPre with
  | ok u sPost =>
    cases u
    have hRun : SolanaM.runEntry (dispatch x.ptr) sPre = (0, sPost) := by
      rw [hPtr]
      simp [SolanaM.runEntry, hStep]
    obtain ⟨y, hHalts, hOut⟩ := hCorr x sPre hContract.inputRep hContract 0 sPost hRun
    refine ⟨.ok sPost, ⟨y, hHalts, hOut⟩, rfl, ?_⟩
    simp [applyOutcome, executeChainTxn, sPre, hStep]
  | err code sPost =>
    let norm := if code == 0 then Err.customBase else code
    have hRun : SolanaM.runEntry (dispatch x.ptr) sPre = (norm, sPost) := by
      rw [hPtr]
      simp [SolanaM.runEntry, hStep, norm]
    obtain ⟨y, hHalts, hOut⟩ := hCorr x sPre hContract.inputRep hContract norm sPost hRun
    refine ⟨.programError norm sPost,
      ⟨outcomeOfSvmStep_err_nonzero code, y, hHalts, hOut⟩, trivial, ?_⟩
    simp [applyOutcome, executeChainTxn, sPre, hStep]

/-- Any host syscall whose `solanaSyscallSem.call` returns `none` transitions `MonoStep`
    directly to `.trapped` (`.runtimeAbort`). -/
theorem externCall_none_traps (m : MonoProgram) (ro : MonoRodata)
    (e : MonoEnv) (k : MonoKont) (mc : MonoMach)
    (v : MonoVar) (sym : String) (args : List MonoAtom) (body : MonoCode)
    (xs : List MonoVal) (t : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (hEval : evalAtoms e args = some xs) (hSys : sysArgs xs = some t)
    (hNone : solanaSyscallSem.call sym t mc.mem mc.host = none) :
    MonoStep m ro (.running (.letBind v (.externCall sym args) body) e k mc) .trapped := by
  apply MonoStep.letTrap
  simp [evalRhs, hEval, hSys, hNone]

/-- Exact semantics on failing CPIs (`sol_invoke_signed_c` returning `.err`): `solanaSyscallSem`
    aborts (`none`), `MonoStep` traps (`.runtimeAbort`), `SolanaM` short-circuits to
    `.programError`, and both outcomes atomically roll back `Chain` to `c` unchanged. -/
theorem syscall_error_semantics
    (m : MonoProgram) (ro : MonoRodata) (e : MonoEnv) (k : MonoKont) (mc : MonoMach)
    (v : MonoVar) (args : List MonoAtom) (body : MonoCode)
    (a1 a2 a3 a4 a5 rc : UInt64) (sErr : SvmState) (cont : UInt64 → SolanaM Unit)
    (hArgs : evalAtoms e args =
      some [.scalar a1, .scalar a2, .scalar a3, .scalar a4, .scalar a5])
    (hFail : sysInvokeSignedC a1 a2 a3 a4 a5 (SvmState.ofMemMeta mc.mem mc.host) = .err rc sErr)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) :
    solanaSyscallSem.call "sol_invoke_signed_c" (a1, a2, a3, a4, a5) mc.mem mc.host = none ∧
    MonoStep m ro
      (.running (.letBind v (.externCall "sol_invoke_signed_c" args) body) e k mc) .trapped ∧
    applyOutcome c metas signers
      (outcomeOfSvmStep ((sysInvokeSignedC a1 a2 a3 a4 a5 >>= cont)
        (SvmState.ofMemMeta mc.mem mc.host))) = c ∧
    applyOutcome c metas signers .runtimeAbort = c := by
  have hNone :
      solanaSyscallSem.call "sol_invoke_signed_c" (a1, a2, a3, a4, a5) mc.mem mc.host = none := by
    simp [solanaSyscallSem, hFail]
  have hTrap := externCall_none_traps m ro e k mc v "sol_invoke_signed_c" args body
    [.scalar a1, .scalar a2, .scalar a3, .scalar a4, .scalar a5]
    (a1, a2, a3, a4, a5) hArgs rfl hNone
  have hBind :
      (sysInvokeSignedC a1 a2 a3 a4 a5 >>= cont) (SvmState.ofMemMeta mc.mem mc.host) =
        .err rc sErr := by
    change SolanaM.bind (sysInvokeSignedC a1 a2 a3 a4 a5) cont _ = .err rc sErr
    simp [SolanaM.bind, hFail]
  refine ⟨hNone, hTrap, ?_, rfl⟩
  rw [hBind]
  rfl

/-! ## 5. Account-Memory Agreement (`AccMemEq`) & Machine State Snapshot
       (core definitions live in `LeanSVM.Compiler.RuntimeContractCore`) -/

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ExecutionContract."

end LeanSVM.Compiler.ExecutionContract
