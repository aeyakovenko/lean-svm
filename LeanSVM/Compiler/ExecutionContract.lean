/-
  LeanSVM.Compiler.ExecutionContract (Milestone M9, `#169` / `lean-svm#73`):
  `RuntimeInputContract`, three-way `ExecutionOutcome` (`.ok` / `.programError` / `.runtimeAbort`),
  domain-restricted `SourceCorrespondenceOn`, `TransactionRefinement`, `syscall_error_semantics`,
  and `rejected_transaction_atomic`. Strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/
import LeanSVM.Compiler.EntrypointSemantics
import LeanSVM.Verify.World
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.ExecutionContract

open LeanSVM LeanSVM.Verify
open LeanSVM.Compiler LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ProgramRefinement

/-! ## 1. Supported Host Operations & `RuntimeInputContract` -/

/-- Exact list of host syscalls supported by `CompileProofs.solanaSyscallSem`. -/
def supportedHostSyscalls : List String :=
  [ "sol_log_", "sol_log_64_", "sol_log_compute_units_"
  , "sol_memcpy_", "sol_memset_", "sol_memcmp_"
  , "sol_sha256", "sol_keccak256", "sol_blake3", "sol_secp256k1_recover"
  , "sol_get_clock_sysvar", "sol_get_rent_sysvar"
  , "sol_set_return_data", "sol_get_return_data"
  , "sol_create_program_address", "sol_try_find_program_address", "sol_invoke_signed_c" ]

/-- Unsupported host syscall names always abort (`none`) in `solanaSyscallSem`. -/
theorem solanaSyscallSem_unsupported_none (sym : String)
    (hNotSup : sym ∉ supportedHostSyscalls)
    (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (mem : UInt64 → UInt8) (md : SvmMeta) :
    solanaSyscallSem.call sym args mem md = none := by
  unfold solanaSyscallSem
  dsimp only
  split
  all_goals first | rfl | exact absurd (by simp [supportedHostSyscalls]) hNotSup

/-- Actual Agave/SVM input domain: serialized & aligned inputs, stack geometry, supported host
    syscalls, observable account memory (`≥ ACC_MEM_LO`), and clean initial return data.
    Covers top-level transaction executions (`cpiBaselineNone`), not CPI callee re-entry where
    `marshalCpiCalleeStateWith` sets `cpiBaselineMem := some calMem`. -/
structure RuntimeInputContract (x : Input) (s : SvmState) : Prop where
  inputRep : InputRep x s
  ptrEq : x.ptr = ACC_MEM_LO
  stackGeometry :
    0 < s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat % 8 = 0
  observableAccounts : ∀ addr : UInt64, x.privateRegion addr → addr.toNat < ACC_MEM_LO.toNat
  cleanReturnData : s.returnData = [] ∧ s.returnDataProgramId = [] ∧ s.cpiTrace = []
  supportedHostOps :
    ∀ sym : String, sym ∉ supportedHostSyscalls →
      ∀ args mem md, solanaSyscallSem.call sym args mem md = none
  cpiBaselineNone : x.hostState.cpiBaselineMem = none
  callerOrigLensValid :
    ∃ specs ixLen, ValidSerializedInput s x.ptr specs ixLen ∧
      ∀ (k : Nat) (hk : k < specs.length), (specs[k]'hk).isDup = false →
        (x.hostState.callerSlotOrigDataLens (accPtr x.ptr specs k)).getD (specs[k]'hk).dataLen =
          (specs[k]'hk).dataLen

/-- Every input satisfying `RuntimeInputContract` has a valid serialized input layout. -/
theorem RuntimeInputContract.serializedValid {x : Input} {s : SvmState}
    (h : RuntimeInputContract x s) : ∃ specs ixLen, ValidSerializedInput s x.ptr specs ixLen :=
  let ⟨specs, ixLen, hv, _⟩ := h.callerOrigLensValid
  ⟨specs, ixLen, hv⟩

/-- Replacing `x.privateRegion` with any predicate confined strictly below `ACC_MEM_LO`
    preserves `RuntimeInputContract` (since `InputRep`, `initState`, and serialized account
    memory are independent of `x.privateRegion`). -/
theorem RuntimeInputContract.with_privateRegion {x : Input} {s : SvmState}
    (h : RuntimeInputContract x s) (priv : UInt64 → Prop)
    (hPriv : ∀ addr : UInt64, priv addr → addr.toNat < ACC_MEM_LO.toNat) :
    RuntimeInputContract { x with privateRegion := priv } s where
  inputRep := h.inputRep.with_privateRegion priv
  ptrEq := h.ptrEq
  stackGeometry := h.stackGeometry
  observableAccounts := hPriv
  cleanReturnData := h.cleanReturnData
  supportedHostOps := h.supportedHostOps
  cpiBaselineNone := h.cpiBaselineNone
  callerOrigLensValid := h.callerOrigLensValid

/-- Every input satisfying `RuntimeInputContract` has an 8-byte aligned input pointer. -/
theorem RuntimeInputContract.ptr_aligned {x : Input} {s : SvmState}
    (h : RuntimeInputContract x s) : x.ptr.toNat % 8 = 0 := by
  rw [h.ptrEq]
  decide

/-- Every account/input address `≥ ACC_MEM_LO` is outside `x.privateRegion` (directly observable). -/
theorem RuntimeInputContract.account_mem_observable {x : Input} {s : SvmState}
    (h : RuntimeInputContract x s) {addr : UInt64} (hAcc : ACC_MEM_LO.toNat ≤ addr.toNat) :
    ¬ x.privateRegion addr := by
  intro hPriv
  have hLt := h.observableAccounts addr hPriv
  omega

/-- Any `OutputRep` under `RuntimeInputContract` preserves all account memory bytes and return
    data exactly. -/
theorem RuntimeInputContract.output_observes_accounts_and_returnData
    {x : Input} {s s' : SvmState} {y : Output} {code : UInt64}
    (h : RuntimeInputContract x s) (hOut : OutputRep x y code s') :
    (∀ addr : UInt64, ACC_MEM_LO.toNat ≤ addr.toNat → y.finalMem addr = s'.mem addr) ∧
    y.finalHost.returnData = s'.returnData ∧
    y.finalHost.returnDataProgramId = s'.returnDataProgramId := by
  refine ⟨fun addr hAcc => hOut.mem_eq addr (h.account_mem_observable hAcc), ?_, ?_⟩
  · exact congrArg SvmMeta.returnData hOut.2.1
  · exact congrArg SvmMeta.returnDataProgramId hOut.2.1

/-- Canonical sBPF v3 base stack pointer for depth-0 entry frames (`STACK_MEM_LO + 4096`).
    Each internal helper call advances `stackPtr` by `+ 4096`, giving room for all
    `maxDepth < 64` call frames within `[STACK_MEM_LO, STACK_MEM_HI]`. -/
def sbpfInitStackSp : UInt64 := STACK_MEM_LO + 4096

/-- `sbpfInitStackSp` satisfies `RuntimeInputContract.stackGeometry`. -/
theorem sbpfInitStackSp_geometry :
    0 < sbpfInitStackSp.toNat ∧
    sbpfInitStackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    sbpfInitStackSp.toNat % 8 = 0 := by
  decide

/-- `sbpfInitStackSp` automatically satisfies M10's lower and upper stack-frame bounds for every
    valid `FrameLayoutCert` (`maxFrameBytes ≤ 4096`, `maxDepth < 64`). -/
theorem sbpfInitStackSp_frame_bounds {maxFrameBytes maxDepth : Nat}
    (hFrame : maxFrameBytes ≤ 4096) (hDepth : maxDepth < 64) :
    STACK_MEM_LO.toNat + maxFrameBytes ≤ sbpfInitStackSp.toNat ∧
    sbpfInitStackSp.toNat + 4096 * maxDepth ≤ STACK_MEM_HI.toNat := by
  have hLo : sbpfInitStackSp.toNat = STACK_MEM_LO.toNat + 4096 := by decide
  have hHi : STACK_MEM_LO.toNat + 4096 * 64 ≤ STACK_MEM_HI.toNat := by decide
  omega

/-- Serialize a transaction with an explicit CPI handler and explicit initial stack pointer
    `initSp`, reconciling `serializeTx` (`STACK_MEM_HI`) with sBPF v3's `sbpfInitStackSp`. -/
def serializeTxWithCpiSp (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey)
    (cpi : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8))
    (initSp : UInt64) : SvmState :=
  { serializeTx c metas signers ix progId with stackSp := initSp, cpiHandler := cpi }

private theorem validSerializedInput_of_mem_eq {s1 s2 : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hMem : s1.mem = s2.mem) (hv : ValidSerializedInput s1 input accs ixLen) :
    ValidSerializedInput s2 input accs ixLen := by
  have hU8 : ∀ a, s2.readU8 a = s1.readU8 a := fun a => by
    simp only [SvmState.readU8, hMem]
  have hU32 : ∀ a, s2.readU32 a = s1.readU32 a := fun a => by
    simp only [SvmState.readU32, hMem]
  have hU64 : ∀ a, s2.readU64 a = s1.readU64 a := fun a => by
    simp only [SvmState.readU64, hU32]
  have hPk : ∀ a, readPubkey s2 a = readPubkey s1 a := fun a => by
    simp only [readPubkey, hU64]
  refine
    { aboveAccLo := hv.aboveAccLo
      noWrap := hv.noWrap
      lenLt64 := hv.lenLt64
      numAccsEq := by
        rw [hU64]
        exact hv.numAccsEq
      slotsValid := fun k hk => ?_
      ixLenEq := by
        rw [hU64]
        exact hv.ixLenEq }
  have hs := hv.slotsValid k hk
  unfold ValidAccSlot at hs ⊢
  simpa only [hU8, hU64, hPk] using hs

/-- Changing `stackSp` and `cpiHandler` preserves `ValidSerializedInput` (which depends only
    on account/input memory bytes). -/
theorem serializeTxWithCpiSp_valid_input
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (progId : Pubkey)
    (cpi : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8))
    (initSp : UInt64)
    (hMaxAccs : metas.length ≤ 255)
    (hDataSmall : ∀ m ∈ metas,
      (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hNoWrap :
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 <
        2 ^ 64) :
    ValidSerializedInput (serializeTxWithCpiSp c metas signers ix progId cpi initSp)
      ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
  validSerializedInput_of_mem_eq
    (s1 := serializeTx c metas signers ix progId)
    (s2 := serializeTxWithCpiSp c metas signers ix progId cpi initSp) rfl
    (serializeTx_valid_input c metas signers ix progId hMaxAccs hDataSmall hNoWrap)

private theorem callerOrigLens_of_serialize {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO accs ixLen)
    (hLens : s.callerSlotOrigDataLens = origDataLensOfSpecs ACC_MEM_LO accs) :
    ∀ (k : Nat) (hk : k < accs.length), (accs[k]'hk).isDup = false →
      (s.callerSlotOrigDataLens (accPtr ACC_MEM_LO accs k)).getD (accs[k]'hk).dataLen =
        (accs[k]'hk).dataLen := fun _ hk hNd => by
  rw [hLens, hv.origDataLensOfSpecs_accPtr hk hNd]
  rfl

/-- Any Agave-serialized transaction from `serializeTxWithCpiSp` with an admissible initial stack
    pointer `initSp` satisfies `RuntimeInputContract`. -/
theorem RuntimeInputContract.of_serializeTxWithCpiSp
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (progId : Pubkey)
    (cpi : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8))
    (initSp rodataBase : UInt64) (privateRegion : UInt64 → Prop)
    (hSp : 0 < initSp.toNat ∧ initSp.toNat ≤ STACK_MEM_HI.toNat ∧ initSp.toNat % 8 = 0)
    (hMaxAccs : metas.length ≤ 255)
    (hDataSmall : ∀ m ∈ metas,
      (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hNoWrap :
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 <
        2 ^ 64)
    (hPriv : ∀ addr : UInt64, privateRegion addr → addr.toNat < ACC_MEM_LO.toNat) :
    let s := serializeTxWithCpiSp c metas signers ix progId cpi initSp
    RuntimeInputContract (Input.ofSvmState ACC_MEM_LO s s.stackSp rodataBase privateRegion) s := by
  intro s
  have hv := serializeTxWithCpiSp_valid_input c metas signers ix progId cpi initSp
    hMaxAccs hDataSmall hNoWrap
  refine
    { inputRep := InputRep.ofSvmState ACC_MEM_LO s rodataBase privateRegion
      ptrEq := rfl
      stackGeometry := hSp
      observableAccounts := hPriv
      cleanReturnData := ⟨rfl, rfl, rfl⟩
      supportedHostOps := solanaSyscallSem_unsupported_none
      cpiBaselineNone := rfl
      callerOrigLensValid := ⟨txAccSpecs c metas signers, UInt64.ofNat ix.size, hv,
        callerOrigLens_of_serialize hv rfl⟩ }

/-- Any Agave-serialized transaction from `serializeTx` satisfies `RuntimeInputContract` whenever
    the compiler's private scratch region stays strictly below `ACC_MEM_LO`. -/
theorem RuntimeInputContract.of_serializeTx
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (rodataBase : UInt64) (privateRegion : UInt64 → Prop)
    (hMaxAccs : metas.length ≤ 255)
    (hDataSmall : ∀ m ∈ metas,
      (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hNoWrap :
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 <
        2 ^ 64)
    (hPriv : ∀ addr : UInt64, privateRegion addr → addr.toNat < ACC_MEM_LO.toNat) :
    let s := serializeTx c metas signers ix progId
    RuntimeInputContract (Input.ofSvmState ACC_MEM_LO s s.stackSp rodataBase privateRegion) s := by
  intro s
  have hv := serializeTx_valid_input c metas signers ix progId hMaxAccs hDataSmall hNoWrap
  refine
    { inputRep := InputRep.ofSvmState ACC_MEM_LO s rodataBase privateRegion
      ptrEq := rfl
      stackGeometry := ?_
      observableAccounts := hPriv
      cleanReturnData := ⟨rfl, rfl, rfl⟩
      supportedHostOps := solanaSyscallSem_unsupported_none
      cpiBaselineNone := rfl
      callerOrigLensValid := ⟨txAccSpecs c metas signers, UInt64.ofNat ix.size, hv,
        callerOrigLens_of_serialize hv rfl⟩ }
  have hSp : s.stackSp = STACK_MEM_HI := rfl
  rw [hSp]
  decide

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
    { inputRep := ⟨h.inputRep.1, h.inputRep.2.1, rfl⟩
      ptrEq := h.ptrEq
      stackGeometry := h.stackGeometry
      observableAccounts := h.observableAccounts
      cleanReturnData := h.cleanReturnData
      supportedHostOps := h.supportedHostOps
      cpiBaselineNone := by
        have hEq : x'.hostState.cpiBaselineMem = x.hostState.cpiBaselineMem := by
          change s.cpiBaselineMem = x.hostState.cpiBaselineMem
          exact congrArg SvmMeta.cpiBaselineMem h.inputRep.2.2.symm
        rw [hEq]
        exact h.cpiBaselineNone
      callerOrigLensValid := ⟨specsO, ixLenO, hvO', fun k hk hNd => by
        have hEq : x'.hostState.callerSlotOrigDataLens = x.hostState.callerSlotOrigDataLens := by
          change s.callerSlotOrigDataLens = x.hostState.callerSlotOrigDataLens
          exact congrArg SvmMeta.callerSlotOrigDataLens h.inputRep.2.2.symm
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
            | .halted rv mem' env' =>
              let irst1 := irst.setMem mem'
              let irst2 := match dst? with | some d => irst1.setVReg d rv | none => irst1
              evalIRStmtsWithFuel prog sys fuel rest irst2 env'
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

/-- Classify a fuel-aware `IROutcome SvmMeta` into `Option ExecutionOutcome`:
    `.halted` maps to `some (.ok _)` or `some (.programError _ _)`, `.trap` maps to
    `some .runtimeAbort`, and `.outOfFuel` maps to `none` (never masquerading as a trap). -/
def outcomeOfIR : IROutcome SvmMeta → Option ExecutionOutcome
  | .halted rv mem host =>
    let post := SvmState.ofMemMeta mem host
    some (if rv == 0 then .ok post else .programError rv post)
  | .trap => some .runtimeAbort
  | .outOfFuel => none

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

/-! ## 5. Account-Memory Agreement (`AccMemEq`) & Machine State Snapshot -/

/-- Account-memory equality at all addresses at or above `ACC_MEM_LO`. -/
def AccMemEq (s₁ s₂ : SvmState) : Prop :=
  ∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → s₁.mem addr = s₂.mem addr

theorem AccMemEq.refl (s : SvmState) : AccMemEq s s := fun _ _ => rfl

theorem AccMemEq.symm {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) : AccMemEq s₂ s₁ :=
  fun addr hLo => (h addr hLo).symm

theorem AccMemEq.trans {s₁ s₂ s₃ : SvmState} (h₁ : AccMemEq s₁ s₂) (h₂ : AccMemEq s₂ s₃) :
    AccMemEq s₁ s₃ := fun addr hLo => (h₁ addr hLo).trans (h₂ addr hLo)

/-- Lift a halting sBPF machine output into an `SvmState` snapshot for account-memory readback. -/
def machineSvmState (z : Output) : SvmState := SvmState.ofMemMeta z.finalMem z.finalHost

private theorem add_ofNat_toNat_noWrap {p : Ptr} {k : Nat} (hNW : p.toNat + k < 2 ^ 64) :
    (p + UInt64.ofNat k).toNat = p.toNat + k := by
  have hk : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, hk, Nat.mod_eq_of_lt (by omega)]

private theorem add_ge_accMemLo {p : Ptr} {k : Nat}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + k < 2 ^ 64) :
    ACC_MEM_LO.toNat ≤ (p + UInt64.ofNat k).toNat := by
  rw [add_ofNat_toNat_noWrap hNW]
  omega

theorem AccMemEq.readU8 {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) : s₁.readU8 p = s₂.readU8 p := h p hLo

theorem AccMemEq.readU16 {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 2 ≤ 2 ^ 64) :
    s₁.readU16 p = s₂.readU16 p := by
  unfold SvmState.readU16
  rw [h p hLo, h (p + 1) (add_ge_accMemLo (k := 1) hLo (by omega))]

theorem AccMemEq.readU32 {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 4 ≤ 2 ^ 64) :
    s₁.readU32 p = s₂.readU32 p := by
  unfold SvmState.readU32
  rw [h p hLo, h (p + 1) (add_ge_accMemLo (k := 1) hLo (by omega)),
      h (p + 2) (add_ge_accMemLo (k := 2) hLo (by omega)),
      h (p + 3) (add_ge_accMemLo (k := 3) hLo (by omega))]

theorem AccMemEq.readU64 {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    s₁.readU64 p = s₂.readU64 p := by
  unfold SvmState.readU64
  have h4 : (p + 4).toNat = p.toNat + 4 := add_ofNat_toNat_noWrap (k := 4) (by omega)
  rw [h.readU32 hLo (by omega), h.readU32 (by omega) (by omega)]

theorem AccMemEq.readPubkey {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 32 ≤ 2 ^ 64) :
    LeanSVM.Verify.readPubkey s₁ p = LeanSVM.Verify.readPubkey s₂ p := by
  unfold LeanSVM.Verify.readPubkey
  have h8 : (p + 8).toNat = p.toNat + 8 := add_ofNat_toNat_noWrap (k := 8) (by omega)
  have h16 : (p + 16).toNat = p.toNat + 16 := add_ofNat_toNat_noWrap (k := 16) (by omega)
  have h24 : (p + 24).toNat = p.toNat + 24 := add_ofNat_toNat_noWrap (k := 24) (by omega)
  rw [h.readU64 hLo (by omega), h.readU64 (by omega) (by omega),
      h.readU64 (by omega) (by omega), h.readU64 (by omega) (by omega)]

theorem AccMemEq.readByteArray {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) {p : Ptr} {len : Nat}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + len ≤ 2 ^ 64) :
    LeanSVM.Verify.readByteArray s₁ p len = LeanSVM.Verify.readByteArray s₂ p len := by
  unfold LeanSVM.Verify.readByteArray
  congr 1
  refine Array.ext (by simp) fun i hi₁ _ => ?_
  simpa only [Array.getElem_ofFn] using h (p + UInt64.ofNat i) (add_ge_accMemLo hLo (by
    have : i < len := by simpa using hi₁
    omega))

theorem AccMemEq.readChainAcctFromSlot {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂)
    (key : Pubkey) {p : Ptr} (exec : Bool) (hLo : ACC_MEM_LO.toNat ≤ p.toNat)
    (hNW : p.toNat + 88 + (s₂.readU64 (p + ABI.accDataLenOffset)).toNat < 2 ^ 64) :
    LeanSVM.Verify.readChainAcctFromSlot s₁ key p exec =
      LeanSVM.Verify.readChainAcctFromSlot s₂ key p exec := by
  unfold LeanSVM.Verify.readChainAcctFromSlot AccountView.ownerPtr AccountView.dataPtr
  dsimp only
  have hOwn : (p + ABI.accOwnerOffset).toNat = p.toNat + 40 :=
    add_ofNat_toNat_noWrap (k := 40) (by omega)
  have hLam : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 :=
    add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hLen : (p + ABI.accDataLenOffset).toNat = p.toNat + 80 :=
    add_ofNat_toNat_noWrap (k := 80) (by omega)
  have hDat : (p + ABI.accDataOffset).toNat = p.toNat + 88 :=
    add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hLenEq := h.readU64 (p := p + ABI.accDataLenOffset) (by omega) (by omega)
  rw [h.readPubkey (by omega) (by omega), h.readU64 (by omega) (by omega), hLenEq,
      h.readByteArray (by omega) (by omega)]

/-- Writable non-duplicate account slots fit without 64-bit wrap in account memory. -/
def CommitSlotsInAccMem (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (s : SvmState) : Prop :=
  let specs := txAccSpecs c metas signers
  ∀ idx m spec, metas[idx]? = some m → specs[idx]? = some spec →
    metaIsWritable metas m.key = true → spec.isDup = false →
    let p := accPtr ACC_MEM_LO specs idx
    ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 88 + (s.readU64 (p + ABI.accDataLenOffset)).toNat < 2 ^ 64

private theorem commitAcctsGo_eq_of_accMemEq {allMetas : List TxAccMeta}
    {allSpecs : List SerializedAccSpec} {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct),
      (∀ k m spec, ms[k]? = some m → ss[k]? = some spec →
        metaIsWritable allMetas m.key = true → spec.isDup = false →
        let p := accPtr ACC_MEM_LO allSpecs (idx + k)
        ACC_MEM_LO.toNat ≤ p.toNat ∧
          p.toNat + 88 + (s₂.readU64 (p + ABI.accDataLenOffset)).toNat < 2 ^ 64) →
      commitAcctsGo allMetas allSpecs s₁ idx ms ss acc =
        commitAcctsGo allMetas allSpecs s₂ idx ms ss acc := by
  intro idx ms
  induction ms generalizing idx with
  | nil => exact fun _ _ _ => rfl
  | cons m ms' ih =>
    intro ss acc hFit
    cases ss with
    | nil => rfl
    | cons spec ss' =>
      unfold commitAcctsGo
      by_cases hCond : (metaIsWritable allMetas m.key && !spec.isDup) = true
      · simp only [hCond, ↓reduceIte]
        have hParts := Bool.and_eq_true_iff.mp hCond
        have hSlot := hFit 0 m spec rfl rfl hParts.1
          (Bool.eq_false_iff.mpr (by simpa using hParts.2))
        simp only [Nat.add_zero] at hSlot
        rw [h.readChainAcctFromSlot m.key (spec.isExecutable != 0) hSlot.1 hSlot.2]
        exact ih (idx + 1) ss' _ fun k m' sp' hm hsp hw hd => by
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using hFit (k + 1) m' sp' hm hsp hw hd
      · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        exact ih (idx + 1) ss' _ fun k m' sp' hm hsp hw hd => by
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using hFit (k + 1) m' sp' hm hsp hw hd

/-- Any two `SvmState`s agreeing on account memory (`≥ ACC_MEM_LO`) commit the exact same `Chain`. -/
theorem AccMemEq.commitTx_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) (hFit : CommitSlotsInAccMem c metas signers s₂) :
    commitTx c metas signers s₁ = commitTx c metas signers s₂ := by
  unfold commitTx
  dsimp only
  have hAccts := commitAcctsGo_eq_of_accMemEq h 0 metas (txAccSpecs c metas signers) c.accts
    (fun k m sp hm hsp hw hd => by simpa [Nat.zero_add] using hFit k m sp hm hsp hw hd)
  cases c
  simp only [hAccts]

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ExecutionContract."

end LeanSVM.Compiler.ExecutionContract
