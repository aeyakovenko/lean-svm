import LeanSVM.Compiler.ObservationCore
import LeanSVM.Compiler.ProgramRefinement
import LeanSVM.Verify.World

/-!
# LeanSVM.Compiler.RuntimeContractCore

Minimal, compiler-free runtime input contract and account-memory readback definitions
(`supportedHostSyscalls`, `RuntimeInputContract`, `sbpfInitStackSp`, `serializeTxWithCpiSp`,
`AccMemEq`, `machineSvmState`, `CommitSlotsInAccMem`) for `LeanSVM.Svm.Chain` (`lean-svm#124`).
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.ExecutionContract

open LeanSVM LeanSVM.Verify
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.EntrypointSemantics LeanSVM.Compiler.ProgramRefinement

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

/-- A serialized transaction leaves the stack, and so the cell, zero. -/
theorem loadBytes_serializeMem_stackCell (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) :
    Proofs.loadBytes (serializeMem c metas signers ix progId) stackCell .b8 = 0 := by
  refine (ProgramRefinement.loadBytes_eq_of_mem_agree _ (fun _ => 0) _ .b8 fun k hk => ?_).trans rfl
  change k < 8 at hk
  have below : (stackCell + UInt64.ofNat k).toNat < ACC_MEM_LO.toNat := by
    have hc : stackCell.toNat = 8590196728 := by decide
    have hacc : ACC_MEM_LO.toNat = 17179869184 := by decide
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := k) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  unfold serializeMem
  exact ite_eq_left below

/-- Actual Agave/SVM input domain: serialized & aligned inputs, stack geometry, supported host
    syscalls, observable account memory (`≥ ACC_MEM_LO`), and clean initial return data.
    Covers top-level transaction executions (`cpiBaselineNone`), not CPI callee re-entry where
    `marshalCpiCalleeStateWith` sets `cpiBaselineMem := some calMem`. -/
structure RuntimeInputContract (x : Input) (s : SvmState) : Prop where
  inputRep : InputRep x s
  ptrEq : x.ptr = ACC_MEM_LO
  stackGeometry :
    0 < x.initStackSp.toNat ∧ x.initStackSp.toNat ≤ STACK_MEM_HI.toNat ∧ x.initStackSp.toNat % 8 = 0
  observableAccounts : ∀ addr : UInt64, x.privateRegion addr → addr.toNat < ACC_MEM_LO.toNat
  cleanReturnData : s.returnData = [] ∧ s.returnDataProgramId = [] ∧ s.cpiTrace = []
  supportedHostOps :
    ∀ sym : String, sym ∉ supportedHostSyscalls →
      ∀ args mem md, solanaSyscallSem.call sym args mem md = none
  cpiBaselineNone : x.hostState.cpiBaselineMem = none
  /-- The count of bytes `stackAlloc` has taken (lean-svm#173) is zero when the program starts. A fact about Solana,
  trusted: every invocation, nested ones too, gets a zeroed stack. In `solana-program-runtime` 4.3.2 every invocation
  of a loaded program (`solana-bpf-loader-program` 4.3.2, `src/lib.rs:142`) runs `execute`, which builds its VM with
  `create_vm!` (`src/vm.rs:292`) on a stack from a pool (`:123`) and puts it back after the run (`:320`). The pool's
  stacks are zero-filled at the start (`src/mem_pool.rs:105-108`), again when put back (`:44-60`), and a new one is
  zero-filled when the pool is empty (`:125-129`). -/
  stackZero : Proofs.loadBytes x.initMem stackCell .b8 = 0
  /-- The model's `stackAlloc` starts at the top of the stack region. -/
  modelStackStart : s.stackSp = STACK_MEM_HI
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
    preserves `RuntimeInputContract`. -/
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
  stackZero := h.stackZero
  modelStackStart := h.modelStackStart
  callerOrigLensValid := h.callerOrigLensValid

/-- Every input satisfying `RuntimeInputContract` has an 8-byte aligned input pointer. -/
theorem RuntimeInputContract.ptr_aligned {x : Input} {s : SvmState}
    (h : RuntimeInputContract x s) : x.ptr.toNat % 8 = 0 := by
  rw [h.ptrEq]
  decide

/-- Every account/input address `≥ ACC_MEM_LO` is outside `x.privateRegion`. -/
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

/-- Canonical sBPF v3 base stack pointer for depth-0 entry frames (`STACK_MEM_LO + 4096`). -/
def sbpfInitStackSp : UInt64 := STACK_MEM_LO + 4096

/-- The count of `stackAlloc` is kept right after the stack region, so the compiled code allocates where the model's
start, `STACK_MEM_HI`, does. -/
theorem stackCell_eq_STACK_MEM_HI : stackCell = STACK_MEM_HI := rfl

/-- `sbpfInitStackSp` satisfies `RuntimeInputContract.stackGeometry`. -/
theorem sbpfInitStackSp_geometry :
    0 < sbpfInitStackSp.toNat ∧
    sbpfInitStackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    sbpfInitStackSp.toNat % 8 = 0 := by
  decide

/-- `sbpfInitStackSp` satisfies lower and upper stack-frame bounds for every valid
    `FrameLayoutCert` (`maxFrameBytes ≤ 4096`, `maxDepth < 63`). -/
theorem sbpfInitStackSp_frame_bounds {maxFrameBytes maxDepth : Nat}
    (hFrame : maxFrameBytes ≤ 4096) (hDepth : maxDepth < 63) :
    STACK_MEM_LO.toNat + maxFrameBytes ≤ sbpfInitStackSp.toNat ∧
    sbpfInitStackSp.toNat + 4096 * maxDepth ≤ STACK_MEM_HI.toNat := by
  have hLo : sbpfInitStackSp.toNat = STACK_MEM_LO.toNat + 4096 := by decide
  have hHi : STACK_MEM_LO.toNat + 4096 * 63 ≤ STACK_MEM_HI.toNat := by decide
  omega

/-- Serialize a transaction with an explicit CPI handler and explicit initial stack pointer
    `initSp`, reconciling `serializeTx` (`STACK_MEM_HI`) with sBPF v3's `sbpfInitStackSp`. -/
def serializeTxWithCpiSp (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey)
    (cpi : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8))
    (initSp : UInt64) : SvmState :=
  { serializeTx c metas signers ix progId with stackSp := initSp, cpiHandler := cpi }

theorem validSerializedInput_of_mem_eq {s1 s2 : SvmState} {input : Ptr}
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

/-- Changing `stackSp` and `cpiHandler` preserves `ValidSerializedInput`. -/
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

private theorem callerOrigLens_of_serialize {s : SvmState} {accs : List SerializedAccSpec}
    {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO accs ixLen)
    (hLens : s.callerSlotOrigDataLens = origDataLensOfSpecs ACC_MEM_LO accs) :
    ∀ (k : Nat) (hk : k < accs.length), (accs[k]'hk).isDup = false →
      (s.callerSlotOrigDataLens (accPtr ACC_MEM_LO accs k)).getD (accs[k]'hk).dataLen =
        (accs[k]'hk).dataLen := fun _ hk hNd => by
  rw [hLens, hv.origDataLensOfSpecs_accPtr hk hNd]
  rfl

/-- Any Agave-serialized transaction from `serializeTxWithCpiSp` at the model's stack start satisfies
    `RuntimeInputContract` with any admissible frame pointer `initSp`. -/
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
    let s := serializeTxWithCpiSp c metas signers ix progId cpi STACK_MEM_HI
    RuntimeInputContract (Input.ofSvmState ACC_MEM_LO s initSp rodataBase privateRegion) s := by
  intro s
  have hv := serializeTxWithCpiSp_valid_input c metas signers ix progId cpi STACK_MEM_HI
    hMaxAccs hDataSmall hNoWrap
  refine
    { inputRep := InputRep.ofSvmState ACC_MEM_LO s rodataBase privateRegion
      ptrEq := rfl
      stackGeometry := hSp
      observableAccounts := hPriv
      cleanReturnData := ⟨rfl, rfl, rfl⟩
      supportedHostOps := solanaSyscallSem_unsupported_none
      cpiBaselineNone := rfl
      stackZero := loadBytes_serializeMem_stackCell _ _ _ _ _
      modelStackStart := rfl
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
      stackZero := loadBytes_serializeMem_stackCell _ _ _ _ _
      modelStackStart := rfl
      callerOrigLensValid := ⟨txAccSpecs c metas signers, UInt64.ofNat ix.size, hv,
        callerOrigLens_of_serialize hv rfl⟩ }
  show 0 < STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat % 8 = 0
  decide

/-! ## 2. Account-Memory Agreement (`AccMemEq`) & Machine State Snapshot -/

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
    ACC_MEM_LO.toNat ≤ p.toNat ∧
      p.toNat + 88 + (s.readU64 (p + ABI.accDataLenOffset)).toNat < 2 ^ 64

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

end LeanSVM.Compiler.ExecutionContract
