import LeanSVM.Verify.CheckedDispatchPrelude
import LeanSVM.Verify.CertifiedProgramAutoCore
import LeanSVM.Verify.CheckedProgramAutoCore
import LeanSVM.Compiler.StrictElfDischarge
import LeanSVM.Compiler.StrictElfDischargeCursor

/-!
Generic opcode tables, account readback and links from verified dispatch to checked ELF execution.
The direct and cursor theorems keep source correspondence and runtime inputs explicit.
-/
set_option autoImplicit false
namespace LeanSVM.Verify.CheckedDispatch
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.CertifiedProgramAuto
open LeanSVM.Verify.CheckedProgramAuto
open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.EntrypointSemantics LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.CertificateSHA256
open LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.RuntimeFrameSafety
open LeanSVM.Compiler.RuntimeHostSafety
open LeanSVM.Compiler.StrictElfDischarge LeanSVM.Compiler.StrictElfDischargeCursor
open LeanSVM.Compiler.LowerReachEndToEnd
export LeanSVM.Compiler (CheckedArtifact)
export LeanSVM.Compiler.LowerObservation (Input Output)
export LeanSVM.Compiler.CertifiedAdmissibility (LoadedArtifact)
export LeanSVM.Verify.CheckedProgramAuto (DirectLowerConditions DirectRuntimeObligations CheckedCursorRuntimeObligations
  CheckedOutcomeCore CheckedExactMachineOutcome CheckedCursorMachineOutcome checked_refines_runEntry
  checked_refines_dispatch_ok checked_refines_dispatch_err checked_cursor_refines_runEntry
  checked_cursor_refines_dispatch_ok checked_cursor_refines_dispatch_err
  lift_chain_txn_to_checked_elf lift_chain_txn_cursor_to_checked_elf lift_chain_txn_canon_cursor_to_checked_elf)
export LeanSVM.Verify.CertifiedProgramAuto (AccMemEq machineSvmState CommitSlotsInAccMem serializeTxWithCpiSp
  serializeTxSp
  executeChainTxnWithCpiSp StackSpAccAgreement)
export LeanSVM.Compiler.StrictElfDischarge (FullReplayCertificate)
export LeanSVM.Compiler.StrictElfDischargeCursor (FullCursorReplayCertificate CursorRuntimeInput
  CursorSourceObligations)
export LeanSVM.Compiler.ExecutionContract (RuntimeInputContract SourceCorrespondenceOn sbpfInitStackSp)
export LeanSVM.Compiler.RuntimeFrameSafety (backendPrivate)
export LeanSVM.Compiler.ProgramRefinement (RodataMirror)
export LeanSVM.Compiler.LowerReachEndToEnd (checkedCursorRuntimeObligations_of_replay)

theorem runEntry_ok_iff {dispatch : Ptr → SolanaM Unit} {input : Ptr} {s post : SvmState} :
    SolanaM.runEntry (dispatch input) s = (0, post) ↔ dispatch input s = .ok () post := by
  unfold SolanaM.runEntry
  cases h : dispatch input s with
  | ok u t =>
    cases u
    simp
  | err code t =>
    by_cases hz : code = 0
    · simp [hz, Err.customBase]
    · simp [hz]
/-- A succeeding entrypoint ran the handler `h` that `dispatch` routes to (`hEq`), with the same post-state. -/
theorem handler_ok_of_entry {dispatch h : Ptr → SolanaM Unit} {input : Ptr} {s post : SvmState}
    (hEq : dispatch input s = h input s) (hEntry : SolanaM.runEntry (dispatch input) s = (0, post)) :
    h input s = .ok () post :=
  hEq.symm.trans (runEntry_ok_iff.mp hEntry)
theorem opcode_prefix_ok {op : UInt8} {input : Ptr} {s : SvmState} (hOp : OpcodeInput op input s) :
    ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      parseIxOnly input s = .ok (n, acc, ix, pid) s ∧
      SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData s = .ok () s ∧
      loadU8 ix.ptr 0 s = .ok op s := by
  obtain ⟨n, acc, ix, pid, hParse, hLen, hByte⟩ := hOp
  refine ⟨n, acc, ix, pid, hParse,
    require_succeeds _ _ s (decide_eq_true (UInt64.le_iff_toNat_le.mpr hLen)), ?_⟩
  change SvmStep.ok (s.readU8 (ix.ptr + 0)) s = SvmStep.ok op s
  rw [u64_add_0, hByte]
theorem op_ne_of_lt_le {op k : UInt8} {n : Nat} (hGe : n ≤ op.toNat) (hLt : k.toNat < n) :
    op ≠ k := fun h => by
  subst h
  omega
abbrev OpcodeRows := List (UInt8 × (Ptr → SolanaM Unit))

def selectOp (rows : OpcodeRows) (bad : UInt64) (op : UInt8) (input : Ptr) : SolanaM Unit :=
  rows.foldr (fun r rest => if op == r.1 then r.2 input else rest) (SolanaM.fail bad)

def dispatchRows (rows : OpcodeRows) (bad : UInt64) (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  selectOp rows bad op input

theorem dispatchRows_eq (rows : OpcodeRows) (bad : UInt64) {op : UInt8} {input : Ptr} {s : SvmState}
    (hOp : OpcodeInput op input s) : dispatchRows rows bad input s = selectOp rows bad op input s := by
  obtain ⟨_, _, _, _, hP, hR, hL⟩ := opcode_prefix_ok hOp
  simp only [dispatchRows, bind_ok hP, bind_ok hR, bind_ok hL]

theorem selectOp_iff {rows : OpcodeRows} {bad : UInt64} {op : UInt8} {input : Ptr} {s post : SvmState}
    (unique : (rows.map Prod.fst).Nodup) :
    selectOp rows bad op input s = .ok () post ↔ ∃ h, (op, h) ∈ rows ∧ h input s = .ok () post := by
  unfold selectOp
  induction rows with
  | nil => simp [SolanaM.fail]
  | cons row rows ih =>
    obtain ⟨k, f⟩ := row
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    rw [List.foldr_cons]
    by_cases eq : op = k
    · subst op
      have absent (h : Ptr → SolanaM Unit) : (k, h) ∉ rows :=
        fun mem => fresh (List.mem_map.mpr ⟨_, mem, rfl⟩)
      simp [absent]
    · simpa [eq] using ih tail

theorem dispatchRows_iff {rows : OpcodeRows} {bad : UInt64} {input : Ptr} {s post : SvmState}
    (unique : (rows.map Prod.fst).Nodup) :
    dispatchRows rows bad input s = .ok () post ↔
      ∃ h, (∃ op, OpcodeInput op input s ∧ (op, h) ∈ rows) ∧ h input s = .ok () post := by
  constructor
  · intro run
    obtain ⟨⟨n, acc, ix, pid⟩, t, parse, next⟩ := (bind_ok_iff ..).mp run
    cases PureM.parseIxOnly input s _ t parse
    obtain ⟨_, _, check, _⟩ := (bind_ok_iff ..).mp next
    have parsed : OpcodeInput (s.readU8 ix.ptr) input s :=
      ⟨n, acc, ix, pid, parse, UInt64.le_iff_toNat_le.mp (of_decide_eq_true ((require_ok_iff ..).mp check).1), rfl⟩
    obtain ⟨h, mem, ok⟩ := (selectOp_iff unique).mp ((dispatchRows_eq rows bad parsed).symm.trans run)
    exact ⟨h, ⟨_, parsed, mem⟩, ok⟩
  · rintro ⟨h, ⟨op, parsed, mem⟩, ok⟩
    exact (dispatchRows_eq rows bad parsed).trans ((selectOp_iff unique).mpr ⟨h, mem, ok⟩)

theorem selectOp_past {rows : OpcodeRows} {bad : UInt64} {op : UInt8} {input : Ptr} {s : SvmState}
    {n : Nat} (ge : n ≤ op.toNat) (lt : rows.all (fun r => r.1.toNat < n)) :
    selectOp rows bad op input s = .err bad s := by
  unfold selectOp
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at lt
    have ne : op ≠ r.1 := fun e => Nat.not_lt_of_le ge (e ▸ lt.1)
    simpa [ne] using ih lt.2
theorem u64_add_mul_toNat_noWrap {base i stride : UInt64}
    (hNW : base.toNat + i.toNat * stride.toNat < 2 ^ 64) :
    (base + i * stride).toNat = base.toNat + i.toNat * stride.toNat := by
  have hm : (i * stride).toNat = i.toNat * stride.toNat := by
    rw [UInt64.toNat_mul]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, hm]
  exact Nat.mod_eq_of_lt (by omega)
theorem fieldFits {base size off width : Nat} (bound : base + size ≤ 2 ^ 64) (fit : off + width ≤ size) :
    base + off + width ≤ 2 ^ 64 := by omega

theorem byteFits {base size off : Nat} (bound : base + size ≤ 2 ^ 64) (fit : off < size) :
    base + off < 2 ^ 64 := by omega

theorem accMemEq_readU8_off {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) (b o : Ptr)
    (hLo : ACC_MEM_LO.toNat ≤ b.toNat) (hNW : b.toNat + o.toNat < 2 ^ 64) :
    s₁.readU8 (b + o) = s₂.readU8 (b + o) := by
  have hB := u64_add_toNat_noWrap hNW
  exact h.readU8 (by omega)
theorem accMemEq_readU32_off {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) (b o : Ptr)
    (hLo : ACC_MEM_LO.toNat ≤ b.toNat) (hNW : b.toNat + o.toNat + 4 ≤ 2 ^ 64) :
    s₁.readU32 (b + o) = s₂.readU32 (b + o) := by
  have hB := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
  exact h.readU32 (by omega) (by omega)
theorem accMemEq_readU64_off {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) (b o : Ptr)
    (hLo : ACC_MEM_LO.toNat ≤ b.toNat) (hNW : b.toNat + o.toNat + 8 ≤ 2 ^ 64) :
    s₁.readU64 (b + o) = s₂.readU64 (b + o) := by
  have hB := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
  exact h.readU64 (by omega) (by omega)
theorem accMemEq_readPubkey_off {s₁ s₂ : SvmState} (h : AccMemEq s₁ s₂) (b o : Ptr)
    (hLo : ACC_MEM_LO.toNat ≤ b.toNat) (hNW : b.toNat + o.toNat + 32 ≤ 2 ^ 64) :
    readPubkey s₁ (b + o) = readPubkey s₂ (b + o) := by
  have hB := u64_add_toNat_noWrap (a := b) (b := o) (by omega)
  exact h.readPubkey (by omega) (by omega)

/-- Witness-level checked machine outcome binding `(a, z)` for `machineSvmState z` readback. -/
abbrev CheckedElfWitness {sz hex} (art : CheckedArtifact sz hex) (x : Input) (rc : UInt64)
    (post : SvmState) (a : LoadedArtifact) (z : Output) : Prop :=
  a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = sz ∧ a.sha256Hex = hex ∧
  ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
  MachineHalts art.result.insns art.result.optProg.rodata x z ∧
  z.retCode = rc ∧ observeHost z.finalHost = observeHost post.toMeta ∧
  AccMemEq (machineSvmState z) post ∧
  (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
  (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z)

/-- Fault-free deterministic halting execution of a `CheckedArtifact` bound to `(sz, hex)`. -/
abbrev CheckedElfExec {sz hex} (art : CheckedArtifact sz hex) (x : Input)
    (a : LoadedArtifact) (z : Output) : Prop :=
  a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = sz ∧ a.sha256Hex = hex ∧
  ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
  MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
  (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
  (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z)

/-- Persistent `Chain` commit outcome for `CheckedArtifact` (0 `Lean.Environment`). -/
abbrev CheckedChainCommitOutcome {sz hex} (art : CheckedArtifact sz hex) (c : Chain)
    (progId : Pubkey) (dispatch : Ptr → SolanaM Unit) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (cpi : VerifyCpiHandler) (initSp : UInt64)
    (x : Input) : Prop :=
  ∃ (a : LoadedArtifact) (z : Output),
    a.elfBytes = art.result.elfBytes ∧ a.elfBytes.size = sz ∧ a.sha256Hex = hex ∧
    ArtifactBinding a art.result.insns art.result.optProg.rodata ∧
    MachineHalts art.result.insns art.result.optProg.rodata x z ∧ z.retCode = 0 ∧
    commitTx c metas signers (machineSvmState z) =
      executeChainTxnWithCpiSp c progId dispatch metas signers ix cpi initSp ∧
    (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
    (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z)

/-- Direct-ABI checked error specialization for a nonzero return code. -/
theorem checked_refines_err_nonzero {sz hex} (art : CheckedArtifact sz hex)
    {dispatch : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop}
    {x : Input} {s post : SvmState} {code : UInt64}
    (obs : DirectRuntimeObligations art dispatch lowerPriv x s)
    (hErr : dispatch x.ptr s = .err code post) (hNz : code ≠ 0) :
    CheckedExactMachineOutcome art x code post ∧ code ≠ 0 := by
  have hRes := checked_refines_dispatch_err art obs hErr
  simpa [beq_false_of_ne hNz] using hRes

/-- Cursor-scratch checked error specialization for a nonzero return code. -/
theorem checked_cursor_refines_err_nonzero {sz hex} (art : CheckedArtifact sz hex)
    {dispatch : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop}
    {x : Input} {s post : SvmState} {code : UInt64}
    (obs : CheckedCursorRuntimeObligations art dispatch lowerPriv x s)
    (hErr : dispatch x.ptr s = .err code post) (hNz : code ≠ 0) :
    CheckedCursorMachineOutcome art x code post ∧ code ≠ 0 := by
  have hRes := checked_cursor_refines_dispatch_err art obs hErr
  simpa [beq_false_of_ne hNz] using hRes

/-- The complete opcode table of an entrypoint, including the fallback error. -/
abbrev Dispatches (dispatch : Ptr → SolanaM Unit) (rows : OpcodeRows) (bad : UInt64) : Prop :=
  ∀ {op : UInt8} {input : Ptr} {s : SvmState}, OpcodeInput op input s →
    dispatch input s = selectOp rows bad op input s

/-- Outside the table's range the checked machine rejects without mutating the state. -/
abbrev RejectsFrom {sz hex} (art : CheckedArtifact sz hex) (dispatch : Ptr → SolanaM Unit)
    (bad : UInt64) (bound : Nat) : Prop :=
  ∀ {lowerPriv : Input → Ptr → Prop} {op : UInt8} {x : Input} {s : SvmState},
    CheckedCursorRuntimeObligations art dispatch lowerPriv x s → OpcodeInput op x.ptr s → bound ≤ op.toNat →
    CheckedCursorMachineOutcome art x bad s ∧ bad ≠ 0

theorem Dispatches.rejectsFrom {sz hex dispatch rows bad bound} {art : CheckedArtifact sz hex}
    (table : Dispatches dispatch rows bad) (lt : rows.all (fun r => r.1.toNat < bound)) (nz : bad ≠ 0) :
    RejectsFrom art dispatch bad bound :=
  fun obs hOp hGe => checked_cursor_refines_err_nonzero art obs ((table hOp).trans (selectOp_past hGe lt)) nz

/-- Private runtime slots determined by the checked frame layout. -/
abbrev spillRegion (c : FullReplayCertificate) (x : Input) :=
  directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay x.initStackSp

/-- Bridge from `FullReplayCertificate` (`fullReplay_to_checkedArtifact`) to
    `CheckedExactMachineOutcome c.toCheckedArtifact`. -/
theorem checkedArtifact_halts_of_spec (c : FullReplayCertificate)
    (progId : Pubkey) (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch
      c.lowerReplay.monoProg c.lowerReplay.rodata)
    {x : Input} {s post : SvmState} {rc : UInt64}
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = spillRegion c x)
    (hRodata : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata)
    (hBelow : x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate (spillRegion c x) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler)
    (hLower : CertifiedEndToEnd.LowerEvidence.RefinementConditions
      c.toLowerEvidence c.lowerReplay.target (abiObservationInput x))
    (hRun : SolanaM.runEntry (dispatch x.ptr) s = (rc, post)) :
    CheckedExactMachineOutcome c.toCheckedArtifact x rc post := by
  obtain ⟨art, a, hArtEq, hBytes, hSz, hSha, hBind, _, _, hRef⟩ :=
    fullReplay_to_checkedArtifact c progId dispatch hSource
  obtain ⟨_, z, hHalts, hRc, hHost, hMem, hNoTrap, hDet⟩ :=
    hRef x s post rc hContract hSp hPriv hRodata hBelow hCpiPriv hLower hRun
  exact ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hHost, hMem, hNoTrap, hDet⟩

/-- Bridge from `FullCursorReplayCertificate` (`fullCursorReplay_to_checkedArtifact`) to
    `CheckedCursorMachineOutcome`. -/
theorem checkedCursor_halts_of_spec (c : FullCursorReplayCertificate)
    (hRegFacts : c.lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts c.lowerReplay.target)
    (hNarrowFacts : c.lowerReplay.narrowFacts.cert = LowerNarrowMask.computeNarrowFacts c.lowerReplay.target)
    (progId : Pubkey) (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch
      c.lowerReplay.monoProg c.lowerReplay.rodata)
    {x : Input} {s post : SvmState} {rc : UInt64}
    (hContract : RuntimeInputContract x s) (hIn : CursorRuntimeInput c x)
    (hSrc : CursorSourceObligations c.cursorBundle c.lowerReplay.ctx (abiObservationInput x))
    (hRun : SolanaM.runEntry (dispatch x.ptr) s = (rc, post)) :
    CheckedCursorMachineOutcome (c.toCheckedArtifact hRegFacts hNarrowFacts) x rc post := by
  obtain ⟨art, a, hArtEq, hBytes, hSz, hSha, hBind, _, _, hRef⟩ :=
    fullCursorReplay_to_checkedArtifact c hRegFacts hNarrowFacts progId dispatch hSource
  obtain ⟨_, _, _, z, hHalts, hRc, hHost, hMem, hNoTrap, hDet⟩ := hRef x s post rc hContract hIn hSrc hRun
  exact ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hHost, hMem, hNoTrap, hDet⟩

/-- Direct-ABI `Chain`-step lift directly from `FullReplayCertificate`. -/
theorem fullReplay_chain_step (c : FullReplayCertificate) (ch : Chain) (progId : Pubkey)
    (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch
      c.lowerReplay.monoProg c.lowerReplay.rodata)
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    {x : Input} {post : SvmState}
    (hContract : RuntimeInputContract x
      (serializeTxWithCpiSp ch metas signers ix progId cpi sbpfInitStackSp))
    (hSp : x.initStackSp = sbpfInitStackSp) (hPriv : x.privateRegion = spillRegion c x)
    (hRodata : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata)
    (hBelow : x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate (spillRegion c x) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler)
    (hLower : CertifiedEndToEnd.LowerEvidence.RefinementConditions
      c.toLowerEvidence c.lowerReplay.target (abiObservationInput x))
    (hOk : dispatch ACC_MEM_LO
      (serializeTxWithCpiSp ch metas signers ix progId cpi sbpfInitStackSp) = .ok () post)
    (hFit : CommitSlotsInAccMem ch metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfExec c.toCheckedArtifact x a z ∧ z.finalHost = post.toMeta ∧
      commitTx ch metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp ch progId dispatch metas signers ix cpi sbpfInitStackSp := by
  have hRun : SolanaM.runEntry (dispatch x.ptr)
      (serializeTxWithCpiSp ch metas signers ix progId cpi sbpfInitStackSp) = (0, post) := by
    rw [hContract.ptrEq]
    exact runEntry_ok_iff.mpr hOk
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hHost, hMem, hNoTrap, hDet⟩ :=
    checkedArtifact_halts_of_spec c progId dispatch hSource hContract hSp hPriv hRodata hBelow hCpiPriv
      hLower hRun
  refine ⟨a, z, ⟨hBytes, hSz, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩, hHost, ?_⟩
  rw [hMem.commitTx_eq hFit]
  simp only [executeChainTxnWithCpiSp, hOk]

/-- Cursor-scratch `Chain`-step lift directly from `FullCursorReplayCertificate`
    (facts-as-data, ZERO `computeRegFacts` or `computeNarrowFacts` required!). -/
theorem fullCursorReplay_chain_step (c : FullCursorReplayCertificate) (ch : Chain)
    (progId : Pubkey) (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch
      c.lowerReplay.monoProg c.lowerReplay.rodata)
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    {x : Input} {post : SvmState}
    (hIn : CursorRuntimeInput c x) (hContract : RuntimeInputContract x
      (serializeTxWithCpiSp ch metas signers ix progId cpi sbpfInitStackSp))
    (hSrc : CursorSourceObligations c.cursorBundle c.lowerReplay.ctx (abiObservationInput x))
    (hOk : dispatch ACC_MEM_LO
      (serializeTxWithCpiSp ch metas signers ix progId cpi sbpfInitStackSp) = .ok () post)
    (hFit : CommitSlotsInAccMem ch metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = c.elfBytes ∧ a.elfBytes.size = c.expectedSize ∧ a.sha256Hex = c.expectedSha256Hex ∧
      ArtifactBinding a c.machineReplay.whole c.optReplay.optProg.rodata ∧
      MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx ch metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp ch progId dispatch metas signers ix cpi sbpfInitStackSp ∧
      (∀ n, (machineRun c.machineReplay.whole c.optReplay.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x other → other = z) := by
  have hRun : SolanaM.runEntry (dispatch x.ptr)
      (serializeTxWithCpiSp ch metas signers ix progId cpi sbpfInitStackSp) = (0, post) := by
    rw [hContract.ptrEq]
    exact runEntry_ok_iff.mpr hOk
  obtain ⟨z, hHalts, hRc, _, hMem, hNoTrap, hDet⟩ :=
    c.machineHalts_of_runEntry (fun _ _ h => h) (fun _ _ h => runtimeInputContract_abiObservation h)
      dispatch hSource hContract hIn hSrc hRun
  refine ⟨⟨c.elfBytes, c.expectedSha256Hex, c.elfReplay.textChunk.bytes⟩, z, rfl, c.hSize, rfl,
    c.toArtifactBinding, hHalts, hRc, ?_, hNoTrap, hDet⟩
  have hMemEq : ∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → (machineSvmState z).mem addr = post.mem addr := hMem
  rw [AccMemEq.commitTx_eq hMemEq hFit]
  simp only [executeChainTxnWithCpiSp, hOk]

/-- Backward soundness shape of a cursor-scratch leaf: a succeeding `dispatch` is a succeeding entrypoint, the
    checked ELF halts with code `0` in an agreeing state, and the handler-level fact `P` holds. -/
theorem cursor_sound {sz hex} (art : CheckedArtifact sz hex) {dispatch : Ptr → SolanaM Unit}
    {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState} {P : Prop}
    (obs : CheckedCursorRuntimeObligations art dispatch lowerPriv x s)
    (hOk : dispatch x.ptr s = .ok () post) (hP : P) :
    SolanaM.runEntry (dispatch x.ptr) s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧ P :=
  ⟨runEntry_ok_iff.mpr hOk, checked_cursor_refines_dispatch_ok art obs hOk, hP⟩

/-- A handler fact travels with both the successful source entry and the checked machine result. -/
abbrev HandlerGuarantee {sz hex dispatch lowerPriv x s} {art : CheckedArtifact sz hex}
    (entry : Ptr → SvmState → UInt64 × SvmState) (_obs : CheckedCursorRuntimeObligations art dispatch lowerPriv x s)
    (post : SvmState) {P : Prop} (_fact : P) : Prop :=
  entry x.ptr s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post ∧ P

theorem HandlerGuarantee.of_dispatch {sz hex dispatch lowerPriv x s post} {art : CheckedArtifact sz hex}
    {obs : CheckedCursorRuntimeObligations art dispatch lowerPriv x s} {P : Prop} {fact : P}
    (ok : dispatch x.ptr s = .ok () post) :
    HandlerGuarantee (fun input => SolanaM.runEntry (dispatch input)) obs post fact :=
  cursor_sound art obs ok fact

/-- Statement of the cursor-scratch `Chain` commit lift of a leaf: every succeeding `dispatch` transaction
    serialized at `initSp` is committed by a halting, fault-free, deterministic run of the checked ELF
    (proved for every `art` and `dispatch` by `lift_chain_txn_cursor_to_checked_elf`). -/
abbrev CursorChainCommit {sz hex} (art : CheckedArtifact sz hex) (dispatch : Ptr → SolanaM Unit) : Prop :=
  ∀ {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64} {x : Input}
    {post : SvmState}, x.ptr = ACC_MEM_LO →
    CheckedCursorRuntimeObligations art dispatch lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp) →
    dispatch ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post →
    CommitSlotsInAccMem c metas signers post →
    CheckedChainCommitOutcome art c progId dispatch metas signers ix cpi initSp x

/-- Statement of the full replay-certificate `Chain` commit lift of a cursor-scratch leaf, directly from a
    `FullCursorReplayCertificate` pinned to `(sz, hex)` and `SourceCorrespondenceOn RuntimeInputContract`
    (zero `Lean.Environment`, zero `StrictElfArtifact`, zero manual `RuntimeAdmissibility`). -/
abbrev CursorReplayChainCommit (cert : FullCursorReplayCertificate) (dispatch : Entrypoint) (sz : Nat)
    (hex : String) : Prop :=
  cert.expectedSize = sz → cert.expectedSha256Hex = hex →
  SourceCorrespondenceOn RuntimeInputContract dispatch cert.lowerReplay.monoProg cert.lowerReplay.rodata →
  ∀ {c : Chain} {progId : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {cpi : VerifyCpiHandler} {x : Input} {post : SvmState},
    CursorRuntimeInput cert x → RuntimeInputContract x
      (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) →
    CursorSourceObligations cert.cursorBundle cert.lowerReplay.ctx (abiObservationInput x) →
    dispatch ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) = .ok () post →
    CommitSlotsInAccMem c metas signers post →
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = cert.elfBytes ∧ a.elfBytes.size = sz ∧ a.sha256Hex = hex ∧
      ArtifactBinding a cert.machineReplay.whole cert.optReplay.optProg.rodata ∧
      MachineHalts cert.machineReplay.whole cert.optReplay.optProg.rodata x z ∧ z.retCode = 0 ∧
      commitTx c metas signers (machineSvmState z) =
        executeChainTxnWithCpiSp c progId dispatch metas signers ix cpi sbpfInitStackSp ∧
      (∀ n, (machineRun cert.machineReplay.whole cert.optReplay.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts cert.machineReplay.whole cert.optReplay.optProg.rodata x other → other = z)

/-- Every cursor-scratch replay certificate of the pinned size and digest satisfies `CursorReplayChainCommit`. -/
theorem fullCursorReplay_chain_commit (cert : FullCursorReplayCertificate) (dispatch : Entrypoint)
    {sz : Nat} {hex : String} : CursorReplayChainCommit cert dispatch sz hex := by
  intro hSz hHex hSource c progId metas signers ix cpi x post hIn hc hSrc hOk hFit
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    fullCursorReplay_chain_step cert c progId dispatch hSource hIn hc hSrc hOk hFit
  exact ⟨a, z, hBytes, hSzE.trans hSz, hSha.trans hHex, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩

/-- Specialize a cursor target once. The dispatcher must reduce to this exact row table.
    A dense upper bound is optional because some programs have reserved interior opcodes. -/
scoped syntax "checked_dispatch " ident " for " ident " with " ident " else " ident
    " cursor_replay " ident " at " ident ident (" reject_from " num " as " ident)? : command
macro_rules
| `(checked_dispatch $eq for $program with $rows else $bad
     cursor_replay $replay at $sz $digest $[reject_from $bound as $reject]?) => do
  let route ← `(theorem $eq : Dispatches $program $rows $bad := @dispatchRows_eq $rows $bad)
  let commit ← `(theorem $replay (cert : FullCursorReplayCertificate) :
    CursorReplayChainCommit cert $program $sz $digest := fullCursorReplay_chain_commit cert _)
  if let (some n, some name) := (bound, reject) then
    let err ← `(theorem $name (art : CheckedArtifact $sz $digest) : RejectsFrom art $program $bad $n :=
      Dispatches.rejectsFrom $eq (by decide) (by decide))
    return Lean.mkNullNode #[route, commit, err]
  return Lean.mkNullNode #[route, commit]

/-- Chain two successful runs when the second instruction ignores the first result. -/
theorem seq_ok {α β : Type} {m : SolanaM α} {f : SolanaM β} {v : α} {r : β} {s u t : SvmState}
    (h : m s = .ok v u) (next : f u = .ok r t) : (m >>= fun _ => f) s = .ok r t :=
  (bind_ok (f := fun _ => f) h).trans next

end LeanSVM.Verify.CheckedDispatch
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CheckedDispatch."
