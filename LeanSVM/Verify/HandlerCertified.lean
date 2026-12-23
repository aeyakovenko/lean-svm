import LeanSVM.Verify.HandlerClose
import LeanSVM.Verify.CheckedDispatch

/-! Transport a validated contract through either checked ABI.
    Artifact validation, admissibility and stack agreement are separate obligations. -/
namespace LeanSVM.Verify.HandlerContract.Contract
open LeanSVM.Compiler LowerObservation LowerSemantics ProgramMachine CertifiedElf
open CertifiedAdmissibility CheckedDispatch CheckedProgramAuto CertifiedProgramAuto

variable {a : Contract} {s : Scope} {c : Chain} {ix : ByteArray} {pda : Pubkey → Pubkey → Prop}

/-- Accounts that do not grow need no more memory at commit than they had at the start. -/
theorem commit_bounds_to {after : AccountDb} {t : SvmState} (bounds : AgaveTxBounds c s.metas s.signers ix)
    (size : NoLonger after c.acctOrEmpty) (bytes : Encodes c s after t) :
    CommitSlotsInAccMem c s.metas s.signers t := by
  intro i m spec metaAt specAt wr nd
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp metaAt
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp specAt
  have span := serializeTx_slot_info c _ _ ix s.program bounds hi nd
  have len := congrArg (fun r : ChainAcct => r.data.size) (bytes i hi wr nd)
  simp only [readChainAcctFromSlot, readByteArray_size] at len
  refine ⟨span.1, ?_⟩
  rw [len]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (size _) _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) span.2.1)

/-- Fixed-size field and balance effects cannot increase the memory needed by commit. -/
theorem noLonger_apply (a : Contract) (db : AccountDb) : NoLonger (a.apply db) db := fun k =>
  Nat.le_of_eq (a.metadata db k).2.2.2

theorem commit_bounds {t : SvmState} (bounds : AgaveTxBounds c s.metas s.signers ix)
    (bytes : Encodes c s (a.apply c.acctOrEmpty) t) : CommitSlotsInAccMem c s.metas s.signers t :=
  commit_bounds_to bounds (a.noLonger_apply _) bytes

/-- Commit the machine's account memory only on a zero return. A nonzero
    return discards every write, even if the handler changed memory before failing. -/
def machineAccounts (c : Chain) (s : Scope) (z : Output) : Pubkey → Option ChainAcct :=
  if z.retCode == 0 then (commitTx c s.metas s.signers (machineSvmState z)).accts else c.accts

/-- Deterministic, trap-free execution of the bound binary, with the same success bit
    and the same persistent accounts as the functional contract. -/
def CheckedResult {sz hex} (art : CheckedArtifact sz hex) (x : Input)
    (a : Contract) (pda : Pubkey → Pubkey → Prop) (s : Scope) (c : Chain) : Prop :=
  ∃ (load : LoadedArtifact) (z : Output),
    load.elfBytes = art.result.elfBytes ∧ load.elfBytes.size = sz ∧ load.sha256Hex = hex ∧
    ArtifactBinding load art.result.insns art.result.optProg.rodata ∧
    MachineHalts art.result.insns art.result.optProg.rodata x z ∧
    (∀ n, (machineRun art.result.insns art.result.optProg.rodata n (initState x)).status ≠ .trapped) ∧
    (∀ other, MachineHalts art.result.insns art.result.optProg.rodata x other → other = z) ∧
    a.Outcome pda s c (z.retCode == 0) (machineAccounts c s z)

/-- Both checked ABIs, both outcomes. Validation is at the actual serialized entry
    stack. Error normalization in the checked dispatcher includes a source error of zero. -/
theorem ValidatesTo.checked_result {sz hex} (art : CheckedArtifact sz hex)
    {prog : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop} {x : Input} {entry : SvmState}
    (obs : CheckedCursorRuntimeObligations art prog lowerPriv x entry ∨
      DirectRuntimeObligations art prog lowerPriv x entry)
    (bounds : AgaveTxBounds c s.metas s.signers ix)
    {after : AccountDb} (same : a.Enabled pda s c.acctOrEmpty → SameLive after (a.apply c.acctOrEmpty))
    (size : NoLonger after c.acctOrEmpty)
    (valid : a.ValidatesTo after pda s c (prog x.ptr entry)) : CheckedResult art x a pda s c := by
  generalize run : prog x.ptr entry = result at valid
  cases valid with
  | @ok t enabled bytes =>
    have proof : ∃ rel, CheckedOutcomeCore art rel x 0 t :=
      obs.elim (fun h => ⟨_, checked_cursor_refines_dispatch_ok art h run⟩)
        (fun h => ⟨_, checked_refines_dispatch_ok art h run⟩)
    obtain ⟨_, l, z, h, n, d, b, halt, rc, _, mem, safe, det⟩ := proof
    refine ⟨l, z, h, n, d, b, halt, safe, det, iff_of_true (by simp [rc]) enabled, ?_⟩
    simp only [machineAccounts, rc, BEq.rfl, ite_true]
    rw [mem.commitTx_eq (commit_bounds_to bounds size bytes), commit_eq_to (same enabled) bytes]
  | @err e t disabled =>
    let code := if e == 0 then Err.customBase else e
    have proof : ∃ rel, CheckedOutcomeCore art rel x code t ∧ code ≠ 0 :=
      obs.elim (fun h => ⟨_, checked_cursor_refines_dispatch_err art h run⟩)
        (fun h => ⟨_, checked_refines_dispatch_err art h run⟩)
    obtain ⟨_, ⟨l, z, h, n, d, b, halt, rc, _, _, safe, det⟩, nz⟩ := proof
    refine ⟨l, z, h, n, d, b, halt, safe, det, ?_⟩
    simp [Outcome, machineAccounts, rc, nz, disabled]

/-- `ValidatesTo.checked_result` for accounts that are what the contract computes. -/
theorem Validates.checked_result {sz hex} (art : CheckedArtifact sz hex)
    {prog : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop} {x : Input} {entry : SvmState}
    (obs : CheckedCursorRuntimeObligations art prog lowerPriv x entry ∨
      DirectRuntimeObligations art prog lowerPriv x entry)
    (bounds : AgaveTxBounds c s.metas s.signers ix)
    (valid : a.Validates pda s c (prog x.ptr entry)) : CheckedResult art x a pda s c :=
  (validatesTo_apply.mpr valid).checked_result art obs bounds (fun _ _ => .inl rfl) (a.noLonger_apply _)

/-- Validate at the actual admissible entry state, including its stack pointer. Both
    checked ABIs preserve all account memory, even when host observations differ. -/
theorem Validates.checked {sz hex} (art : CheckedArtifact sz hex)
    {prog : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop} {x : Input} {entry : SvmState}
    (obs : CheckedCursorRuntimeObligations art prog lowerPriv x entry ∨
      DirectRuntimeObligations art prog lowerPriv x entry)
    (bounds : AgaveTxBounds c s.metas s.signers ix)
    (valid : a.Validates pda s c (prog x.ptr entry)) (enabled : a.Enabled pda s c.acctOrEmpty) :
    ∃ load z, CheckedElfExec art x load z ∧
      (commitTx c s.metas s.signers (machineSvmState z)).accts = a.commit s c := by
  obtain ⟨l, z, h, n, d, b, halt, safe, det, en, result⟩ := valid.checked_result art obs bounds
  have rc := en.mpr enabled
  refine ⟨l, z, ⟨h, n, d, b, halt, beq_iff_eq.mp rc, safe, det⟩, ?_⟩
  simpa only [machineAccounts, rc, ite_true] using result

/-- Every halting execution has the success bit and committed database predicted by any
    other validation of this contract, including a run at the canonical stack pointer. -/
theorem CheckedResult.agrees {sz hex} {art : CheckedArtifact sz hex} {x : Input} {success accounts}
    (checked : CheckedResult art x a pda s c) (model : a.Outcome pda s c success accounts)
    {z : Output} (halt : MachineHalts art.result.insns art.result.optProg.rodata x z) :
    (z.retCode == 0) = success ∧ machineAccounts c s z = accounts := by
  obtain ⟨_, out, _, _, _, _, _, _, det, actual⟩ := checked
  cases det z halt
  have eq := Bool.eq_iff_iff.mpr (actual.1.trans model.1.symm)
  exact ⟨eq, actual.2.trans (by rw [eq, ← model.2])⟩

/-- The enabled functional step determines the exact database written by the machine.
    This statement requires runtime evidence for the input, but no handler success,
    post-state, account bounds on output or separate handler-to-dispatch routing proof. -/
theorem Validates.checked_cursor {sz hex} (art : CheckedArtifact sz hex)
    {prog : Ptr → SolanaM Unit} {lowerPriv : Input → Ptr → Prop} {x : Input}
    {sp : UInt64} {cpi : VerifyCpiHandler} (ptr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art prog lowerPriv x
      (serializeTxWithCpiSp c s.metas s.signers ix s.program cpi sp))
    (stack : StackSpAccAgreement prog ACC_MEM_LO (serializeTxWithCpi c s.metas s.signers ix s.program cpi)
      (serializeTxWithCpiSp c s.metas s.signers ix s.program cpi sp))
    (bounds : AgaveTxBounds c s.metas s.signers ix)
    (valid : a.Validates pda s c (prog ACC_MEM_LO (serializeTxWithCpi c s.metas s.signers ix s.program cpi)))
    (enabled : a.Enabled pda s c.acctOrEmpty) :
    ∃ load z, CheckedElfExec art x load z ∧
      (commitTx c s.metas s.signers (machineSvmState z)).accts = a.commit s c := by
  obtain ⟨t, run, bytes⟩ := valid.success enabled
  obtain ⟨load, z, elf, len, digest, binding, halts, rc, result, safe, det⟩ :=
    lift_chain_txn_canon_cursor_to_checked_elf art ptr obs run stack (commit_bounds bounds bytes)
  refine ⟨load, z, ⟨elf, len, digest, binding, halts, rc, safe, det⟩, ?_⟩
  rw [result]
  simpa only [executeChainTxnWithCpi, run] using commit_eq bytes

end LeanSVM.Verify.HandlerContract.Contract
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerContract.Contract."
