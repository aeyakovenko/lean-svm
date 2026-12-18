import LeanSVM.Verify.HandlerContract
import LeanSVM.Verify.CheckedDispatch

/-! Transport a validated contract through either checked ABI.
    Artifact validation, admissibility and stack agreement are separate obligations. -/
namespace LeanSVM.Verify.HandlerContract.Contract
open LeanSVM.Compiler LowerObservation LowerSemantics ProgramMachine CertifiedElf
open CertifiedAdmissibility CheckedDispatch CheckedProgramAuto CertifiedProgramAuto

variable {a : Contract} {s : Scope} {c : Chain} {ix : ByteArray} {pda : Pubkey → Pubkey → Prop}

/-- Fixed-size field and balance effects cannot increase the memory needed by commit. -/
theorem commit_bounds {t : SvmState} (bounds : AgaveTxBounds c s.metas s.signers ix)
    (bytes : Encodes c s (a.apply c.acctOrEmpty) t) : CommitSlotsInAccMem c s.metas s.signers t := by
  intro i m spec metaAt specAt wr nd
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp metaAt
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp specAt
  have span := serializeTx_slot_info c _ _ ix s.program bounds hi nd
  have size := congrArg (fun r : ChainAcct => r.data.size) (bytes i hi wr nd)
  have len := size.trans (a.metadata _ _).2.2.2
  simp only [readChainAcctFromSlot, readByteArray_size] at len
  refine ⟨span.1, ?_⟩
  rw [len]
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) span.2.1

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
  obtain ⟨t, run, bytes⟩ := valid.success enabled
  have outcome : ∃ rel, CheckedOutcomeCore art rel x 0 t :=
    obs.elim (fun cursor => ⟨_, checked_cursor_refines_dispatch_ok art cursor run⟩)
      (fun direct => ⟨_, checked_refines_dispatch_ok art direct run⟩)
  obtain ⟨_, l, z, h, n, d, b, halt, rc, _, mem, safe, det⟩ := outcome
  refine ⟨l, z, ⟨h, n, d, b, halt, rc, safe, det⟩, ?_⟩
  rw [mem.commitTx_eq (commit_bounds bounds bytes), commit_eq bytes]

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
