import LeanSVM.Verify.HandlerGuard
import LeanSVM.Verify.HandlerCertified

/-! Alias rejection for programs that require distinct keys in a prefix of the
account list. The suffix is unrestricted, including repeated keys. -/
namespace LeanSVM.Verify.HandlerContract.StrictInput
open CheckedDispatch CertifiedProgramAuto

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {n : Nat} {s : SvmState} {α β : Type} {specs : List SerializedAccSpec} {len : UInt64}

/-- This is a property of the requested account keys, independent of serialization. -/
def Aliased (n : Nat) (ms : List TxAccMeta) : Prop := ¬ ((ms.take n).map TxAccMeta.key).Nodup

/-- Require a distinct prefix and preserve the exact flags and aliases in the remaining accounts. -/
structure Prefix (n : Nat) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) : Prop where
  bounds : AgaveTxBounds c ms sg ix
  unique : ((ms.take n).map TxAccMeta.key).Nodup

namespace Prefix
open ConstructiveChainAuto

theorem ofLocal (n : Nat) (S : LocalTxSetup c ms sg ix pid) : Prefix n c ms sg ix pid :=
  ⟨S.bounds, by rw [List.map_take]
                exact S.keys.take⟩

abbrev slots (S : Prefix n c ms sg ix pid) := canonical S.bounds pid

theorem full (S : Prefix n c ms sg ix pid) (j : Fin ms.length) (hj : j.val < n) :
    S.slots.nonDup j = true := by
  have nd := txAccSpecs_prefix_nonDup c ms sg S.unique j.isLt hj
  simp only [slots, canonical, nd, Bool.not_false]

theorem facts (S : Prefix n c ms sg ix pid) (j : Nat) (hj : j < ms.length) (lt : j < n) :
    SlotFacts S.slots j hj :=
  slotFacts S.slots hj (S.full _ lt)

theorem room (S : Prefix n c ms sg ix pid) {k : Nat} (h : k ≤ STACK_MEM_HI.toNat) :
    MathSpecs.StackRoom S.slots.sPre k := ⟨h, Nat.le_refl _⟩

theorem dirty (S : LocalTxSetup c ms sg ix pid) {ids : List (Fin ms.length)} :
    ∀ p, TxCommitFrame.dirtyData (ofLocal n S).slots ids p → TxCommitFrame.dirtyData S.slots ids p := by
  rintro p ⟨i, mem, _, hit⟩
  exact ⟨i, mem, S.nonDup i, hit⟩

end Prefix

private def guards (specs : List SerializedAccSpec) (err : UInt64) (next : SolanaM α) :
    List Nat → SolanaM α
  | [] => next
  | i :: rest => AccountView.requireNonDup (accPtr ACC_MEM_LO specs i) err >>= fun _ =>
      guards specs err next rest

theorem bind_error {m : SolanaM α} {e : UInt64} {f : α → SolanaM β}
    (fail : m s = .err e s) : (m >>= f) s = .err e s := by
  simp only [Bind.bind, SolanaM.bind, fail]

private theorem guards_fail (specs : List SerializedAccSpec) (err : UInt64) (next : SolanaM α) (is : List Nat)
    (stub : ¬ ∀ i ∈ is, s.mem (accPtr ACC_MEM_LO specs i) = ABI.nonDupMarker) :
    guards specs err next is s = .err err s := by
  induction is with
  | nil => exact absurd (by simp) stub
  | cons i rest ih =>
    rw [guards]
    by_cases hi : s.mem (accPtr ACC_MEM_LO specs i) = ABI.nonDupMarker
    · rw [bind_ok ((AccountView.requireNonDup_ok_iff _ err s s).mpr ⟨hi, rfl⟩)]
      exact ih fun h => stub (List.forall_mem_cons.mpr ⟨hi, h⟩)
    exact bind_error (requireNonDup_rejects_dup_preserves_state _ _ _ hi)

private theorem reject (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) len)
    (alias : Aliased n ms) (err : UInt64) (next : SolanaM α) :
    guards (txAccSpecs c ms sg) err next (List.range n) s = .err err s := by
  apply guards_fail
  intro all
  apply alias
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj lt
  simp only [List.length_map, List.length_take] at hi hj
  have full (k : Nat) (h : k < n ∧ k < ms.length) :=
    nonDup_of_marker_on_validInput hv (k := k) (by simpa only [txAccSpecs_length] using h.2)
      (all _ (List.mem_range.mpr h.1))
  rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take]
  exact txAccSpecs_nonDup_key_ne c ms sg (i := i) (j := j) (by omega) (by omega) (Nat.ne_of_lt lt)
    (full i (by omega)) (full j (by omega))

theorem pair (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) len)
    (alias : Aliased 2 ms) (count : 2 ≤ ms.length) (err : UInt64) :
    Input.parseStrict2 ACC_MEM_LO err s = .err err s := by
  have size : 2 ≤ (txAccSpecs c ms sg).length := by simpa only [txAccSpecs_length] using count
  unfold Input.parseStrict2
  rw [bind_ok (hv.parse2_valid size)]
  exact reject hv alias err (pure (_, _, _, _))

theorem four (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) len)
    (alias : Aliased 4 ms) (count : 4 ≤ ms.length) (err : UInt64) :
    Input.parseStrict4 ACC_MEM_LO err s = .err err s := by
  have size : 4 ≤ (txAccSpecs c ms sg).length := by simpa only [txAccSpecs_length] using count
  unfold Input.parseStrict4
  rw [bind_ok (hv.parse4_valid size)]
  exact reject hv alias err (pure (_, _, _, _, _, _))

theorem opcode (bounds : AgaveTxBounds c ms sg ix) {op : UInt8} (tag : byteArrayRead ix 0 = op)
    (nz : op ≠ 0) (pid : Pubkey) (sp : UInt64) :
    OpcodeInput op ACC_MEM_LO (serializeTxSp c ms sg ix pid sp) := by
  have size : 0 < ix.size := Decidable.byContradiction fun h => nz (tag.symm.trans (dite_eq_right h))
  have hv := Contract.stack_input sp (bounds.valid_input pid)
  have byte := serializeTx_ix_byte c ms sg ix pid bounds.2.2 size
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at byte
  refine ⟨_, _, _, _, hv.parseIxOnly_valid, ?_, byte.trans tag⟩
  change 1 ≤ (UInt64.ofNat ix.size).toNat
  have bound := bounds.2.2
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact size

/-- A parser rejection leaves even the transient state untouched. -/
def Rejects (prog : Ptr → SolanaM Unit) (c : Chain) (scope : Scope) (ix : ByteArray) (code : UInt64) : Prop :=
  ∀ sp, let st := serializeTxSp c scope.metas scope.signers ix scope.program sp
        prog ACC_MEM_LO st = .err code st

variable {prog : Ptr → SolanaM Unit} {scope : Scope} {code : UInt64}

theorem Rejects.rollback (reject : Rejects prog c scope ix code) :
    executeChainTxn c scope.program prog scope.metas scope.signers ix = c := by
  have run : prog ACC_MEM_LO (serializeTx c scope.metas scope.signers ix scope.program) =
      .err code (serializeTx c scope.metas scope.signers ix scope.program) := reject STACK_MEM_HI
  simp only [executeChainTxn, run]

open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.CertifiedAdmissibility in
theorem Rejects.checked {sz hex} {art : CheckedArtifact sz hex} {lowerPriv : Input → Ptr → Prop}
    {x : Input} {sp : UInt64} (reject : Rejects prog c scope ix code) (nz : code ≠ 0) (ptr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art prog lowerPriv x
      (serializeTxSp c scope.metas scope.signers ix scope.program sp)) :
    CheckedCursorMachineOutcome art x code (serializeTxSp c scope.metas scope.signers ix scope.program sp) :=
  (checked_cursor_refines_err_nonzero art obs (ptr.symm ▸ reject sp) nz).1

end LeanSVM.Verify.HandlerContract.StrictInput
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerContract.StrictInput."
