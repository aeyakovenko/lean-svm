import LeanSVM.Verify.TransactionDsl
import LeanSVM.Verify.QueryTrailingDecode

/-!
# An entry that succeeds got its accounts

`Prefix.of_ok`: if an entry that reads `n` declared accounts succeeds, the instruction has at least `n` accounts and
the first `n` are distinct. The accounts after them do not matter.
-/

namespace LeanSVM.Verify.HandlerContract.StrictInput
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler ConstructiveChainAuto TxForward TxCommitFrame

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- An entry that succeeds got its `n` declared accounts, and they are distinct. -/
theorem Prefix.of_ok {n : Nat} {α' : Type} (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix)
    {st post : SvmState} (same : st.mem = (serializeTx c ms sg ix pid).mem) (fits : n < 2 ^ 64) {value : α'}
    {rest : Query.Cursor (Fin n) → SolanaM α'}
    (run : withPrefixTrailing n ACC_MEM_LO dupErr rest st = .ok value post) :
    ∃ _ : n ≤ ms.length, Prefix n c ms sg ix pid := by
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  have count : n ≤ ms.length := by
    refine Classical.byContradiction fun few => ?_
    have small : decide (st.readU64 ACC_MEM_LO ≥ UInt64.ofNat n) = false := by
      refine decide_eq_false fun enough => ?_
      have le := UInt64.le_iff_toNat_le.mp enough
      have length := bounds.1
      rw [valid.numAccsEq, txAccSpecs_length, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (by omega)] at le
      exact few le
    unfold withPrefixTrailing Input.numAccounts rawLoadU64 at run
    simp only [Bind.bind, SolanaM.bind, SolanaM.require, small, Bool.false_eq_true, ↓reduceIte] at run
    cases run
  have unique : ((ms.take n).map TxAccMeta.key).Nodup := by
    refine Classical.byContradiction fun alias => ?_
    have le : n ≤ (txAccSpecs c ms sg).length := by rwa [txAccSpecs_length]
    obtain ⟨hNum, hReq, hFirst⟩ := parsePrefix_head n valid le
    unfold withPrefixTrailing at run
    rw [CheckedDispatch.bind_ok hNum, hReq, pure_bind, hFirst, DslGenericEntry.parseSlotsFlat_eq_parseSlotsStrict,
      bind_error (parseSlotsStrict_reject_alias n dupErr valid alias count)] at run
    cases run
  exact ⟨count, bounds, unique⟩

end LeanSVM.Verify.HandlerContract.StrictInput

