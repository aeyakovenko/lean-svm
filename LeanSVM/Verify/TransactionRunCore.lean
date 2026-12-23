import LeanSVM.Verify.DslCreateRecordChain
import LeanSVM.Verify.TransactionStepCpi

/-!
# From `executeChainTxn` to the transaction model

`executeChainTxn` commits with `commitTx`, which removes a writable account without lamports; a step of the model
commits with `commitIx` and removes them at the end of the transaction (`reapZeroLamportAccounts`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- On a writable account `commitTx` is `commitIx` followed by the removal of an account without lamports. -/
theorem commitTx_writable_eq (post : SvmState) {k : Pubkey} (writable : metaIsWritable ms k = true) :
    (commitTx c ms sg post).accts k = (reapZeroLamportAccounts (commitIx c ms sg post)).accts k := by
  obtain ⟨j, hj, key, nodup, now⟩ := commitTx_writable_slot c ms sg post writable
  obtain ⟨j', hj', key', nodup', now'⟩ := DslCreateRecord.commitIx_writable_slot c ms sg post writable
  obtain rfl : j = j' := Classical.byContradiction fun ne =>
    txAccSpecs_nonDup_key_ne c ms sg hj hj' ne nodup nodup' (key.trans key'.symm)
  refine now.trans ?_
  simp only [reapZeroLamportAccounts, now']

/-- A call of `executeChainTxn` whose entry point succeeds is a run of the model with `defaultCpiHandler`, and the
chain it returns differs from that of the model only in that writable accounts without lamports are gone. -/
theorem executeChainTxn_ran {entry : Ptr → SolanaM Unit} {post : SvmState}
    (ok : entry ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    RanWith defaultCpiHandler entry c ms sg ix pid (commitIx c ms sg post) post.cpiCalls ∧
      (∀ k, metaIsWritable ms k = true → (executeChainTxn c pid entry ms sg ix).accts k =
        (reapZeroLamportAccounts (commitIx c ms sg post)).accts k) ∧
      (∀ k, metaIsWritable ms k = false → (executeChainTxn c pid entry ms sg ix).accts k = c.accts k) ∧
      (executeChainTxn c pid entry ms sg ix).slot = c.slot := by
  have done : executeChainTxn c pid entry ms sg ix = commitTx c ms sg post := by
    simp only [executeChainTxn, ok]
  rw [done]
  refine ⟨⟨_, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, defaultCpiHandler_satisfies_cpiPolicyNested _,
    unlinked_nil, ok, rfl, rfl⟩, fun k writable => commitTx_writable_eq post writable,
    fun k readOnly => commitTx_not_writable_eq c ms sg post readOnly, rfl⟩

end LeanSVM.Verify
