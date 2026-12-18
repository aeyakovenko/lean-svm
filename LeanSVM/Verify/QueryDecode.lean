import LeanSVM.Verify.Query
import LeanSVM.Verify.HandlerGuard

namespace LeanSVM.Verify.Query
open ConstructiveChainAuto HandlerContract TxForward AccountView

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {ι : Type} {l : Nat}

def inputs (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (index : ι → Fin ms.length) : Inputs ι :=
  let key := fun i => ms[(index i).val].key
  ⟨key, fun i => c.acctOrEmpty (key i), fun i => metaIsWritable ms (key i), fun i => decide (key i ∈ sg), ix, pid⟩

def cursor (S : LocalTxSetup c ms sg ix pid) (index : ι → Fin ms.length) : Cursor ι :=
  ⟨fun i => S.slots.slotPtr (index i), TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩

/-- The concrete transaction serializer implements every query primitive, even on
empty or undersized accounts, at every initial stack pointer. -/
theorem decode (S : LocalTxSetup c ms sg ix pid) (index : ι → Fin ms.length) (sp : UInt64) (len : l ≤ ix.size) :
    Decodes l (inputs c ms sg ix pid index) (cursor S index) { S.slots.sPre with stackSp := sp } := by
  let b := S.slots
  have fact (i : ι) := S.facts (index i) (index i).isLt
  have mem (i : ι) (k : Nat) (hk : k < ABI.maxPermittedDataIncrease.toNat) :
      byteArrayRead (b.acct (index i)).data k = b.sPre.mem (b.dataPtr (index i) + UInt64.ofNat k) :=
    (serializeTx_data_byte_padded c ms sg ix pid b.hB.2.1 b.hB.2.2 (index i).isLt
      (b.hNonDup (index i) rfl) (Nat.lt_of_lt_of_le hk (Nat.le_add_left _ _))).symm
  have span (i : ι) : SpanValid (b.dataPtr (index i)) ABI.maxPermittedDataIncrease := by
    have fit := (fact i).fits
    refine ⟨(fact i).dataSpan.1, ?_⟩
    change (S.slots.slotPtr (index i) + ABI.accDataOffset).toNat + _ < _
    have off : ABI.accDataOffset.toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [Contract.stackKey]
    cases k with
    | program => exact b.lift_progId
    | account i => exact (fact i).key
    | owner i => exact (fact i).owner
    | field i o h => exact (rb_pubkey_of_mem (mem i) (span i) h).symm
  · intro i
    rw [(fwd_isWritable ..).run, Contract.stack8]
    congr 1
    exact Bool.eq_iff_iff.mpr (bne_iff_ne.trans (fact i).writable)
  · intro i
    rw [(fwd_isSigner ..).run, Contract.stack8]
    congr 1
    exact Bool.eq_iff_iff.mpr (bne_iff_ne.trans ((fact i).signer.trans (iff_of_eq decide_eq_true_eq).symm))
  · intro i
    rw [(fwd_dataLen ..).run, Contract.stack64]
    exact congrArg (fun v => SvmStep.ok v _) (fact i).dataLen
  · intro i o h
    rw [(fwd_loadU8 ..).run, Contract.stack8]
    exact congrArg (fun v => SvmStep.ok v _) (rb_u8_of_mem (mem i) h).symm
  · intro i o h
    rw [(fwd_loadU32 ..).run, Contract.stack32]
    exact congrArg (fun v => SvmStep.ok v _) (rb_u32_of_mem (mem i) (span i) h).symm
  · intro i o h
    rw [(fwd_loadU64 ..).run, Contract.stack64]
    exact congrArg (fun v => SvmStep.ok v _) (rb_u64_of_mem (mem i) (span i) h).symm
  · intro o h
    rw [(fwd_loadU64 ..).run, Contract.stack64]
    exact congrArg (fun v => SvmStep.ok v _) (S.ixWord o (Nat.le_trans h len))

/-- Every query on any set of named slots computes its pure result and preserves
the complete input state, on rejection as well as success. -/
theorem run_eq {α : Type} (q : Query ι l α) (S : LocalTxSetup c ms sg ix pid)
    (index : ι → Fin ms.length) (sp : UInt64) (len : l ≤ ix.size) :
    let st := { S.slots.sPre with stackSp := sp }
    q.run (cursor S index) st = result st (q.eval (inputs c ms sg ix pid index)) :=
  q.valid (decode S index sp len)

end LeanSVM.Verify.Query
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Query."
