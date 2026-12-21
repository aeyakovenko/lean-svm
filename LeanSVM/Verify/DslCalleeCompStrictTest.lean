import LeanSVM.Verify.DslCalleeCompJointTest

/-!
# LeanSVM.Verify.DslCalleeCompStrictTest

The concrete `matcherEntry` step preserves `StrictJointInv`, including the router's stored CPI
target and the uniqueness of the router-owned account.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeCompStrictTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslFootprintFrame LeanSVM.Verify.DslCalleeComp LeanSVM.Verify.DslCalleeCompIff
open LeanSVM.Verify.DslCalleeCompTest LeanSVM.Verify.DslCalleeCompRejectTest
open LeanSVM.Verify.DslCalleeCompInvTest LeanSVM.Verify.DslCalleeCompSpecTest
open LeanSVM.Verify.DslCalleeCompJointTest

theorem commitTx_acct_owner_of_mem_agree
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hHdr : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(txAccSpecs_length c metas signers ▸ hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      ∀ x : UInt64, p.toNat + 40 ≤ x.toNat → x.toNat < p.toNat + 72 →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {k : Pubkey} {a : ChainAcct} (hk : (commitTx c metas signers sPost).accts k = some a)
    (hNz : a.owner ≠ Pubkey.zero) :
    ∃ a0, c.accts k = some a0 ∧ a0.owner = a.owner := by
  rcases commitTx_accts_cases c metas signers sPost k with hEq | ⟨j, hj, hkj, _, hnd, hVal⟩
  · exact ⟨a, hEq ▸ hk, rfl⟩
  · rw [hVal] at hk
    split at hk
    · cases hk
    · cases hk
      have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
      have hP40 : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
        u64_add_toNat_noWrap (by
          have := hIj.2.1
          have : ABI.accOwnerOffset.toNat = 40 := rfl
          omega)
      have hOwEq : readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) =
          (c.acctOrEmpty k).owner := by
        rw [readPubkey_eq_of_bytes32
          (s1 := sPost) (s2 := serializeTx c metas signers ix progId)
          (by
            rw [hP40]
            have := hIj.2.1
            omega)
          (fun x hx1 hx2 => by
            rw [hP40] at hx1 hx2
            exact hHdr j hj hnd x hx1 hx2)]
        rw [hIj.2.2.2.2.1, hkj]
      have hOw : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
          (((txAccSpecs c metas signers)[j]'(txAccSpecs_length c metas signers ▸ hj)).isExecutable != 0)).owner =
          (c.acctOrEmpty k).owner := by
        rw [readChainAcctFromSlot_owner]
        exact hOwEq
      cases hC : c.accts k with
      | none =>
        have hZ : (c.acctOrEmpty k).owner = Pubkey.zero := by
          unfold Chain.acctOrEmpty
          rw [hC]
        rw [hOw, hZ] at hNz
        exact absurd rfl hNz
      | some a0 =>
        have hOr : (c.acctOrEmpty k).owner = a0.owner := by
          unfold Chain.acctOrEmpty
          rw [hC]
        exact ⟨a0, rfl, (hOw.trans hOr).symm⟩

theorem matcherEntry_preserves_strictJoint
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hSJ : StrictJointInv c)
    (hRun : matcherEntry ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix matcherProgId defaultCpiHandler) = .ok () sPost) :
    StrictJointInv (commitTx c metas signers sPost) := by
  have hJoint := matcherEntry_preserves_joint hB hSJ.1 hRun
  obtain ⟨hLen, _, hOwn0, hSz16, _, _, _, _, _, rfl⟩ := matcherEntry_ok_elim hB hRun
  have hnd0 := txAccSpecs_zero_isDup c metas signers hLen
  have hI0 := serializeTx_slot_info c metas signers ix matcherProgId hB hLen hnd0
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    (by
      have := hI0.2.1
      omega)
  have hD0NW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat + 16 < 2 ^ 64 := by
    have := hI0.2.1
    omega
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hD8 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 8).toNat =
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat + 8 :=
    u64_add_toNat_noWrap (by
      rw [h8n]
      omega)
  have hHdr : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(txAccSpecs_length c metas signers ▸ hj)).isDup = false →
      ∀ x : UInt64, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 ≤ x.toNat →
        x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 72 →
        (((serializeTxWithCpi c metas signers ix matcherProgId defaultCpiHandler).writeU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0)
      (byteArrayReadU64 (c.acctOrEmpty metas[0].key).data 0 + 1)).writeU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 8)
      (byteArrayReadU64 (c.acctOrEmpty metas[0].key).data 8 + byteArrayReadU64 ix 1)).mem x
          = (serializeTx c metas signers ix matcherProgId).mem x := by
    intro j hj hnd x hx1 hx2
    by_cases hj0 : j = 0
    · subst hj0
      rw [mem_writeU64_outside_span _ _ x _ (by
        rw [hD8]
        omega)
        (by
          unfold inSpan
          rw [hD8]
          omega)]
      rw [mem_writeU64_outside_span _ _ x _ (by
        rw [u64_add_0]
        omega)
        (by
          unfold inSpan
          rw [u64_add_0]
          omega)]
      rfl
    · have hDisj := serializeTx_nonDup_disj_slots c metas signers ix matcherProgId hB hLen hj
        (Ne.symm hj0) hnd0 hnd
      have hIj := serializeTx_slot_info c metas signers ix matcherProgId hB hj hnd
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      rw [mem_writeU64_outside_span _ _ x _ (by
        rw [hD8]
        omega) (by
        unfold inSpan
        rw [hD8]
        rcases hDisj with h0LtJ | hJLt0
        · omega
        · omega)]
      rw [mem_writeU64_outside_span _ _ x _ (by
        rw [u64_add_0]
        omega) (by
        unfold inSpan
        rw [u64_add_0]
        rcases hDisj with h0LtJ | hJLt0
        · omega
        · omega)]
      rfl
  refine ⟨hJoint, fun k a hk hOwn => ?_, fun k a hk hOwn => ?_, ?_⟩
  · obtain ⟨a0, ha0, hOw0⟩ := commitTx_acct_owner_of_mem_agree (progId := matcherProgId) hB hHdr
      hk (by
        rw [hOwn]
        decide)
    exact hSJ.2.1 k a0 ha0 (hOw0.trans hOwn)
  · obtain ⟨a0, ha0, hOw0⟩ := commitTx_acct_owner_of_mem_agree (progId := matcherProgId) hB hHdr
      hk (by
        rw [hOwn]
        decide)
    exact hSJ.2.2.1 k a0 ha0 (hOw0.trans hOwn)
  · obtain ⟨aR, hRA, hROwn, hRLam, _, _⟩ := hSJ.1.1
    have hNe : routerStateKey ≠ (metas[0]'hLen).key := by
      intro he
      have hOr : c.acctOrEmpty (metas[0]'hLen).key = aR := by
        unfold Chain.acctOrEmpty
        rw [← he, hRA]
      rw [hOr, hROwn] at hOwn0
      exact absurd hOwn0 (by decide)
    have hSame := commitTx_writeU64_slot0_other_unchanged (progId := matcherProgId)
      (sPost := (((serializeTxWithCpi c metas signers ix matcherProgId defaultCpiHandler).writeU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0)
      (byteArrayReadU64 (c.acctOrEmpty metas[0].key).data 0 + 1)).writeU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 8)
      (byteArrayReadU64 (c.acctOrEmpty metas[0].key).data 8 + byteArrayReadU64 ix 1)))
      hB hLen hSz16 hNe hRA (fun _ => hRLam) (fun x hx => by
        rw [mem_writeU64_outside_span _ _ x _ (by
          rw [hD8]
          omega) (by
          unfold inSpan
          rw [hD8]
          omega)]
        rw [mem_writeU64_outside_span _ _ x _ (by
          rw [u64_add_0]
          omega) (by
          unfold inSpan
          rw [u64_add_0]
          omega)]
        rfl)
    exact (routerStoredTarget_congr (hSame.trans hRA.symm)).trans hSJ.2.2.2

end LeanSVM.Verify.DslCalleeCompStrictTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCalleeCompStrictTest."
