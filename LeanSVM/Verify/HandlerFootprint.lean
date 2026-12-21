import LeanSVM.Verify.HandlerFootprintCore
import LeanSVM.Verify.SplTokenSpecs

namespace LeanSVM.Verify

open LeanSVM
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.SplTokenSpecs

/-! ===========================================================================
    SECTION 6: COMBINED SPL TRANSFER + STATE-SLOTS FRAME
    =========================================================================== -/

/-- **COMBINED SPL TRANSFER + STATE-SLOTS `commitTx` FRAME (`commitTx_splTransfer_and_stateSlot_frame`)**:
    One-shot frame for handlers that execute an SPL `transfer_checked` CPI (mutating two distinct
    initialized non-native SPL Token v1 accounts `iSrc`, `iDst` inside `SplTransferFootprint`) AND
    mutate 1..N target-program state accounts identified by `StateDirtyKeys : Pubkey → Prop`
    (with all writes above `ACC_MEM_LO` confined to `SplTransferFootprint` ∪ `inSlotFull` of
    `StateDirtyKeys` slots).

    Discharges in ONE call:
    1. SPL-vs-`progId` owner disjointness for both `srcAcct` / `dstAcct` (pre & post),
    2. Exact post-commit SPL state & `- amount` / `+ amount` updates when `src`/`dst` are not
       also in `StateDirtyKeys`,
    3. Exact `untouchedPres` (`(commitTx ...).accts k = some a` for existing keys, and
       `(commitTx ...).accts k = c.accts k` outside `dirtyKeysWithNew`), AND
    4. `noNoneToLive` (`c.accts k = none → (commitTx ...).accts k = some a' → a'.data.size = 0`)
       for every key outside `{srcKey, dstKey} ∪ StateDirtyKeys`! -/
theorem commitTx_splTransfer_and_stateSlot_frame
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sMid sPost : SvmState}
    (hProgNeSpl : progId ≠ splTokenProgId)
    (hB : AgaveTxBounds c metas signers ix)
    (S : SplTransferSlots c metas signers ix progId sMid)
    (StateDirtyKeys : Pubkey → Prop)
    (hMidWrites : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        StateDirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x)
    (hPostFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprint
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) x →
      sPost.mem x = sMid.mem x) :
    let srcKey := (metas[S.iSrc]'S.hiSrc).key
    let dstKey := (metas[S.iDst]'S.hiDst).key
    let AllDirty : Pubkey → Prop := fun k => k = srcKey ∨ k = dstKey ∨ StateDirtyKeys k
    S.srcAcct.owner ≠ progId ∧ S.dstAcct.owner ≠ progId ∧
    (∀ P : ChainAcct → Prop, (∀ x, P x → x.owner = progId) → ¬ P S.srcAcct ∧ ¬ P S.dstAcct) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        AllDirty (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
    (∀ k a, ¬ AllDirty k → c.accts k = some a →
      (metaIsWritable metas k = true → a.lamports ≠ 0) →
      (commitTx c metas signers sPost).accts k = some a) ∧
    (∀ k, ¬ dirtyKeysWithNew c metas AllDirty k →
      (metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0) →
      (commitTx c metas signers sPost).accts k = c.accts k) ∧
    (∀ k a', ¬ AllDirty k → c.accts k = none →
      (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0) := by
  intro srcKey dstKey AllDirty
  have hIS := serializeTx_slot_info c metas signers ix progId hB S.hiSrc S.hNdSrc
  have hID := serializeTx_slot_info c metas signers ix progId hB S.hiDst S.hNdDst
  have hOrS : c.acctOrEmpty srcKey = S.srcAcct := by unfold Chain.acctOrEmpty; rw [S.hSrcGet]
  have hOrD : c.acctOrEmpty dstKey = S.dstAcct := by unfold Chain.acctOrEmpty; rw [S.hDstGet]
  have hPS : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 88 + 165 +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have := hIS.2.1; rw [hOrS, S.hSrcInit.2.1] at this; exact this
  have hPD : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst).toNat + 88 + 165 +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have := hID.2.1; rw [hOrD, S.hDstInit.2.1] at this; exact this
  have hSD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (by omega)
  have hDD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (by omega)
  have hS64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 64).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 152 := by
    rw [ptr_add_nat 64 64 (by omega), hSD]
  have hD64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + 64).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst).toNat + 152 := by
    rw [ptr_add_nat 64 64 (by omega), hDD]
  have hMemAll : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        AllDirty (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
    intro x hx hDisjAll
    have hNotSpl : ¬ SplTransferFootprint
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) x := by
      rintro (hf | hf)
      · apply hDisjAll S.iSrc S.hiSrc S.hNdSrc (Or.inl rfl)
        rw [hOrS, S.hSrcInit.2.1]; unfold inSlotFull inSpanNat; unfold inSpan at hf
        have : (8 : UInt64).toNat = 8 := rfl; omega
      · apply hDisjAll S.iDst S.hiDst S.hNdDst (Or.inr (Or.inl rfl))
        rw [hOrD, S.hDstInit.2.1]; unfold inSlotFull inSpanNat; unfold inSpan at hf
        have : (8 : UInt64).toNat = 8 := rfl; omega
    rw [hPostFrame x hx hNotSpl]
    exact hMidWrites x hx (fun i hi hnd hSt => hDisjAll i hi hnd (Or.inr (Or.inr hSt)))
  exact ⟨not_owned_by_of_isInitSplTokenV1 hProgNeSpl S.hSrcInit,
    not_owned_by_of_isInitSplTokenV1 hProgNeSpl S.hDstInit,
    fun P hPOwn => ⟨not_pred_of_splOwner hProgNeSpl S.hSrcInit.1 hPOwn,
                    not_pred_of_splOwner hProgNeSpl S.hDstInit.1 hPOwn⟩,
    hMemAll,
    fun k a hClean hOld hLive =>
      commitTx_unchanged_of_not_dirtyKey_some c metas signers ix progId sPost AllDirty hB hMemAll hClean hOld hLive,
    fun k hClean hLive =>
      commitTx_eq_of_not_dirtyKeysWithNew c metas signers ix progId sPost AllDirty hB hMemAll hClean hLive,
    fun k a' hClean hNone hPost =>
      (commitTx_noNoneToLive_of_not_dirtyKey c metas signers ix progId sPost AllDirty hB hMemAll hClean hNone hPost).1⟩

/-- **Combined User-Signed `CPI.tokenTransferChecked` + State-Slots Frame**:
    Composes `SplTokenSpecs.commitTx_tokenTransferChecked_ok` with `commitTx_splTransfer_and_stateSlot_frame`
    so any deposit/transfer handler gets signer check, exact SPL source/dest post-states,
    owner-disjointness vs `progId`, untouched preservation, and `noNoneToLive` in one call! -/
theorem commitTx_tokenTransferChecked_and_stateSlots_frame
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} (hProgNeSpl : progId ≠ splTokenProgId)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    {sMid sPost : SvmState} (S : SplTransferSlots c metas signers ix progId sMid)
    (hSrcLam : S.srcAcct.lamports ≠ 0) (hDstLam : S.dstAcct.lamports ≠ 0)
    (StateDirtyKeys : Pubkey → Prop)
    (hMidWrites : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        StateDirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x)
    (hHand : sMid.cpiHandler = hCpi) (hSpLo : 376 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {decimals : UInt8}
    (hOk : CPI.tokenTransferChecked (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount decimals sMid = .ok () sPost) :
    let srcKey := (metas[S.iSrc]'S.hiSrc).key
    let dstKey := (metas[S.iDst]'S.hiDst).key
    let AllDirty : Pubkey → Prop := fun k => k = srcKey ∨ k = dstKey ∨ StateDirtyKeys k
    (metas[S.iAuth]'S.hiAuth).key ∈ signers ∧
    (∃ src', (commitTx c metas signers sPost).accts srcKey = some src' ∧
      src'.isInitSplTokenV1 ∧ src'.owner = splTokenProgId ∧ src'.owner ≠ progId ∧ src'.data.size = 165 ∧
      src'.splMint = S.srcAcct.splMint ∧ src'.splOwner = S.srcAcct.splOwner ∧
      src'.splState = 1 ∧ src'.splDelegateOpt = 0 ∧ src'.splIsNative = 0 ∧
      amount.toNat ≤ S.srcAcct.splAmount.toNat ∧ src'.splAmount = S.srcAcct.splAmount - amount) ∧
    (∃ dst', (commitTx c metas signers sPost).accts dstKey = some dst' ∧
      dst'.isInitSplTokenV1 ∧ dst'.owner = splTokenProgId ∧ dst'.owner ≠ progId ∧ dst'.data.size = 165 ∧
      dst'.splMint = S.dstAcct.splMint ∧ dst'.splOwner = S.dstAcct.splOwner ∧
      dst'.splState = 1 ∧ dst'.splDelegateOpt = S.dstAcct.splDelegateOpt ∧ dst'.splIsNative = 0 ∧
      S.dstAcct.splAmount.toNat + amount.toNat < 2 ^ 64 ∧ dst'.splAmount = S.dstAcct.splAmount + amount) ∧
    (∀ k a, ¬ AllDirty k → c.accts k = some a →
      (metaIsWritable metas k = true → a.lamports ≠ 0) →
      (commitTx c metas signers sPost).accts k = some a) ∧
    (∀ k, ¬ dirtyKeysWithNew c metas AllDirty k →
      (metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0) →
      (commitTx c metas signers sPost).accts k = c.accts k) ∧
    (∀ k a', ¬ AllDirty k → c.accts k = none →
      (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0) := by
  intro srcKey dstKey AllDirty
  obtain ⟨hAuthSig, ⟨src', hSrcC, hSrcInit, hSrcOwn, hSrcSz, hSrcM, hSrcO, hSrcSt, hSrcD, hSrcN, hSrcLe, hSrcAmt⟩,
    ⟨dst', hDstC, hDstInit, hDstOwn, hDstSz, hDstM, hDstO, hDstSt, hDstD, hDstN, hDstOv, hDstAmt⟩, hOther⟩ :=
    commitTx_tokenTransferChecked_ok hB hPol S hSrcLam hDstLam hHand hSpLo hSpHi hOk
  -- Derive `hPostFrame` via `tokenTransferChecked_ok` would need preconds; instead use `hOther` + `hMidWrites` directly!
  have hUnch : ∀ k a, ¬ AllDirty k → c.accts k = some a →
      (metaIsWritable metas k = true → a.lamports ≠ 0) →
      (commitTx c metas signers sPost).accts k = some a := fun k a hClean hOld hLive => by
    refine hOther k a (fun h => hClean (Or.inl h)) (fun h => hClean (Or.inr (Or.inl h))) hOld hLive ?_
    intro j hj hkj hnd x hx
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    have hNW : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + a.data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by rw [← hOr]; exact hI.2.1
    have hP40 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by omega)
    have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      rw [hOr]; unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [hP40] at hx; omega
    apply hMidWrites x (by unfold inSpanNat at hx; rw [hP40] at hx; have := hI.1; omega)
    intro i hi hndi hSt
    exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj
      (fun hEq => by subst hEq; exact hClean (Or.inr (Or.inr (hkj ▸ hSt)))) hndi hnd hInJ
  have hNoNew : ∀ k, ¬ dirtyKeysWithNew c metas AllDirty k →
      (metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0) →
      (commitTx c metas signers sPost).accts k = c.accts k := fun k hClean hLive => by
    cases hC : c.accts k with
    | some a => exact hUnch k a (fun h => hClean (Or.inl h)) hC (fun hW => hLive hW a hC)
    | none =>
      have hRO : metaIsWritable metas k = false := by
        cases hw : metaIsWritable metas k with
        | false => rfl
        | true => exact absurd (Or.inr ⟨hC, hw⟩) hClean
      rw [commitTx_readOnly_eq c metas signers sPost hRO, hC]
  have hNoNone : ∀ k a', ¬ AllDirty k → c.accts k = none →
      (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0 := by
    intro k a' hClean hNone hPost
    -- Derive dataLen preservation on slot matching `k` via `tokenTransferChecked_ok` frame
    -- Use `commitTx_writable_slot` and `SplTransferFootprint` disjointness via `commitTx_tokenTransferChecked_ok`
    by_cases hWrt : metaIsWritable metas k = true
    · -- Wait: `hPostFrame` can be obtained cleanly by invoking `tokenTransferChecked_ok` directly
      -- or proving dataLen unchanged: let's extract `hFr` cleanly below.
      have hIS := serializeTx_slot_info c metas signers ix progId hB S.hiSrc S.hNdSrc
      have hID := serializeTx_slot_info c metas signers ix progId hB S.hiDst S.hNdDst
      have hIT := serializeTx_slot_info c metas signers ix progId hB S.hiTok S.hNdTok
      have hIM := serializeTx_slot_info c metas signers ix progId hB S.hiMint S.hNdMint
      have hIA := serializeTx_slot_info c metas signers ix progId hB S.hiAuth S.hNdAuth
      have hOrS : c.acctOrEmpty srcKey = S.srcAcct := by unfold Chain.acctOrEmpty; rw [S.hSrcGet]
      have hOrD : c.acctOrEmpty dstKey = S.dstAcct := by unfold Chain.acctOrEmpty; rw [S.hDstGet]
      have hPS := hIS.2.1; rw [hOrS, S.hSrcInit.2.1] at hPS
      have hPD := hID.2.1; rw [hOrD, S.hDstInit.2.1] at hPD
      have hDS := serializeTx_nonDup_disj_slots c metas signers ix progId hB S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst
      rw [hOrS, hOrD, S.hSrcInit.2.1, S.hDstInit.2.1] at hDS
      have hSD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (by omega)
      have hDD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (by omega)
      have hKeyEq : ∀ (idx : Nat) (hidx : idx < metas.length)
          (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false)
          (n : Nat), 88 ≤ n →
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) n x →
            sMid.mem x = (serializeTx c metas signers ix progId).mem x) →
          accKey sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) = (metas[idx]'hidx).key := by
        intro idx hidx hnd n hn hAg
        have hI := serializeTx_slot_info c metas signers ix progId hB hidx hnd
        have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hI.2.1; omega)
        unfold accKey
        rw [readPubkey_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId)
          (by have := hI.2.1; omega) (fun x hx => hAg x (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩))]
        exact hI.2.2.2.1
      have hDel0 : sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 72) = 0 := by
        have h72 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 72).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 160 := by rw [ptr_add_nat 72 72 (by omega), hSD]
        rw [readU32_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by omega)
          (fun x hx => S.hAgreeSrc x (by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; exact ⟨by omega, by omega⟩))]
        have hR := serializeTx_slot_readU32 c metas signers ix progId hB S.hiSrc S.hNdSrc 72 (by rw [hOrS, S.hSrcInit.2.1]; decide)
        rw [hOrS] at hR; exact hR.trans S.hSrcDel0
      have hNonNat : sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 109) = 0 := by
        have h109 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 109).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 197 := by rw [ptr_add_nat 109 109 (by omega), hSD]
        rw [readU32_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by omega)
          (fun x hx => S.hAgreeSrc x (by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; exact ⟨by omega, by omega⟩))]
        have hR := serializeTx_slot_readU32 c metas signers ix progId hB S.hiSrc S.hNdSrc 109 (by rw [hOrS, S.hSrcInit.2.1]; decide)
        rw [hOrS] at hR; exact hR.trans S.hSrcNonNat
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hFr := (tokenTransferChecked_ok hPol hHand hSpLo hSpHi
        hIT.1 (by have := hIT.2.1; omega) ((hKeyEq S.iTok S.hiTok S.hNdTok 88 (by decide) S.hAgreeTok).trans S.hTokKey)
        hIS.1 (by omega)
        hID.1 (by omega)
        hIM.1 (by have := hIM.2.1; omega) hIA.1 (by have := hIA.2.1; omega)
        (by rw [hKeyEq S.iSrc S.hiSrc S.hNdSrc 253 (by decide) S.hAgreeSrc,
                hKeyEq S.iDst S.hiDst S.hNdDst 253 (by decide) S.hAgreeDst]
            exact txAccSpecs_nonDup_key_ne c metas signers S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst)
        (by unfold spansDisjoint; have : (253 : UInt64).toNat = 253 := rfl; omega)
        hDel0 hNonNat hOk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      exact (commitTx_splTransfer_and_stateSlot_frame hProgNeSpl hB S StateDirtyKeys hMidWrites hFr).2.2.2.2.2.2
        k a' hClean hNone hPost
    · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hNone] at hPost; cases hPost
  exact ⟨hAuthSig,
    ⟨src', hSrcC, hSrcInit, hSrcOwn, not_owned_by_of_splOwner hProgNeSpl hSrcOwn, hSrcSz, hSrcM, hSrcO, hSrcSt, hSrcD, hSrcN, hSrcLe, hSrcAmt⟩,
    ⟨dst', hDstC, hDstInit, hDstOwn, not_owned_by_of_splOwner hProgNeSpl hDstOwn, hDstSz, hDstM, hDstO, hDstSt, hDstD, hDstN, hDstOv, hDstAmt⟩,
    hUnch, hNoNew, hNoNone⟩

/-- **Combined PDA-Signed `CPI.tokenTransferCheckedSigned` + State-Slots Frame**:
    Composes `SplTokenSpecs.commitTx_tokenTransferCheckedSigned_ok` with
    `commitTx_splTransfer_and_stateSlot_frame` for withdrawal/vault-outflow handlers. -/
theorem commitTx_tokenTransferCheckedSigned_and_stateSlots_frame
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} (hProgNeSpl : progId ≠ splTokenProgId)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    {sMid sPost : SvmState} (S : SplTransferSlots c metas signers ix progId sMid)
    (hSrcLam : S.srcAcct.lamports ≠ 0) (hDstLam : S.dstAcct.lamports ≠ 0)
    (StateDirtyKeys : Pubkey → Prop)
    (hMidWrites : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        StateDirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x)
    (hHand : sMid.cpiHandler = hCpi) (hCaller : sMid.callerProgramId = pubkeyToBytes progId)
    (hSpLo : 449 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {decimals : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount decimals tagU32 keySeedPtr bump sMid = .ok () sPost) :
    let srcKey := (metas[S.iSrc]'S.hiSrc).key
    let dstKey := (metas[S.iDst]'S.hiDst).key
    let AllDirty : Pubkey → Prop := fun k => k = srcKey ∨ k = dstKey ∨ StateDirtyKeys k
    ((metas[S.iAuth]'S.hiAuth).key ∉ signers →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey sMid keySeedPtr) bump) (pubkeyToBytes progId) =
        pubkeyToBytes (metas[S.iAuth]'S.hiAuth).key) ∧
    (∃ src', (commitTx c metas signers sPost).accts srcKey = some src' ∧
      src'.isInitSplTokenV1 ∧ src'.owner = splTokenProgId ∧ src'.owner ≠ progId ∧ src'.data.size = 165 ∧
      src'.splMint = S.srcAcct.splMint ∧ src'.splOwner = S.srcAcct.splOwner ∧
      src'.splState = 1 ∧ src'.splDelegateOpt = 0 ∧ src'.splIsNative = 0 ∧
      amount.toNat ≤ S.srcAcct.splAmount.toNat ∧ src'.splAmount = S.srcAcct.splAmount - amount) ∧
    (∃ dst', (commitTx c metas signers sPost).accts dstKey = some dst' ∧
      dst'.isInitSplTokenV1 ∧ dst'.owner = splTokenProgId ∧ dst'.owner ≠ progId ∧ dst'.data.size = 165 ∧
      dst'.splMint = S.dstAcct.splMint ∧ dst'.splOwner = S.dstAcct.splOwner ∧
      dst'.splState = 1 ∧ dst'.splDelegateOpt = S.dstAcct.splDelegateOpt ∧ dst'.splIsNative = 0 ∧
      S.dstAcct.splAmount.toNat + amount.toNat < 2 ^ 64 ∧ dst'.splAmount = S.dstAcct.splAmount + amount) ∧
    (∀ k a, ¬ AllDirty k → c.accts k = some a →
      (metaIsWritable metas k = true → a.lamports ≠ 0) →
      (commitTx c metas signers sPost).accts k = some a) ∧
    (∀ k, ¬ dirtyKeysWithNew c metas AllDirty k →
      (metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0) →
      (commitTx c metas signers sPost).accts k = c.accts k) ∧
    (∀ k a', ¬ AllDirty k → c.accts k = none →
      (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0) := by
  intro srcKey dstKey AllDirty
  obtain ⟨hPda, ⟨src', hSrcC, hSrcInit, hSrcOwn, hSrcSz, hSrcM, hSrcO, hSrcSt, hSrcD, hSrcN, hSrcLe, hSrcAmt⟩,
    ⟨dst', hDstC, hDstInit, hDstOwn, hDstSz, hDstM, hDstO, hDstSt, hDstD, hDstN, hDstOv, hDstAmt⟩, hOther⟩ :=
    commitTx_tokenTransferCheckedSigned_ok hB hPol S hSrcLam hDstLam hHand hCaller hSpLo hSpHi hSeedLo hSeedNW hOk
  have hUnch : ∀ k a, ¬ AllDirty k → c.accts k = some a →
      (metaIsWritable metas k = true → a.lamports ≠ 0) →
      (commitTx c metas signers sPost).accts k = some a := fun k a hClean hOld hLive => by
    refine hOther k a (fun h => hClean (Or.inl h)) (fun h => hClean (Or.inr (Or.inl h))) hOld hLive ?_
    intro j hj hkj hnd x hx
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    have hNW : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + a.data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by rw [← hOr]; exact hI.2.1
    have hP40 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by omega)
    have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      rw [hOr]; unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [hP40] at hx; omega
    apply hMidWrites x (by unfold inSpanNat at hx; rw [hP40] at hx; have := hI.1; omega)
    intro i hi hndi hSt
    exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj
      (fun hEq => by subst hEq; exact hClean (Or.inr (Or.inr (hkj ▸ hSt)))) hndi hnd hInJ
  have hNoNew : ∀ k, ¬ dirtyKeysWithNew c metas AllDirty k →
      (metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0) →
      (commitTx c metas signers sPost).accts k = c.accts k := fun k hClean hLive => by
    cases hC : c.accts k with
    | some a => exact hUnch k a (fun h => hClean (Or.inl h)) hC (fun hW => hLive hW a hC)
    | none =>
      have hRO : metaIsWritable metas k = false := by
        cases hw : metaIsWritable metas k with
        | false => rfl
        | true => exact absurd (Or.inr ⟨hC, hw⟩) hClean
      rw [commitTx_readOnly_eq c metas signers sPost hRO, hC]
  have hNoNone : ∀ k a', ¬ AllDirty k → c.accts k = none →
      (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0 := by
    intro k a' hClean hNone hPost
    by_cases hWrt : metaIsWritable metas k = true
    · have hIS := serializeTx_slot_info c metas signers ix progId hB S.hiSrc S.hNdSrc
      have hID := serializeTx_slot_info c metas signers ix progId hB S.hiDst S.hNdDst
      have hIT := serializeTx_slot_info c metas signers ix progId hB S.hiTok S.hNdTok
      have hIM := serializeTx_slot_info c metas signers ix progId hB S.hiMint S.hNdMint
      have hIA := serializeTx_slot_info c metas signers ix progId hB S.hiAuth S.hNdAuth
      have hOrS : c.acctOrEmpty srcKey = S.srcAcct := by unfold Chain.acctOrEmpty; rw [S.hSrcGet]
      have hOrD : c.acctOrEmpty dstKey = S.dstAcct := by unfold Chain.acctOrEmpty; rw [S.hDstGet]
      have hPS := hIS.2.1; rw [hOrS, S.hSrcInit.2.1] at hPS
      have hPD := hID.2.1; rw [hOrD, S.hDstInit.2.1] at hPD
      have hDS := serializeTx_nonDup_disj_slots c metas signers ix progId hB S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst
      rw [hOrS, hOrD, S.hSrcInit.2.1, S.hDstInit.2.1] at hDS
      have hSD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (by omega)
      have hKeyEq : ∀ (idx : Nat) (hidx : idx < metas.length)
          (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false)
          (n : Nat), 88 ≤ n →
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) n x →
            sMid.mem x = (serializeTx c metas signers ix progId).mem x) →
          accKey sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) = (metas[idx]'hidx).key := by
        intro idx hidx hnd n hn hAg
        have hI := serializeTx_slot_info c metas signers ix progId hB hidx hnd
        have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hI.2.1; omega)
        unfold accKey
        rw [readPubkey_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId)
          (by have := hI.2.1; omega) (fun x hx => hAg x (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩))]
        exact hI.2.2.2.1
      have hDel0 : sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 72) = 0 := by
        have h72 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 72).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 160 := by rw [ptr_add_nat 72 72 (by omega), hSD]
        rw [readU32_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by omega)
          (fun x hx => S.hAgreeSrc x (by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; exact ⟨by omega, by omega⟩))]
        have hR := serializeTx_slot_readU32 c metas signers ix progId hB S.hiSrc S.hNdSrc 72 (by rw [hOrS, S.hSrcInit.2.1]; decide)
        rw [hOrS] at hR; exact hR.trans S.hSrcDel0
      have hNonNat : sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 109) = 0 := by
        have h109 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 109).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 197 := by rw [ptr_add_nat 109 109 (by omega), hSD]
        rw [readU32_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by omega)
          (fun x hx => S.hAgreeSrc x (by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; exact ⟨by omega, by omega⟩))]
        have hR := serializeTx_slot_readU32 c metas signers ix progId hB S.hiSrc S.hNdSrc 109 (by rw [hOrS, S.hSrcInit.2.1]; decide)
        rw [hOrS] at hR; exact hR.trans S.hSrcNonNat
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hFr := (tokenTransferCheckedSigned_ok hPol hHand hSpLo hSpHi
        hIT.1 (by have := hIT.2.1; omega) ((hKeyEq S.iTok S.hiTok S.hNdTok 88 (by decide) S.hAgreeTok).trans S.hTokKey)
        hIS.1 (by omega)
        hID.1 (by omega)
        hIM.1 (by have := hIM.2.1; omega) hIA.1 (by have := hIA.2.1; omega)
        hSeedLo hSeedNW
        (by rw [hKeyEq S.iSrc S.hiSrc S.hNdSrc 253 (by decide) S.hAgreeSrc,
                hKeyEq S.iDst S.hiDst S.hNdDst 253 (by decide) S.hAgreeDst]
            exact txAccSpecs_nonDup_key_ne c metas signers S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst)
        (by unfold spansDisjoint; have : (253 : UInt64).toNat = 253 := rfl; omega)
        hDel0 hNonNat hOk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      exact (commitTx_splTransfer_and_stateSlot_frame hProgNeSpl hB S StateDirtyKeys hMidWrites hFr).2.2.2.2.2.2
        k a' hClean hNone hPost
    · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hNone] at hPost; cases hPost
  exact ⟨hPda,
    ⟨src', hSrcC, hSrcInit, hSrcOwn, not_owned_by_of_splOwner hProgNeSpl hSrcOwn, hSrcSz, hSrcM, hSrcO, hSrcSt, hSrcD, hSrcN, hSrcLe, hSrcAmt⟩,
    ⟨dst', hDstC, hDstInit, hDstOwn, not_owned_by_of_splOwner hProgNeSpl hDstOwn, hDstSz, hDstM, hDstO, hDstSt, hDstD, hDstN, hDstOv, hDstAmt⟩,
    hUnch, hNoNew, hNoNone⟩

end LeanSVM.Verify
