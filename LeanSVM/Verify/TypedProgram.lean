import LeanSVM.Verify.TypedProgramCore
import LeanSVM.Verify.TypedCpi

namespace LeanSVM.Verify

open LeanSVM

/-! ### 4. Typed SPL-CPI + `svm_struct` & `svm_accounts` Bridge -/

namespace TxSlotBundle

/-- Lift `CPI.checkTokenProg` on a non-duplicate `TxSlotBundle` slot to `b.key i = splTokenProgId`. -/
theorem lift_checkTokenProg {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {i : Fin k} (hnd : b.nonDup i = true) {s' : SvmState}
    (h : CPI.checkTokenProg (b.slotPtr i.val) b.sPre = .ok () s') :
    b.key i = splTokenProgId ∧ s' = b.sPre := by
  obtain ⟨rfl, h0, h1, h2, h3⟩ := CPI.checkTokenProg_sound (b.slotPtr i.val) b.sPre s' h
  have hK := b.lift_read_keyPtr hnd
  have hEq : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i.val)) = splTokenProgId := by
    unfold readPubkey splTokenProgId
    rw [u64_add_0] at h0
    rw [h0, h1, h2, h3]
  exact ⟨hK.symm.trans hEq, rfl⟩

/-- Lift `checkUninit` on a non-duplicate `TxSlotBundle` slot to zero magic at offset `0`. -/
theorem lift_checkUninit {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {i : Fin k} (hnd : b.nonDup i = true) (hGe4 : 4 ≤ (b.acct i).data.size) {s' : SvmState}
    (h : checkUninit (b.slotPtr i.val) b.sPre = .ok () s') :
    s' = b.sPre ∧ byteArrayReadU32 (b.acct i).data 0 = 0 :=
  b.lift_checkMagic hnd hGe4 h

/-- Lift `pubkeyEq` between two non-duplicate `TxSlotBundle` slot keys to `b.key i = b.key j`. -/
theorem lift_pubkeyEq_keys {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {i j : Fin k} (hndi : b.nonDup i = true) (hndj : b.nonDup j = true)
    {eq : Bool} {s' : SvmState}
    (h : pubkeyEq (AccountView.keyPtr (b.slotPtr i.val))
      (AccountView.keyPtr (b.slotPtr j.val)) b.sPre = .ok eq s') :
    s' = b.sPre ∧ (eq = true ↔ b.key i = b.key j) := by
  obtain ⟨hEq, hs'⟩ := (pubkeyEq_ok_iff _ _ eq b.sPre s').mp h
  rw [b.lift_read_keyPtr hndi, b.lift_read_keyPtr hndj] at hEq
  refine ⟨hs', ⟨fun hT => of_decide_eq_true (hEq ▸ hT), fun hK => hEq.trans (decide_eq_true hK)⟩⟩

end TxSlotBundle

/-- **1-Line `CPI.tokenTransferCheckedSigned` + `svm_struct` Bridge**:
    Preserves ANY `svm_struct`-generated `<Struct>.read` across `CPI.tokenTransferCheckedSigned`
    for any target slot `iTarget ∉ {iSrc, iDst}` in a `TxSlotBundle`. -/
theorem splTransferCheckedSigned_bundle_preserves_struct_read
    {α : Type} (readFn : SvmState → Ptr → α) {sz : UInt64}
    (hAgree : ∀ {s1 s2 : SvmState} {base : Ptr},
      SpanValid base sz → AccMemUnchanged s1 s2 base sz → readFn s2 base = readFn s1 base)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iTok iSrc iMint iDst iAuth iTarget : Fin k}
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true)
    (hNdDst : b.nonDup iDst = true) (hNdTgt : b.nonDup iTarget = true)
    (hNeTS : iTarget ≠ iSrc) (hNeTD : iTarget ≠ iDst)
    (hTokId : b.key iTok = splTokenProgId)
    (hSv : SpanValid (b.dataPtr iTarget.val) sz) (hSz : sz.toNat ≤ (b.acct iTarget).data.size)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amt : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hOk : CPI.tokenTransferCheckedSigned (b.slotPtr iTok.val) (b.slotPtr iSrc.val)
      (b.slotPtr iMint.val) (b.slotPtr iDst.val) (b.slotPtr iAuth.val)
      amt dec tagU32 keySeedPtr bump s = .ok () s') :
    readFn s' (b.dataPtr iTarget.val) = readFn s (b.dataPtr iTarget.val) ∧
    MemStackOr b.sPre s' (b.inDirtySlots (iSrc.val :: iDst.val :: dirty)) := by
  have ⟨hDataU, _, hAll⟩ := splTransferCheckedSigned_bundle_preserves_struct b hPol
    hNdTok hNdSrc hNdDst hNdTgt hNeTS hNeTD hTokId hPre hHand hSpLo hSpHi hOk
  have hSzI : (b.acct iTarget).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta iTarget) (List.getElem_mem (Nat.lt_of_lt_of_le iTarget.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have hSub := hDataU.subspan (b.slot_spanValid hNdTgt).1 (off := 0) (subSz := sz) (by
    rw [h0, Nat.zero_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hSz)
  rw [u64_add_0] at hSub
  exact ⟨hAgree hSv hSub, hAll⟩

/-- Preserve BOTH `sa.readHdr`, `sa.slotView`, and `sa.slotList` of a `TypedStructArray`
    across `CPI.tokenTransferCheckedSigned` in `TxSlotBundle`. -/
theorem splTransferCheckedSigned_bundle_preserves_structArray
    {H E : Type} (sa : TypedStructArray H E)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iTok iSrc iMint iDst iAuth iTarget : Fin k}
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true)
    (hNdDst : b.nonDup iDst = true) (hNdTgt : b.nonDup iTarget = true)
    (hNeTS : iTarget ≠ iSrc) (hNeTD : iTarget ≠ iDst)
    (hTokId : b.key iTok = splTokenProgId)
    (hSv : SpanValid (b.dataPtr iTarget.val) sa.totalSize)
    (hSz : sa.totalSize.toNat ≤ (b.acct iTarget).data.size)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amt : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hOk : CPI.tokenTransferCheckedSigned (b.slotPtr iTok.val) (b.slotPtr iSrc.val)
      (b.slotPtr iMint.val) (b.slotPtr iDst.val) (b.slotPtr iAuth.val)
      amt dec tagU32 keySeedPtr bump s = .ok () s') :
    sa.readHdr s' (b.dataPtr iTarget.val) = sa.readHdr s (b.dataPtr iTarget.val) ∧
    sa.slotView s' (b.dataPtr iTarget.val) = sa.slotView s (b.dataPtr iTarget.val) ∧
    sa.slotList s' (b.dataPtr iTarget.val) = sa.slotList s (b.dataPtr iTarget.val) ∧
    MemStackOr b.sPre s' (b.inDirtySlots (iSrc.val :: iDst.val :: dirty)) := by
  have hf := sa.frame_of_spanValid hSv
  have ⟨hHdr, hAll⟩ := splTransferCheckedSigned_bundle_preserves_struct_read sa.hdr.read sa.hdr.read_local b hPol
    hNdTok hNdSrc hNdDst hNdTgt hNeTS hNeTD hTokId hf.hdr_spanValid
    (by have := sa.totalSize_toNat; omega) hPre hHand hSpLo hSpHi hOk
  have hFit : sa.hdr.size.toNat + sa.count.toNat * sa.stride.toNat ≤ (b.acct iTarget).data.size := by
    rw [← sa.totalSize_toNat]; exact hSz
  have ⟨hSnap, _⟩ := splTransferCheckedSigned_bundle_preserves_array b hPol
    hNdTok hNdSrc hNdDst hNdTgt hNeTS hNeTD hTokId hf hFit sa.elem.read
    (fun hv hEq => sa.elem_local hv hEq) hPre hHand hSpLo hSpHi hOk
  have hView : sa.slotView s' (b.dataPtr iTarget.val) = sa.slotView s (b.dataPtr iTarget.val) := by
    funext j
    have hG := congrArg (fun xs : List E => xs[j.val]?) hSnap
    simpa [TypedStructArray.slotList, arraySnapshot, arrayView, TypedStructArray.slotView,
           TypedStructArray.arrBase] using hG
  exact ⟨hHdr, hView, hSnap, hAll⟩

/-- **Zero-Boilerplate User-Signed `CPI.tokenTransferChecked` Bundle Frame**:
    Preserves any target slot `iTarget ∉ {iSrc, iDst}` and returns exact SPL balance updates. -/
theorem splTransfer_bundle_preserves_slot
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iTok iSrc iMint iDst iAuth iTarget : Fin k}
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true)
    (hNdMint : b.nonDup iMint = true) (hNdDst : b.nonDup iDst = true)
    (hNdAuth : b.nonDup iAuth = true) (hNdTgt : b.nonDup iTarget = true)
    (hNeSD : iSrc ≠ iDst) (hNeTS : iTarget ≠ iSrc) (hNeTD : iTarget ≠ iDst)
    (hTokId : b.key iTok = splTokenProgId)
    (hSrcSz : 165 ≤ (b.acct iSrc).data.size) (hDstSz : 165 ≤ (b.acct iDst).data.size)
    (hMintSz : 82 ≤ (b.acct iMint).data.size)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hDel0 : s.readU32 (b.dataPtr iSrc.val + 72) = 0)
    (hNonNat : s.readU32 (b.dataPtr iSrc.val + 109) = 0)
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 376 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amt : UInt64} {dec : UInt8}
    (hOk : CPI.tokenTransferChecked (b.slotPtr iTok.val) (b.slotPtr iSrc.val)
      (b.slotPtr iMint.val) (b.slotPtr iDst.val) (b.slotPtr iAuth.val) amt dec s = .ok () s') :
    AccMemUnchanged s s' (b.dataPtr iTarget.val) (UInt64.ofNat (b.acct iTarget).data.size) ∧
    AccMemUnchanged s s' (b.slotPtr iTarget.val) (UInt64.ofNat (88 + (b.acct iTarget).data.size)) ∧
    amt.toNat ≤ (splBalance s (b.slotPtr iSrc.val)).toNat ∧
    (splBalance s (b.slotPtr iDst.val)).toNat + amt.toNat < 2 ^ 64 ∧
    splBalance s' (b.slotPtr iSrc.val) = splBalance s (b.slotPtr iSrc.val) - amt ∧
    splBalance s' (b.slotPtr iDst.val) = splBalance s (b.slotPtr iDst.val) + amt ∧
    SplTokenSpecs.accCallerSigner s (b.slotPtr iAuth.val) = true := by
  have hTok := b.slot_hdr_info_of_unchanged hNdTok (b.hdr_unchanged_of_inDirtyDataSlots hPre hNdTok)
  have hSrc := b.slot_hdr_info_of_unchanged hNdSrc (b.hdr_unchanged_of_inDirtyDataSlots hPre hNdSrc)
  have hMint := b.slot_hdr_info_of_unchanged hNdMint (b.hdr_unchanged_of_inDirtyDataSlots hPre hNdMint)
  have hDst := b.slot_hdr_info_of_unchanged hNdDst (b.hdr_unchanged_of_inDirtyDataSlots hPre hNdDst)
  have hAuth := b.slot_hdr_info_of_unchanged hNdAuth (b.hdr_unchanged_of_inDirtyDataSlots hPre hNdAuth)
  have hTgtI := b.slot_info hNdTgt
  have hSrcI := b.slot_info hNdSrc
  have hMintI := b.slot_info hNdMint
  have hDstI := b.slot_info hNdDst
  have hAuthI := b.slot_info hNdAuth
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDisjSD : spansDisjoint (b.slotPtr iSrc.val) 253 (b.slotPtr iDst.val) 253 := by
    have hd := serializeTx_nonDup_disj_slots c metas signers ix progId b.hB
      (Nat.lt_of_lt_of_le iSrc.isLt b.hLen) (Nat.lt_of_lt_of_le iDst.isLt b.hLen)
      (fun h => hNeSD (Fin.ext h)) (b.hNonDup iSrc hNdSrc) (b.hNonDup iDst hNdDst)
    dsimp only [TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta] at *
    unfold spansDisjoint; have : (253 : UInt64).toNat = 253 := rfl
    rcases hd with h | h
    · left; omega
    · right; omega
  have hOkSpec := SplTokenSpecs.tokenTransferChecked_ok hPol hHand hSpLo hSpHi
    hTok.2.2.2.1 (by have := hTok.2.2.2.2; omega) (hTok.1.trans hTokId)
    hSrc.2.2.2.1 (by have := hSrcI.2.1; omega)
    hDst.2.2.2.1 (by have := hDstI.2.1; omega)
    hMint.2.2.2.1 (by have := hMintI.2.1; omega)
    hAuth.2.2.2.1 (by have := hAuthI.2.1; omega)
    (by rw [hSrc.1, hDst.1]; exact b.key_ne hNeSD hNdSrc hNdDst)
    hDisjSD hDel0 hNonNat hOk
  rcases hOkSpec with ⟨_, _, _, hBalLe, hNoOv, hSB, hDB, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSig, hFr⟩
  have hDisjTS : spansDisjoint (b.slotPtr iTarget.val) (UInt64.ofNat (88 + (b.acct iTarget).data.size))
      (b.slotPtr iSrc.val) 253 := by
    have hd := serializeTx_nonDup_disj_slots c metas signers ix progId b.hB
      (Nat.lt_of_lt_of_le iTarget.isLt b.hLen) (Nat.lt_of_lt_of_le iSrc.isLt b.hLen)
      (fun h => hNeTS (Fin.ext h)) (b.hNonDup iTarget hNdTgt) (b.hNonDup iSrc hNdSrc)
    have hSzT := b.hB.2.1 (b.accMeta iTarget) (List.getElem_mem (Nat.lt_of_lt_of_le iTarget.isLt b.hLen))
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hS88 : (UInt64.ofNat (88 + (b.acct iTarget).data.size)).toNat = 88 + (b.acct iTarget).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    dsimp only [TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta] at *
    unfold spansDisjoint; rw [hS88]; have : (253 : UInt64).toNat = 253 := rfl
    rcases hd with h | h
    · left; omega
    · right; omega
  have hDisjTD : spansDisjoint (b.slotPtr iTarget.val) (UInt64.ofNat (88 + (b.acct iTarget).data.size))
      (b.slotPtr iDst.val) 253 := by
    have hd := serializeTx_nonDup_disj_slots c metas signers ix progId b.hB
      (Nat.lt_of_lt_of_le iTarget.isLt b.hLen) (Nat.lt_of_lt_of_le iDst.isLt b.hLen)
      (fun h => hNeTD (Fin.ext h)) (b.hNonDup iTarget hNdTgt) (b.hNonDup iDst hNdDst)
    have hSzT := b.hB.2.1 (b.accMeta iTarget) (List.getElem_mem (Nat.lt_of_lt_of_le iTarget.isLt b.hLen))
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hS88 : (UInt64.ofNat (88 + (b.acct iTarget).data.size)).toNat = 88 + (b.acct iTarget).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    dsimp only [TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta] at *
    unfold spansDisjoint; rw [hS88]; have : (253 : UInt64).toNat = 253 := rfl
    rcases hd with h | h
    · left; omega
    · right; omega
  have hSlotU : AccMemUnchanged s s' (b.slotPtr iTarget.val) (UInt64.ofNat (88 + (b.acct iTarget).data.size)) := by
    intro x hx
    have hAccX : ACC_MEM_LO.toNat ≤ x.toNat := by
      have hSv := (b.slot_spanValid hNdTgt).2
      unfold inSpan at hx; omega
    refine (hFr x hAccX fun hFp => ?_).symm
    rcases (show SplTokenSpecs.SplTransferFootprint (b.slotPtr iSrc.val) (b.slotPtr iDst.val) x →
        inSpan (b.slotPtr iSrc.val) 253 x ∨ inSpan (b.slotPtr iDst.val) 253 x from fun hFp => by
      have hSD := dataPtr_toNat_of_lt (a := b.slotPtr iSrc.val) (by omega)
      have hDD := dataPtr_toNat_of_lt (a := b.slotPtr iDst.val) (by omega)
      have h64 : (64 : UInt64).toNat = 64 := rfl
      have hS64 : (AccountView.dataPtr (b.slotPtr iSrc.val) + 64).toNat = (b.slotPtr iSrc.val).toNat + 152 := by
        rw [u64_add_toNat_noWrap (by omega), hSD, h64]
      have hD64 : (AccountView.dataPtr (b.slotPtr iDst.val) + 64).toNat = (b.slotPtr iDst.val).toNat + 152 := by
        rw [u64_add_toNat_noWrap (by omega), hDD, h64]
      unfold SplTokenSpecs.SplTransferFootprint inSpan at *
      have : (8 : UInt64).toNat = 8 := rfl; have : (253 : UInt64).toNat = 253 := rfl
      rcases hFp with h | h
      · left; rw [hS64] at h; omega
      · right; rw [hD64] at h; omega) hFp with hS | hD
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjTS) hx hS
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjTD) hx hD
  have hDataU : AccMemUnchanged s s' (b.dataPtr iTarget.val) (UInt64.ofNat (b.acct iTarget).data.size) := by
    have hSv := (b.slot_spanValid hNdTgt).2
    have hSzT := b.hB.2.1 (b.accMeta iTarget) (List.getElem_mem (Nat.lt_of_lt_of_le iTarget.isLt b.hLen))
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hS88 : (UInt64.ofNat (88 + (b.acct iTarget).data.size)).toNat = 88 + (b.acct iTarget).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hSD : (UInt64.ofNat (b.acct iTarget).data.size).toNat = (b.acct iTarget).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h88 : (88 : UInt64).toNat = 88 := rfl
    change AccMemUnchanged s s' (b.slotPtr iTarget.val + 88) (UInt64.ofNat (b.acct iTarget).data.size)
    exact hSlotU.subspan hSv (by rw [h88, hSD, hS88]; omega)
  have hSigAuth : SplTokenSpecs.accCallerSigner s (b.slotPtr iAuth.val) = true := by
    rcases hSig with ⟨a, hMem, hKeyEq, hSigA⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · have hIdx : iSrc = iAuth := Classical.byContradiction fun hNe => by
        rw [hSrc.1, hAuth.1] at hKeyEq
        exact b.key_ne hNe hNdSrc hNdAuth hKeyEq
      subst hIdx
      exact hSigA
    · have hIdx : iMint = iAuth := Classical.byContradiction fun hNe => by
        rw [hMint.1, hAuth.1] at hKeyEq
        exact b.key_ne hNe hNdMint hNdAuth hKeyEq
      subst hIdx
      exact hSigA
    · have hIdx : iDst = iAuth := Classical.byContradiction fun hNe => by
        rw [hDst.1, hAuth.1] at hKeyEq
        exact b.key_ne hNe hNdDst hNdAuth hKeyEq
      subst hIdx
      exact hSigA
    · exact hSigA
  exact ⟨hDataU, hSlotU, hBalLe, hNoOv, hSB, hDB, hSigAuth⟩

/-- Preserve ANY `svm_struct` `<Struct>.read` across user-signed `CPI.tokenTransferChecked`
    in a `TxSlotBundle`. -/
theorem splTransfer_bundle_preserves_struct_read
    {α : Type} (readFn : SvmState → Ptr → α) {sz : UInt64}
    (hAgree : ∀ {s1 s2 : SvmState} {base : Ptr},
      SpanValid base sz → AccMemUnchanged s1 s2 base sz → readFn s2 base = readFn s1 base)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iTok iSrc iMint iDst iAuth iTarget : Fin k}
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true)
    (hNdMint : b.nonDup iMint = true) (hNdDst : b.nonDup iDst = true)
    (hNdAuth : b.nonDup iAuth = true) (hNdTgt : b.nonDup iTarget = true)
    (hNeSD : iSrc ≠ iDst) (hNeTS : iTarget ≠ iSrc) (hNeTD : iTarget ≠ iDst)
    (hTokId : b.key iTok = splTokenProgId)
    (hSrcSz : 165 ≤ (b.acct iSrc).data.size) (hDstSz : 165 ≤ (b.acct iDst).data.size)
    (hMintSz : 82 ≤ (b.acct iMint).data.size)
    (hSv : SpanValid (b.dataPtr iTarget.val) sz) (hSz : sz.toNat ≤ (b.acct iTarget).data.size)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hDel0 : s.readU32 (b.dataPtr iSrc.val + 72) = 0)
    (hNonNat : s.readU32 (b.dataPtr iSrc.val + 109) = 0)
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 376 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amt : UInt64} {dec : UInt8}
    (hOk : CPI.tokenTransferChecked (b.slotPtr iTok.val) (b.slotPtr iSrc.val)
      (b.slotPtr iMint.val) (b.slotPtr iDst.val) (b.slotPtr iAuth.val) amt dec s = .ok () s') :
    readFn s' (b.dataPtr iTarget.val) = readFn s (b.dataPtr iTarget.val) := by
  have ⟨hDataU, _⟩ := splTransfer_bundle_preserves_slot b hPol hNdTok hNdSrc hNdMint hNdDst hNdAuth hNdTgt
    hNeSD hNeTS hNeTD hTokId hSrcSz hDstSz hMintSz hPre hDel0 hNonNat hHand hSpLo hSpHi hOk
  have hSzI : (b.acct iTarget).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta iTarget) (List.getElem_mem (Nat.lt_of_lt_of_le iTarget.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have hSub := hDataU.subspan (b.slot_spanValid hNdTgt).1 (off := 0) (subSz := sz) (by
    rw [h0, Nat.zero_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hSz)
  rw [u64_add_0] at hSub
  exact hAgree hSv hSub

/-- Preserve BOTH `sa.readHdr`, `sa.slotView`, and `sa.slotList` of a `TypedStructArray`
    across user-signed `CPI.tokenTransferChecked` in `TxSlotBundle`. -/
theorem splTransfer_bundle_preserves_structArray
    {H E : Type} (sa : TypedStructArray H E)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iTok iSrc iMint iDst iAuth iTarget : Fin k}
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true)
    (hNdMint : b.nonDup iMint = true) (hNdDst : b.nonDup iDst = true)
    (hNdAuth : b.nonDup iAuth = true) (hNdTgt : b.nonDup iTarget = true)
    (hNeSD : iSrc ≠ iDst) (hNeTS : iTarget ≠ iSrc) (hNeTD : iTarget ≠ iDst)
    (hTokId : b.key iTok = splTokenProgId)
    (hSrcSz : 165 ≤ (b.acct iSrc).data.size) (hDstSz : 165 ≤ (b.acct iDst).data.size)
    (hMintSz : 82 ≤ (b.acct iMint).data.size)
    (hSv : SpanValid (b.dataPtr iTarget.val) sa.totalSize)
    (hSz : sa.totalSize.toNat ≤ (b.acct iTarget).data.size)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hDel0 : s.readU32 (b.dataPtr iSrc.val + 72) = 0)
    (hNonNat : s.readU32 (b.dataPtr iSrc.val + 109) = 0)
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 376 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amt : UInt64} {dec : UInt8}
    (hOk : CPI.tokenTransferChecked (b.slotPtr iTok.val) (b.slotPtr iSrc.val)
      (b.slotPtr iMint.val) (b.slotPtr iDst.val) (b.slotPtr iAuth.val) amt dec s = .ok () s') :
    sa.readHdr s' (b.dataPtr iTarget.val) = sa.readHdr s (b.dataPtr iTarget.val) ∧
    sa.slotView s' (b.dataPtr iTarget.val) = sa.slotView s (b.dataPtr iTarget.val) ∧
    sa.slotList s' (b.dataPtr iTarget.val) = sa.slotList s (b.dataPtr iTarget.val) := by
  have hf := sa.frame_of_spanValid hSv
  have ⟨hDataU, _⟩ := splTransfer_bundle_preserves_slot b hPol hNdTok hNdSrc hNdMint hNdDst hNdAuth hNdTgt
    hNeSD hNeTS hNeTD hTokId hSrcSz hDstSz hMintSz hPre hDel0 hNonNat hHand hSpLo hSpHi hOk
  have hHdr := splTransfer_bundle_preserves_struct_read sa.hdr.read sa.hdr.read_local b hPol
    hNdTok hNdSrc hNdMint hNdDst hNdAuth hNdTgt hNeSD hNeTS hNeTD hTokId hSrcSz hDstSz hMintSz
    hf.hdr_spanValid (by have := sa.totalSize_toNat; omega) hPre hDel0 hNonNat hHand hSpLo hSpHi hOk
  have hFit : sa.hdr.size.toNat + sa.count.toNat * sa.stride.toNat ≤ (b.acct iTarget).data.size := by
    rw [← sa.totalSize_toNat]; exact hSz
  have hSnap := (b.arraySnapshot_of_unchanged hNdTgt hDataU hf hFit sa.elem.read
    (fun hv hEq => sa.elem_local hv hEq)).symm
  have hView : sa.slotView s' (b.dataPtr iTarget.val) = sa.slotView s (b.dataPtr iTarget.val) := by
    funext j
    have hG := congrArg (fun xs : List E => xs[j.val]?) hSnap
    simpa [TypedStructArray.slotList, arraySnapshot, arrayView, TypedStructArray.slotView,
           TypedStructArray.arrBase] using hG
  exact ⟨hHdr, hView, hSnap⟩

/-- Chain-level `commitTx` bridge for user-signed `CPI.tokenTransferChecked` in `TxSlotBundle`. -/
theorem splTransfer_bundle_commitTx
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iTok iSrc iMint iDst iAuth : Fin k}
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true)
    (hNdMint : b.nonDup iMint = true) (hNdDst : b.nonDup iDst = true)
    (hNdAuth : b.nonDup iAuth = true)
    (hNeSD : iSrc ≠ iDst) (hTokId : b.key iTok = splTokenProgId)
    {srcAcct dstAcct : ChainAcct}
    (hSrcGet : c.accts (b.key iSrc) = some srcAcct) (hDstGet : c.accts (b.key iDst) = some dstAcct)
    (hSrcLam : srcAcct.lamports ≠ 0) (hDstLam : dstAcct.lamports ≠ 0)
    (hSrcInit : srcAcct.isInitSplTokenV1) (hDstInit : dstAcct.isInitSplTokenV1)
    (hSrcDel0 : srcAcct.splDelegateOpt = 0) (hSrcNonNat : srcAcct.splIsNative = 0)
    (hMintSz : 82 ≤ (b.acct iMint).data.size)
    {dirty : List Nat} {sMid sPost : SvmState}
    (hPre : MemStackOr b.sPre sMid (b.inDirtyDataSlots dirty))
    (hCleanTok : iTok.val ∉ dirty) (hCleanSrc : iSrc.val ∉ dirty)
    (hCleanMint : iMint.val ∉ dirty) (hCleanDst : iDst.val ∉ dirty) (hCleanAuth : iAuth.val ∉ dirty)
    (hHand : sMid.cpiHandler = hCpi)
    (hPriv : sMid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : 376 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amt : UInt64} {dec : UInt8}
    (hOk : CPI.tokenTransferChecked (b.slotPtr iTok.val) (b.slotPtr iSrc.val)
      (b.slotPtr iMint.val) (b.slotPtr iDst.val) (b.slotPtr iAuth.val) amt dec sMid = .ok () sPost) :
    b.key iAuth ∈ signers ∧
    (∃ src', (commitTx c metas signers sPost).accts (b.key iSrc) = some src' ∧
      src'.isInitSplTokenV1 ∧ src'.owner = splTokenProgId ∧ src'.data.size = 165 ∧
      src'.splMint = srcAcct.splMint ∧ src'.splOwner = srcAcct.splOwner ∧
      src'.splState = 1 ∧ src'.splDelegateOpt = 0 ∧ src'.splIsNative = 0 ∧
      amt.toNat ≤ srcAcct.splAmount.toNat ∧ src'.splAmount = srcAcct.splAmount - amt) ∧
    (∃ dst', (commitTx c metas signers sPost).accts (b.key iDst) = some dst' ∧
      dst'.isInitSplTokenV1 ∧ dst'.owner = splTokenProgId ∧ dst'.data.size = 165 ∧
      dst'.splMint = dstAcct.splMint ∧ dst'.splOwner = dstAcct.splOwner ∧
      dst'.splState = 1 ∧ dst'.splDelegateOpt = dstAcct.splDelegateOpt ∧ dst'.splIsNative = 0 ∧
      dstAcct.splAmount.toNat + amt.toNat < 2 ^ 64 ∧ dst'.splAmount = dstAcct.splAmount + amt) := by
  have hPreSlots : MemStackOr b.sPre sMid (b.inDirtySlots dirty) :=
    hPre.weaken fun _ hx => b.inDirtyDataSlots_sub_inDirtySlots hx
  have hAg : ∀ (i : Fin k) (n : Nat), b.nonDup i = true → i.val ∉ dirty →
      n ≤ 88 + (b.acct i).data.size →
      ∀ x, inSpanNat (b.slotPtr i.val) n x → sMid.mem x = b.sPre.mem x := fun i n hnd hcl hn x hx => by
    have hU := (b.slot_unchanged_of_memStackOr hPreSlots hnd hcl).1
    have hSv := (b.slot_spanValid hnd).2
    have hSzI := b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hS88 : (UInt64.ofNat (88 + (b.acct i).data.size)).toNat = 88 + (b.acct i).data.size := by
      dsimp only [TxSlotBundle.acct, TxSlotBundle.accMeta, TxSlotBundle.key] at *
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    unfold inSpanNat at hx
    exact (hU x (by unfold inSpan; rw [hS88]; omega)).symm
  have hOrS : b.acct iSrc = srcAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hSrcGet]
  have hOrD : b.acct iDst = dstAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hDstGet]
  let S : SplTokenSpecs.SplTransferSlots c metas signers ix progId sMid :=
    { iTok := iTok.val, iSrc := iSrc.val, iMint := iMint.val, iDst := iDst.val, iAuth := iAuth.val
      hiTok := Nat.lt_of_lt_of_le iTok.isLt b.hLen
      hiSrc := Nat.lt_of_lt_of_le iSrc.isLt b.hLen
      hiMint := Nat.lt_of_lt_of_le iMint.isLt b.hLen
      hiDst := Nat.lt_of_lt_of_le iDst.isLt b.hLen
      hiAuth := Nat.lt_of_lt_of_le iAuth.isLt b.hLen
      hNeSD := fun h => hNeSD (Fin.ext h)
      hNdTok := b.hNonDup iTok hNdTok, hNdSrc := b.hNonDup iSrc hNdSrc
      hNdMint := b.hNonDup iMint hNdMint, hNdDst := b.hNonDup iDst hNdDst
      hNdAuth := b.hNonDup iAuth hNdAuth
      hTokKey := hTokId
      srcAcct := srcAcct, dstAcct := dstAcct
      hSrcGet := hSrcGet, hDstGet := hDstGet
      hSrcInit := hSrcInit, hDstInit := hDstInit
      hSrcDel0 := hSrcDel0, hSrcNonNat := hSrcNonNat
      hAgreeTok := hAg iTok 88 hNdTok hCleanTok (by omega)
      hAgreeSrc := hAg iSrc 253 hNdSrc hCleanSrc (by rw [hOrS, hSrcInit.2.1]; omega)
      hAgreeMint := hAg iMint 170 hNdMint hCleanMint (by omega)
      hAgreeDst := hAg iDst 253 hNdDst hCleanDst (by rw [hOrD, hDstInit.2.1]; omega)
      hAgreeAuth := hAg iAuth 88 hNdAuth hCleanAuth (by omega)
      hPriv := hPriv }
  have hC := SplTokenSpecs.commitTx_tokenTransferChecked_ok b.hB hPol S hSrcLam hDstLam hHand hSpLo hSpHi hOk
  exact ⟨hC.1, hC.2.1, hC.2.2.1⟩

/-- **1-Call DeFi Bridge for Account Mutation + User-Signed `CPI.tokenTransferChecked`**:
    Combines `TypedStructArray` preservation, `commitTx` account readback for `iTarget`,
    SPL balance credit/debit on `iSrc`/`iDst`, and preservation of all untouched accounts. -/
theorem splTransfer_bundle_structArray_commitTx
    {H E : Type} (sa : TypedStructArray H E)
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iTok iSrc iMint iDst iAuth iTarget : Fin k}
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true)
    (hNdMint : b.nonDup iMint = true) (hNdDst : b.nonDup iDst = true)
    (hNdAuth : b.nonDup iAuth = true) (hNdTgt : b.nonDup iTarget = true)
    (hNeSD : iSrc ≠ iDst) (hNeTS : iTarget ≠ iSrc) (hNeTD : iTarget ≠ iDst)
    (hTokId : b.key iTok = splTokenProgId)
    {tgtAcct srcAcct dstAcct : ChainAcct}
    (hTgtGet : c.accts (b.key iTarget) = some tgtAcct)
    (hTgtLam : tgtAcct.lamports ≠ 0)
    (hTgtWrt : metaIsWritable metas (b.key iTarget) = true)
    (hTgtSz : sa.totalSize.toNat ≤ tgtAcct.data.size)
    (hSrcGet : c.accts (b.key iSrc) = some srcAcct) (hDstGet : c.accts (b.key iDst) = some dstAcct)
    (hSrcLam : srcAcct.lamports ≠ 0) (hDstLam : dstAcct.lamports ≠ 0)
    (hSrcInit : srcAcct.isInitSplTokenV1) (hDstInit : dstAcct.isInitSplTokenV1)
    (hSrcDel0 : srcAcct.splDelegateOpt = 0) (hSrcNonNat : srcAcct.splIsNative = 0)
    (hMintSz : 82 ≤ (b.acct iMint).data.size)
    {sMid sPost : SvmState}
    (hPre : MemStackOr b.sPre sMid (b.inDirtyDataSlots [iTarget.val]))
    (hCleanTok : iTok.val ≠ iTarget.val) (hCleanMint : iMint.val ≠ iTarget.val) (hCleanAuth : iAuth.val ≠ iTarget.val)
    (hHand : sMid.cpiHandler = hCpi)
    (hPriv : sMid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : 376 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amt : UInt64} {dec : UInt8}
    (hOk : CPI.tokenTransferChecked (b.slotPtr iTok.val) (b.slotPtr iSrc.val)
      (b.slotPtr iMint.val) (b.slotPtr iDst.val) (b.slotPtr iAuth.val) amt dec sMid = .ok () sPost) :
    b.key iAuth ∈ signers ∧
    (∃ tgt', (commitTx c metas signers sPost).accts (b.key iTarget) = some tgt' ∧
      tgt'.owner = tgtAcct.owner ∧ tgt'.data.size = tgtAcct.data.size ∧ tgt'.executable = tgtAcct.executable ∧
      sa.readHdrBytes tgt'.data = sa.readHdr sMid (b.dataPtr iTarget.val) ∧
      sa.slotListBytes tgt'.data = sa.slotList sMid (b.dataPtr iTarget.val)) ∧
    (∃ src', (commitTx c metas signers sPost).accts (b.key iSrc) = some src' ∧
      src'.isInitSplTokenV1 ∧ src'.owner = splTokenProgId ∧ src'.data.size = 165 ∧
      src'.splMint = srcAcct.splMint ∧ src'.splOwner = srcAcct.splOwner ∧
      src'.splState = 1 ∧ src'.splDelegateOpt = 0 ∧ src'.splIsNative = 0 ∧
      amt.toNat ≤ srcAcct.splAmount.toNat ∧ src'.splAmount = srcAcct.splAmount - amt) ∧
    (∃ dst', (commitTx c metas signers sPost).accts (b.key iDst) = some dst' ∧
      dst'.isInitSplTokenV1 ∧ dst'.owner = splTokenProgId ∧ dst'.data.size = 165 ∧
      dst'.splMint = dstAcct.splMint ∧ dst'.splOwner = dstAcct.splOwner ∧
      dst'.splState = 1 ∧ dst'.splDelegateOpt = dstAcct.splDelegateOpt ∧ dst'.splIsNative = 0 ∧
      dstAcct.splAmount.toNat + amt.toNat < 2 ^ 64 ∧ dst'.splAmount = dstAcct.splAmount + amt) ∧
    (∀ key a, key ≠ b.key iTarget → key ≠ b.key iSrc → key ≠ b.key iDst →
      c.accts key = some a → (metaIsWritable metas key = true → a.lamports ≠ 0) →
      (commitTx c metas signers sPost).accts key = some a) := by
  have hOrS : b.acct iSrc = srcAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hSrcGet]
  have hOrD : b.acct iDst = dstAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hDstGet]
  have hOrT : b.acct iTarget = tgtAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hTgtGet]
  have hPreSlots : MemStackOr b.sPre sMid (b.inDirtySlots [iTarget.val]) :=
    hPre.weaken fun _ hx => b.inDirtyDataSlots_sub_inDirtySlots hx
  have hSrcNotMem : iSrc.val ∉ [iTarget.val] := by
    intro hm; exact hNeTS (Fin.ext (List.mem_singleton.mp hm)).symm
  have hSrcUnch := (b.slot_unchanged_of_memStackOr hPreSlots hNdSrc hSrcNotMem).2
  have hSrcSv := (b.slot_spanValid hNdSrc).1
  have hSrcSzI : (b.acct iSrc).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta iSrc) (List.getElem_mem (Nat.lt_of_lt_of_le iSrc.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hS165 : (UInt64.ofNat (b.acct iSrc).data.size).toNat = 165 := by
    rw [hOrS, hSrcInit.2.1]; rfl
  have hOrS_raw : c.acctOrEmpty (metas[iSrc.val]'(Nat.lt_of_lt_of_le iSrc.isLt b.hLen)).key = srcAcct := hOrS
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h109 : (109 : UInt64).toNat = 109 := rfl
  have hDel0 : sMid.readU32 (b.dataPtr iSrc.val + 72) = 0 := by
    have hEq := (hSrcUnch.readU32 hSrcSv (off := 72) (by rw [hS165, h72]; omega)).symm
    have hPreR := serializeTx_slot_readU32 c metas signers ix progId b.hB
      (Nat.lt_of_lt_of_le iSrc.isLt b.hLen) (b.hNonDup iSrc hNdSrc) 72 (by rw [hOrS_raw, hSrcInit.2.1]; decide)
    rw [show (UInt64.ofNat 72) = 72 from rfl, hOrS_raw] at hPreR
    change sMid.readU32 (b.dataPtr iSrc.val + 72) = b.sPre.readU32 (b.dataPtr iSrc.val + 72) at hEq
    exact hEq.trans (hPreR.trans hSrcDel0)
  have hNonNat : sMid.readU32 (b.dataPtr iSrc.val + 109) = 0 := by
    have hEq := (hSrcUnch.readU32 hSrcSv (off := 109) (by rw [hS165, h109]; omega)).symm
    have hPreR := serializeTx_slot_readU32 c metas signers ix progId b.hB
      (Nat.lt_of_lt_of_le iSrc.isLt b.hLen) (b.hNonDup iSrc hNdSrc) 109 (by rw [hOrS_raw, hSrcInit.2.1]; decide)
    rw [show (UInt64.ofNat 109) = 109 from rfl, hOrS_raw] at hPreR
    change sMid.readU32 (b.dataPtr iSrc.val + 109) = b.sPre.readU32 (b.dataPtr iSrc.val + 109) at hEq
    exact hEq.trans (hPreR.trans hSrcNonNat)
  have ⟨hDataU, hSlotU, _⟩ := splTransfer_bundle_preserves_slot b hPol hNdTok hNdSrc hNdMint hNdDst hNdAuth hNdTgt
    hNeSD hNeTS hNeTD hTokId (by rw [hOrS, hSrcInit.2.1]; decide) (by rw [hOrD, hDstInit.2.1]; decide) hMintSz
    hPre hDel0 hNonNat hHand hSpLo hSpHi hOk
  have hHdrPre := b.hdr_unchanged_of_inDirtyDataSlots hPre hNdTgt
  have hHdrPost : AccMemUnchanged sMid sPost (b.slotPtr iTarget.val) 88 := by
    have hSv := (b.slot_spanValid hNdTgt).2
    have hSzI := b.hB.2.1 (b.accMeta iTarget) (List.getElem_mem (Nat.lt_of_lt_of_le iTarget.isLt b.hLen))
    have hS88 : (UInt64.ofNat (88 + (b.acct iTarget).data.size)).toNat = 88 + (b.acct iTarget).data.size := by
      dsimp only [TxSlotBundle.acct, TxSlotBundle.accMeta, TxSlotBundle.key] at *
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hSub := hSlotU.subspan hSv (off := 0) (subSz := 88) (by rw [h0, Nat.zero_add, h88, hS88]; omega)
    rw [u64_add_0] at hSub; exact hSub
  obtain ⟨tgt', hTgtC, hTgtO, hTgtS, hTgtE, hTgtH, _, hTgtL⟩ :=
    sa.readBytes_commitTx_of_accUnch b hNdTgt hTgtGet hTgtSz hTgtWrt hTgtLam (hHdrPre.trans hHdrPost) hDataU
  have hAg : ∀ (i : Fin k) (n : Nat), b.nonDup i = true → i.val ∉ [iTarget.val] →
      n ≤ 88 + (b.acct i).data.size →
      ∀ x, inSpanNat (b.slotPtr i.val) n x → sMid.mem x = b.sPre.mem x := fun i n hnd hcl hn x hx => by
    have hU := (b.slot_unchanged_of_memStackOr hPreSlots hnd hcl).1
    have hSv := (b.slot_spanValid hnd).2
    have hSzI := b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
    have hS88 : (UInt64.ofNat (88 + (b.acct i).data.size)).toNat = 88 + (b.acct i).data.size := by
      dsimp only [TxSlotBundle.acct, TxSlotBundle.accMeta, TxSlotBundle.key] at *
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    unfold inSpanNat at hx
    exact (hU x (by unfold inSpan; rw [hS88]; omega)).symm
  let S : SplTokenSpecs.SplTransferSlots c metas signers ix progId sMid :=
    { iTok := iTok.val, iSrc := iSrc.val, iMint := iMint.val, iDst := iDst.val, iAuth := iAuth.val
      hiTok := Nat.lt_of_lt_of_le iTok.isLt b.hLen
      hiSrc := Nat.lt_of_lt_of_le iSrc.isLt b.hLen
      hiMint := Nat.lt_of_lt_of_le iMint.isLt b.hLen
      hiDst := Nat.lt_of_lt_of_le iDst.isLt b.hLen
      hiAuth := Nat.lt_of_lt_of_le iAuth.isLt b.hLen
      hNeSD := fun h => hNeSD (Fin.ext h)
      hNdTok := b.hNonDup iTok hNdTok, hNdSrc := b.hNonDup iSrc hNdSrc
      hNdMint := b.hNonDup iMint hNdMint, hNdDst := b.hNonDup iDst hNdDst
      hNdAuth := b.hNonDup iAuth hNdAuth
      hTokKey := hTokId
      srcAcct := srcAcct, dstAcct := dstAcct
      hSrcGet := hSrcGet, hDstGet := hDstGet
      hSrcInit := hSrcInit, hDstInit := hDstInit
      hSrcDel0 := hSrcDel0, hSrcNonNat := hSrcNonNat
      hAgreeTok := hAg iTok 88 hNdTok (by simpa using hCleanTok) (by omega)
      hAgreeSrc := hAg iSrc 253 hNdSrc hSrcNotMem (by rw [hOrS, hSrcInit.2.1]; omega)
      hAgreeMint := hAg iMint 170 hNdMint (by simpa using hCleanMint) (by omega)
      hAgreeDst := hAg iDst 253 hNdDst (by intro hm; exact hNeTD (Fin.ext (List.mem_singleton.mp hm)).symm)
        (by rw [hOrD, hDstInit.2.1]; omega)
      hAgreeAuth := hAg iAuth 88 hNdAuth (by simpa using hCleanAuth) (by omega)
      hPriv := hPriv }
  have hC := SplTokenSpecs.commitTx_tokenTransferChecked_ok b.hB hPol S hSrcLam hDstLam hHand hSpLo hSpHi hOk
  refine ⟨hC.1, ⟨tgt', hTgtC, hTgtO, hTgtS, hTgtE, hTgtH, hTgtL⟩, hC.2.1, hC.2.2.1, ?_⟩
  intro key a hkT hkS hkD hGet hLive
  refine hC.2.2.2 key a hkS hkD hGet hLive fun j hj hkj hndj x hx => ?_
  have hjT : j ≠ iTarget.val := fun h => hkT (by subst h; exact hkj.symm)
  have hIJ := serializeTx_slot_info c metas signers ix progId b.hB hj hndj
  have hIT := b.slot_info hNdTgt
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 := by
    rw [u64_add_toNat_noWrap (by omega), h40n]
  have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := by unfold inSpanNat at hx; omega
  have hOrJ : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hGet]
  have hDJ := serializeTx_nonDup_disj_slots c metas signers ix progId b.hB
    hj (Nat.lt_of_lt_of_le iTarget.isLt b.hLen) hjT hndj (b.hNonDup iTarget hNdTgt)
  rw [hOrJ] at hDJ
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hTD : (b.dataPtr iTarget.val).toNat = (b.slotPtr iTarget.val).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr iTarget.val) (by omega)
  exact hPre x (fun hIn => by
    rcases hIn with hL | ⟨q, hqM, _, hqIn⟩
    · exact hNotSt hL
    · have hqEq : q = iTarget := Fin.ext (List.mem_singleton.mp hqM)
      subst hqEq
      unfold inSpanNat at hx hqIn
      dsimp only [TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs,
        TxSlotBundle.acct, TxSlotBundle.accMeta, TxSlotBundle.key] at *
      rw [hTD] at hqIn
      rcases hDJ with h1 | h2 <;> omega)

end LeanSVM.Verify
