import LeanSVM.Verify.DslSplSelfAuthV1

/-!
A token account that is its own authority pays: the slots of a transaction, after the program wrote other accounts,
give the geometry that the transfer lemmas of `DslSplSelfAuthCore` and `DslSplSelfAuthV1` ask.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplSelfAuth

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiInvokeAuto.CpiMarshalForward
open LeanSVM.Verify.Token2022Cpi LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward TxCommitFrame

theorem TxSlotBundle.transferViewsGeomSelfAuth_of_mid {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {dirty : List Nat} {mid : SvmState}
    {iTok iSrc iMint iDst : Fin n}
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty))
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hOrig : mid.callerSlots = b.sPre.callerSlots)
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true)
    (hNdMint : b.nonDup iMint = true) (hNdDst : b.nonDup iDst = true)
    (hNodup3 : ([iSrc, iMint, iDst] : List (Fin n)).Nodup)
    (hSrcWr : metaIsWritable ms (b.key iSrc) = true)
    (hDstWr : metaIsWritable ms (b.key iDst) = true)
    (hSrcNonExec : (b.acct iSrc).executable = false)
    (hDstNonExec : (b.acct iDst).executable = false)
    (hLensMax : ∀ j ∈ ([iSrc, iMint, iDst] : List (Fin n)), (b.acct j).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (hTxOk : mid.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : mid.cpiBaselineMem = none)
    (hUnlinked : pubkeyToBytes (b.key iTok) ∉ mid.linkedCalleeProgs) :
    TransferViewsGeomSelfAuth mid (b.slotPtr iTok.val) (b.slotPtr iSrc.val)
      (b.slotPtr iMint.val) (b.slotPtr iDst.val) := by
  have hCaller : ∀ i : Fin n, b.nonDup i = true → CallerAccount mid (b.slotPtr i.val) := fun i hi => by
    obtain ⟨hLo, hHi, _⟩ := b.slot_info hi
    have recorded := CpiCallerTransport.callerRecorded_of_serialized b hi (s := mid) hOrig fun x hx =>
      hPre x fun h => h.elim
        (fun hLt => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_trans hLt (by decide))
          (CpiCallerFrame.CallerHeaderByte.input_le b.validInput hx)))
        (fun hw => CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots b hw hx)
    refine ⟨hLo, by omega, ?_, recorded⟩
    rw [hPriv, b.bundle_callerSlotPrivileges_at hi]
    simp
  have hRec : ∀ i : Fin n, b.nonDup i = true → OwnRecord mid (b.slotPtr i.val) := fun i hi => by
    have info := b.slot_info hi
    have header := b.hdr_unchanged_of_inDirtyDataSlots hPre hi
    refine (OwnRecord.of_bundle b hi).of_header hOrig (by omega) fun x from_ to_ _ => ?_
    refine (header x ?_).symm
    have size : (88 : UInt64).toNat = 88 := rfl
    unfold inSpan
    omega
  have hCon : ∀ (i : Fin n) (w : Bool), b.nonDup i = true → (!w || !(b.acct i).executable) = true →
      AgaveAuto.CallerSlotConsistent mid (b.slotPtr i.val) w := fun i w hi hEx =>
    (CpiCallerTransport.callerSlotCert_of_serialized b hi hEx).of_memStackOr hOrig hPre
      fun _ hx => CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots b hx
  have hDisjSlot : ∀ (t a : Fin n), b.nonDup t = true → b.nonDup a = true →
      ∀ k : UInt64, k.toNat < 16 →
        ¬ inSpanNat (AccountView.dataPtr (b.slotPtr t.val) + 64) 8 (b.slotPtr a.val + ABI.accLamportsOffset + k) := by
    intro t a ht ha k hk hIn
    obtain ⟨_, hTHi, _⟩ := b.slot_info ht
    obtain ⟨_, hAHi, _⟩ := b.slot_info ha
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hTD := dataPtr_toNat_of_lt (a := b.slotPtr t.val) (by omega)
    have hT64 := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr t.val)) (c := 64) (k := 64) rfl (by omega)
    have hA72 := u64_add_k_toNat (p := b.slotPtr a.val) (c := ABI.accLamportsOffset) (k := 72) rfl (by omega)
    have hA72k := u64_add_toNat_noWrap (a := b.slotPtr a.val + ABI.accLamportsOffset) (b := k) (by omega)
    unfold inSpanNat at hIn
    by_cases hEq : t = a
    · subst hEq
      omega
    · have hD := TxCommitFrame.slotDisjoint hEq ht ha
      unfold TxCommitFrame.SlotDisjoint at hD
      omega
  have hKeyEq : ∀ i : Fin n, b.nonDup i = true → accKey mid (b.slotPtr i.val) = b.key i :=
    fun i hi => slot_key_mid b hi hPre
  refine {
    tokOk := slot_accPtrOk b hNdTok
    srcOk := slot_accPtrOk b hNdSrc
    mintOk := slot_accPtrOk b hNdMint
    dstOk := slot_accPtrOk b hNdDst
    caller := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hCaller iSrc hNdSrc
      · exact hCaller iMint hNdMint
      · exact hCaller iDst hNdDst
    mintRec := hRec iMint hNdMint
    nodup3 := by
      have hKeys : ([b.slotPtr iSrc.val, b.slotPtr iMint.val, b.slotPtr iDst.val].map (accKey mid)) =
          ([iSrc, iMint, iDst].map b.key) := by
        simp only [List.map_cons, List.map_nil, hKeyEq iSrc hNdSrc, hKeyEq iMint hNdMint, hKeyEq iDst hNdDst]
      rw [hKeys]
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ hNodup3
      intro x y hx hy hNe hEq
      have hNdOf : ∀ j ∈ ([iSrc, iMint, iDst] : List (Fin n)), b.nonDup j = true := by
        intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl
        · exact hNdSrc
        · exact hNdMint
        · exact hNdDst
      exact b.key_ne hNe (hNdOf x hx) (hNdOf y hy) hEq
    srcConW := hCon iSrc true hNdSrc (by simp [hSrcNonExec])
    srcConR := hCon iSrc false hNdSrc rfl
    mintCon := hCon iMint false hNdMint rfl
    dstCon := hCon iDst true hNdDst (by simp [hDstNonExec])
    srcWr := (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB hPriv
      (Nat.lt_of_lt_of_le iSrc.isLt b.hLen) (b.hNonDup iSrc hNdSrc)).mpr hSrcWr
    dstWr := (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB hPriv
      (Nat.lt_of_lt_of_le iDst.isLt b.hLen) (b.hNonDup iDst hNdDst)).mpr hDstWr
    srcSpan := slot_span_mid b hNdSrc hPre
    dstSpan := slot_span_mid b hNdDst hPre
    lensMax := by
      intro a ha
      have hMk : ∀ j : Fin n, b.nonDup j = true → j ∈ ([iSrc, iMint, iDst] : List (Fin n)) →
          mid.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := fun j hj hMem => by
        rw [slot_dataLen_mid b hj hPre]
        exact UInt64.le_iff_toNat_le.mpr (by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt64 b j)]
          exact hLensMax j hMem)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hMk iSrc hNdSrc (by simp)
      · exact hMk iMint hNdMint (by simp)
      · exact hMk iDst hNdDst (by simp)
    disjHdr := by
      intro a ha k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨hDisjSlot iSrc iSrc hNdSrc hNdSrc k hk, hDisjSlot iDst iSrc hNdDst hNdSrc k hk⟩
      · exact ⟨hDisjSlot iSrc iMint hNdSrc hNdMint k hk, hDisjSlot iDst iMint hNdDst hNdMint k hk⟩
      · exact ⟨hDisjSlot iSrc iDst hNdSrc hNdDst k hk, hDisjSlot iDst iDst hNdDst hNdDst k hk⟩
    txOk := hTxOk
    baseNone := hBaseNone
    unlinked := by
      rw [hKeyEq iTok hNdTok]
      exact hUnlinked
  }

end LeanSVM.Verify.DslSplSelfAuth
