import LeanSVM.Verify.DslSplForwardV1

/-!
Accounts at different positions of a transaction do not overlap (`SafeDistinct`, `verify_cpi_state_distinct`), and
what a classic SPL transfer writes is what the runtime copies back (`TxSlotBundle`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplForward

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.Token2022Cpi
open LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

/-! ### Section 2: `TxSlotBundle` Geometry & Universal `CpiWriteback` Bridges -/

theorem slot_accPtrOk {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n) {i : Fin n} (hnd : b.nonDup i = true) :
    AccPtrOk (b.slotPtr i.val) := by
  obtain ⟨hLo, hHi, _⟩ := b.slot_info hnd
  exact ⟨hLo, by omega⟩

theorem slot_size_lt64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n) (i : Fin n) :
    (b.acct i).data.size < 2 ^ 64 := by
  have h := b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  change (b.acct i).data.size + _ < _ at h
  omega

theorem slot_dataLen_mid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n) {dirty : List Nat}
    {mid : SvmState} {i : Fin n} (hnd : b.nonDup i = true)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty)) :
    mid.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size :=
  (b.slot_hdr_info_of_unchanged hnd (b.hdr_unchanged_of_inDirtyDataSlots hPre hnd)).2.2.1

theorem slot_key_mid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n) {dirty : List Nat}
    {mid : SvmState} {i : Fin n} (hnd : b.nonDup i = true)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty)) :
    accKey mid (b.slotPtr i.val) = b.key i :=
  (b.slot_hdr_info_of_unchanged hnd (b.hdr_unchanged_of_inDirtyDataSlots hPre hnd)).1

theorem slot_owner_mid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n) {dirty : List Nat}
    {mid : SvmState} {i : Fin n} (hnd : b.nonDup i = true)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty)) :
    accOwner mid (b.slotPtr i.val) = (b.acct i).owner :=
  (b.slot_hdr_info_of_unchanged hnd (b.hdr_unchanged_of_inDirtyDataSlots hPre hnd)).2.1

theorem slot_span_mid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n) {dirty : List Nat}
    {mid : SvmState} {i : Fin n} (hnd : b.nonDup i = true)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty)) :
    (AccountView.dataPtr (b.slotPtr i.val)).toNat +
      (mid.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
  obtain ⟨_, hHi, _⟩ := b.slot_info hnd
  have hLen := slot_dataLen_mid b hnd hPre
  rw [hLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt64 b i)]
  have hD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hM : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
  omega

/-- Accounts at different positions of a transaction have different addresses. -/
theorem slot_keys_nodup_mid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n) {dirty : List Nat} {mid : SvmState}
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty)) {is : List (Fin n)}
    (hNd : ∀ i ∈ is, b.nonDup i = true) (hIs : is.Nodup) :
    ((is.map fun i => b.slotPtr i.val).map (accKey mid)).Nodup := by
  refine List.pairwise_map.mpr (List.pairwise_map.mpr (hIs.imp_of_mem fun hx hy hNe hEq => ?_))
  rw [slot_key_mid b (hNd _ hx) hPre, slot_key_mid b (hNd _ hy) hPre] at hEq
  exact b.key_ne hNe (hNd _ hx) (hNd _ hy) hEq

/-- Construct `TransferAccounts` automatically from a `TxSlotBundle` and a dirty-data-slot frame. The authority can have
    the position of the source. -/
theorem TxSlotBundle.transferAccounts_of_mid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n)
    {dirty : List Nat} {mid : SvmState} {iTok iSrc iMint iDst iAuth : Fin n}
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty))
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hOrig : mid.callerSlots = b.sPre.callerSlots)
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true) (hNdMint : b.nonDup iMint = true)
    (hNdDst : b.nonDup iDst = true) (hNdAuth : b.nonDup iAuth = true)
    (hSrcWr : metaIsWritable ms (b.key iSrc) = true)
    (hDstWr : metaIsWritable ms (b.key iDst) = true)
    (hSrcNonExec : (b.acct iSrc).executable = false)
    (hDstNonExec : (b.acct iDst).executable = false)
    (hLensMax : ∀ j ∈ ([iSrc, iMint, iDst, iAuth] : List (Fin n)), (b.acct j).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (hTxOk : mid.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : mid.cpiBaselineMem = none)
    (hUnlinked : pubkeyToBytes (b.key iTok) ∉ mid.linkedCalleeProgs) :
    TransferAccounts mid (b.slotPtr iTok.val) (b.slotPtr iSrc.val) (b.slotPtr iMint.val)
      (b.slotPtr iDst.val) (b.slotPtr iAuth.val) := by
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
    authOk := slot_accPtrOk b hNdAuth
    mintRec := hRec iMint hNdMint
    authRec := hRec iAuth hNdAuth
    caller := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hCaller iSrc hNdSrc
      · exact hCaller iMint hNdMint
      · exact hCaller iDst hNdDst
      · exact hCaller iAuth hNdAuth
    srcCon := hCon iSrc true hNdSrc (by simp [hSrcNonExec])
    mintCon := hCon iMint false hNdMint rfl
    dstCon := hCon iDst true hNdDst (by simp [hDstNonExec])
    authCon := hCon iAuth false hNdAuth rfl
    srcWr := (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB hPriv
      (Nat.lt_of_lt_of_le iSrc.isLt b.hLen) (b.hNonDup iSrc hNdSrc)).mpr hSrcWr
    dstWr := (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB hPriv
      (Nat.lt_of_lt_of_le iDst.isLt b.hLen) (b.hNonDup iDst hNdDst)).mpr hDstWr
    srcSpan := slot_span_mid b hNdSrc hPre
    dstSpan := slot_span_mid b hNdDst hPre
    lensMax := by
      intro a ha
      have hMk : ∀ j : Fin n, b.nonDup j = true → j ∈ ([iSrc, iMint, iDst, iAuth] : List (Fin n)) →
          mid.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := fun j hj hMem => by
        rw [slot_dataLen_mid b hj hPre]
        exact UInt64.le_iff_toNat_le.mpr (by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt64 b j)]
          exact hLensMax j hMem)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hMk iSrc hNdSrc (by simp)
      · exact hMk iMint hNdMint (by simp)
      · exact hMk iDst hNdDst (by simp)
      · exact hMk iAuth hNdAuth (by simp)
    disjHdr := by
      intro a ha k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨hDisjSlot iSrc iSrc hNdSrc hNdSrc k hk, hDisjSlot iDst iSrc hNdDst hNdSrc k hk⟩
      · exact ⟨hDisjSlot iSrc iMint hNdSrc hNdMint k hk, hDisjSlot iDst iMint hNdDst hNdMint k hk⟩
      · exact ⟨hDisjSlot iSrc iDst hNdSrc hNdDst k hk, hDisjSlot iDst iDst hNdDst hNdDst k hk⟩
      · exact ⟨hDisjSlot iSrc iAuth hNdSrc hNdAuth k hk, hDisjSlot iDst iAuth hNdDst hNdAuth k hk⟩
    txOk := hTxOk
    baseNone := hBaseNone
    unlinked := by
      rw [hKeyEq iTok hNdTok]
      exact hUnlinked
  }

/-- Construct `TransferViewsGeom` automatically from a `TxSlotBundle` and a dirty-data-slot frame. -/
theorem TxSlotBundle.transferViewsGeom_of_mid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n)
    {dirty : List Nat} {mid : SvmState} {iTok iSrc iMint iDst iAuth : Fin n}
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty))
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hOrig : mid.callerSlots = b.sPre.callerSlots)
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true) (hNdMint : b.nonDup iMint = true)
    (hNdDst : b.nonDup iDst = true) (hNdAuth : b.nonDup iAuth = true)
    (hNodupIdx : ([iSrc, iMint, iDst, iAuth] : List (Fin n)).Nodup)
    (hSrcWr : metaIsWritable ms (b.key iSrc) = true)
    (hDstWr : metaIsWritable ms (b.key iDst) = true)
    (hSrcNonExec : (b.acct iSrc).executable = false)
    (hDstNonExec : (b.acct iDst).executable = false)
    (hLensMax : ∀ j ∈ ([iSrc, iMint, iDst, iAuth] : List (Fin n)), (b.acct j).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (hTxOk : mid.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : mid.cpiBaselineMem = none)
    (hUnlinked : pubkeyToBytes (b.key iTok) ∉ mid.linkedCalleeProgs) :
    TransferViewsGeom mid (b.slotPtr iTok.val) (b.slotPtr iSrc.val) (b.slotPtr iMint.val)
      (b.slotPtr iDst.val) (b.slotPtr iAuth.val) :=
  { TxSlotBundle.transferAccounts_of_mid b hPre hPriv hOrig hNdTok hNdSrc hNdMint hNdDst hNdAuth hSrcWr hDstWr
      hSrcNonExec hDstNonExec hLensMax hTxOk hBaseNone hUnlinked with
    nodup := slot_keys_nodup_mid b hPre (is := [iSrc, iMint, iDst, iAuth])
      (by simp [hNdSrc, hNdMint, hNdDst, hNdAuth]) hNodupIdx }

end LeanSVM.Verify.DslSplForward
