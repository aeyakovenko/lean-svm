import LeanSVM.Verify.DslSplSelfAuth2022

/-!
Self-authority (`auth = src`) chain-level precondition bundles, `TxSlotBundle` constructors,
and mid-state forward execution (SPL v1, Token-2022, and dynamic dual-program).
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

/-! ### 4. Chain-Level Self-Authority Preconditions & `TxSlotBundle` Constructors -/

/-- Chain-level classic SPL Token v1 self-authority (`auth = src`) preconditions (no `srcNoDel`!). -/
structure SplChainPreV1SelfAuth {ι α β : Type} (spl : SplTransferCall ι α β) (x : Query.Inputs ι)
    (v : α) (pid : Pubkey) : Prop where
  tokKey        : x.key spl.tokProg = splTokenProgId
  srcOwn        : (x.acct spl.src).owner = splTokenProgId
  dstOwn        : (x.acct spl.dst).owner = splTokenProgId
  mintOwn       : (x.acct spl.mint).owner = splTokenProgId
  srcSz         : (x.acct spl.src).data.size = 165
  dstSz         : (x.acct spl.dst).data.size = 165
  mintSz        : (x.acct spl.mint).data.size = 82
  mintInit      : byteArrayRead (x.acct spl.mint).data 45 = 1
  mintDec       : byteArrayRead (x.acct spl.mint).data 44 = spl.decimals v
  srcState      : byteArrayRead (x.acct spl.src).data 108 = 1
  dstState      : byteArrayRead (x.acct spl.dst).data 108 = 1
  srcNotNative  : byteArrayReadU32 (x.acct spl.src).data 109 = 0
  dstNotNative  : byteArrayReadU32 (x.acct spl.dst).data 109 = 0
  srcMint       : byteArrayReadPubkey (x.acct spl.src).data 0 = x.key spl.mint
  dstMint       : byteArrayReadPubkey (x.acct spl.dst).data 0 = x.key spl.mint
  srcSelfAuth   : byteArrayReadPubkey (x.acct spl.src).data 32 = x.key spl.src
  srcNotDelAuth : byteArrayReadU32 (x.acct spl.src).data 72 = 1 →
    byteArrayReadPubkey (x.acct spl.src).data 76 ≠ x.key spl.src
  srcNonExec    : (x.acct spl.src).executable = false
  dstNonExec    : (x.acct spl.dst).executable = false
  pdaOk         : match spl.auth with
    | .signer _ => True
    | .pda auth tag seedAcct bump =>
      pdaDerive (pda3SeedsBytes tag (x.key seedAcct) (bump v)) (pubkeyToBytes pid) = pubkeyToBytes (x.key auth) ∧
      ConcreteIsOffCurvePda (x.key auth)

/-- Chain-level Token-2022 165B / 170B `ImmutableOwner` ATA self-authority (`auth = src`)
    preconditions (no `srcNoDel`!). -/
structure SplChainPre2022SelfAuth {ι α β : Type} (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (x : Query.Inputs ι) (v : α) (pid : Pubkey) : Prop where
  tokKey        : x.key spl.tokProg = splToken2022ProgId
  srcOwn        : (x.acct spl.src).owner = splToken2022ProgId
  dstOwn        : (x.acct spl.dst).owner = splToken2022ProgId
  mintOwn       : (x.acct spl.mint).owner = splToken2022ProgId
  srcLayout     : ChainAcct2022Layout (x.acct spl.src)
  dstLayout     : ChainAcct2022Layout (x.acct spl.dst)
  mintSz        : (x.acct spl.mint).data.size = 82
  mintInit      : byteArrayRead (x.acct spl.mint).data 45 = 1
  mintDec       : byteArrayRead (x.acct spl.mint).data 44 = spl.decimals v
  mintAuthOpt   : byteArrayReadU32 (x.acct spl.mint).data 0 = 0 ∨ byteArrayReadU32 (x.acct spl.mint).data 0 = 1
  mintFrzOpt    : byteArrayReadU32 (x.acct spl.mint).data 46 = 0 ∨
    (allowKyc = true ∧ byteArrayReadU32 (x.acct spl.mint).data 46 = 1)
  srcState      : byteArrayRead (x.acct spl.src).data 108 = 1
  dstState      : byteArrayRead (x.acct spl.dst).data 108 = 1
  srcNotNative  : byteArrayReadU32 (x.acct spl.src).data 109 = 0
  dstNotNative  : byteArrayReadU32 (x.acct spl.dst).data 109 = 0
  srcDelOpt     : byteArrayReadU32 (x.acct spl.src).data 72 = 0 ∨ byteArrayReadU32 (x.acct spl.src).data 72 = 1
  srcNotDelAuth : byteArrayReadU32 (x.acct spl.src).data 72 = 1 →
    byteArrayReadPubkey (x.acct spl.src).data 76 ≠ x.key spl.src
  dstDelOpt     : byteArrayReadU32 (x.acct spl.dst).data 72 = 0 ∨ byteArrayReadU32 (x.acct spl.dst).data 72 = 1
  srcCloseOpt   : byteArrayReadU32 (x.acct spl.src).data 129 = 0 ∨ byteArrayReadU32 (x.acct spl.src).data 129 = 1
  dstCloseOpt   : byteArrayReadU32 (x.acct spl.dst).data 129 = 0 ∨ byteArrayReadU32 (x.acct spl.dst).data 129 = 1
  srcMint       : byteArrayReadPubkey (x.acct spl.src).data 0 = x.key spl.mint
  dstMint       : byteArrayReadPubkey (x.acct spl.dst).data 0 = x.key spl.mint
  srcSelfAuth   : byteArrayReadPubkey (x.acct spl.src).data 32 = x.key spl.src
  srcNonExec    : (x.acct spl.src).executable = false
  dstNonExec    : (x.acct spl.dst).executable = false
  pdaOk         : match spl.auth with
    | .signer _ => True
    | .pda auth tag seedAcct bump =>
      pdaDerive (pda3SeedsBytes tag (x.key seedAcct) (bump v)) (pubkeyToBytes pid) = pubkeyToBytes (x.key auth) ∧
      ConcreteIsOffCurvePda (x.key auth)

theorem SplChainPre2022SelfAuth.mintBytesOk {ι α β : Type} {spl : SplTransferCall ι α β}
    {allowKyc : Bool} {x : Query.Inputs ι} {v : α} {pid : Pubkey}
    (pre : SplChainPre2022SelfAuth spl allowKyc x v pid) :
    mint2022BytesOk (x.acct spl.mint) (x.key spl.tokProg) (spl.decimals v) allowKyc = true := by
  unfold mint2022BytesOk
  rcases pre.mintFrzOpt with h0 | ⟨hKyc, _⟩
  · simp [pre.tokKey, pre.mintOwn, pre.mintInit, pre.mintDec, pre.mintSz, h0, BASE_MINT_SIZE]
  · simp [pre.tokKey, pre.mintOwn, pre.mintInit, pre.mintDec, pre.mintSz, hKyc, BASE_MINT_SIZE]

/-- Dynamic dual-program self-authority precondition: either SPL Token v1 (165B, safe mint)
    OR Token-2022 (165B / 170B `ImmutableOwner` ATA, safe mint). -/
def SplChainPreDynSelfAuth {ι α β : Type} (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (x : Query.Inputs ι) (v : α) (pid : Pubkey) : Prop :=
  (SplChainPreV1SelfAuth spl x v pid ∧
    (allowKyc = true ∨ byteArrayReadU32 (x.acct spl.mint).data 46 = 0)) ∨
  SplChainPre2022SelfAuth spl allowKyc x v pid

theorem TxSlotBundle.transferViewsGeomSelfAuth_of_mid {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {dirty : List Nat} {mid : SvmState}
    {iTok iSrc iMint iDst : Fin n}
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty))
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hOrig : mid.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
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
    refine ⟨hLo, by omega, ?_⟩
    rw [hPriv, b.bundle_callerSlotPrivileges_at hi]
    simp
  have hCon : ∀ (i : Fin n) (w : Bool), b.nonDup i = true → (!w || !(b.acct i).executable) = true →
      AgaveAuto.CallerSlotConsistent mid (b.slotPtr i.val) w := fun i w hi hEx =>
    (CpiCallerTransport.callerSlotCert_of_serialized b hi hEx).of_memStackOr hOrig hPre
      fun _ hx => CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots b hx
  have hDisjSlot : ∀ (t a : Fin n), b.nonDup t = true → b.nonDup a = true →
      ∀ k : UInt64, k.toNat < 8 →
        ¬ inSpanNat (AccountView.dataPtr (b.slotPtr t.val) + 64) 8 (b.slotPtr a.val + ABI.accDataLenOffset + k) := by
    intro t a ht ha k hk hIn
    obtain ⟨_, hTHi, _⟩ := b.slot_info ht
    obtain ⟨_, hAHi, _⟩ := b.slot_info ha
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hTD := dataPtr_toNat_of_lt (a := b.slotPtr t.val) (by omega)
    have hT64 := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr t.val)) (c := 64) (k := 64) rfl (by omega)
    have hA80 := u64_add_k_toNat (p := b.slotPtr a.val) (c := ABI.accDataLenOffset) (k := 80) rfl (by omega)
    have hA80k := u64_add_toNat_noWrap (a := b.slotPtr a.val + ABI.accDataLenOffset) (b := k) (by omega)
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

theorem TxSlotBundle.token2022DataApartSelfAuth_of_mid {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {dirty : List Nat} {mid : SvmState}
    {iTok iSrc iMint iDst : Fin n}
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots dirty))
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true)
    (hNdMint : b.nonDup iMint = true) (hNdDst : b.nonDup iDst = true)
    (hNodup4 : ([iTok, iSrc, iMint, iDst] : List (Fin n)).Nodup) :
    Token2022DataApartSelfAuth mid (b.slotPtr iTok.val) (b.slotPtr iSrc.val)
      (b.slotPtr iMint.val) (b.slotPtr iDst.val) := by
  have hSpanOf : ∀ i : Fin n, b.nonDup i = true →
      (AccountView.dataPtr (b.slotPtr i.val)).toNat +
        (mid.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat < 2 ^ 64 := fun i hi => by
    have h := slot_span_mid b hi hPre
    omega
  have hApartData : ∀ i j : Fin n, i ≠ j → b.nonDup i = true → b.nonDup j = true →
      apart (AccountView.dataPtr (b.slotPtr i.val))
        (mid.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat
        (AccountView.dataPtr (b.slotPtr j.val))
        (mid.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat := fun i j hne hi hj => by
    obtain ⟨_, hHiI, _⟩ := b.slot_info hi
    obtain ⟨_, hHiJ, _⟩ := b.slot_info hj
    have hD := TxCommitFrame.slotDisjoint hne hi hj
    unfold TxCommitFrame.SlotDisjoint at hD
    have hDI := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have hDJ := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    have hLI : (mid.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size := by
      rw [slot_dataLen_mid b hi hPre, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt64 b i)]
    have hLJ : (mid.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat = (b.acct j).data.size := by
      rw [slot_dataLen_mid b hj hPre, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt64 b j)]
    have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold apart
    rcases hD with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hApartDataKey : ∀ i j : Fin n, i ≠ j → b.nonDup i = true → b.nonDup j = true →
      apart (AccountView.dataPtr (b.slotPtr i.val))
        (mid.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat
        (AccountView.keyPtr (b.slotPtr j.val)) 32 := fun i j hne hi hj => by
    obtain ⟨_, hHiI, _⟩ := b.slot_info hi
    obtain ⟨_, hHiJ, _⟩ := b.slot_info hj
    have hD := TxCommitFrame.slotDisjoint hne hi hj
    unfold TxCommitFrame.SlotDisjoint at hD
    have hDI := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have hKJ := keyPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    have hLI : (mid.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size := by
      rw [slot_dataLen_mid b hi hPre, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt64 b i)]
    have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold apart
    rcases hD with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hBalHdr : ∀ t a : Fin n, b.nonDup t = true → b.nonDup a = true →
      apart (AccountView.dataPtr (b.slotPtr t.val) + 64) 8 (b.slotPtr a.val + ABI.accLamportsOffset) 16 ∧
      apart (AccountView.dataPtr (b.slotPtr t.val) + 64) 8 (AccountView.ownerPtr (b.slotPtr a.val)) 32 ∧
      apart (AccountView.dataPtr (b.slotPtr t.val) + 64) 8 (AccountView.keyPtr (b.slotPtr a.val)) 32 := by
    intro t a ht ha
    obtain ⟨_, hHiT, _⟩ := b.slot_info ht
    obtain ⟨_, hHiA, _⟩ := b.slot_info ha
    have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hDT := dataPtr_toNat_of_lt (a := b.slotPtr t.val) (by omega)
    have hT64 := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr t.val)) (c := 64) (k := 64) rfl (by omega)
    have hAL := u64_add_k_toNat (p := b.slotPtr a.val) (c := ABI.accLamportsOffset) (k := 72) rfl (by omega)
    have hAO := ownerPtr_toNat_of_lt (a := b.slotPtr a.val) (by omega)
    have hAK := keyPtr_toNat_of_lt (a := b.slotPtr a.val) (by omega)
    by_cases hEq : t = a
    · subst hEq
      exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega)⟩
    · have hD := TxCommitFrame.slotDisjoint hEq ht ha
      unfold TxCommitFrame.SlotDisjoint at hD
      rcases hD with h1 | h2
      · exact ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
      · exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega)⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup4
  obtain ⟨⟨hTS, hTM, hTD⟩, ⟨hSM, hSD⟩, hMD, _⟩ := hNodup4
  refine {
    mintSpan := hSpanOf iMint hNdMint
    apartTok := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hApartDataKey iSrc iTok (Ne.symm hTS) hNdSrc hNdTok
      · exact hApartDataKey iMint iTok (Ne.symm hTM) hNdMint hNdTok
      · exact hApartDataKey iDst iTok (Ne.symm hTD) hNdDst hNdTok
    apartSD := hApartData iSrc iDst hSD hNdSrc hNdDst
    apartBalHdr := by
      intro t ht a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ha
      rcases ht with rfl | rfl
      · rcases ha with rfl | rfl | rfl
        · exact hBalHdr iSrc iSrc hNdSrc hNdSrc
        · exact hBalHdr iSrc iMint hNdSrc hNdMint
        · exact hBalHdr iSrc iDst hNdSrc hNdDst
      · rcases ha with rfl | rfl | rfl
        · exact hBalHdr iDst iSrc hNdDst hNdSrc
        · exact hBalHdr iDst iMint hNdDst hNdMint
        · exact hBalHdr iDst iDst hNdDst hNdDst
    apartBalMint := by
      intro t ht
      have hSub : ∀ i j : Fin n, i ≠ j → b.nonDup i = true → b.nonDup j = true →
          apart (AccountView.dataPtr (b.slotPtr i.val) + 64) 8 (AccountView.dataPtr (b.slotPtr j.val))
            (mid.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat := fun i j hne hi hj => by
        obtain ⟨_, hHiI, _⟩ := b.slot_info hi
        obtain ⟨_, hHiJ, _⟩ := b.slot_info hj
        have hD := TxCommitFrame.slotDisjoint hne hi hj
        unfold TxCommitFrame.SlotDisjoint at hD
        have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        have hDI := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
        have hDJ := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
        have hI64 := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr i.val)) (c := 64) (k := 64) rfl (by omega)
        have hLJ : (mid.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat = (b.acct j).data.size := by
          rw [slot_dataLen_mid b hj hPre, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt64 b j)]
        unfold apart
        rcases hD with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact hSub iSrc iMint hSM hNdSrc hNdMint
      · exact hSub iDst iMint (Ne.symm hMD) hNdDst hNdMint
  }

/-! ### 5. Mid-State Forward Execution (`SplTransferCall.run` & Dual `runSplTransfer2022`) -/

private theorem splCall_run_fwd_core_selfAuth {ι α β : Type} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (spl : SplTransferCall ι α β)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {dirty : List (Fin ms.length)} {mid : SvmState} {v : α} {res : β}
    (hAuthSelf : spl.authAcct = spl.src)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots (dirty.map Fin.val)))
    (hCaller : mid.callerProgramId = pubkeyToBytes pid)
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack + 1 ≤ mid.stackSp.toNat) (hSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true)
    (geom : TransferViewsGeomSelfAuth mid (b.slotPtr (idx spl.tokProg).val)
      (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.dst).val))
    (hSrcOwn : accOwner mid (b.slotPtr (idx spl.src).val) = accKey mid (b.slotPtr (idx spl.tokProg).val))
    (hDstOwn : accOwner mid (b.slotPtr (idx spl.dst).val) = accKey mid (b.slotPtr (idx spl.tokProg).val))
    (hSrcLen : 165 ≤ (mid.readU64 (b.slotPtr (idx spl.src).val + ABI.accDataLenOffset)).toNat)
    (hDstLen : 165 ≤ (mid.readU64 (b.slotPtr (idx spl.dst).val + ABI.accDataLenOffset)).toNat)
    (hAuthSig : match spl.auth with | .signer auth => b.key (idx auth) ∈ sg | .pda _ _ _ _ => True)
    (hPdaOk : match spl.auth with
      | .signer _ => True
      | .pda auth tag seedAcct bump =>
        pdaDerive (pda3SeedsBytes tag (b.key (idx seedAcct)) (bump v)) (pubkeyToBytes pid) =
          pubkeyToBytes (b.key (idx auth)) ∧ ConcreteIsOffCurvePda (b.key (idx auth)))
    (hCallee : TransferCalleeAdmits mid (b.slotPtr (idx spl.tokProg).val)
      (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.mint).val)
      (b.slotPtr (idx spl.dst).val) (b.slotPtr (idx spl.src).val)
      (spl.amount v res) (spl.decimals v))
    (hProg : spl.programs.allows (accKey mid (b.slotPtr (idx spl.tokProg).val)) = true) :
    ∃ post stackUsed, spl.run v res (Query.slotCursor b idx) mid = .ok () post ∧
      SplTransferFwdPost mid post (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.dst).val)
        (spl.amount v res) stackUsed := by
  cases hAuth : spl.auth with
  | signer auth =>
    rw [hAuth] at hSpLo hAuthSig
    have hAEq : auth = spl.src := by
      have : spl.authAcct = auth := by simp [SplTransferCall.authAcct, hAuth, SplAuthKind.acct]
      exact this.symm.trans hAuthSelf
    subst hAEq
    have hSigMid : accCallerSigner mid (b.slotPtr (idx spl.src).val) = true :=
      (SplTokenSpecs.accCallerSigner_iff_mem_signers c ms sg ix pid b.hB hPriv
        (idx spl.src).isLt (b.hNonDup _ (hNd spl.src))).mpr hAuthSig
    obtain ⟨post, hRun, hPost⟩ := tokenTransferChecked_selfAuth_fwd_core geom
      (by
        simp only [SplAuthKind.minStack] at hSpLo
        omega) hSpHi hSrcOwn hDstOwn hSrcLen hDstLen
      hSigMid hCallee
    exact ⟨post, 376, spl.run_ok_iff.mpr ⟨hProg,
      by simpa [SplTransferCall.send, hAuth, Query.slotCursor] using hRun⟩, hPost⟩
  | pda auth tag seedAcct bump =>
    rw [hAuth] at hSpLo hPdaOk
    have hAEq : auth = spl.src := by
      have : spl.authAcct = auth := by simp [SplTransferCall.authAcct, hAuth, SplAuthKind.acct]
      exact this.symm.trans hAuthSelf
    subst hAEq
    have hSeedK := accPtr_key_bounds (slot_accPtrOk b (hNd seedAcct))
    have hProgLen : mid.callerProgramId.length = 32 := by
      rw [hCaller]
      simp [pubkeyToBytes, u64ToLeBytes]
    have hDerMid : pdaDerive (pda3SeedsBytes tag (readPubkey mid (AccountView.keyPtr (b.slotPtr (idx seedAcct).val)))
        (bump v)) mid.callerProgramId = pubkeyToBytes (accKey mid (b.slotPtr (idx spl.src).val)) := by
      rw [hCaller, slot_key_mid b (hNd spl.src) hPre]
      change pdaDerive (pda3SeedsBytes tag (accKey mid (b.slotPtr (idx seedAcct).val)) (bump v))
        (pubkeyToBytes pid) = pubkeyToBytes (b.key (idx spl.src))
      rw [slot_key_mid b (hNd seedAcct) hPre]
      exact hPdaOk.1
    have hOffMid : ConcreteIsOffCurvePda (accKey mid (b.slotPtr (idx spl.src).val)) := by
      rw [slot_key_mid b (hNd spl.src) hPre]
      exact hPdaOk.2
    obtain ⟨post, hRun, hPost⟩ := tokenTransferCheckedSigned_selfAuth_fwd_core geom
      (by
        simp only [SplAuthKind.minStack] at hSpLo
        omega) hSpHi hSeedK.1 hSeedK.2 hProgLen
      hSrcOwn hDstOwn hSrcLen hDstLen hDerMid hOffMid hCallee
    exact ⟨post, 448, spl.run_ok_iff.mpr ⟨hProg,
      by simpa [SplTransferCall.send, hAuth, Query.slotCursor] using hRun⟩, hPost⟩

/-- Mid-state forward execution of classic SPL Token v1 `spl.run` for self-authority (`auth = src`). -/
theorem splCall_run_fwd_v1_selfAuth {ι α β : Type} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (spl : SplTransferCall ι α β)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {dirty : List (Fin ms.length)} {mid : SvmState} {v : α} {res : β}
    (hAuthSelf : spl.authAcct = spl.src)
    (hHand : mid.cpiHandler = defaultCpiHandler ∨ mid.cpiHandler = token2022CpiHandler)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots (dirty.map Fin.val)))
    (hCaller : mid.callerProgramId = pubkeyToBytes pid)
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hOrig : mid.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (hTxOk : mid.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : mid.cpiBaselineMem = none)
    (hUnlinked : pubkeyToBytes splTokenProgId ∉ mid.linkedCalleeProgs)
    (hSpLo : spl.auth.minStack + 1 ≤ mid.stackSp.toNat) (hSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true)
    (hNodup3 : ([idx spl.src, idx spl.mint, idx spl.dst] : List (Fin ms.length)).Nodup)
    (hCleanSrc : idx spl.src ∉ dirty) (hCleanDst : idx spl.dst ∉ dirty) (hCleanMint : idx spl.mint ∉ dirty)
    (hSrcWr : metaIsWritable ms (b.key (idx spl.src)) = true)
    (hDstWr : metaIsWritable ms (b.key (idx spl.dst)) = true)
    (hChain : SplChainPreV1SelfAuth spl (Query.inputs c ms sg ix pid idx) v pid)
    (hBalLe : (spl.amount v res).toNat ≤ (b.acct (idx spl.src)).splAmount.toNat)
    (hNoOv : (b.acct (idx spl.dst)).splAmount.toNat + (spl.amount v res).toNat < 2 ^ 64)
    (hAuthSig : match spl.auth with | .signer auth => b.key (idx auth) ∈ sg | .pda _ _ _ _ => True) :
    ∃ post stackUsed, spl.run v res (Query.slotCursor b idx) mid = .ok () post ∧
      SplTransferFwdPost mid post (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.dst).val)
        (spl.amount v res) stackUsed := by
  have hSrcSz : (b.acct (idx spl.src)).data.size = 165 := hChain.srcSz
  have hDstSz : (b.acct (idx spl.dst)).data.size = 165 := hChain.dstSz
  have hMintSz : (b.acct (idx spl.mint)).data.size = 82 := hChain.mintSz
  have hLensMax : ∀ j ∈ ([idx spl.src, idx spl.mint, idx spl.dst] : List (Fin ms.length)),
      (b.acct j).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
    intro j hj
    have hM : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · omega
    · omega
    · omega
  have hGeom := TxSlotBundle.transferViewsGeomSelfAuth_of_mid b hPre hPriv hOrig
    (hNd spl.tokProg) (hNd spl.src) (hNd spl.mint) (hNd spl.dst) hNodup3 hSrcWr hDstWr
    hChain.srcNonExec hChain.dstNonExec hLensMax hTxOk hBaseNone (by
      have hk : b.key (idx spl.tokProg) = splTokenProgId := hChain.tokKey
      rw [hk]
      exact hUnlinked)
  have hSrcBal : splBalance mid (b.slotPtr (idx spl.src).val) = (b.acct (idx spl.src)).splAmount := by
    simpa [splBalance, ChainAcct.splAmount, SPL_TOKEN_AMOUNT_OFF] using
      clean_slot_u64 b (hNd spl.src) hCleanSrc hPre (off := 64) (by omega)
  have hDstBal : splBalance mid (b.slotPtr (idx spl.dst).val) = (b.acct (idx spl.dst)).splAmount := by
    simpa [splBalance, ChainAcct.splAmount, SPL_TOKEN_AMOUNT_OFF] using
      clean_slot_u64 b (hNd spl.dst) hCleanDst hPre (off := 64) (by omega)
  have hNeSD : idx spl.src ≠ idx spl.dst := (nodup3_ne hNodup3).2.1
  have hDisjBal : apart (AccountView.dataPtr (b.slotPtr (idx spl.src).val) + 64) 8
      (AccountView.dataPtr (b.slotPtr (idx spl.dst).val) + 64) 8 := by
    have hS := b.slot_info (hNd spl.src)
    have hD := b.slot_info (hNd spl.dst)
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hSD := dataPtr_toNat_of_lt (a := b.slotPtr (idx spl.src).val) (by omega)
    have hDD := dataPtr_toNat_of_lt (a := b.slotPtr (idx spl.dst).val) (by omega)
    have hS64 := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr (idx spl.src).val))
      (c := 64) (k := 64) rfl (by omega)
    have hD64 := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr (idx spl.dst).val))
      (c := 64) (k := 64) rfl (by omega)
    have hDisj := TxCommitFrame.slotDisjoint hNeSD (hNd spl.src) (hNd spl.dst)
    unfold TxCommitFrame.SlotDisjoint at hDisj
    unfold apart
    rcases hDisj with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hPreV1 : SplV1SelfAuthPre mid (b.slotPtr (idx spl.tokProg).val) (b.slotPtr (idx spl.src).val)
      (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.dst).val) (spl.amount v res) (spl.decimals v) := {
    tokKey := (slot_key_mid b (hNd spl.tokProg) hPre).trans hChain.tokKey
    srcOwn := (slot_owner_mid b (hNd spl.src) hPre).trans hChain.srcOwn
    dstOwn := (slot_owner_mid b (hNd spl.dst) hPre).trans hChain.dstOwn
    mintOwn := (slot_owner_mid b (hNd spl.mint) hPre).trans hChain.mintOwn
    srcLen := (slot_dataLen_mid b (hNd spl.src) hPre).trans (congrArg UInt64.ofNat hSrcSz)
    dstLen := (slot_dataLen_mid b (hNd spl.dst) hPre).trans (congrArg UInt64.ofNat hDstSz)
    mintLen := (slot_dataLen_mid b (hNd spl.mint) hPre).trans (congrArg UInt64.ofNat hMintSz)
    mintSpan := by
      have hM := slot_span_mid b (hNd spl.mint) hPre
      rw [slot_dataLen_mid b (hNd spl.mint) hPre, hMintSz] at hM
      have : (UInt64.ofNat 82).toNat = 82 := rfl
      omega
    mintInit := (clean_slot_mem_eq b (hNd spl.mint) hCleanMint hPre 45 (by omega)).trans hChain.mintInit
    mintDec := (clean_slot_mem_eq b (hNd spl.mint) hCleanMint hPre 44 (by omega)).trans hChain.mintDec
    srcState := (clean_slot_mem_eq b (hNd spl.src) hCleanSrc hPre 108 (by omega)).trans hChain.srcState
    dstState := (clean_slot_mem_eq b (hNd spl.dst) hCleanDst hPre 108 (by omega)).trans hChain.dstState
    srcNotNative := (clean_slot_u32 b (hNd spl.src) hCleanSrc hPre (off := 109) (by omega)).trans hChain.srcNotNative
    dstNotNative := (clean_slot_u32 b (hNd spl.dst) hCleanDst hPre (off := 109) (by omega)).trans hChain.dstNotNative
    srcMint := by
      have h := clean_slot_pubkey b (hNd spl.src) hCleanSrc hPre (off := 0) (by omega)
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h
      exact h.trans (hChain.srcMint.trans (slot_key_mid b (hNd spl.mint) hPre).symm)
    dstMint := by
      have h := clean_slot_pubkey b (hNd spl.dst) hCleanDst hPre (off := 0) (by omega)
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h
      exact h.trans (hChain.dstMint.trans (slot_key_mid b (hNd spl.mint) hPre).symm)
    srcSelfAuth := (clean_slot_pubkey b (hNd spl.src) hCleanSrc hPre (off := 32) (by omega)).trans
      (hChain.srcSelfAuth.trans (slot_key_mid b (hNd spl.src) hPre).symm)
    srcNotDelAuth := fun hDel => by
      have h72 := clean_slot_u32 b (hNd spl.src) hCleanSrc hPre (off := 72) (by omega)
      have h76 := clean_slot_pubkey b (hNd spl.src) hCleanSrc hPre (off := 76) (by omega)
      rw [show (72 : UInt64) = UInt64.ofNat 72 from rfl, h72] at hDel
      rw [show (76 : UInt64) = UInt64.ofNat 76 from rfl, h76, slot_key_mid b (hNd spl.src) hPre]
      exact hChain.srcNotDelAuth hDel
    balLe := hSrcBal ▸ hBalLe
    noOv := hDstBal ▸ hNoOv
    disjBal := hDisjBal
  }
  exact splCall_run_fwd_core_selfAuth spl b idx hAuthSelf hPre hCaller hPriv hSpLo hSpHi hNd
    hGeom (hPreV1.srcOwn.trans hPreV1.tokKey.symm) (hPreV1.dstOwn.trans hPreV1.tokKey.symm)
    (by
      rw [hPreV1.srcLen]
      decide) (by
      rw [hPreV1.dstLen]
      decide) hAuthSig hChain.pdaOk
    (splV1_selfAuth_callee_admits hHand hGeom hPreV1) (hPreV1.tokKey ▸ spl.programs.allows_token)

/-- Mid-state forward execution of Token-2022 165B / 170B `ImmutableOwner` ATA
    `CpiEffect.runSplTransfer2022` for self-authority (`auth = src`). -/
theorem splCall_run_fwd_2022_selfAuth {ι α β : Type} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {dirty : List (Fin ms.length)} {mid : SvmState} {v : α} {res : β}
    (hAuthSelf : spl.authAcct = spl.src)
    (hHand : mid.cpiHandler = token2022CpiHandler)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots (dirty.map Fin.val)))
    (hCaller : mid.callerProgramId = pubkeyToBytes pid)
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hOrig : mid.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (hTxOk : mid.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : mid.cpiBaselineMem = none)
    (hUnlinked : pubkeyToBytes splToken2022ProgId ∉ mid.linkedCalleeProgs)
    (hSpLo : spl.auth.minStack + 1 ≤ mid.stackSp.toNat) (hSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true)
    (hNodup4 : ([idx spl.tokProg, idx spl.src, idx spl.mint, idx spl.dst] : List (Fin ms.length)).Nodup)
    (hCleanSrc : idx spl.src ∉ dirty) (hCleanDst : idx spl.dst ∉ dirty) (hCleanMint : idx spl.mint ∉ dirty)
    (hSrcWr : metaIsWritable ms (b.key (idx spl.src)) = true)
    (hDstWr : metaIsWritable ms (b.key (idx spl.dst)) = true)
    (hChain : SplChainPre2022SelfAuth spl allowKyc (Query.inputs c ms sg ix pid idx) v pid)
    (hBalLe : (spl.amount v res).toNat ≤ (b.acct (idx spl.src)).splAmount.toNat)
    (hNoOv : (b.acct (idx spl.dst)).splAmount.toNat + (spl.amount v res).toNat < 2 ^ 64)
    (hAuthSig : match spl.auth with | .signer auth => b.key (idx auth) ∈ sg | .pda _ _ _ _ => True)
    (hProg : spl.programs.allows splToken2022ProgId = true := by rfl) :
    ∃ post stackUsed, CpiEffect.runSplTransfer2022 spl allowKyc v res (Query.slotCursor b idx) mid = .ok () post ∧
      SplTransferFwdPost mid post (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.dst).val)
        (spl.amount v res) stackUsed := by
  have hNodup3 : ([idx spl.src, idx spl.mint, idx spl.dst] : List (Fin ms.length)).Nodup :=
    (List.nodup_cons.mp hNodup4).2
  have hSrcGe : 165 ≤ (b.acct (idx spl.src)).data.size := hChain.srcLayout.size_ge_165
  have hDstGe : 165 ≤ (b.acct (idx spl.dst)).data.size := hChain.dstLayout.size_ge_165
  have hMintSz : (b.acct (idx spl.mint)).data.size = 82 := hChain.mintSz
  have hLensMax : ∀ j ∈ ([idx spl.src, idx spl.mint, idx spl.dst] : List (Fin ms.length)),
      (b.acct j).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
    intro j hj
    have hM : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact hChain.srcLayout.size_le_max
    · omega
    · exact hChain.dstLayout.size_le_max
  have hGeom := TxSlotBundle.transferViewsGeomSelfAuth_of_mid b hPre hPriv hOrig
    (hNd spl.tokProg) (hNd spl.src) (hNd spl.mint) (hNd spl.dst) hNodup3 hSrcWr hDstWr
    hChain.srcNonExec hChain.dstNonExec hLensMax hTxOk hBaseNone (by
      have hk : b.key (idx spl.tokProg) = splToken2022ProgId := hChain.tokKey
      rw [hk]
      exact hUnlinked)
  have hApart := TxSlotBundle.token2022DataApartSelfAuth_of_mid b hPre
    (hNd spl.tokProg) (hNd spl.src) (hNd spl.mint) (hNd spl.dst) hNodup4
  have hLayMid : ∀ (j : Fin ms.length), b.nonDup j = true → j ∉ dirty →
      ChainAcct2022Layout (b.acct j) → Token2022AccountLayout mid (b.slotPtr j.val) := fun j hj hCl hL => by
    rcases hL with h165 | ⟨h170, hTp, hTy, hSz⟩
    · exact Or.inl ((slot_dataLen_mid b hj hPre).trans (congrArg UInt64.ofNat h165))
    · refine Or.inr ⟨(slot_dataLen_mid b hj hPre).trans (congrArg UInt64.ofNat h170),
        (clean_slot_mem_eq b hj hCl hPre 165 (by omega)).trans hTp,
        (clean_slot_u16 b hj hCl hPre (off := 166) (by omega)).trans hTy, ?_⟩
      have h168 : AccountView.dataPtr (b.slotPtr j.val) + TLV_START_OFF + 2 =
          AccountView.dataPtr (b.slotPtr j.val) + UInt64.ofNat 168 := by
        rw [u64_add_assoc]
        rfl
      rw [h168]
      exact (clean_slot_u16 b hj hCl hPre (off := 168) (by omega)).trans hSz
  have hSrcBal : splBalance mid (b.slotPtr (idx spl.src).val) = (b.acct (idx spl.src)).splAmount := by
    simpa [splBalance, ChainAcct.splAmount, SPL_TOKEN_AMOUNT_OFF] using
      clean_slot_u64 b (hNd spl.src) hCleanSrc hPre (off := 64) (by omega)
  have hDstBal : splBalance mid (b.slotPtr (idx spl.dst).val) = (b.acct (idx spl.dst)).splAmount := by
    simpa [splBalance, ChainAcct.splAmount, SPL_TOKEN_AMOUNT_OFF] using
      clean_slot_u64 b (hNd spl.dst) hCleanDst hPre (off := 64) (by omega)
  have hPre22 : Token2022Ata170SelfAuthPre mid (b.slotPtr (idx spl.tokProg).val)
      (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.dst).val)
      (spl.amount v res) (spl.decimals v) := {
    tokKey := (slot_key_mid b (hNd spl.tokProg) hPre).trans hChain.tokKey
    srcOwn := (slot_owner_mid b (hNd spl.src) hPre).trans hChain.srcOwn
    dstOwn := (slot_owner_mid b (hNd spl.dst) hPre).trans hChain.dstOwn
    mintOwn := (slot_owner_mid b (hNd spl.mint) hPre).trans hChain.mintOwn
    srcLayout := hLayMid _ (hNd spl.src) hCleanSrc hChain.srcLayout
    dstLayout := hLayMid _ (hNd spl.dst) hCleanDst hChain.dstLayout
    mintLen := (slot_dataLen_mid b (hNd spl.mint) hPre).trans (congrArg UInt64.ofNat hMintSz)
    mintInit := (clean_slot_mem_eq b (hNd spl.mint) hCleanMint hPre 45 (by omega)).trans hChain.mintInit
    mintDec := (clean_slot_mem_eq b (hNd spl.mint) hCleanMint hPre 44 (by omega)).trans hChain.mintDec
    mintAuthOpt := by
      have h0 := clean_slot_u32 b (hNd spl.mint) hCleanMint hPre (off := 0) (by omega)
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
      rw [h0]
      exact hChain.mintAuthOpt
    mintFrzOpt := by
      have h46 := clean_slot_u32 b (hNd spl.mint) hCleanMint hPre (off := 46) (by omega)
      rw [show (46 : UInt64) = UInt64.ofNat 46 from rfl, h46]
      rcases hChain.mintFrzOpt with h0 | ⟨_, h1⟩
      · exact Or.inl h0
      · exact Or.inr h1
    srcState := (clean_slot_mem_eq b (hNd spl.src) hCleanSrc hPre 108 (by omega)).trans hChain.srcState
    dstState := (clean_slot_mem_eq b (hNd spl.dst) hCleanDst hPre 108 (by omega)).trans hChain.dstState
    srcNotNative := (clean_slot_u32 b (hNd spl.src) hCleanSrc hPre (off := 109) (by omega)).trans hChain.srcNotNative
    dstNotNative := (clean_slot_u32 b (hNd spl.dst) hCleanDst hPre (off := 109) (by omega)).trans hChain.dstNotNative
    srcDelOpt := by
      have h72 := clean_slot_u32 b (hNd spl.src) hCleanSrc hPre (off := 72) (by omega)
      rw [show (72 : UInt64) = UInt64.ofNat 72 from rfl, h72]
      exact hChain.srcDelOpt
    srcNotDelAuth := fun hDel => by
      have h72 := clean_slot_u32 b (hNd spl.src) hCleanSrc hPre (off := 72) (by omega)
      have h76 := clean_slot_pubkey b (hNd spl.src) hCleanSrc hPre (off := 76) (by omega)
      rw [show (72 : UInt64) = UInt64.ofNat 72 from rfl, h72] at hDel
      rw [show (76 : UInt64) = UInt64.ofNat 76 from rfl, h76, slot_key_mid b (hNd spl.src) hPre]
      exact hChain.srcNotDelAuth hDel
    dstDelOpt := by
      have h72 := clean_slot_u32 b (hNd spl.dst) hCleanDst hPre (off := 72) (by omega)
      rw [show (72 : UInt64) = UInt64.ofNat 72 from rfl, h72]
      exact hChain.dstDelOpt
    srcCloseOpt := by
      have h129 := clean_slot_u32 b (hNd spl.src) hCleanSrc hPre (off := 129) (by omega)
      rw [show (129 : UInt64) = UInt64.ofNat 129 from rfl, h129]
      exact hChain.srcCloseOpt
    dstCloseOpt := by
      have h129 := clean_slot_u32 b (hNd spl.dst) hCleanDst hPre (off := 129) (by omega)
      rw [show (129 : UInt64) = UInt64.ofNat 129 from rfl, h129]
      exact hChain.dstCloseOpt
    srcMint := by
      have h := clean_slot_pubkey b (hNd spl.src) hCleanSrc hPre (off := 0) (by omega)
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h
      exact h.trans (hChain.srcMint.trans (slot_key_mid b (hNd spl.mint) hPre).symm)
    dstMint := by
      have h := clean_slot_pubkey b (hNd spl.dst) hCleanDst hPre (off := 0) (by omega)
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h
      exact h.trans (hChain.dstMint.trans (slot_key_mid b (hNd spl.mint) hPre).symm)
    srcSelfAuth := (clean_slot_pubkey b (hNd spl.src) hCleanSrc hPre (off := 32) (by omega)).trans
      (hChain.srcSelfAuth.trans (slot_key_mid b (hNd spl.src) hPre).symm)
    balLe := hSrcBal ▸ hBalLe
    noOv := hDstBal ▸ hNoOv
    dataApart := hApart
  }
  have hReqTok : ∀ (acc : AccountView), accOwner mid acc = splToken2022ProgId →
      Token2022AccountLayout mid acc →
      (requireTokenAccount2022 acc (b.slotPtr (idx spl.tokProg).val)) mid = .ok () mid := fun acc hOwn hL => by
    apply requireTokenAccount2022_ok_iff.mpr
    refine ⟨rfl, hOwn.trans hPre22.tokKey.symm, ?_⟩
    rcases hL with h165 | ⟨h170, hTp, _, _⟩
    · exact Or.inl h165
    · refine Or.inr ⟨hPre22.tokKey, h170 ▸ by decide, h170 ▸ by decide, hTp⟩
  have hReqS := hReqTok _ hPre22.srcOwn hPre22.srcLayout
  have hReqD := hReqTok _ hPre22.dstOwn hPre22.dstLayout
  have hReqM := requireSafeCollateralMint_base82_ok (allowKyc := allowKyc)
    (ownerErr := Err.illegalOwner) (lenErr := Err.invalidAccountData)
    (uninitErr := Err.uninitializedAccount) (paramErr := Err.invalidArgument)
    (hPre22.mintOwn.trans hPre22.tokKey.symm) hPre22.mintLen hPre22.mintInit hPre22.mintDec
    (by
      have h46 := clean_slot_u32 b (hNd spl.mint) hCleanMint hPre (off := 46) (by omega)
      rw [show (46 : UInt64) = UInt64.ofNat 46 from rfl, h46]
      rcases hChain.mintFrzOpt with h0 | ⟨hKyc, _⟩
      · exact Or.inr h0
      · exact Or.inl hKyc)
  obtain ⟨post, stackUsed, hRun, hPost⟩ := splCall_run_fwd_core_selfAuth spl b idx hAuthSelf
    hPre hCaller hPriv hSpLo hSpHi hNd hGeom (hPre22.srcOwn.trans hPre22.tokKey.symm)
    (hPre22.dstOwn.trans hPre22.tokKey.symm) hPre22.srcLayout.len_ge_165 hPre22.dstLayout.len_ge_165
    hAuthSig hChain.pdaOk (token2022_ata170_selfAuth_callee_admits hHand hGeom hPre22)
    (TokenPrograms.allows_either hProg (Or.inr hPre22.tokKey))
  refine ⟨post, stackUsed, ?_, hPost⟩
  unfold CpiEffect.runSplTransfer2022
  simp only [Query.slotCursor] at hRun ⊢
  rw [bind_step_eq hReqS, bind_step_eq hReqD, bind_step_eq hReqM]
  exact hRun

/-- Dynamic dual-program mid-state forward execution of `CpiEffect.runSplTransfer2022` for
    self-authority (`auth = src`) under `token2022CpiHandler`: succeeds for BOTH SPL Token v1 (165B)
    AND Token-2022 (165B base / 170B `ImmutableOwner` ATA)! -/
theorem splCall_run_fwd_dyn_selfAuth {ι α β : Type} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {dirty : List (Fin ms.length)} {mid : SvmState} {v : α} {res : β}
    (hAuthSelf : spl.authAcct = spl.src)
    (hHand : mid.cpiHandler = token2022CpiHandler)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots (dirty.map Fin.val)))
    (hCaller : mid.callerProgramId = pubkeyToBytes pid)
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hOrig : mid.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (hTxOk : mid.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : mid.cpiBaselineMem = none)
    (hUnlinkedV1 : pubkeyToBytes splTokenProgId ∉ mid.linkedCalleeProgs)
    (hUnlinked22 : pubkeyToBytes splToken2022ProgId ∉ mid.linkedCalleeProgs)
    (hSpLo : spl.auth.minStack + 1 ≤ mid.stackSp.toNat) (hSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true)
    (hNodup4 : ([idx spl.tokProg, idx spl.src, idx spl.mint, idx spl.dst] : List (Fin ms.length)).Nodup)
    (hCleanSrc : idx spl.src ∉ dirty) (hCleanDst : idx spl.dst ∉ dirty) (hCleanMint : idx spl.mint ∉ dirty)
    (hSrcWr : metaIsWritable ms (b.key (idx spl.src)) = true)
    (hDstWr : metaIsWritable ms (b.key (idx spl.dst)) = true)
    (hChain : SplChainPreDynSelfAuth spl allowKyc (Query.inputs c ms sg ix pid idx) v pid)
    (hBalLe : (spl.amount v res).toNat ≤ (b.acct (idx spl.src)).splAmount.toNat)
    (hNoOv : (b.acct (idx spl.dst)).splAmount.toNat + (spl.amount v res).toNat < 2 ^ 64)
    (hAuthSig : match spl.auth with | .signer auth => b.key (idx auth) ∈ sg | .pda _ _ _ _ => True)
    (hProg : spl.programs.allows splToken2022ProgId = true := by rfl) :
    ∃ post stackUsed, CpiEffect.runSplTransfer2022 spl allowKyc v res (Query.slotCursor b idx) mid = .ok () post ∧
      SplTransferFwdPost mid post (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.dst).val)
        (spl.amount v res) stackUsed := by
  rcases hChain with ⟨hV1, hFrz⟩ | h22
  · have hNodup3 : ([idx spl.src, idx spl.mint, idx spl.dst] : List (Fin ms.length)).Nodup :=
      (List.nodup_cons.mp hNodup4).2
    have hSrcSz : (b.acct (idx spl.src)).data.size = 165 := hV1.srcSz
    have hDstSz : (b.acct (idx spl.dst)).data.size = 165 := hV1.dstSz
    have hMintSz : (b.acct (idx spl.mint)).data.size = 82 := hV1.mintSz
    have hTokMid : accKey mid (b.slotPtr (idx spl.tokProg).val) = splTokenProgId :=
      (slot_key_mid b (hNd spl.tokProg) hPre).trans hV1.tokKey
    have hReqS : (requireTokenAccount2022 (b.slotPtr (idx spl.src).val)
        (b.slotPtr (idx spl.tokProg).val)) mid = .ok () mid :=
      requireTokenAccount2022_ok_iff.mpr ⟨rfl,
        ((slot_owner_mid b (hNd spl.src) hPre).trans hV1.srcOwn).trans hTokMid.symm,
        Or.inl ((slot_dataLen_mid b (hNd spl.src) hPre).trans (congrArg UInt64.ofNat hSrcSz))⟩
    have hReqD : (requireTokenAccount2022 (b.slotPtr (idx spl.dst).val)
        (b.slotPtr (idx spl.tokProg).val)) mid = .ok () mid :=
      requireTokenAccount2022_ok_iff.mpr ⟨rfl,
        ((slot_owner_mid b (hNd spl.dst) hPre).trans hV1.dstOwn).trans hTokMid.symm,
        Or.inl ((slot_dataLen_mid b (hNd spl.dst) hPre).trans (congrArg UInt64.ofNat hDstSz))⟩
    have hReqM := requireSafeCollateralMint_base82_ok (allowKyc := allowKyc)
      (ownerErr := Err.illegalOwner) (lenErr := Err.invalidAccountData)
      (uninitErr := Err.uninitializedAccount) (paramErr := Err.invalidArgument)
      (((slot_owner_mid b (hNd spl.mint) hPre).trans hV1.mintOwn).trans hTokMid.symm)
      ((slot_dataLen_mid b (hNd spl.mint) hPre).trans (congrArg UInt64.ofNat hMintSz))
      ((clean_slot_mem_eq b (hNd spl.mint) hCleanMint hPre 45 (by omega)).trans hV1.mintInit)
      ((clean_slot_mem_eq b (hNd spl.mint) hCleanMint hPre 44 (by omega)).trans hV1.mintDec)
      (by
        rcases hFrz with hKyc | h0
        · exact Or.inl hKyc
        · exact Or.inr ((clean_slot_u32 b (hNd spl.mint) hCleanMint hPre (off := 46) (by omega)).trans h0))
    obtain ⟨post, stackUsed, hRun, hPost⟩ := splCall_run_fwd_v1_selfAuth spl b idx hAuthSelf
      (Or.inr hHand) hPre hCaller hPriv hOrig hTxOk hBaseNone hUnlinkedV1 hSpLo hSpHi hNd hNodup3
      hCleanSrc hCleanDst hCleanMint hSrcWr hDstWr hV1 hBalLe hNoOv hAuthSig
    refine ⟨post, stackUsed, ?_, hPost⟩
    unfold CpiEffect.runSplTransfer2022
    simp only [Query.slotCursor] at hRun ⊢
    rw [bind_step_eq hReqS, bind_step_eq hReqD, bind_step_eq hReqM]
    exact hRun
  · exact splCall_run_fwd_2022_selfAuth spl allowKyc b idx hAuthSelf hHand hPre hCaller hPriv hOrig
      hTxOk hBaseNone hUnlinked22 hSpLo hSpHi hNd hNodup4 hCleanSrc hCleanDst hCleanMint
      hSrcWr hDstWr h22 hBalLe hNoOv hAuthSig hProg


end LeanSVM.Verify.DslSplSelfAuth
