import LeanSVM.Verify.DslSplForwardBridge
import LeanSVM.Verify.ConstructiveChainAuto

/-!
Chain-level precondition bundles (`SplChainPreV1`), clean-slot mid-state readback helpers, and constructive
forward execution of `SplTransferCall.run` (`splCall_run_fwd_v1`) on a `TxSlotBundle` mid-state.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplForward

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.Token2022Cpi
open LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

/-! ### Section 1: Clean Chain-Level Precondition Bundles -/

/-- Chain-level classic SPL Token v1 semantic preconditions on `src`, `dst`, `mint`, `auth`
    (independent of `amt`, which is governed by `Contract.splTransfer.Enabled`). -/
structure SplChainPreV1 {ι α β : Type} (spl : SplTransferCall ι α β) (x : Query.Inputs ι)
    (v : α) (pid : Pubkey) : Prop where
  tokKey       : x.key spl.tokProg = splTokenProgId
  srcOwn       : (x.acct spl.src).owner = splTokenProgId
  dstOwn       : (x.acct spl.dst).owner = splTokenProgId
  mintOwn      : (x.acct spl.mint).owner = splTokenProgId
  srcSz        : (x.acct spl.src).data.size = 165
  dstSz        : (x.acct spl.dst).data.size = 165
  mintSz       : (x.acct spl.mint).data.size = 82
  mintInit     : byteArrayRead (x.acct spl.mint).data 45 = 1
  mintDec      : byteArrayRead (x.acct spl.mint).data 44 = spl.decimals v
  srcState     : byteArrayRead (x.acct spl.src).data 108 = 1
  dstState     : byteArrayRead (x.acct spl.dst).data 108 = 1
  srcNotNative : byteArrayReadU32 (x.acct spl.src).data 109 = 0
  dstNotNative : byteArrayReadU32 (x.acct spl.dst).data 109 = 0
  srcMint      : byteArrayReadPubkey (x.acct spl.src).data 0 = x.key spl.mint
  dstMint      : byteArrayReadPubkey (x.acct spl.dst).data 0 = x.key spl.mint
  srcAuth      : byteArrayReadPubkey (x.acct spl.src).data 32 = x.key spl.authAcct
  srcNoDel     : byteArrayReadU32 (x.acct spl.src).data 72 = 0
  srcNonExec   : (x.acct spl.src).executable = false
  dstNonExec   : (x.acct spl.dst).executable = false
  authLenMax   : (x.acct spl.authAcct).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  pdaOk        : match spl.auth with
    | .signer _ => True
    | .pda auth tag seedAcct bump =>
      pdaDerive (pda3SeedsBytes tag (x.key seedAcct) (bump v)) (pubkeyToBytes pid) = pubkeyToBytes (x.key auth) ∧
      ConcreteIsOffCurvePda (x.key auth)

/-! ### Section 2: Mid-State Byte-Reading Helpers from `TxSlotBundle` -/

theorem clean_slot_mem_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n)
    {dirty : List (Fin n)} {mid : SvmState} {i : Fin n}
    (hnd : b.nonDup i = true) (hClean : i ∉ dirty)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots (dirty.map Fin.val))) :
    ∀ off : Nat, off < (b.acct i).data.size →
      mid.mem (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) =
        byteArrayRead (b.acct i).data off := fun off hoff => by
  have hUnch := (b.slot_unchanged_of_memStackOr
    (hPre.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) hnd (fun hMem => by
      obtain ⟨j, hj, hVal⟩ := List.mem_map.mp hMem
      exact hClean ((Fin.ext hVal : j = i) ▸ hj))).2
  have hInfo := b.slot_info hnd
  have hSzLt := slot_size_lt64 b i
  have hD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hOffNat : (UInt64.ofNat off).toNat = off := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hAdd := u64_add_k_toNat (p := AccountView.dataPtr (b.slotPtr i.val)) (c := UInt64.ofNat off)
    (k := off) hOffNat (by omega)
  have hSzNat : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
  have hEq : mid.mem (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) =
      b.sPre.mem (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) :=
    (hUnch (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) (by
      unfold inSpan
      change (AccountView.dataPtr (b.slotPtr i.val)).toNat ≤ _ ∧
        _ < (AccountView.dataPtr (b.slotPtr i.val)).toNat + (UInt64.ofNat (b.acct i).data.size).toNat
      omega)).symm
  exact hEq.trans (hInfo.2.2.2.2.2.2.2.2.2 off hoff)

theorem clean_slot_u32 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n)
    {dirty : List (Fin n)} {mid : SvmState} {i : Fin n}
    (hnd : b.nonDup i = true) (hClean : i ∉ dirty)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots (dirty.map Fin.val)))
    {off : Nat} (hFit : off + 4 ≤ (b.acct i).data.size) :
    mid.readU32 (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) =
      byteArrayReadU32 (b.acct i).data off := by
  have hSzLt := slot_size_lt64 b i
  have hStep : ∀ (k : Nat) (c : UInt64), c.toNat = k → k < 4 →
      mid.mem (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off + c) =
        byteArrayRead (b.acct i).data (off + k) := fun k c hc hk => by
    have hEq : AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off + c =
        AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat (off + k) := by
      rw [u64_add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      have hO : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hOK : (UInt64.ofNat (off + k)).toNat = off + k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_k_toNat (p := UInt64.ofNat off) hc (by omega), hO, hOK]
    rw [hEq]
    exact clean_slot_mem_eq b hnd hClean hPre (off + k) (by omega)
  unfold SvmState.readU32 byteArrayReadU32
  have h0 := hStep 0 0 rfl (by decide)
  rw [u64_add_0, Nat.add_zero] at h0
  rw [h0, hStep 1 1 rfl (by decide), hStep 2 2 rfl (by decide), hStep 3 3 rfl (by decide)]

theorem clean_slot_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n)
    {dirty : List (Fin n)} {mid : SvmState} {i : Fin n}
    (hnd : b.nonDup i = true) (hClean : i ∉ dirty)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots (dirty.map Fin.val)))
    {off : Nat} (hFit : off + 8 ≤ (b.acct i).data.size) :
    mid.readU64 (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) =
      byteArrayReadU64 (b.acct i).data off := by
  have hSzLt := slot_size_lt64 b i
  have hLo := clean_slot_u32 b hnd hClean hPre (off := off) (by omega)
  have hHi := clean_slot_u32 b hnd hClean hPre (off := off + 4) (by omega)
  have hAdd4 : AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off + 4 =
      AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat (off + 4) := by
    rw [u64_add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    have hO : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hO4 : (UInt64.ofNat (off + 4)).toNat = off + 4 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_k_toNat (p := UInt64.ofNat off) (k := 4) rfl (by omega), hO, hO4]
  unfold SvmState.readU64 byteArrayReadU64
  rw [hLo, hAdd4, hHi]

theorem clean_slot_pubkey {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n)
    {dirty : List (Fin n)} {mid : SvmState} {i : Fin n}
    (hnd : b.nonDup i = true) (hClean : i ∉ dirty)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots (dirty.map Fin.val)))
    {off : Nat} (hFit : off + 32 ≤ (b.acct i).data.size) :
    readPubkey mid (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) =
      byteArrayReadPubkey (b.acct i).data off := by
  have hSzLt := slot_size_lt64 b i
  have hW : ∀ (k : Nat) (c : UInt64), c.toNat = k → k ≤ 24 →
      mid.readU64 (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off + c) =
        byteArrayReadU64 (b.acct i).data (off + k) := fun k c hc hk => by
    have hEq : AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off + c =
        AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat (off + k) := by
      rw [u64_add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      have hO : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hOK : (UInt64.ofNat (off + k)).toNat = off + k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_k_toNat (p := UInt64.ofNat off) hc (by omega), hO, hOK]
    rw [hEq]
    exact clean_slot_u64 b hnd hClean hPre (by omega)
  unfold readPubkey byteArrayReadPubkey
  have h0 := hW 0 0 rfl (by decide)
  rw [u64_add_0, Nat.add_zero] at h0
  rw [h0, hW 8 8 rfl (by decide), hW 16 16 rfl (by decide), hW 24 24 rfl (by decide)]

/-! ### Section 3: Forward Execution of `SplTransferCall.run` -/

/-- The declared transfer succeeds from a state that differs from the transaction's start only in the data of `dirty`
accounts (and the stack), when the facts hold on the accounts the transaction started with. The source may have a
delegate other than the authority. Classic SPL Token. -/
theorem splCall_run_fwd_v1_of_facts {ι α β : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (spl : SplTransferCall ι α β)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {dirty : List (Fin ms.length)} {mid : SvmState} {v : α} {res : β}
    (hHand : ∀ mem inv, IsModelledCall mem inv → mid.cpiHandler mem inv = defaultCpiHandler mem inv)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots (dirty.map Fin.val)))
    (hCaller : mid.callerProgramId = pubkeyToBytes pid)
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hOrig : mid.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (hTxOk : mid.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : mid.cpiBaselineMem = none)
    (hUnlinked : pubkeyToBytes splTokenProgId ∉ mid.linkedCalleeProgs)
    (hSpLo : spl.auth.minStack + 1 ≤ mid.stackSp.toNat) (hSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true)
    (hNodup4 : ([idx spl.src, idx spl.mint, idx spl.dst, idx spl.authAcct] : List (Fin ms.length)).Nodup)
    (hCleanSrc : idx spl.src ∉ dirty) (hCleanDst : idx spl.dst ∉ dirty) (hCleanMint : idx spl.mint ∉ dirty)
    (hSrcWr : metaIsWritable ms (b.key (idx spl.src)) = true)
    (hDstWr : metaIsWritable ms (b.key (idx spl.dst)) = true)
    (tokKey : b.key (idx spl.tokProg) = splTokenProgId)
    (facts : SplTransferFacts (b.acct (idx spl.src)) (b.acct (idx spl.mint)) (b.acct (idx spl.dst))
      (b.key (idx spl.mint)) (b.key (idx spl.authAcct)) (spl.amount v res) (spl.decimals v))
    (authLenMax : (b.acct (idx spl.authAcct)).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (pdaOk : match spl.auth with
      | .signer _ => True
      | .pda auth tag seedAcct bump =>
        pdaDerive (pda3SeedsBytes tag (b.key (idx seedAcct)) (bump v)) (pubkeyToBytes pid) =
          pubkeyToBytes (b.key (idx auth)) ∧ ConcreteIsOffCurvePda (b.key (idx auth)))
    (hAuthSig : match spl.auth with | .signer auth => b.key (idx auth) ∈ sg | .pda _ _ _ _ => True) :
    ∃ post stackUsed, spl.run v res (Query.slotCursor b idx) mid = .ok () post ∧
      SplTransferFwdPost mid post (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.dst).val)
        (spl.amount v res) stackUsed := by
  have hLensMax : ∀ j ∈ ([idx spl.src, idx spl.mint, idx spl.dst, idx spl.authAcct] : List (Fin ms.length)),
      (b.acct j).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
    intro j hj
    have hM : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · have : (b.acct (idx spl.src)).data.size = 165 := facts.srcSize
      omega
    · have : (b.acct (idx spl.mint)).data.size = 82 := facts.mintSize
      omega
    · have : (b.acct (idx spl.dst)).data.size = 165 := facts.dstSize
      omega
    · exact authLenMax
  have hGeom := TxSlotBundle.transferViewsGeom_of_mid b hPre hPriv hOrig (hNd spl.tokProg) (hNd spl.src)
    (hNd spl.mint) (hNd spl.dst) (hNd spl.authAcct) hNodup4 hSrcWr hDstWr facts.srcNonExec
    facts.dstNonExec hLensMax hTxOk hBaseNone (by
      have hk : b.key (idx spl.tokProg) = splTokenProgId := tokKey
      rw [hk]
      exact hUnlinked)
  have hSrcSz : (b.acct (idx spl.src)).data.size = 165 := facts.srcSize
  have hDstSz : (b.acct (idx spl.dst)).data.size = 165 := facts.dstSize
  have hMintSz : (b.acct (idx spl.mint)).data.size = 82 := facts.mintSize
  have hSrcBal : splBalance mid (b.slotPtr (idx spl.src).val) = (b.acct (idx spl.src)).splAmount := by
    simpa [splBalance, ChainAcct.splAmount, SPL_TOKEN_AMOUNT_OFF] using
      clean_slot_u64 b (hNd spl.src) hCleanSrc hPre (off := 64) (by omega)
  have hDstBal : splBalance mid (b.slotPtr (idx spl.dst).val) = (b.acct (idx spl.dst)).splAmount := by
    simpa [splBalance, ChainAcct.splAmount, SPL_TOKEN_AMOUNT_OFF] using
      clean_slot_u64 b (hNd spl.dst) hCleanDst hPre (off := 64) (by omega)
  have hNeSD : idx spl.src ≠ idx spl.dst := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hNodup4
    exact hNodup4.1.2.1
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
  have hPreV1 : SplV1TransferPre mid (b.slotPtr (idx spl.tokProg).val) (b.slotPtr (idx spl.src).val)
      (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.dst).val) (b.slotPtr (idx spl.authAcct).val)
      (spl.amount v res) (spl.decimals v) := {
    tokKey := (slot_key_mid b (hNd spl.tokProg) hPre).trans tokKey
    srcOwn := (slot_owner_mid b (hNd spl.src) hPre).trans facts.srcOwner
    dstOwn := (slot_owner_mid b (hNd spl.dst) hPre).trans facts.dstOwner
    mintOwn := (slot_owner_mid b (hNd spl.mint) hPre).trans facts.mintOwner
    srcLen := (slot_dataLen_mid b (hNd spl.src) hPre).trans (congrArg UInt64.ofNat hSrcSz)
    dstLen := (slot_dataLen_mid b (hNd spl.dst) hPre).trans (congrArg UInt64.ofNat hDstSz)
    mintLen := (slot_dataLen_mid b (hNd spl.mint) hPre).trans (congrArg UInt64.ofNat hMintSz)
    mintSpan := by
      have hM := slot_span_mid b (hNd spl.mint) hPre
      rw [slot_dataLen_mid b (hNd spl.mint) hPre, hMintSz] at hM
      have : (UInt64.ofNat 82).toNat = 82 := rfl
      omega
    mintInit := (clean_slot_mem_eq b (hNd spl.mint) hCleanMint hPre 45 (by omega)).trans facts.mintInit
    mintDec := (clean_slot_mem_eq b (hNd spl.mint) hCleanMint hPre 44 (by omega)).trans facts.mintDecimals
    srcState := (clean_slot_mem_eq b (hNd spl.src) hCleanSrc hPre 108 (by omega)).trans facts.srcInit
    dstState := (clean_slot_mem_eq b (hNd spl.dst) hCleanDst hPre 108 (by omega)).trans facts.dstInit
    srcNotNative := (clean_slot_u32 b (hNd spl.src) hCleanSrc hPre (off := 109) (by omega)).trans facts.srcNative
    dstNotNative := (clean_slot_u32 b (hNd spl.dst) hCleanDst hPre (off := 109) (by omega)).trans facts.dstNative
    srcMint := by
      have h := clean_slot_pubkey b (hNd spl.src) hCleanSrc hPre (off := 0) (by omega)
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h
      exact h.trans (facts.srcMint.trans (slot_key_mid b (hNd spl.mint) hPre).symm)
    dstMint := by
      have h := clean_slot_pubkey b (hNd spl.dst) hCleanDst hPre (off := 0) (by omega)
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h
      exact h.trans (facts.dstMint.trans (slot_key_mid b (hNd spl.mint) hPre).symm)
    srcAuth := (clean_slot_pubkey b (hNd spl.src) hCleanSrc hPre (off := 32) (by omega)).trans
      (facts.srcAuthority.trans (slot_key_mid b (hNd spl.authAcct) hPre).symm)
    noDelegate := by
      have tag := clean_slot_u32 b (hNd spl.src) hCleanSrc hPre (off := 72) (by omega)
      have key := clean_slot_pubkey b (hNd spl.src) hCleanSrc hPre (off := 76) (by omega)
      rcases facts.noMatchingDelegate with free | other
      · exact Or.inl fun one => free (tag.symm.trans one)
      · exact Or.inr fun same => other (key.symm.trans (same.trans (slot_key_mid b (hNd spl.authAcct) hPre)))
    balLe := hSrcBal ▸ facts.debit
    noOv := hDstBal ▸ facts.credit
    disjBal := hDisjBal
  }
  have hPdaOk := pdaOk
  cases hAuth : spl.auth with
  | signer auth =>
    rw [hAuth] at hSpLo hAuthSig
    have hAuthEq : spl.authAcct = auth := by simp [SplTransferCall.authAcct, hAuth, SplAuthKind.acct]
    subst hAuthEq
    have hSigMid : accCallerSigner mid (b.slotPtr (idx spl.authAcct).val) = true :=
      (SplTokenSpecs.accCallerSigner_iff_mem_signers c ms sg ix pid b.hB hPriv
        (idx spl.authAcct).isLt (b.hNonDup _ (hNd spl.authAcct))).mpr hAuthSig
    obtain ⟨post, hRun, hPost⟩ := splTransferChecked_fwd_ok hHand hGeom hPreV1
      (by simp only [SplAuthKind.minStack] at hSpLo
          omega) hSpHi hSigMid
    exact ⟨post, 376, (spl.run_slots (hNd spl.tokProg) hPre tokKey).trans
      (by simpa [SplTransferCall.send, hAuth, Query.slotCursor] using hRun), hPost⟩
  | pda auth tag seedAcct bump =>
    rw [hAuth] at hSpLo hPdaOk
    have hAuthEq : spl.authAcct = auth := by simp [SplTransferCall.authAcct, hAuth, SplAuthKind.acct]
    subst hAuthEq
    have hSeedK := accPtr_key_bounds (slot_accPtrOk b (hNd seedAcct))
    have hProgLen : mid.callerProgramId.length = 32 := by
      rw [hCaller]
      simp [pubkeyToBytes, u64ToLeBytes]
    have hDerMid : pdaDerive (pda3SeedsBytes tag (readPubkey mid (AccountView.keyPtr (b.slotPtr (idx seedAcct).val)))
        (bump v)) mid.callerProgramId = pubkeyToBytes (accKey mid (b.slotPtr (idx spl.authAcct).val)) := by
      rw [hCaller, slot_key_mid b (hNd spl.authAcct) hPre]
      change pdaDerive (pda3SeedsBytes tag (accKey mid (b.slotPtr (idx seedAcct).val)) (bump v))
        (pubkeyToBytes pid) = pubkeyToBytes (b.key (idx spl.authAcct))
      rw [slot_key_mid b (hNd seedAcct) hPre]
      exact hPdaOk.1
    have hOffMid : ConcreteIsOffCurvePda (accKey mid (b.slotPtr (idx spl.authAcct).val)) := by
      rw [slot_key_mid b (hNd spl.authAcct) hPre]
      exact hPdaOk.2
    obtain ⟨post, hRun, hPost⟩ := splTransferCheckedSigned_fwd_ok hHand hGeom hPreV1
      (by simp only [SplAuthKind.minStack] at hSpLo
          omega) hSpHi hSeedK.1 hSeedK.2 hProgLen hDerMid hOffMid
    exact ⟨post, 448, (spl.run_slots (hNd spl.tokProg) hPre tokKey).trans
      (by simpa [SplTransferCall.send, hAuth, Query.slotCursor] using hRun), hPost⟩

/-- Constructive forward execution of `spl.run` (classic SPL Token v1, unsigned OR 3-seed PDA-signed)
    directly on a `TxSlotBundle` mid-state. -/
theorem splCall_run_fwd_v1 {ι α β : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (spl : SplTransferCall ι α β)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {dirty : List (Fin ms.length)} {mid : SvmState} {v : α} {res : β}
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
    (hNodup4 : ([idx spl.src, idx spl.mint, idx spl.dst, idx spl.authAcct] : List (Fin ms.length)).Nodup)
    (hCleanSrc : idx spl.src ∉ dirty) (hCleanDst : idx spl.dst ∉ dirty) (hCleanMint : idx spl.mint ∉ dirty)
    (hSrcWr : metaIsWritable ms (b.key (idx spl.src)) = true)
    (hDstWr : metaIsWritable ms (b.key (idx spl.dst)) = true)
    (hChain : SplChainPreV1 spl (Query.inputs c ms sg ix pid idx) v pid)
    (hBalLe : (spl.amount v res).toNat ≤ (b.acct (idx spl.src)).splAmount.toNat)
    (hNoOv : (b.acct (idx spl.dst)).splAmount.toNat + (spl.amount v res).toNat < 2 ^ 64)
    (hAuthSig : match spl.auth with | .signer auth => b.key (idx auth) ∈ sg | .pda _ _ _ _ => True) :
    ∃ post stackUsed, spl.run v res (Query.slotCursor b idx) mid = .ok () post ∧
      SplTransferFwdPost mid post (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.dst).val)
        (spl.amount v res) stackUsed := by
  have agrees : ∀ mem inv, IsModelledCall mem inv → mid.cpiHandler mem inv = defaultCpiHandler mem inv := by
    rcases hHand with plain | wide
    · intro _ _ _
      rw [plain]
    · rw [wide]
      exact fun mem inv known => (token2022CpiHandler_satisfies_cpiPolicyAgave pid).1 mem inv
        (known.elim (fun k => Or.inr k.1) (fun k => Or.inl k.1))
  refine splCall_run_fwd_v1_of_facts spl b idx agrees hPre hCaller hPriv hOrig hTxOk hBaseNone hUnlinked hSpLo hSpHi
    hNd hNodup4 hCleanSrc hCleanDst hCleanMint hSrcWr hDstWr hChain.tokKey ?_ hChain.authLenMax hChain.pdaOk hAuthSig
  exact {
    srcOwner := hChain.srcOwn, mintOwner := hChain.mintOwn, dstOwner := hChain.dstOwn, srcSize := hChain.srcSz
    mintSize := hChain.mintSz, dstSize := hChain.dstSz, mintInit := hChain.mintInit, mintDecimals := hChain.mintDec
    srcInit := hChain.srcState, dstInit := hChain.dstState, srcMint := hChain.srcMint, dstMint := hChain.dstMint
    srcNative := hChain.srcNotNative, dstNative := hChain.dstNotNative, srcAuthority := hChain.srcAuth
    noMatchingDelegate := Or.inl fun one => by
      have zero : (b.acct (idx spl.src)).splDelegateOpt = 0 := hChain.srcNoDel
      rw [zero] at one
      exact absurd one (by decide)
    debit := hBalLe, credit := hNoOv, srcNonExec := hChain.srcNonExec, dstNonExec := hChain.dstNonExec }

end LeanSVM.Verify.DslSplForward
