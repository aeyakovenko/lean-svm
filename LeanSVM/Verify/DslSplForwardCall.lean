import LeanSVM.Verify.DslSplForwardBridge
import LeanSVM.Verify.ConstructiveChainAuto

/-!
Chain-level precondition bundles (`SplChainPreV1`, `ChainAcct2022Layout`, `SplChainPre2022`),
clean-slot mid-state readback helpers, and constructive forward execution of `SplTransferCall.run`
(`splCall_run_fwd_v1`) and `CpiEffect.runSplTransfer2022` (`splCall_run_fwd_2022`) on a
`TxSlotBundle` mid-state.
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

/-- Chain-level Token-2022 165B base OR 170B `ImmutableOwner` ATA layout predicate. -/
def ChainAcct2022Layout (a : ChainAcct) : Prop :=
  a.data.size = 165 ∨
    (a.data.size = 170 ∧
     byteArrayRead a.data 165 = ACCT_TYPE_ACCOUNT ∧
     byteArrayReadU16 a.data 166 = ImmutableOwner ∧
     byteArrayReadU16 a.data 168 = 0)

theorem ChainAcct2022Layout.size_le_max {a : ChainAcct} (h : ChainAcct2022Layout a) :
    a.data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
  have hMax : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
  rcases h with h165 | ⟨h170, _⟩
  · omega
  · omega

theorem ChainAcct2022Layout.size_ge_165 {a : ChainAcct} (h : ChainAcct2022Layout a) :
    165 ≤ a.data.size := by
  rcases h with h165 | ⟨h170, _⟩
  · omega
  · omega

theorem ChainAcct2022Layout.tokAcctBytesOk {a : ChainAcct} (hOwn : a.owner = splToken2022ProgId)
    (hLay : ChainAcct2022Layout a) : tokAcct2022BytesOk a splToken2022ProgId = true := by
  unfold tokAcct2022BytesOk
  rcases hLay with h165 | ⟨h170, hTp, _, _⟩
  · simp [hOwn, h165, BASE_ACCOUNT_SIZE]
  · simp [hOwn, h170, hTp, BASE_ACCOUNT_SIZE, TLV_START_OFF, ACCOUNT_TYPE_OFF]

/-- Chain-level Token-2022 semantic preconditions on 165B base OR 170B `ImmutableOwner` ATAs and
    an 82B base Token-2022 mint (zero transfer fee, non-paused, no `CpiGuard`/`MemoTransfer`, non-frozen). -/
structure SplChainPre2022 {ι α β : Type} (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (x : Query.Inputs ι) (v : α) (pid : Pubkey) : Prop where
  tokKey       : x.key spl.tokProg = splToken2022ProgId
  srcOwn       : (x.acct spl.src).owner = splToken2022ProgId
  dstOwn       : (x.acct spl.dst).owner = splToken2022ProgId
  mintOwn      : (x.acct spl.mint).owner = splToken2022ProgId
  srcLayout    : ChainAcct2022Layout (x.acct spl.src)
  dstLayout    : ChainAcct2022Layout (x.acct spl.dst)
  mintSz       : (x.acct spl.mint).data.size = 82
  mintInit     : byteArrayRead (x.acct spl.mint).data 45 = 1
  mintDec      : byteArrayRead (x.acct spl.mint).data 44 = spl.decimals v
  mintAuthOpt  : byteArrayReadU32 (x.acct spl.mint).data 0 = 0 ∨ byteArrayReadU32 (x.acct spl.mint).data 0 = 1
  mintFrzOpt   : byteArrayReadU32 (x.acct spl.mint).data 46 = 0 ∨
    (allowKyc = true ∧ byteArrayReadU32 (x.acct spl.mint).data 46 = 1)
  srcState     : byteArrayRead (x.acct spl.src).data 108 = 1
  dstState     : byteArrayRead (x.acct spl.dst).data 108 = 1
  srcNotNative : byteArrayReadU32 (x.acct spl.src).data 109 = 0
  dstNotNative : byteArrayReadU32 (x.acct spl.dst).data 109 = 0
  srcNoDel     : byteArrayReadU32 (x.acct spl.src).data 72 = 0
  dstDelOpt    : byteArrayReadU32 (x.acct spl.dst).data 72 = 0 ∨ byteArrayReadU32 (x.acct spl.dst).data 72 = 1
  srcCloseOpt  : byteArrayReadU32 (x.acct spl.src).data 129 = 0 ∨ byteArrayReadU32 (x.acct spl.src).data 129 = 1
  dstCloseOpt  : byteArrayReadU32 (x.acct spl.dst).data 129 = 0 ∨ byteArrayReadU32 (x.acct spl.dst).data 129 = 1
  srcMint      : byteArrayReadPubkey (x.acct spl.src).data 0 = x.key spl.mint
  dstMint      : byteArrayReadPubkey (x.acct spl.dst).data 0 = x.key spl.mint
  srcAuth      : byteArrayReadPubkey (x.acct spl.src).data 32 = x.key spl.authAcct
  srcNonExec   : (x.acct spl.src).executable = false
  dstNonExec   : (x.acct spl.dst).executable = false
  authLenMax   : (x.acct spl.authAcct).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  pdaOk        : match spl.auth with
    | .signer _ => True
    | .pda auth tag seedAcct bump =>
      pdaDerive (pda3SeedsBytes tag (x.key seedAcct) (bump v)) (pubkeyToBytes pid) = pubkeyToBytes (x.key auth) ∧
      ConcreteIsOffCurvePda (x.key auth)

theorem SplChainPre2022.mintBytesOk {ι α β : Type} {spl : SplTransferCall ι α β} {allowKyc : Bool}
    {x : Query.Inputs ι} {v : α} {pid : Pubkey} (pre : SplChainPre2022 spl allowKyc x v pid) :
    mint2022BytesOk (x.acct spl.mint) (x.key spl.tokProg) (spl.decimals v) allowKyc = true := by
  unfold mint2022BytesOk
  rcases pre.mintFrzOpt with h0 | ⟨hKyc, _⟩
  · simp [pre.tokKey, pre.mintOwn, pre.mintInit, pre.mintDec, pre.mintSz, h0, BASE_MINT_SIZE]
  · simp [pre.tokKey, pre.mintOwn, pre.mintInit, pre.mintDec, pre.mintSz, hKyc, BASE_MINT_SIZE]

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

theorem clean_slot_u16 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n)
    {dirty : List (Fin n)} {mid : SvmState} {i : Fin n}
    (hnd : b.nonDup i = true) (hClean : i ∉ dirty)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots (dirty.map Fin.val)))
    {off : Nat} (hFit : off + 2 ≤ (b.acct i).data.size) :
    mid.readU16 (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off) =
      byteArrayReadU16 (b.acct i).data off := by
  have hSzLt := slot_size_lt64 b i
  have h0 := clean_slot_mem_eq b hnd hClean hPre off (by omega)
  have h1 := clean_slot_mem_eq b hnd hClean hPre (off + 1) (by omega)
  have hAdd1 : AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat off + 1 =
      AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat (off + 1) := by
    rw [u64_add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    have hO : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hO1 : (UInt64.ofNat (off + 1)).toNat = off + 1 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_k_toNat (p := UInt64.ofNat off) (k := 1) rfl (by omega), hO, hO1]
  unfold SvmState.readU16 byteArrayReadU16
  rw [h0, hAdd1, h1]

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

/-! ### Section 3: Forward Execution of `SplTransferCall.run` & `CpiEffect.runSplTransfer2022` -/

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

/-- Forward execution of `requireSafeCollateralMint` on an 82-byte base mint (classic SPL or Token-2022). -/
theorem requireSafeCollateralMint_base82_ok {mint tokProg : AccountView} {decimals : UInt8}
    {allowKyc : Bool} {ownerErr lenErr uninitErr paramErr : UInt64} {s : SvmState}
    (hOwn : accOwner s mint = accKey s tokProg)
    (hLen : s.readU64 (mint + ABI.accDataLenOffset) = BASE_MINT_SIZE)
    (hInit : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hDec : s.mem (AccountView.dataPtr mint + 44) = decimals)
    (hFrz : allowKyc = true ∨ s.readU32 (AccountView.dataPtr mint + 46) = 0) :
    requireSafeCollateralMint mint tokProg decimals allowKyc ownerErr lenErr uninitErr paramErr s = .ok () s := by
  have hOwnRun : pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokProg) s = .ok true s :=
    (pubkeyEq_ok_iff ..).mpr ⟨by simpa [accOwner, accKey] using hOwn, rfl⟩
  unfold requireSafeCollateralMint requireCollateralMint
  rcases hFrz with rfl | h0
  · simp only [Bind.bind, SolanaM.bind, hOwnRun, SolanaM.require, ↓reduceIte, Pure.pure, SolanaM.pure,
      AccountView.dataLen, rawLoadU64, hLen, beq_self_eq_true, loadU8, rawLoadU8, SvmState.readU8,
      hInit, hDec, findExtensionOffset, Bool.not_true, Bool.false_eq_true, Bool.true_or]
  · cases allowKyc
    · simp only [Bind.bind, SolanaM.bind, hOwnRun, SolanaM.require, ↓reduceIte, Pure.pure, SolanaM.pure,
        AccountView.dataLen, rawLoadU64, hLen, beq_self_eq_true, loadU8, rawLoadU8, SvmState.readU8,
        hInit, hDec, loadU32, rawLoadU32, h0, findExtensionOffset, Bool.not_false, Bool.true_or]
    · simp only [Bind.bind, SolanaM.bind, hOwnRun, SolanaM.require, ↓reduceIte, Pure.pure, SolanaM.pure,
        AccountView.dataLen, rawLoadU64, hLen, beq_self_eq_true, loadU8, rawLoadU8, SvmState.readU8,
        hInit, hDec, findExtensionOffset, Bool.not_true, Bool.false_eq_true, Bool.true_or]

/-- Constructive forward execution of `CpiEffect.runSplTransfer2022` (Token-2022 165B base OR 170B
    `ImmutableOwner` ATAs + 82B base mint, unsigned OR 3-seed PDA-signed) on a `TxSlotBundle` mid-state. -/
theorem splCall_run_fwd_2022 {ι α β : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {dirty : List (Fin ms.length)} {mid : SvmState} {v : α} {res : β}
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
    (hNodup5 : [idx spl.tokProg, idx spl.src, idx spl.mint, idx spl.dst, idx spl.authAcct].Nodup)
    (hCleanSrc : idx spl.src ∉ dirty) (hCleanDst : idx spl.dst ∉ dirty) (hCleanMint : idx spl.mint ∉ dirty)
    (hSrcWr : metaIsWritable ms (b.key (idx spl.src)) = true)
    (hDstWr : metaIsWritable ms (b.key (idx spl.dst)) = true)
    (hChain : SplChainPre2022 spl allowKyc (Query.inputs c ms sg ix pid idx) v pid)
    (hBalLe : (spl.amount v res).toNat ≤ (b.acct (idx spl.src)).splAmount.toNat)
    (hNoOv : (b.acct (idx spl.dst)).splAmount.toNat + (spl.amount v res).toNat < 2 ^ 64)
    (hAuthSig : match spl.auth with | .signer auth => b.key (idx auth) ∈ sg | .pda _ _ _ _ => True)
    (hProg : spl.programs.allows splToken2022ProgId = true := by rfl) :
    ∃ post stackUsed, CpiEffect.runSplTransfer2022 spl allowKyc v res (Query.slotCursor b idx) mid = .ok () post ∧
      SplTransferFwdPost mid post (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.dst).val)
        (spl.amount v res) stackUsed := by
  have hNodup4 : ([idx spl.src, idx spl.mint, idx spl.dst, idx spl.authAcct] : List (Fin ms.length)).Nodup :=
    (List.nodup_cons.mp hNodup5).2
  have hLensMax : ∀ j ∈ ([idx spl.src, idx spl.mint, idx spl.dst, idx spl.authAcct] : List (Fin ms.length)),
      (b.acct j).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
    intro j hj
    have hM : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact hChain.srcLayout.size_le_max
    · have : (b.acct (idx spl.mint)).data.size = 82 := hChain.mintSz
      omega
    · exact hChain.dstLayout.size_le_max
    · exact hChain.authLenMax
  have hGeom := TxSlotBundle.transferViewsGeom_of_mid b hPre hPriv hOrig (hNd spl.tokProg) (hNd spl.src)
    (hNd spl.mint) (hNd spl.dst) (hNd spl.authAcct) hNodup4 hSrcWr hDstWr hChain.srcNonExec
    hChain.dstNonExec hLensMax hTxOk hBaseNone (by
      have hk : b.key (idx spl.tokProg) = splToken2022ProgId := hChain.tokKey
      rw [hk]
      exact hUnlinked)
  have hApart := TxSlotBundle.token2022DataApart_of_mid b hPre (hNd spl.tokProg) (hNd spl.src)
    (hNd spl.mint) (hNd spl.dst) (hNd spl.authAcct) hNodup5
  have hMkLayout : ∀ (j : ι), idx j ∉ dirty → ChainAcct2022Layout (b.acct (idx j)) →
      Token2022AccountLayout mid (b.slotPtr (idx j).val) := fun j hCl hL => by
    unfold Token2022AccountLayout
    rcases hL with h165 | ⟨h170, hTp, hTy, hSz⟩
    · exact Or.inl ((slot_dataLen_mid b (hNd j) hPre).trans (congrArg UInt64.ofNat h165))
    · refine Or.inr ⟨(slot_dataLen_mid b (hNd j) hPre).trans (congrArg UInt64.ofNat h170), ?_, ?_, ?_⟩
      · exact (clean_slot_mem_eq b (hNd j) hCl hPre 165 (by omega)).trans hTp
      · exact (clean_slot_u16 b (hNd j) hCl hPre (off := 166) (by omega)).trans hTy
      · have h168 : AccountView.dataPtr (b.slotPtr (idx j).val) + TLV_START_OFF + 2 =
            AccountView.dataPtr (b.slotPtr (idx j).val) + UInt64.ofNat 168 := by
          rw [u64_add_assoc]
          rfl
        rw [h168]
        exact (clean_slot_u16 b (hNd j) hCl hPre (off := 168) (by omega)).trans hSz
  have hSrcSzGe : 165 ≤ (b.acct (idx spl.src)).data.size := hChain.srcLayout.size_ge_165
  have hDstSzGe : 165 ≤ (b.acct (idx spl.dst)).data.size := hChain.dstLayout.size_ge_165
  have hMintSz : (b.acct (idx spl.mint)).data.size = 82 := hChain.mintSz
  have hSrcBal : splBalance mid (b.slotPtr (idx spl.src).val) = (b.acct (idx spl.src)).splAmount := by
    simpa [splBalance, ChainAcct.splAmount, SPL_TOKEN_AMOUNT_OFF] using
      clean_slot_u64 b (hNd spl.src) hCleanSrc hPre (off := 64) (by omega)
  have hDstBal : splBalance mid (b.slotPtr (idx spl.dst).val) = (b.acct (idx spl.dst)).splAmount := by
    simpa [splBalance, ChainAcct.splAmount, SPL_TOKEN_AMOUNT_OFF] using
      clean_slot_u64 b (hNd spl.dst) hCleanDst hPre (off := 64) (by omega)
  have hPre22 : Token2022Ata170TransferPre mid (b.slotPtr (idx spl.tokProg).val) (b.slotPtr (idx spl.src).val)
      (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.dst).val) (b.slotPtr (idx spl.authAcct).val)
      (spl.amount v res) (spl.decimals v) := {
    tokKey := (slot_key_mid b (hNd spl.tokProg) hPre).trans hChain.tokKey
    srcOwn := (slot_owner_mid b (hNd spl.src) hPre).trans hChain.srcOwn
    dstOwn := (slot_owner_mid b (hNd spl.dst) hPre).trans hChain.dstOwn
    mintOwn := (slot_owner_mid b (hNd spl.mint) hPre).trans hChain.mintOwn
    srcLayout := hMkLayout spl.src hCleanSrc hChain.srcLayout
    dstLayout := hMkLayout spl.dst hCleanDst hChain.dstLayout
    mintLen := (slot_dataLen_mid b (hNd spl.mint) hPre).trans (congrArg UInt64.ofNat hMintSz)
    mintInit := (clean_slot_mem_eq b (hNd spl.mint) hCleanMint hPre 45 (by omega)).trans hChain.mintInit
    mintDec := (clean_slot_mem_eq b (hNd spl.mint) hCleanMint hPre 44 (by omega)).trans hChain.mintDec
    mintAuthOpt := by
      have h := clean_slot_u32 b (hNd spl.mint) hCleanMint hPre (off := 0) (by omega)
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h
      rw [h]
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
    srcNoDel := (clean_slot_u32 b (hNd spl.src) hCleanSrc hPre (off := 72) (by omega)).trans hChain.srcNoDel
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
    srcAuth := (clean_slot_pubkey b (hNd spl.src) hCleanSrc hPre (off := 32) (by omega)).trans
      (hChain.srcAuth.trans (slot_key_mid b (hNd spl.authAcct) hPre).symm)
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
  have hWrap : ∀ {post : SvmState},
      spl.send v res (Query.slotCursor b idx) mid = .ok () post →
      CpiEffect.runSplTransfer2022 spl allowKyc v res (Query.slotCursor b idx) mid = .ok () post := fun hRun => by
    unfold CpiEffect.runSplTransfer2022
    simp only [Query.slotCursor] at hRun ⊢
    rw [bind_step_eq hReqS, bind_step_eq hReqD, bind_step_eq hReqM]
    exact spl.run_ok_iff.mpr ⟨TokenPrograms.allows_either hProg (Or.inr hPre22.tokKey), hRun⟩
  have hPdaOk := hChain.pdaOk
  cases hAuth : spl.auth with
  | signer auth =>
    rw [hAuth] at hSpLo hAuthSig
    have hAuthEq : spl.authAcct = auth := by simp [SplTransferCall.authAcct, hAuth, SplAuthKind.acct]
    subst hAuthEq
    have hSigMid : accCallerSigner mid (b.slotPtr (idx spl.authAcct).val) = true :=
      (SplTokenSpecs.accCallerSigner_iff_mem_signers c ms sg ix pid b.hB hPriv
        (idx spl.authAcct).isLt (b.hNonDup _ (hNd spl.authAcct))).mpr hAuthSig
    obtain ⟨post, hRun, hPost⟩ := token2022TransferChecked_ata170_fwd_ok hHand hGeom hPre22
      (by simp only [SplAuthKind.minStack] at hSpLo
          omega) hSpHi hSigMid
    exact ⟨post, 376, hWrap (by simpa [SplTransferCall.send, hAuth, Query.slotCursor] using hRun), hPost⟩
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
    obtain ⟨post, hRun, hPost⟩ := token2022TransferCheckedSigned_ata170_fwd_ok hHand hGeom hPre22
      (by simp only [SplAuthKind.minStack] at hSpLo
          omega) hSpHi hSeedK.1 hSeedK.2 hProgLen hDerMid hOffMid
    exact ⟨post, 448, hWrap (by simpa [SplTransferCall.send, hAuth, Query.slotCursor] using hRun), hPost⟩


end LeanSVM.Verify.DslSplForward
