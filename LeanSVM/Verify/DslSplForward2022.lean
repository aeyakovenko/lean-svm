import LeanSVM.Verify.DslSplForwardV1

/-!
Constructive forward `TransferChecked` theorems for Token-2022 165B base accounts and 170B
`ImmutableOwner` ATAs under `token2022CpiHandler`, both unsigned (`token2022TransferChecked_ata170_fwd_ok`)
and 3-seed PDA-signed (`token2022TransferCheckedSigned_ata170_fwd_ok`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplForward

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.Token2022Cpi

/-- Valid Token-2022 token account layout for forward transfers: either a 165-byte base account,
    or a 170-byte `ImmutableOwner` ATA (`byte[165] = ACCT_TYPE_ACCOUNT`, `u16@166 = ImmutableOwner`,
    `u16@168 = 0`). -/
def Token2022AccountLayout (s0 : SvmState) (acc : AccountView) : Prop :=
  s0.readU64 (acc + ABI.accDataLenOffset) = BASE_ACCOUNT_SIZE ∨
    (s0.readU64 (acc + ABI.accDataLenOffset) = 170 ∧
     s0.mem (AccountView.dataPtr acc + ACCOUNT_TYPE_OFF) = ACCT_TYPE_ACCOUNT ∧
     s0.readU16 (AccountView.dataPtr acc + TLV_START_OFF) = ImmutableOwner ∧
     s0.readU16 (AccountView.dataPtr acc + TLV_START_OFF + 2) = 0)

theorem Token2022AccountLayout.len_ge_165 {s0 : SvmState} {acc : AccountView}
    (h : Token2022AccountLayout s0 acc) : 165 ≤ (s0.readU64 (acc + ABI.accDataLenOffset)).toNat := by
  rcases h with h165 | ⟨h170, _⟩
  · rw [h165]
    decide
  · rw [h170]
    decide

theorem scanAccountExtensions_ata170 {mem : UInt64 → UInt8} {dp : UInt64}
    (hNW : dp.toNat + 170 < 2 ^ 64)
    (hTy : SvmState.readU16 { mem := mem } (dp + TLV_START_OFF) = ImmutableOwner)
    (hSz : SvmState.readU16 { mem := mem } (dp + TLV_START_OFF + 2) = 0)
    (sel : UInt32) (hSel : sel ≠ ImmutableOwner.toUInt32 ∧ sel ≠ MINT_POLICY ∧ sel ≠ KYC_MINT_POLICY) :
    scanAccountExtensions dp 170 sel { mem := mem } = .ok 0 { mem := mem } := by
  have hLe : dp ≤ dp + 170 := by
    have hAdd := u64_add_k_toNat (p := dp) (c := 170) (k := 170) rfl (by omega)
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  have hStep0 : scanExtensions dp 0 (TLV_START_OFF + 4 + 0) 0 sel { mem := mem } =
      .ok 0 { mem := mem } := by
    rw [scanExtensions]
    rfl
  unfold scanAccountExtensions
  simp only [Bind.bind, SolanaM.bind, SolanaM.require,
    show (TLV_START_OFF ≤ (170 : UInt64)) = true by decide, decide_true,
    decide_eq_true hLe, Bool.and_self, ↓reduceIte, SolanaM.pure,
    show (170 : UInt64) - TLV_START_OFF = 4 from rfl]
  rw [scanExtensions]
  simp only [Bind.bind, SolanaM.bind, loadU16, rawLoadU16, SolanaM.require,
    show ((4 : UInt64) == 0) = false by decide, show ((4 : UInt64) == 1) = false by decide,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, hTy, show (ImmutableOwner == Uninitialized) = false by decide,
    show (ImmutableOwner ≤ PermissionedBurn) = true by decide, decide_true,
    show (4 : UInt64) ≤ 4 from UInt64.le_refl _,
    show dp + (TLV_START_OFF + 2) = dp + TLV_START_OFF + 2 from (u64_add_assoc dp TLV_START_OFF 2).symm,
    hSz, show (0 : UInt16).toUInt64 = 0 from rfl,
    show (0 : UInt64) ≤ (4 : UInt64) - 4 from UInt64.le_refl _,
    show (4 : UInt64) - 4 - 0 = 0 from rfl,
    show (sel != MINT_POLICY) = true from decide_eq_true hSel.2.1,
    show (sel != KYC_MINT_POLICY) = true from decide_eq_true hSel.2.2,
    show (sel == ImmutableOwner.toUInt32) = false from decide_eq_false hSel.1,
    Bool.true_or, Bool.and_self, Bool.and_false, SolanaM.pure]
  exact hStep0

theorem findExtensionOffset_ata170_ne {mem : UInt64 → UInt8} {dp : UInt64}
    (hNW : dp.toNat + 170 < 2 ^ 64)
    (hTy : SvmState.readU16 { mem := mem } (dp + TLV_START_OFF) = ImmutableOwner)
    (hSz : SvmState.readU16 { mem := mem } (dp + TLV_START_OFF + 2) = 0)
    {ty : UInt16} (hNe : ty ≠ ImmutableOwner) :
    findExtensionOffset dp 170 ty { mem := mem } = .ok 0 { mem := mem } := by
  have hNe32 : ty.toUInt32 ≠ ImmutableOwner.toUInt32 := fun h => by
    have h1 := congrArg UInt32.toNat h
    simp only [UInt16.toNat_toUInt32] at h1
    exact hNe (UInt16.toNat_inj.mp h1)
  have hNeM : ty.toUInt32 ≠ MINT_POLICY := fun h => by
    have h1 := congrArg UInt32.toNat h
    have h2 : ty.toNat < 2 ^ 16 := ty.toBitVec.isLt
    have h3 : ty.toUInt32.toNat = ty.toNat := by simp
    have h4 : MINT_POLICY.toNat = 65536 := rfl
    omega
  have hNeK : ty.toUInt32 ≠ KYC_MINT_POLICY := fun h => by
    have h1 := congrArg UInt32.toNat h
    have h2 : ty.toNat < 2 ^ 16 := ty.toBitVec.isLt
    have h3 : ty.toUInt32.toNat = ty.toNat := by simp
    have h4 : KYC_MINT_POLICY.toNat = 65537 := rfl
    omega
  unfold findExtensionOffset
  simp only [show ((170 : UInt64) == BASE_MINT_SIZE) = false by decide,
    show ((170 : UInt64) == BASE_ACCOUNT_SIZE) = false by decide, Bool.or_self]
  exact scanAccountExtensions_ata170 hNW hTy hSz ty.toUInt32 ⟨hNe32, hNeM, hNeK⟩

private theorem accountTlvValid_of_layout {u s0 : SvmState} {acc : AccountView} {ip : Ptr}
    (hOk : AccPtrOk acc)
    (hSpan : (AccountView.dataPtr acc).toNat + (s0.readU64 (acc + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x)
    (hLay : Token2022AccountLayout s0 acc) :
    accountTlvValid u.mem (expectedCpiInfo s0 ip acc) = true := by
  unfold accountTlvValid expectedCpiInfo
  rcases hLay with h165 | ⟨h170, hTp, hTy, hSz⟩
  · simp [h165]
  · rw [h170] at hSpan ⊢
    have h170Nat : (170 : UInt64).toNat = 170 := rfl
    have hD := accPtr_data_bounds hOk (by omega : (AccountView.dataPtr acc).toNat + 170 < 2 ^ 64)
    have hTpU : u.mem (AccountView.dataPtr acc + ACCOUNT_TYPE_OFF) = ACCT_TYPE_ACCOUNT :=
      (mem_add_eq_of_above (k := 165) rfl hD.1 (by omega) hAbv).trans hTp
    have hTlv := u64_add_k_toNat (p := AccountView.dataPtr acc) (c := TLV_START_OFF) (k := 166) rfl (by omega)
    have hTlv2 := u64_add_k_toNat (p := AccountView.dataPtr acc + TLV_START_OFF) (c := 2) (k := 2) rfl (by omega)
    have hTyU : SvmState.readU16 { mem := u.mem } (AccountView.dataPtr acc + TLV_START_OFF) = ImmutableOwner :=
      (readU16_eq_of_above (by omega) (by omega) hAbv).trans hTy
    have hSzU : SvmState.readU16 { mem := u.mem } (AccountView.dataPtr acc + TLV_START_OFF + 2) = 0 :=
      (readU16_eq_of_above (by omega) (by omega) hAbv).trans hSz
    have hScan := scanAccountExtensions_ata170 (mem := u.mem) (dp := AccountView.dataPtr acc)
      (by omega) hTyU hSzU 0 (by decide)
    simp only [show ((170 : UInt64) == BASE_ACCOUNT_SIZE) = false by decide,
      show (TLV_START_OFF ≤ (170 : UInt64)) = true by decide, decide_true,
      show ((170 : UInt64) != 355) = true by decide, hTpU, beq_self_eq_true, hScan,
      Bool.false_or, Bool.and_self]

private theorem boolExtEnabled_false_of_layout {u s0 : SvmState} {acc : AccountView} {ip : Ptr}
    {ty : UInt16} (hNe : ty ≠ ImmutableOwner) (hOk : AccPtrOk acc)
    (hSpan : (AccountView.dataPtr acc).toNat + (s0.readU64 (acc + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x)
    (hLay : Token2022AccountLayout s0 acc) :
    boolExtEnabled u.mem (expectedCpiInfo s0 ip acc) ty = false := by
  unfold boolExtEnabled expectedCpiInfo
  rcases hLay with h165 | ⟨h170, _, hTy, hSz⟩
  · simp [h165, findExtensionOffset, pure, SolanaM.pure]
  · rw [h170] at hSpan ⊢
    have h170Nat : (170 : UInt64).toNat = 170 := rfl
    have hD := accPtr_data_bounds hOk (by omega : (AccountView.dataPtr acc).toNat + 170 < 2 ^ 64)
    have hTlv := u64_add_k_toNat (p := AccountView.dataPtr acc) (c := TLV_START_OFF) (k := 166) rfl (by omega)
    have hTlv2 := u64_add_k_toNat (p := AccountView.dataPtr acc + TLV_START_OFF) (c := 2) (k := 2) rfl (by omega)
    have hTyU : SvmState.readU16 { mem := u.mem } (AccountView.dataPtr acc + TLV_START_OFF) = ImmutableOwner :=
      (readU16_eq_of_above (by omega) (by omega) hAbv).trans hTy
    have hSzU : SvmState.readU16 { mem := u.mem } (AccountView.dataPtr acc + TLV_START_OFF + 2) = 0 :=
      (readU16_eq_of_above (by omega) (by omega) hAbv).trans hSz
    rw [findExtensionOffset_ata170_ne (by omega) hTyU hSzU hNe]
    rfl

private theorem findExtensionOffset_base82 (mem : UInt64 → UInt8) (dp : UInt64) (ty : UInt16) :
    findExtensionOffset dp BASE_MINT_SIZE ty { mem := mem } = .ok 0 { mem := mem } := by
  simp [findExtensionOffset]

/-- Non-overlap geometry between the 4 accounts' data/header regions required by `Token2022Cpi.layout`,
    `transferGeometry`, and `safePatch`/`protects`. Automatically discharged from `TxSlotBundle`. -/
structure Token2022DataApart (s0 : SvmState) (tokProg src mint dst auth : AccountView) : Prop where
  mintSpan : (AccountView.dataPtr mint).toNat + (s0.readU64 (mint + ABI.accDataLenOffset)).toNat < 2 ^ 64
  authSpan : (AccountView.dataPtr auth).toNat + (s0.readU64 (auth + ABI.accDataLenOffset)).toNat < 2 ^ 64
  apartTok : ∀ a ∈ ([src, mint, dst, auth] : List AccountView),
    apart (AccountView.dataPtr a) (s0.readU64 (a + ABI.accDataLenOffset)).toNat (AccountView.keyPtr tokProg) 32
  apartSD  : apart (AccountView.dataPtr src) (s0.readU64 (src + ABI.accDataLenOffset)).toNat
    (AccountView.dataPtr dst) (s0.readU64 (dst + ABI.accDataLenOffset)).toNat
  apartBalHdr : ∀ target ∈ ([src, dst] : List AccountView), ∀ a ∈ ([src, mint, dst, auth] : List AccountView),
    apart (AccountView.dataPtr target + 64) 8 (a + ABI.accLamportsOffset) 16 ∧
    apart (AccountView.dataPtr target + 64) 8 (AccountView.ownerPtr a) 32 ∧
    apart (AccountView.dataPtr target + 64) 8 (AccountView.keyPtr a) 32
  apartBalRo : ∀ target ∈ ([src, dst] : List AccountView), ∀ a ∈ ([mint, auth] : List AccountView),
    apart (AccountView.dataPtr target + 64) 8 (AccountView.dataPtr a)
      (s0.readU64 (a + ABI.accDataLenOffset)).toNat

/-- Semantic preconditions for a Token-2022 `TransferChecked` (op 12) over 165B base OR 170B
    `ImmutableOwner` ATAs and an 82B base Token-2022 mint (zero transfer fee, non-paused,
    no `CpiGuard`, no `MemoTransfer`, non-frozen, owner-signed). -/
structure Token2022Ata170TransferPre (s0 : SvmState) (tokProg src mint dst auth : AccountView)
    (amt : UInt64) (decimals : UInt8) : Prop where
  tokKey       : accKey s0 tokProg = splToken2022ProgId
  srcOwn       : accOwner s0 src = splToken2022ProgId
  dstOwn       : accOwner s0 dst = splToken2022ProgId
  mintOwn      : accOwner s0 mint = splToken2022ProgId
  srcLayout    : Token2022AccountLayout s0 src
  dstLayout    : Token2022AccountLayout s0 dst
  mintLen      : s0.readU64 (mint + ABI.accDataLenOffset) = BASE_MINT_SIZE
  mintInit     : s0.mem (AccountView.dataPtr mint + 45) = 1
  mintDec      : s0.mem (AccountView.dataPtr mint + 44) = decimals
  mintAuthOpt  : s0.readU32 (AccountView.dataPtr mint) = 0 ∨ s0.readU32 (AccountView.dataPtr mint) = 1
  mintFrzOpt   : s0.readU32 (AccountView.dataPtr mint + 46) = 0 ∨ s0.readU32 (AccountView.dataPtr mint + 46) = 1
  srcState     : s0.mem (AccountView.dataPtr src + 108) = 1
  dstState     : s0.mem (AccountView.dataPtr dst + 108) = 1
  srcNotNative : s0.readU32 (AccountView.dataPtr src + 109) = 0
  dstNotNative : s0.readU32 (AccountView.dataPtr dst + 109) = 0
  srcNoDel     : s0.readU32 (AccountView.dataPtr src + 72) = 0
  dstDelOpt    : s0.readU32 (AccountView.dataPtr dst + 72) = 0 ∨ s0.readU32 (AccountView.dataPtr dst + 72) = 1
  srcCloseOpt  : s0.readU32 (AccountView.dataPtr src + 129) = 0 ∨ s0.readU32 (AccountView.dataPtr src + 129) = 1
  dstCloseOpt  : s0.readU32 (AccountView.dataPtr dst + 129) = 0 ∨ s0.readU32 (AccountView.dataPtr dst + 129) = 1
  srcMint      : readPubkey s0 (AccountView.dataPtr src) = accKey s0 mint
  dstMint      : readPubkey s0 (AccountView.dataPtr dst) = accKey s0 mint
  srcAuth      : readPubkey s0 (AccountView.dataPtr src + 32) = accKey s0 auth
  balLe        : amt.toNat ≤ (splBalance s0 src).toNat
  noOv         : (splBalance s0 dst).toNat + amt.toNat < 2 ^ 64
  dataApart    : Token2022DataApart s0 tokProg src mint dst auth

/-- Token-2022 165B base & 170B `ImmutableOwner` ATA callee obligation under `token2022CpiHandler`. -/
theorem token2022_ata170_callee_admits {s0 : SvmState} {tokProg src mint dst auth : AccountView}
    {amt : UInt64} {decimals : UInt8}
    (hHand : s0.cpiHandler = token2022CpiHandler)
    (geom : TransferViewsGeom s0 tokProg src mint dst auth)
    (pre : Token2022Ata170TransferPre s0 tokProg src mint dst auth amt decimals) :
    TransferCalleeAdmits s0 tokProg src mint dst auth amt decimals := by
  intro u buf signersPtr entries views sgCount L inv hBufHi hBufPos hAbv hCaller hPriv
    hProgPtr hMPtr hMLen hDPtr hDLen hInfos hMetas hOp hAmtU hDecU hAccVal hPrivVal hAuth
  have hStackLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hAccLoGt : 72 < ACC_MEM_LO.toNat := by decide
  have hProg22 : isToken2022Inv u.mem inv :=
    isProgInv_of_above geom.tokOk hProgPtr pre.tokKey hAbv
  have hProg22B : isToken2022InvB u.mem inv = true := (isToken2022InvB_iff u.mem inv).mpr hProg22
  have hSrcLenGe := pre.srcLayout.len_ge_165
  have hDstLenGe := pre.dstLayout.len_ge_165
  have hSrcSpan : (AccountView.dataPtr src).toNat + (s0.readU64 (src + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
    have := geom.srcSpan
    omega
  have hDstSpan : (AccountView.dataPtr dst).toNat + (s0.readU64 (dst + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
    have := geom.dstSpan
    omega
  have hMintSpan : (AccountView.dataPtr mint).toNat + 82 < 2 ^ 64 := by
    have hM := pre.dataApart.mintSpan
    rw [pre.mintLen] at hM
    exact hM
  have hSrcD := accPtr_data_bounds geom.srcOk hSrcSpan
  have hDstD := accPtr_data_bounds geom.dstOk hDstSpan
  have hMintD := accPtr_data_bounds geom.mintOk hMintSpan
  have hTokK := accPtr_key_bounds geom.tokOk
  have hSrcK := accPtr_key_bounds geom.srcOk
  have hDstK := accPtr_key_bounds geom.dstOk
  have hMintK := accPtr_key_bounds geom.mintOk
  have hAuthK := accPtr_key_bounds geom.authOk
  have hSrcO := accPtr_owner_bounds geom.srcOk
  have hDstO := accPtr_owner_bounds geom.dstOk
  have hMintO := accPtr_owner_bounds geom.mintOk
  have hInvPriv : inv.callerSlotPrivileges = s0.callerSlotPrivileges := hPriv
  have hInvCaller : inv.callerProgramId = u.callerProgramId := rfl
  have hInvSeeds : inv.seedsPtr = signersPtr ∧ inv.seedsLen = sgCount := ⟨rfl, rfl⟩
  let srcI := expectedCpiInfo s0 (buf + 104) src
  let mintI := expectedCpiInfo s0 (buf + 104 + 56) mint
  let dstI := expectedCpiInfo s0 (buf + 104 + 56 + 56) dst
  let authI := expectedCpiInfo s0 (buf + 104 + 56 + 56 + 56) auth
  have hInfos4 : inv.infos = [srcI, mintI, dstI, authI] := by
    simpa [views, expectedCpiInfosList] using hInfos
  have hW0 := cpiCalleeIsWritable_4 (ip := buf + 104) hBufPos hBufHi hMPtr hMLen hMetas hInvPriv
    geom.srcOk geom.srcWr hAbv (Or.inl ⟨rfl, rfl⟩)
  have hW2 := cpiCalleeIsWritable_4 (ip := buf + 104 + 56 + 56) hBufPos hBufHi hMPtr hMLen hMetas
    hInvPriv geom.dstOk geom.dstWr hAbv (Or.inr ⟨rfl, rfl⟩)
  have hS3 := cpiCalleeIsSigner_4_3 (ip := buf + 104 + 56 + 56 + 56) hBufPos hBufHi hMPtr hMLen
    hMetas hInvPriv geom.authOk (by rwa [hInvCaller, hInvSeeds.1, hInvSeeds.2]) hAbv
  have hMW0 : cpiMetaAllowsWrite u.mem inv srcI = true :=
    cpiCalleeIsWritable_implies_cpiMetaAllowsWrite u.mem inv 0 srcI hW0
  have hMW2 : cpiMetaAllowsWrite u.mem inv dstI = true :=
    cpiCalleeIsWritable_implies_cpiMetaAllowsWrite u.mem inv 2 dstI hW2
  have hOp' : u.mem inv.dataPtr = 12 := hDPtr ▸ hOp
  have hAmt' : memReadU64 u.mem (inv.dataPtr + 1) = amt := by
    rw [hDPtr, u64_add_assoc, show (328 : UInt64) + 1 = 329 from rfl]
    exact hAmtU
  have hDec' : u.mem (inv.dataPtr + 9) = decimals := by
    rw [hDPtr, u64_add_assoc, show (328 : UInt64) + 9 = 337 from rfl]
    exact hDecU
  have hSrcOwnU : memEq32 u.mem srcI.ownerPtr inv.progKeyPtr = true := by
    rw [hProgPtr]
    simp only [srcI, expectedCpiInfo]
    rw [memEq32_of_above hSrcO.1 hSrcO.2 hTokK.1 hTokK.2 hAbv]
    exact decide_eq_true (pre.srcOwn.trans pre.tokKey.symm)
  have hDstOwnU : memEq32 u.mem dstI.ownerPtr inv.progKeyPtr = true := by
    rw [hProgPtr]
    simp only [dstI, expectedCpiInfo]
    rw [memEq32_of_above hDstO.1 hDstO.2 hTokK.1 hTokK.2 hAbv]
    exact decide_eq_true (pre.dstOwn.trans pre.tokKey.symm)
  have hMintOwnU : memEq32 u.mem mintI.ownerPtr inv.progKeyPtr = true := by
    rw [hProgPtr]
    simp only [mintI, expectedCpiInfo]
    rw [memEq32_of_above hMintO.1 hMintO.2 hTokK.1 hTokK.2 hAbv]
    exact decide_eq_true (pre.mintOwn.trans pre.tokKey.symm)
  have hSrcNeDst : accKey s0 src ≠ accKey s0 dst := by
    have hN := geom.nodup
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hN
    exact hN.1.2.1
  have hNotSelf : selfTransfer u.mem srcI dstI = false := by
    unfold selfTransfer
    simp only [srcI, dstI, expectedCpiInfo]
    rw [memEq32_of_above hSrcK.1 hSrcK.2 hDstK.1 hDstK.2 hAbv]
    exact decide_eq_false hSrcNeDst
  have hLayout : layout u.mem inv = true := by
    have hInfoOk : ∀ (a : AccountView) (ip : Ptr), a ∈ ([src, mint, dst, auth] : List AccountView) →
        AccPtrOk a → (AccountView.dataPtr a).toNat + (s0.readU64 (a + ABI.accDataLenOffset)).toNat < 2 ^ 64 →
        (decide (72 ≤ (expectedCpiInfo s0 ip a).lamportsPtr.toNat ∧
          (expectedCpiInfo s0 ip a).dataPtr.toNat + (expectedCpiInfo s0 ip a).dataLen.toNat < 2 ^ 64) &&
          (memReadU64 u.mem ((expectedCpiInfo s0 ip a).lamportsPtr + 8) ==
            (expectedCpiInfo s0 ip a).dataLen) &&
          decide (apart (expectedCpiInfo s0 ip a).dataPtr (expectedCpiInfo s0 ip a).dataLen.toNat
              inv.progKeyPtr 32 ∧
            apart (expectedCpiInfo s0 ip a).dataPtr (expectedCpiInfo s0 ip a).dataLen.toNat
              inv.dataPtr inv.dataLen.toNat ∧
            apart (expectedCpiInfo s0 ip a).dataPtr (expectedCpiInfo s0 ip a).dataLen.toNat
              inv.metasPtr (16 * inv.metasLen.toNat))) = true := fun a ip ha hAOk hASp => by
      have hA1 := hAOk.1
      have hA2 := hAOk.2
      have hLam := u64_add_k_toNat (p := a) (c := ABI.accLamportsOffset) (k := 72) rfl (by omega)
      have hDL : a + ABI.accLamportsOffset + 8 = a + ABI.accDataLenOffset := by
        rw [u64_add_assoc]
        rfl
      have hLenEq : memReadU64 u.mem (a + ABI.accLamportsOffset + 8) = s0.readU64 (a + ABI.accDataLenOffset) := by
        rw [hDL]
        exact memReadU64_add_eq_of_above (k := 80) rfl hA1 (by omega) hAbv
      have hDA := accPtr_data_bounds hAOk hASp
      have hDP := u64_add_k_toNat (p := buf) (c := 328) (k := 328) rfl (by omega)
      have hMP := u64_add_k_toNat (p := buf) (c := 40) (k := 40) rfl (by omega)
      have h10Nat : (10 : UInt64).toNat = 10 := rfl
      have h4Nat : (4 : UInt64).toNat = 4 := rfl
      simp only [expectedCpiInfo, hLenEq, beq_self_eq_true, Bool.and_true, hProgPtr, hDPtr, hDLen,
        hMPtr, hMLen]
      exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true ⟨by omega, hASp⟩,
        decide_eq_true ⟨pre.dataApart.apartTok a ha,
          apart_of_stack_acc hDA.1 (by omega), apart_of_stack_acc hDA.1 (by omega)⟩⟩
    have hSelfKey : ∀ a, AccPtrOk a → memEq32 u.mem (AccountView.keyPtr a) (AccountView.keyPtr a) = true :=
      fun a hA => by
        have hK := accPtr_key_bounds hA
        rw [memEq32_of_above hK.1 hK.2 hK.1 hK.2 hAbv, decide_eq_true rfl]
    have hDP := u64_add_k_toNat (p := buf) (c := 328) (k := 328) rfl (by omega)
    have hMP := u64_add_k_toNat (p := buf) (c := 40) (k := 40) rfl (by omega)
    have h10Nat : (10 : UInt64).toNat = 10 := rfl
    have h4Nat : (4 : UInt64).toNat = 4 := rfl
    have h1 := hInfoOk src (buf + 104) (by simp) geom.srcOk hSrcSpan
    have h2 := hInfoOk mint (buf + 104 + 56) (by simp) geom.mintOk pre.dataApart.mintSpan
    have h3 := hInfoOk dst (buf + 104 + 56 + 56) (by simp) geom.dstOk hDstSpan
    have h4 := hInfoOk auth (buf + 104 + 56 + 56 + 56) (by simp) geom.authOk pre.dataApart.authSpan
    simp only [hMLen, h4Nat] at h1 h2 h3 h4
    unfold layout
    simp only [hAccVal, hPrivVal, hMLen, h4Nat, hMetas, hInfos4, entries, expectedCpiMetasList,
      expectedCpiMeta, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
      Bool.and_true, Bool.true_and]
    dsimp only [srcI, mintI, dstI, authI]
    rw [h1, h2, h3, h4]
    simp only [expectedCpiInfo, hSelfKey src geom.srcOk, hSelfKey mint geom.mintOk,
      hSelfKey dst geom.dstOk, hSelfKey auth geom.authOk,
      Bool.true_and, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
      hProgPtr, hDPtr, hDLen, hMPtr, h10Nat]
    exact ⟨⟨⟨by omega, hTokK.2⟩, ⟨by omega, by omega⟩⟩, ⟨by decide, by omega⟩⟩
  have hSrcBalU : memReadU64 u.mem (AccountView.dataPtr src + 64) = splBalance s0 src :=
    memReadU64_add_eq_of_above (k := 64) rfl hSrcD.1 (by omega) hAbv
  have hDstBalU : memReadU64 u.mem (AccountView.dataPtr dst + 64) = splBalance s0 dst :=
    memReadU64_add_eq_of_above (k := 64) rfl hDstD.1 (by omega) hAbv
  have hPermDel : permanentDelegate u.mem mintI authI = false := by
    unfold permanentDelegate
    simp only [mintI, expectedCpiInfo, pre.mintLen, findExtensionOffset_base82]
    rfl
  have hDeleg : delegated u.mem srcI mintI authI = false := by
    unfold delegated
    simp only [hPermDel, Bool.not_false, Bool.true_and, srcI, expectedCpiInfo]
    rw [(memReadU32_add_eq_of_above (k := 72) rfl hSrcD.1 (by omega) hAbv).trans pre.srcNoDel]
    rfl
  have hFeeOpt : transferFeeOpt u.mem inv mintI amt = some 0 := by
    unfold transferFeeOpt
    simp only [mintI, expectedCpiInfo, pre.mintLen, findExtensionOffset_base82]
    rfl
  have hFeeZero : transferFee u.mem inv mintI amt = 0 := by
    unfold transferFee
    rw [hFeeOpt]
    rfl
  have hChecks : transferChecks u.mem inv srcI mintI dstI authI = true := by
    have hOpt01 : ∀ (p : UInt64), ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 4 < 2 ^ 64 →
        (s0.readU32 p = 0 ∨ s0.readU32 p = 1) →
        (memReadU32 u.mem p == 0 || memReadU32 u.mem p == 1) = true := fun p hLo hNW hO => by
      rw [memReadU32_eq_of_above hLo hNW hAbv]
      rcases hO with h0 | h1
      · simp [h0]
      · simp [h1]
    have hOpt01Add : ∀ (p c : UInt64) (k : Nat), c.toNat = k →
        ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + k + 4 < 2 ^ 64 →
        (s0.readU32 (p + c) = 0 ∨ s0.readU32 (p + c) = 1) →
        (memReadU32 u.mem (p + c) == 0 || memReadU32 u.mem (p + c) == 1) = true :=
      fun p c k hc hLo hNW hO => by
        have hK := u64_add_k_toNat (p := p) hc (by omega)
        exact hOpt01 (p + c) (by omega) (by omega) hO
    have hMintOk : mintOK u.mem inv mintI decimals = true := by
      unfold mintOK
      rw [hMintOwnU]
      simp only [Bool.true_and, mintI, expectedCpiInfo, pre.mintLen, beq_self_eq_true,
        Bool.true_or, (mem_add_eq_of_above (k := 45) rfl hMintD.1 (by omega) hAbv).trans pre.mintInit,
        (mem_add_eq_of_above (k := 44) rfl hMintD.1 (by omega) hAbv).trans pre.mintDec,
        hOpt01 (AccountView.dataPtr mint) hMintD.1 (by omega) pre.mintAuthOpt,
        hOpt01Add (AccountView.dataPtr mint) 46 46 rfl hMintD.1 (by omega) pre.mintFrzOpt]
    have hNotPaused : mintPaused u.mem mintI = false := by
      unfold mintPaused
      simp only [mintI, expectedCpiInfo, pre.mintLen, findExtensionOffset_base82]
      rfl
    have hTlvS : accountTlvValid u.mem srcI = true :=
      accountTlvValid_of_layout (ip := buf + 104) geom.srcOk hSrcSpan hAbv pre.srcLayout
    have hTlvD : accountTlvValid u.mem dstI = true :=
      accountTlvValid_of_layout (ip := buf + 104 + 56 + 56) geom.dstOk hDstSpan hAbv pre.dstLayout
    have hNoCpiG : cpiGuardLocked u.mem srcI = false :=
      boolExtEnabled_false_of_layout (ip := buf + 104) (ty := CpiGuard)
        (by decide) geom.srcOk hSrcSpan hAbv pre.srcLayout
    have hNoMemo : memoTransferRequired u.mem dstI = false :=
      boolExtEnabled_false_of_layout (ip := buf + 104 + 56 + 56) (ty := MemoTransfer)
        (by decide) geom.dstOk hDstSpan hAbv pre.dstLayout
    have hW0' : cpiCalleeIsWritable u.mem inv 0 srcI = true := hW0
    have hW2' : cpiCalleeIsWritable u.mem inv 2 dstI = true := hW2
    have hS3' : cpiCalleeIsSigner u.mem inv 3 authI = true := hS3
    have hGeomT : transferGeometry u.mem srcI dstI := by
      unfold transferGeometry
      rw [hNotSelf]
      exact ⟨hSrcLenGe, hDstLenGe, hSrcSpan, hDstSpan, pre.dataApart.apartSD⟩
    have h32S := u64_add_k_toNat (p := AccountView.dataPtr src) (c := 32) (k := 32) rfl (by omega)
    have hSM : memEq32 u.mem (AccountView.dataPtr src) (AccountView.keyPtr mint) = true := by
      rw [memEq32_of_above hSrcD.1 (by omega) hMintK.1 hMintK.2 hAbv]
      exact decide_eq_true pre.srcMint
    have hDM : memEq32 u.mem (AccountView.dataPtr dst) (AccountView.keyPtr mint) = true := by
      rw [memEq32_of_above hDstD.1 (by omega) hMintK.1 hMintK.2 hAbv]
      exact decide_eq_true pre.dstMint
    have hSA : memEq32 u.mem (AccountView.dataPtr src + 32) (AccountView.keyPtr auth) = true := by
      rw [memEq32_of_above (by omega) (by omega) hAuthK.1 hAuthK.2 hAbv]
      exact decide_eq_true pre.srcAuth
    unfold transferChecks
    simp only [hAmt', hDec', hLayout, hDLen, hMLen, hW0', hW2', hS3', hSrcOwnU, hDstOwnU, hTlvS, hTlvD,
      hMintOk, hNotPaused, hNoCpiG, hNoMemo, hPermDel, hDeleg, hNotSelf, hFeeOpt,
      decide_eq_true hGeomT, Bool.not_false, Bool.true_or, Bool.false_or, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and, Bool.and_true]
    simp only [srcI, dstI, mintI, authI, expectedCpiInfo,
      hOpt01Add (AccountView.dataPtr src) 72 72 rfl hSrcD.1 (by omega) (Or.inl pre.srcNoDel),
      hOpt01Add (AccountView.dataPtr dst) 72 72 rfl hDstD.1 (by omega) pre.dstDelOpt,
      hOpt01Add (AccountView.dataPtr src) 129 129 rfl hSrcD.1 (by omega) pre.srcCloseOpt,
      hOpt01Add (AccountView.dataPtr dst) 129 129 rfl hDstD.1 (by omega) pre.dstCloseOpt,
      (mem_add_eq_of_above (k := 108) rfl hSrcD.1 (by omega) hAbv).trans pre.srcState,
      (mem_add_eq_of_above (k := 108) rfl hDstD.1 (by omega) hAbv).trans pre.dstState,
      (memReadU32_add_eq_of_above (k := 109) rfl hSrcD.1 (by omega) hAbv).trans pre.srcNotNative,
      (memReadU32_add_eq_of_above (k := 109) rfl hDstD.1 (by omega) hAbv).trans pre.dstNotNative,
      hSM, hDM, hSA, hSrcBalU, hDstBalU, show amt - 0 = amt from UInt64.sub_zero amt,
      beq_self_eq_true, Bool.true_and, Bool.and_true]
    exact decide_eq_true ⟨pre.balLe, fun _ => pre.noOv⟩
  let pSrc := wordPatch u.mem (AccountView.dataPtr src + 64) (splBalance s0 src - amt)
  let pDst := wordPatch u.mem (AccountView.dataPtr dst + 64) (splBalance s0 dst + amt)
  have hPatches : transferPatches u.mem inv srcI mintI dstI authI = [pSrc, pDst] := by
    unfold transferPatches
    dsimp only
    rw [hNotSelf, hAmt', hFeeZero, hDeleg]
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      show amt - 0 = amt from UInt64.sub_zero amt, List.append_nil,
      srcI, dstI, expectedCpiInfo, hSrcBalU, hDstBalU]
    rfl
  have hSafeOne : ∀ (t : AccountView) (v : UInt64) (ht : t = src ∨ t = dst),
      safePatch u.mem inv (wordPatch u.mem (AccountView.dataPtr t + 64) v) = true := fun t v ht => by
    have htMem : t ∈ ([src, dst] : List AccountView) := by
      rcases ht with rfl | rfl
      · simp
      · simp
    have hTSpan : (AccountView.dataPtr t).toNat + (s0.readU64 (t + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
      rcases ht with rfl | rfl
      · exact hSrcSpan
      · exact hDstSpan
    have hTLen : 165 ≤ (s0.readU64 (t + ABI.accDataLenOffset)).toNat := by
      rcases ht with rfl | rfl
      · exact hSrcLenGe
      · exact hDstLenGe
    have hTOk : AccPtrOk t := by
      rcases ht with rfl | rfl
      · exact geom.srcOk
      · exact geom.dstOk
    have hTD := accPtr_data_bounds hTOk hTSpan
    have h64NW := u64_add_k_toNat (p := AccountView.dataPtr t) (c := 64) (k := 64) rfl (by omega)
    have hProt : ∀ (a : AccountView) (ip : Ptr), a ∈ ([src, mint, dst, auth] : List AccountView) →
        (ip.toNat + 24 ≤ STACK_MEM_HI.toNat) →
        (src = a ∨ dst = a ∨ a ∈ ([mint, auth] : List AccountView)) →
        protects u.mem inv (wordPatch u.mem (AccountView.dataPtr t + 64) v) (expectedCpiInfo s0 ip a) = true :=
      fun a ip ha hIpStk hCase => by
        obtain ⟨hLamA, hOwnA, hKeyA⟩ := pre.dataApart.apartBalHdr t htMem a ha
        have hLamSub : apart (AccountView.dataPtr t + 64) 8 (a + ABI.accLamportsOffset + 8) 8 :=
          apart_sub_right (by
            have hAOk : AccPtrOk a := by
              rcases (by simpa using ha : a = src ∨ a = mint ∨ a = dst ∨ a = auth) with rfl | rfl | rfl | rfl
              · exact geom.srcOk
              · exact geom.mintOk
              · exact geom.dstOk
              · exact geom.authOk
            have h1 := hAOk.2
            have hL1 := u64_add_k_toNat (p := a) (c := ABI.accLamportsOffset) (k := 72) rfl (by omega)
            have hL2 := u64_add_k_toNat (p := a + ABI.accLamportsOffset) (c := 8) (k := 8) rfl (by omega)
            omega) hLamA
        have hInfoA : apart (AccountView.dataPtr t + 64) 8 (ip + 16) 8 :=
          apart_of_stack_acc (by omega) (by
            have := u64_add_k_toNat (p := ip) (c := 16) (k := 16) rfl (by omega)
            omega)
        unfold protects wordPatch
        dsimp only
        simp only [Bool.and_eq_true]
        refine ⟨⟨⟨⟨⟨decide_eq_true hLamA, decide_eq_true hInfoA⟩, decide_eq_true hOwnA⟩,
          decide_eq_true hKeyA⟩, decide_eq_true hLamSub⟩, ?_⟩
        rcases hCase with hEq | hEq | hRo
        · subst hEq
          have hMW : cpiMetaAllowsWrite u.mem inv (expectedCpiInfo s0 ip src) = true :=
            cpiCalleeIsWritable_implies_cpiMetaAllowsWrite u.mem inv 0 _
              (cpiCalleeIsWritable_4 hBufPos hBufHi hMPtr hMLen hMetas hInvPriv geom.srcOk
                geom.srcWr hAbv (Or.inl ⟨rfl, rfl⟩))
          have hOwnS : memEq32 u.mem (expectedCpiInfo s0 ip src).ownerPtr inv.progKeyPtr = true := hSrcOwnU
          simp [hMW, hOwnS]
        · subst hEq
          have hMW : cpiMetaAllowsWrite u.mem inv (expectedCpiInfo s0 ip dst) = true :=
            cpiCalleeIsWritable_implies_cpiMetaAllowsWrite u.mem inv 2 _
              (cpiCalleeIsWritable_4 hBufPos hBufHi hMPtr hMLen hMetas hInvPriv geom.dstOk
                geom.dstWr hAbv (Or.inr ⟨rfl, rfl⟩))
          have hOwnD : memEq32 u.mem (expectedCpiInfo s0 ip dst).ownerPtr inv.progKeyPtr = true := hDstOwnU
          simp [hMW, hOwnD]
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true (pre.dataApart.apartBalRo t htMem a hRo)))
    unfold safePatch wordPatch
    dsimp only
    rw [hInfos4]
    refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨decide_eq_true ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · apply List.any_eq_true.mpr
      rcases ht with rfl | rfl
      · refine ⟨srcI, by simp, ?_⟩
        rw [hMW0, hSrcOwnU]
        simp only [Bool.true_and, srcI, expectedCpiInfo]
        exact decide_eq_true ⟨by omega, by omega⟩
      · refine ⟨dstI, by simp, ?_⟩
        rw [hMW2, hDstOwnU]
        simp only [Bool.true_and, dstI, expectedCpiInfo]
        exact decide_eq_true ⟨by omega, by omega⟩
    · have hIp0 := u64_add_k_toNat (p := buf) (c := 104) (k := 104) rfl (by omega)
      have hIp1 := u64_add_k_toNat (p := buf + 104) (c := 56) (k := 56) rfl (by omega)
      have hIp2 := u64_add_k_toNat (p := buf + 104 + 56) (c := 56) (k := 56) rfl (by omega)
      have hIp3 := u64_add_k_toNat (p := buf + 104 + 56 + 56) (c := 56) (k := 56) rfl (by omega)
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      exact (Bool.and_eq_true _ _).mpr ⟨hProt src _ (by simp) (by omega) (Or.inl rfl),
        (Bool.and_eq_true _ _).mpr ⟨hProt mint _ (by simp) (by omega) (Or.inr (Or.inr (by simp))),
          (Bool.and_eq_true _ _).mpr ⟨hProt dst _ (by simp) (by omega) (Or.inr (Or.inl rfl)),
            hProt auth _ (by simp) (by omega) (Or.inr (Or.inr (by simp)))⟩⟩⟩
  have hExec : s0.cpiHandler u.mem inv = (0, applyPatches u.mem [pSrc, pDst]) := by
    rw [hHand]
    unfold token2022CpiHandler execToken2022 finish
    simp only [hProg22B, Bool.false_eq_true, ↓reduceIte, hOp', show ((12 : UInt8) == 18) = false by decide,
      beq_self_eq_true, hInfos4, hChecks, hPatches, List.all_cons, List.all_nil,
      pSrc, pDst, hSafeOne src (splBalance s0 src - amt) (Or.inl rfl),
      hSafeOne dst (splBalance s0 dst + amt) (Or.inr rfl), Bool.and_self]
  have hSrc64NW := u64_add_k_toNat (p := AccountView.dataPtr src) (c := 64) (k := 64) rfl (by omega)
  have hDst64NW := u64_add_k_toNat (p := AccountView.dataPtr dst) (c := 64) (k := 64) rfl (by omega)
  have hBalApart : apart (AccountView.dataPtr src + 64) 8 (AccountView.dataPtr dst + 64) 8 :=
    apart_sub_right (by omega) (apart_sub_left (by omega) pre.dataApart.apartSD)
  refine ⟨applyPatches u.mem [pSrc, pDst], hExec, ?_, ?_, ?_⟩
  · have hEq : memReadU64 (applyPatches u.mem [pSrc, pDst]) (AccountView.dataPtr src + 64) =
        memReadU64 (memWriteU64 u.mem (AccountView.dataPtr src + 64) (splBalance s0 src - amt))
          (AccountView.dataPtr src + 64) :=
      Token2022Cpi.read_congr fun k hk => by
        have hK := u64_add_toNat_noWrap (a := AccountView.dataPtr src + 64) (b := k) (by omega)
        have hIn : (AccountView.dataPtr src + 64).toNat ≤ (AccountView.dataPtr src + 64 + k).toNat ∧
            (AccountView.dataPtr src + 64 + k).toNat < (AccountView.dataPtr src + 64).toNat + 8 :=
          ⟨by omega, by omega⟩
        simp only [applyPatches, pSrc, wordPatch]
        exact ite_eq_left_iff.mpr fun hN => absurd hIn hN
    rw [hEq, memReadU64_writeU64_same]
  · have hEq : memReadU64 (applyPatches u.mem [pSrc, pDst]) (AccountView.dataPtr dst + 64) =
        memReadU64 (memWriteU64 u.mem (AccountView.dataPtr dst + 64) (splBalance s0 dst + amt))
          (AccountView.dataPtr dst + 64) :=
      Token2022Cpi.read_congr fun k hk => by
        have hK := u64_add_toNat_noWrap (a := AccountView.dataPtr dst + 64) (b := k) (by omega)
        have hNotSrc : ¬ ((AccountView.dataPtr src + 64).toNat ≤ (AccountView.dataPtr dst + 64 + k).toNat ∧
            (AccountView.dataPtr dst + 64 + k).toNat < (AccountView.dataPtr src + 64).toNat + 8) :=
          apart_excludes hBalApart ⟨by omega, by omega⟩
        have hIn : (AccountView.dataPtr dst + 64).toNat ≤ (AccountView.dataPtr dst + 64 + k).toNat ∧
            (AccountView.dataPtr dst + 64 + k).toNat < (AccountView.dataPtr dst + 64).toNat + 8 :=
          ⟨by omega, by omega⟩
        simp only [applyPatches, pSrc, pDst, wordPatch]
        rw [ite_eq_right_iff.mpr fun hS => absurd hS hNotSrc]
        exact ite_eq_left_iff.mpr fun hN => absurd hIn hN
    rw [hEq, memReadU64_writeU64_same]
  · intro x hNS hND
    exact applyPatches_frame u.mem [pSrc, pDst] x fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hNS
      · exact hND

/-- **THEOREM (`token2022TransferChecked_ata170_fwd_ok`)**: Generic constructive forward execution
    for unsigned Token-2022 `CPI.tokenTransferChecked` on 165B base OR 170B `ImmutableOwner` ATAs
    under `token2022CpiHandler`. -/
theorem token2022TransferChecked_ata170_fwd_ok
    {tokProg src mint dst auth : AccountView} {amt : UInt64} {decimals : UInt8} {s0 : SvmState}
    (hHand : s0.cpiHandler = token2022CpiHandler)
    (geom : TransferViewsGeom s0 tokProg src mint dst auth)
    (pre : Token2022Ata170TransferPre s0 tokProg src mint dst auth amt decimals)
    (hSpLo : 377 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAuthSig : accCallerSigner s0 auth = true) :
    ∃ sPost, CPI.tokenTransferChecked tokProg src mint dst auth amt decimals s0 = .ok () sPost ∧
      SplTransferFwdPost s0 sPost src dst amt 376 :=
  tokenTransferChecked_fwd_core geom hSpLo hSpHi (pre.srcOwn.trans pre.tokKey.symm)
    (pre.dstOwn.trans pre.tokKey.symm) pre.srcLayout.len_ge_165 pre.dstLayout.len_ge_165
    hAuthSig (token2022_ata170_callee_admits hHand geom pre)

/-- **THEOREM (`token2022TransferCheckedSigned_ata170_fwd_ok`)**: Generic constructive forward
    execution for 3-seed PDA-signed Token-2022 `CPI.tokenTransferCheckedSigned` on 165B base OR
    170B `ImmutableOwner` ATAs under `token2022CpiHandler`. -/
theorem token2022TransferCheckedSigned_ata170_fwd_ok
    {tokProg src mint dst pdaAuth : AccountView} {amt : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 : SvmState}
    (hHand : s0.cpiHandler = token2022CpiHandler)
    (geom : TransferViewsGeom s0 tokProg src mint dst pdaAuth)
    (pre : Token2022Ata170TransferPre s0 tokProg src mint dst pdaAuth amt decimals)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hProgLen : s0.callerProgramId.length = 32)
    (hDer : pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId =
      pubkeyToBytes (accKey s0 pdaAuth))
    (hOff : ConcreteIsOffCurvePda (accKey s0 pdaAuth)) :
    ∃ sPost, CPI.tokenTransferCheckedSigned tokProg src mint dst pdaAuth amt decimals tagU32
      keySeedPtr bump s0 = .ok () sPost ∧ SplTransferFwdPost s0 sPost src dst amt 448 :=
  tokenTransferCheckedSigned_fwd_core geom hSpLo hSpHi hSeedLo hSeedNW hProgLen
    (pre.srcOwn.trans pre.tokKey.symm) (pre.dstOwn.trans pre.tokKey.symm)
    pre.srcLayout.len_ge_165 pre.dstLayout.len_ge_165 hDer hOff
    (token2022_ata170_callee_admits hHand geom pre)

end LeanSVM.Verify.DslSplForward
