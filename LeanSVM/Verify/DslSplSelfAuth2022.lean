import LeanSVM.Verify.DslSplSelfAuthV1

/-!
Self-authority (`auth = src`) Token-2022 165B base / 170B `ImmutableOwner` ATA callee admits (no `srcNoDel`).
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

/-- Semantic preconditions for Token-2022 self-authority (`auth = src`) `TransferChecked` over
    165B base OR 170B `ImmutableOwner` ATAs. Drops `srcNoDel` in favor of `srcDelOpt` + `srcNotDelAuth`. -/
structure Token2022Ata170SelfAuthPre (s0 : SvmState) (tokProg src mint dst : AccountView)
    (amt : UInt64) (decimals : UInt8) : Prop where
  tokKey        : accKey s0 tokProg = splToken2022ProgId
  srcOwn        : accOwner s0 src = splToken2022ProgId
  dstOwn        : accOwner s0 dst = splToken2022ProgId
  mintOwn       : accOwner s0 mint = splToken2022ProgId
  srcLayout     : Token2022AccountLayout s0 src
  dstLayout     : Token2022AccountLayout s0 dst
  mintLen       : s0.readU64 (mint + ABI.accDataLenOffset) = BASE_MINT_SIZE
  mintInit      : s0.mem (AccountView.dataPtr mint + 45) = 1
  mintDec       : s0.mem (AccountView.dataPtr mint + 44) = decimals
  mintAuthOpt   : s0.readU32 (AccountView.dataPtr mint) = 0 ∨ s0.readU32 (AccountView.dataPtr mint) = 1
  mintFrzOpt    : s0.readU32 (AccountView.dataPtr mint + 46) = 0 ∨ s0.readU32 (AccountView.dataPtr mint + 46) = 1
  srcState      : s0.mem (AccountView.dataPtr src + 108) = 1
  dstState      : s0.mem (AccountView.dataPtr dst + 108) = 1
  srcNotNative  : s0.readU32 (AccountView.dataPtr src + 109) = 0
  dstNotNative  : s0.readU32 (AccountView.dataPtr dst + 109) = 0
  srcDelOpt     : s0.readU32 (AccountView.dataPtr src + 72) = 0 ∨ s0.readU32 (AccountView.dataPtr src + 72) = 1
  srcNotDelAuth : s0.readU32 (AccountView.dataPtr src + 72) = 1 →
    readPubkey s0 (AccountView.dataPtr src + 76) ≠ accKey s0 src
  dstDelOpt     : s0.readU32 (AccountView.dataPtr dst + 72) = 0 ∨ s0.readU32 (AccountView.dataPtr dst + 72) = 1
  srcCloseOpt   : s0.readU32 (AccountView.dataPtr src + 129) = 0 ∨ s0.readU32 (AccountView.dataPtr src + 129) = 1
  dstCloseOpt   : s0.readU32 (AccountView.dataPtr dst + 129) = 0 ∨ s0.readU32 (AccountView.dataPtr dst + 129) = 1
  srcMint       : readPubkey s0 (AccountView.dataPtr src) = accKey s0 mint
  dstMint       : readPubkey s0 (AccountView.dataPtr dst) = accKey s0 mint
  srcSelfAuth   : readPubkey s0 (AccountView.dataPtr src + 32) = accKey s0 src
  balLe         : amt.toNat ≤ (splBalance s0 src).toNat
  noOv          : (splBalance s0 dst).toNat + amt.toNat < 2 ^ 64
  dataApart     : Token2022DataApartSelfAuth s0 tokProg src mint dst

private theorem accountTlvValid_of_layout_sa {u s0 : SvmState} {acc : AccountView} {ip : Ptr}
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

private theorem boolExtEnabled_false_sa {u s0 : SvmState} {acc : AccountView} {ip : Ptr}
    {ty : UInt16} (hNe : ty ≠ ImmutableOwner) (hOk : AccPtrOk acc)
    (hSpan : (AccountView.dataPtr acc).toNat + (s0.readU64 (acc + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s0.mem x)
    (hLay : Token2022AccountLayout s0 acc) :
    boolExtEnabled u.mem (expectedCpiInfo s0 ip acc) ty = false := by
  unfold boolExtEnabled expectedCpiInfo
  rcases hLay with h165 | ⟨h170, _, hTy, hSz⟩
  · simp [h165, findExtensionOffset, Pure.pure, SolanaM.pure]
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

/-- Token-2022 165B base & 170B `ImmutableOwner` ATA self-authority (`auth = src`) callee
    obligation under `token2022CpiHandler` (no `srcNoDel` required!). -/
theorem token2022_ata170_selfAuth_callee_admits {s0 : SvmState} {tokProg src mint dst : AccountView}
    {amt : UInt64} {decimals : UInt8}
    (hHand : s0.cpiHandler = token2022CpiHandler)
    (geom : TransferViewsGeomSelfAuth s0 tokProg src mint dst)
    (pre : Token2022Ata170SelfAuthPre s0 tokProg src mint dst amt decimals) :
    TransferCalleeAdmits s0 tokProg src mint dst src amt decimals := by
  intro u buf signersPtr entries views sgCount L inv hBufHi hBufPos hAbv hCaller hPriv
    hProgPtr hMPtr hMLen hDPtr hDLen hInfos hMetas hOp hAmtU hDecU hAccVal hPrivVal hAuth
  have hStackLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hAccLoGt : 72 < ACC_MEM_LO.toNat := by decide
  have hProg22 : isToken2022Inv u.mem inv := isProgInv_of_above geom.tokOk hProgPtr pre.tokKey hAbv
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
  have hSrcO := accPtr_owner_bounds geom.srcOk
  have hDstO := accPtr_owner_bounds geom.dstOk
  have hMintO := accPtr_owner_bounds geom.mintOk
  have hInvPriv : inv.callerSlotPrivileges = s0.callerSlotPrivileges := hPriv
  have hInvCaller : inv.callerProgramId = u.callerProgramId := rfl
  have hInvSeeds : inv.seedsPtr = signersPtr ∧ inv.seedsLen = sgCount := ⟨rfl, rfl⟩
  let srcI := expectedCpiInfo s0 (buf + 104) src
  let mintI := expectedCpiInfo s0 (buf + 104 + 56) mint
  let dstI := expectedCpiInfo s0 (buf + 104 + 56 + 56) dst
  let authI := expectedCpiInfo s0 (buf + 104 + 56 + 56 + 56) src
  have hInfos4 : inv.infos = [srcI, mintI, dstI, authI] := by
    simpa [views, expectedCpiInfosList] using hInfos
  have hW0 := cpiCalleeIsWritable_4 (ip := buf + 104) hBufPos hBufHi hMPtr hMLen hMetas hInvPriv
    geom.srcOk geom.srcWr hAbv (Or.inl ⟨rfl, rfl⟩)
  have hW2 := cpiCalleeIsWritable_4 (ip := buf + 104 + 56 + 56) hBufPos hBufHi hMPtr hMLen hMetas
    hInvPriv geom.dstOk geom.dstWr hAbv (Or.inr ⟨rfl, rfl⟩)
  have hS3 := cpiCalleeIsSigner_4_3 (ip := buf + 104 + 56 + 56 + 56) hBufPos hBufHi hMPtr hMLen
    hMetas hInvPriv geom.srcOk (by rwa [hInvCaller, hInvSeeds.1, hInvSeeds.2]) hAbv
  have hMW0 : cpiMetaAllowsWrite u.mem inv srcI = true :=
    cpiCalleeIsWritable_implies_cpiMetaAllowsWrite u.mem inv 0 srcI hW0
  have hMW2 : cpiMetaAllowsWrite u.mem inv dstI = true :=
    cpiCalleeIsWritable_implies_cpiMetaAllowsWrite u.mem inv 2 dstI hW2
  have hMW3 : cpiMetaAllowsWrite u.mem inv authI = true :=
    cpiCalleeIsWritable_implies_cpiMetaAllowsWrite u.mem inv 0 authI
      (cpiCalleeIsWritable_4 (ip := buf + 104 + 56 + 56 + 56) hBufPos hBufHi hMPtr hMLen hMetas
        hInvPriv geom.srcOk geom.srcWr hAbv (Or.inl ⟨rfl, rfl⟩))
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
  have hSrcNeDst : accKey s0 src ≠ accKey s0 dst := (nodup3_ne geom.nodup3).2.1
  have hNotSelf : selfTransfer u.mem srcI dstI = false := by
    unfold selfTransfer
    simp only [srcI, dstI, expectedCpiInfo]
    rw [memEq32_of_above hSrcK.1 hSrcK.2 hDstK.1 hDstK.2 hAbv]
    exact decide_eq_false hSrcNeDst
  have hLayout : layout u.mem inv = true := by
    have hInfoOk : ∀ (a : AccountView) (ip : Ptr), a ∈ ([src, mint, dst] : List AccountView) →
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
    have h4 := hInfoOk src (buf + 104 + 56 + 56 + 56) (by simp) geom.srcOk hSrcSpan
    simp only [hMLen, h4Nat] at h1 h2 h3 h4
    unfold layout
    simp only [hAccVal, hPrivVal, hMLen, h4Nat, hMetas, hInfos4, entries, expectedCpiMetasList,
      expectedCpiMeta, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
      Bool.and_true, Bool.true_and]
    dsimp only [srcI, mintI, dstI, authI]
    rw [h1, h2, h3, h4]
    simp only [expectedCpiInfo, hSelfKey src geom.srcOk, hSelfKey mint geom.mintOk,
      hSelfKey dst geom.dstOk, Bool.true_and, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
      hProgPtr, hDPtr, hDLen, hMPtr, h10Nat]
    exact ⟨⟨⟨by omega, hTokK.2⟩, ⟨by omega, by omega⟩⟩, ⟨by decide, by omega⟩⟩
  have hSrcBalU : memReadU64 u.mem (AccountView.dataPtr src + 64) = splBalance s0 src :=
    memReadU64_add_eq_of_above (k := 64) rfl hSrcD.1 (by omega) hAbv
  have hDstBalU : memReadU64 u.mem (AccountView.dataPtr dst + 64) = splBalance s0 dst :=
    memReadU64_add_eq_of_above (k := 64) rfl hDstD.1 (by omega) hAbv
  have hPermDel : permanentDelegate u.mem mintI authI = false := by
    unfold permanentDelegate
    simp only [mintI, expectedCpiInfo, pre.mintLen, findExtensionOffset]
    rfl
  have hDeleg : delegated u.mem srcI mintI authI = false := by
    unfold delegated
    rw [hPermDel]
    simp only [Bool.not_false, Bool.true_and, srcI, authI, expectedCpiInfo]
    exact not_matching_delegate ⟨hSrcD.1, by omega⟩ hSrcK hAbv pre.srcNotDelAuth
  have hFeeOpt : transferFeeOpt u.mem inv mintI amt = some 0 := by
    unfold transferFeeOpt
    simp only [mintI, expectedCpiInfo, pre.mintLen, findExtensionOffset]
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
      simp only [mintI, expectedCpiInfo, pre.mintLen, findExtensionOffset]
      rfl
    have hTlvS : accountTlvValid u.mem srcI = true :=
      accountTlvValid_of_layout_sa (ip := buf + 104) geom.srcOk hSrcSpan hAbv pre.srcLayout
    have hTlvD : accountTlvValid u.mem dstI = true :=
      accountTlvValid_of_layout_sa (ip := buf + 104 + 56 + 56) geom.dstOk hDstSpan hAbv pre.dstLayout
    have hNoCpiG : cpiGuardLocked u.mem srcI = false :=
      boolExtEnabled_false_sa (ip := buf + 104) (ty := CpiGuard)
        (by decide) geom.srcOk hSrcSpan hAbv pre.srcLayout
    have hNoMemo : memoTransferRequired u.mem dstI = false :=
      boolExtEnabled_false_sa (ip := buf + 104 + 56 + 56) (ty := MemoTransfer)
        (by decide) geom.dstOk hDstSpan hAbv pre.dstLayout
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
    have hSA : memEq32 u.mem (AccountView.dataPtr src + 32) (AccountView.keyPtr src) = true := by
      rw [memEq32_of_above (by omega) (by omega) hSrcK.1 hSrcK.2 hAbv]
      exact decide_eq_true pre.srcSelfAuth
    have hW0' : cpiCalleeIsWritable u.mem inv 0 srcI = true := hW0
    have hW2' : cpiCalleeIsWritable u.mem inv 2 dstI = true := hW2
    have hS3' : cpiCalleeIsSigner u.mem inv 3 authI = true := hS3
    unfold transferChecks
    simp only [hAmt', hDec', hLayout, hDLen, hMLen, hW0', hW2', hS3', hSrcOwnU, hDstOwnU, hTlvS, hTlvD,
      hMintOk, hNotPaused, hNoCpiG, hNoMemo, hPermDel, hDeleg, hNotSelf, hFeeOpt,
      decide_eq_true hGeomT, Bool.not_false, Bool.true_or, Bool.false_or, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and, Bool.and_true]
    simp only [srcI, dstI, mintI, authI, expectedCpiInfo,
      hOpt01Add (AccountView.dataPtr src) 72 72 rfl hSrcD.1 (by omega) pre.srcDelOpt,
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
    have hProt : ∀ (a : AccountView) (ip : Ptr), a ∈ ([src, mint, dst] : List AccountView) →
        ip.toNat + 24 ≤ STACK_MEM_HI.toNat →
        protects u.mem inv (wordPatch u.mem (AccountView.dataPtr t + 64) v) (expectedCpiInfo s0 ip a) = true :=
      fun a ip ha hIpStk => by
        obtain ⟨hLamA, hOwnA, hKeyA⟩ := pre.dataApart.apartBalHdr t htMem a ha
        have hAOk : AccPtrOk a := by
          rcases (by simpa using ha : a = src ∨ a = mint ∨ a = dst) with rfl | rfl | rfl
          · exact geom.srcOk
          · exact geom.mintOk
          · exact geom.dstOk
        have hLamSub : apart (AccountView.dataPtr t + 64) 8 (a + ABI.accLamportsOffset + 8) 8 :=
          apart_sub_right (by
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
        rcases (by simpa using ha : a = src ∨ a = mint ∨ a = dst) with hEq | hEq | hEq
        · rw [hEq]
          have hMW : cpiMetaAllowsWrite u.mem inv (expectedCpiInfo s0 ip src) = true :=
            cpiCalleeIsWritable_implies_cpiMetaAllowsWrite u.mem inv 0 _
              (cpiCalleeIsWritable_4 hBufPos hBufHi hMPtr hMLen hMetas hInvPriv geom.srcOk
                geom.srcWr hAbv (Or.inl ⟨rfl, rfl⟩))
          have hOwnS : memEq32 u.mem (expectedCpiInfo s0 ip src).ownerPtr inv.progKeyPtr = true := hSrcOwnU
          simp [hMW, hOwnS]
        · rw [hEq]
          exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true (pre.dataApart.apartBalMint t htMem)))
        · rw [hEq]
          have hMW : cpiMetaAllowsWrite u.mem inv (expectedCpiInfo s0 ip dst) = true :=
            cpiCalleeIsWritable_implies_cpiMetaAllowsWrite u.mem inv 2 _
              (cpiCalleeIsWritable_4 hBufPos hBufHi hMPtr hMLen hMetas hInvPriv geom.dstOk
                geom.dstWr hAbv (Or.inr ⟨rfl, rfl⟩))
          have hOwnD : memEq32 u.mem (expectedCpiInfo s0 ip dst).ownerPtr inv.progKeyPtr = true := hDstOwnU
          simp [hMW, hOwnD]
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
      exact (Bool.and_eq_true _ _).mpr ⟨hProt src _ (by simp) (by omega),
        (Bool.and_eq_true _ _).mpr ⟨hProt mint _ (by simp) (by omega),
          (Bool.and_eq_true _ _).mpr ⟨hProt dst _ (by simp) (by omega),
            hProt src _ (by simp) (by omega)⟩⟩⟩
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
        have hInD : (AccountView.dataPtr dst + 64).toNat ≤ (AccountView.dataPtr dst + 64 + k).toNat ∧
            (AccountView.dataPtr dst + 64 + k).toNat < (AccountView.dataPtr dst + 64).toNat + 8 :=
          ⟨by omega, by omega⟩
        have hNotS : ¬ ((AccountView.dataPtr src + 64).toNat ≤ (AccountView.dataPtr dst + 64 + k).toNat ∧
            (AccountView.dataPtr dst + 64 + k).toNat < (AccountView.dataPtr src + 64).toNat + 8) :=
          apart_excludes hBalApart hInD
        simp only [applyPatches, pSrc, pDst, wordPatch, hNotS, ↓reduceIte]
        exact ite_eq_left_iff.mpr fun hN => absurd hInD hN
    rw [hEq, memReadU64_writeU64_same]
  · intro x hNS hND
    exact applyPatches_frame u.mem [pSrc, pDst] x fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hNS
      · exact hND


end LeanSVM.Verify.DslSplSelfAuth
