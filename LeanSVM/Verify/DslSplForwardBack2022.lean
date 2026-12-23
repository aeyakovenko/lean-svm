import LeanSVM.Verify.DslSplForwardCall

/-!
Backward precondition extraction (`splCall_run2022_back_req`) for `CpiEffect.runSplTransfer2022`
under `token2022CpiHandler`, eliminating any manual `hBackReq` obligation on
`verifiedCpiEffect_spl2022_iff`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplForward

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.Token2022Cpi
open LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

private theorem priv_above_eq {u mid : SvmState} {v : AccountView}
    (hVOk : AccPtrOk v) (hUPriv : u.callerSlotPrivileges = mid.callerSlotPrivileges)
    (hAbvU : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = mid.mem x)
    {sA : SvmState} {p : Ptr} :
    cpiCallerPrivileges u.callerSlotPrivileges u.mem (expectedCpiInfo sA p v) =
      (accCallerSigner mid v, accCallerWritable mid v) := by
  simp only [cpiCallerPrivileges, expectedCpiInfo, hUPriv, accCallerSigner, accCallerWritable]
  have hS1 := u64_add_k_toNat (p := v) (c := ABI.accIsSignerOffset) (k := 1) rfl (by omega)
  have hW2 := u64_add_k_toNat (p := v) (c := ABI.accIsWritableOffset) (k := 2) rfl (by omega)
  have hL72 := u64_add_k_toNat (p := v) (c := ABI.accLamportsOffset) (k := 72) rfl (by omega)
  have hSub1 : v + ABI.accLamportsOffset - 71 = v + ABI.accIsSignerOffset := by
    apply UInt64.toNat_inj.mp
    have h71 : (71 : UInt64).toNat = 71 := rfl
    rw [u64_sub_toNat_noWrap (by omega)]
    omega
  have hSub2 : v + ABI.accLamportsOffset - 70 = v + ABI.accIsWritableOffset := by
    apply UInt64.toNat_inj.mp
    have h70 : (70 : UInt64).toNat = 70 := rfl
    rw [u64_sub_toNat_noWrap (by omega)]
    omega
  rw [hSub1, hSub2, hAbvU _ (by omega), hAbvU _ (by omega)]
  cases mid.callerSlotPrivileges (v + ABI.accLamportsOffset) with
  | some p => rfl
  | none =>
    cases mid.callerSlotPrivileges v.keyPtr with
    | some p => rfl
    | none => rfl

private theorem callee_writable_to_caller {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {k : Nat} {info : CpiAccountInfo} (h : cpiCalleeIsWritable mem inv k info = true) :
    (cpiCallerPrivileges inv.callerSlotPrivileges mem info).2 = true := by
  unfold cpiCalleeIsWritable at h
  split at h
  · cases h
  · next hNot =>
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hNot
    exact hNot.1.1

private theorem mirrorExec_tok22_back_req {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    {iTok iSrc iMint iDst iAuth : Fin ms.length} {dirty : List (Fin ms.length)}
    {mid sA t : SvmState} {accs4Ptr signersPtr amt : UInt64} {dec : UInt8}
    (hHand : mid.cpiHandler = token2022CpiHandler)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots (dirty.map Fin.val)))
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hNdT : b.nonDup iTok = true) (hNdS : b.nonDup iSrc = true) (hNdM : b.nonDup iMint = true)
    (hNdD : b.nonDup iDst = true) (hNdA : b.nonDup iAuth = true)
    (hNeSD : iSrc ≠ iDst) (hClS : iSrc ∉ dirty) (hClD : iDst ∉ dirty)
    (hTok22 : b.key iTok = splToken2022ProgId)
    (hSrcSz : 165 ≤ (b.acct iSrc).data.size) (hDstSz : 165 ≤ (b.acct iDst).data.size)
    (hMintSz : (b.acct iMint).data.size = 82)
    (hAH : sA.cpiHandler = mid.cpiHandler) (hAPriv : sA.callerSlotPrivileges = mid.callerSlotPrivileges)
    (hALo : 345 ≤ sA.stackSp.toNat) (hAHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = mid.mem x)
    (hA0 : sA.readU64 accs4Ptr = b.slotPtr iSrc.val)
    (hA1 : sA.readU64 (accs4Ptr + 8) = b.slotPtr iMint.val)
    (hA2 : sA.readU64 (accs4Ptr + 16) = b.slotPtr iDst.val)
    (hA3 : sA.readU64 (accs4Ptr + 24) = b.slotPtr iAuth.val)
    (hExec : mirrorExecTransferChecked (b.slotPtr iTok.val) accs4Ptr amt dec signersPtr sA = .ok () t) :
    metaIsWritable ms (b.key iSrc) = true ∧ metaIsWritable ms (b.key iDst) = true ∧
    (signersPtr = 0 → b.key iAuth ∈ sg) ∧
    amt ≤ (b.acct iSrc).splAmount ∧ (b.acct iDst).splAmount.toNat + amt.toNat < 2 ^ 64 := by
  have hStackLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  let tok := b.slotPtr iTok.val
  let src := b.slotPtr iSrc.val
  let mint := b.slotPtr iMint.val
  let dst := b.slotPtr iDst.val
  let auth := b.slotPtr iAuth.val
  have hTokOk := slot_accPtrOk b hNdT
  have hSrcOk := slot_accPtrOk b hNdS
  have hMintOk := slot_accPtrOk b hNdM
  have hDstOk := slot_accPtrOk b hNdD
  have hAuthOk := slot_accPtrOk b hNdA
  have hViewsWin : ∀ a ∈ ([src, mint, dst, auth] : List AccountView), AccWindow a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hSrcOk.toWindow
    · exact hMintOk.toWindow
    · exact hDstOk.toWindow
    · exact hAuthOk.toWindow
  obtain ⟨u, hStep, wire, scU, _, _, _, _, hOp12, hAmtU, _, _, _, _⟩ :=
    mirrorExec_stage_and_marshal (tokProg := tok) (src := src) (mint := mint) (dst := dst)
      (auth := auth) (accs4Ptr := accs4Ptr) (signersPtr := signersPtr) (buf := sA.stackSp - 344)
      (amt := amt) (decimals := dec) rfl hALo hAHi hA0 hA1 hA2 hA3 hViewsWin
  rw [hStep] at hExec
  have result := signedCall_of_run (cpi_require_rc0_elim (err := id) hExec)
  have hAbvU : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = mid.mem x := fun x hx =>
    (wire.above x (by omega)).trans (hAbvA x hx)
  have hUHand : u.cpiHandler = token2022CpiHandler := scU.handler.trans (hAH.trans hHand)
  have hUPrivMid : u.callerSlotPrivileges = mid.callerSlotPrivileges := scU.privileges.trans hAPriv
  let L := metasFirstLayout (sA.stackSp - 344)
    [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)] [src, mint, dst, auth]
    signersPtr (if signersPtr == 0 then 0 else 1)
  have hInfEq : (L.call.inv u).infos =
      expectedCpiInfosList sA ((sA.stackSp - 344) + 104) [src, mint, dst, auth] := wire.infos
  have h22 : isToken2022Inv u.mem (L.call.inv u) :=
    isProgInv_of_above hTokOk wire.programPtr ((slot_key_mid b hNdT hPre).trans hTok22) hAbvU
  have hOpInv : u.mem (L.call.inv u).dataPtr = 12 := by
    rw [wire.dataPtr]
    exact hOp12
  have hCall22 : token2022CpiHandler u.mem (L.call.inv u) = (0, proposal L.call u) := by
    have hS := result.success
    rw [hUHand] at hS
    exact hS
  obtain ⟨sI, mI, dI, aI, hInf', hChk, _, hAmtLe, hBal, _⟩ := token2022_transferChecked_effect h22 hOpInv hCall22
  have hEqInf := hInfEq.symm.trans hInf'
  simp only [expectedCpiInfosList, List.cons.injEq, and_true] at hEqInf
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hEqInf
  unfold Token2022Cpi.transferChecks at hChk
  dsimp only at hChk
  simp only [Bool.and_eq_true, and_assoc] at hChk
  obtain ⟨_, _, _, _, _, _, _, hSrcWrtC, hDstWrtC, hAuthSigC, _⟩ := hChk
  have hWrSrc : metaIsWritable ms (b.key iSrc) = true := by
    have hCW := callee_writable_to_caller hSrcWrtC
    change (cpiCallerPrivileges u.callerSlotPrivileges u.mem _).2 = true at hCW
    rw [priv_above_eq hSrcOk hUPrivMid hAbvU] at hCW
    exact (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB hPriv
      iSrc.isLt (b.hNonDup iSrc hNdS)).mp hCW
  have hWrDst : metaIsWritable ms (b.key iDst) = true := by
    have hCW := callee_writable_to_caller hDstWrtC
    change (cpiCallerPrivileges u.callerSlotPrivileges u.mem _).2 = true at hCW
    rw [priv_above_eq hDstOk hUPrivMid hAbvU] at hCW
    exact (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB hPriv
      iDst.isLt (b.hNonDup iDst hNdD)).mp hCW
  have hAuthInSg : signersPtr = 0 → b.key iAuth ∈ sg := fun hZ => by
    unfold cpiCalleeIsSigner at hAuthSigC
    split at hAuthSigC
    · cases hAuthSigC
    · dsimp only at hAuthSigC
      split at hAuthSigC
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at hAuthSigC
        rcases hAuthSigC.1.2 with hCSig | hSeeds
        · change (cpiCallerPrivileges u.callerSlotPrivileges u.mem _).1 = true at hCSig
          rw [priv_above_eq hAuthOk hUPrivMid hAbvU] at hCSig
          exact (SplTokenSpecs.accCallerSigner_iff_mem_signers c ms sg ix pid b.hB hPriv
            iAuth.isLt (b.hNonDup iAuth hNdA)).mp hCSig
        · simp only [L, metasFirstLayout, CpiCallArgs.inv, hZ, beq_self_eq_true, ↓reduceIte] at hSeeds
          cases hSeeds
      · cases hAuthSigC
  have hAmtEq : memReadU64 u.mem ((L.call.inv u).dataPtr + 1) = amt := by
    rw [wire.dataPtr, u64_add_assoc, show (328 : UInt64) + 1 = 329 from rfl]
    exact hAmtU
  have hSrcBalU : memReadU64 u.mem ((expectedCpiInfo sA ((sA.stackSp - 344) + 104) src).dataPtr + 64) =
      (b.acct iSrc).splAmount := by
    simp only [expectedCpiInfo]
    have hSI := b.slot_info hNdS
    have hSEq : src = b.slotPtr iSrc.val := rfl
    have hD := dataPtr_toNat_of_lt (a := src) (by
      rw [hSEq]
      have := hSrcOk.2
      omega)
    have hEq := memReadU64_add_eq_of_above (u := u) (s0 := mid) (p := AccountView.dataPtr src)
      (c := 64) (k := 64) rfl (by
        rw [hD, hSEq]
        have := hSrcOk.1
        omega) (by
        rw [hD, hSEq]
        have := hSI.2.1
        omega) hAbvU
    exact hEq.trans (clean_slot_u64 b hNdS hClS hPre (off := 64) (by omega))
  have hDstBalU : memReadU64 u.mem ((expectedCpiInfo sA ((sA.stackSp - 344) + 104 + 56 + 56) dst).dataPtr + 64) =
      (b.acct iDst).splAmount := by
    simp only [expectedCpiInfo]
    have hDI := b.slot_info hNdD
    have hDEq : dst = b.slotPtr iDst.val := rfl
    have hD := dataPtr_toNat_of_lt (a := dst) (by
      rw [hDEq]
      have := hDstOk.2
      omega)
    have hEq := memReadU64_add_eq_of_above (u := u) (s0 := mid) (p := AccountView.dataPtr dst)
      (c := 64) (k := 64) rfl (by
        rw [hD, hDEq]
        have := hDstOk.1
        omega) (by
        rw [hD, hDEq]
        have := hDI.2.1
        omega) hAbvU
    exact hEq.trans (clean_slot_u64 b hNdD hClD hPre (off := 64) (by omega))
  rw [hAmtEq, hSrcBalU] at hAmtLe
  have hNotSelf : Token2022Cpi.selfTransfer u.mem (expectedCpiInfo sA ((sA.stackSp - 344) + 104) src)
      (expectedCpiInfo sA ((sA.stackSp - 344) + 104 + 56 + 56) dst) = false := by
    unfold Token2022Cpi.selfTransfer
    simp only [expectedCpiInfo]
    have hKS := accPtr_key_bounds hSrcOk
    have hKD := accPtr_key_bounds hDstOk
    rw [memEq32_of_above hKS.1 hKS.2 hKD.1 hKD.2 hAbvU]
    change decide (accKey mid src = accKey mid dst) = false
    rw [slot_key_mid b hNdS hPre, slot_key_mid b hNdD hPre]
    exact decide_eq_false (b.key_ne hNeSD hNdS hNdD)
  rw [hNotSelf] at hBal
  simp only [Bool.false_eq_true, ↓reduceIte, hAmtEq, hDstBalU] at hBal
  have hFee0 : Token2022Cpi.transferFee u.mem (L.call.inv u)
      (expectedCpiInfo sA ((sA.stackSp - 344) + 104 + 56) mint) amt = 0 := by
    have hMLen : (expectedCpiInfo sA ((sA.stackSp - 344) + 104 + 56) mint).dataLen = BASE_MINT_SIZE := by
      simp only [expectedCpiInfo]
      have hMEq : mint = b.slotPtr iMint.val := rfl
      have h80 := u64_add_k_toNat (p := mint) (c := ABI.accDataLenOffset) (k := 80) rfl (by
        rw [hMEq]
        have := hMintOk.2
        omega)
      have hEq := readU64_eq_of_memEqRange (s1 := sA) (s2 := mid) (a := mint + ABI.accDataLenOffset)
        (by
          rw [h80, hMEq]
          have := hMintOk.2
          omega) fun z hz => hAbvA z (by
          rw [hMEq] at h80 hz
          have := hMintOk.1
          unfold inSpan at hz
          omega)
      exact hEq.trans ((slot_dataLen_mid b hNdM hPre).trans (congrArg UInt64.ofNat hMintSz))
    simp [Token2022Cpi.transferFee, Token2022Cpi.transferFeeOpt, hMLen,
      LeanSVM.Token2022.findExtensionOffset, Pure.pure, SolanaM.pure]
  rw [hFee0, show amt - 0 = amt from UInt64.sub_zero amt] at hBal
  exact ⟨hWrSrc, hWrDst, hAuthInSg, UInt64.le_iff_toNat_le.mpr hAmtLe, hBal.1⟩

/-- Geometry-only backward precondition extraction for `CpiEffect.runSplTransfer2022` under
    `token2022CpiHandler`: shared by both `SplChainPre2022` and self-authority `SplChainPre2022SelfAuth`
    (does NOT require `src ≠ auth` or `srcNoDel`). -/
theorem splCall_run2022_back_req_geom {ι α β : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {dirty : List (Fin ms.length)} {mid t : SvmState} {v : α} {res : β} {pda : Pubkey → Pubkey → Prop}
    (hHand : mid.cpiHandler = token2022CpiHandler)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots (dirty.map Fin.val)))
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack + 1 ≤ mid.stackSp.toNat) (hSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hCleanSrc : idx spl.src ∉ dirty) (hCleanDst : idx spl.dst ∉ dirty)
    (hTok22 : b.key (idx spl.tokProg) = splToken2022ProgId)
    (hSrcGe : 165 ≤ (b.acct (idx spl.src)).data.size)
    (hDstGe : 165 ≤ (b.acct (idx spl.dst)).data.size)
    (hMintSz : (b.acct (idx spl.mint)).data.size = 82)
    (hPdaOk : match spl.auth with
      | .signer _ => True
      | .pda auth tag seedAcct bump =>
        pdaDerive (pda3SeedsBytes tag ((Query.inputs c ms sg ix pid idx).key seedAcct) (bump v))
          (pubkeyToBytes pid) = pubkeyToBytes ((Query.inputs c ms sg ix pid idx).key auth) ∧
        ConcreteIsOffCurvePda ((Query.inputs c ms sg ix pid idx).key auth))
    (hPda : ∀ a k, spl.auth.pdaPred (Query.inputs c ms sg ix pid idx) a pid k → pda pid k)
    (hRun22 : CpiEffect.runSplTransfer2022 spl allowKyc v res (Query.slotCursor b idx) mid = .ok () t) :
    metaIsWritable ms (b.key (idx spl.src)) = true ∧
    metaIsWritable ms (b.key (idx spl.dst)) = true ∧
    (b.key (idx spl.authAcct) ∈ sg ∨ pda pid (b.key (idx spl.authAcct))) ∧
    spl.amount v res ≤ (b.acct (idx spl.src)).splAmount ∧
    (b.acct (idx spl.dst)).splAmount.toNat + (spl.amount v res).toNat < 2 ^ 64 := by
  have hStackLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨_, _, _, hRun⟩ := CpiEffect.runSplTransfer2022_ok hRun22
  cases hAuth : spl.auth with
  | signer auth =>
    rw [hAuth] at hSpLo
    have hAuthEq : spl.authAcct = auth := by simp [SplTransferCall.authAcct, hAuth, SplAuthKind.acct]
    subst hAuthEq
    have hRun' : CPI.tokenTransferChecked (b.slotPtr (idx spl.tokProg).val) (b.slotPtr (idx spl.src).val)
        (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.dst).val) (b.slotPtr (idx spl.authAcct).val)
        (spl.amount v res) (spl.decimals v) mid = .ok () t := by
      simpa [SplTransferCall.send, hAuth, Query.slotCursor] using (spl.run_ok_iff.mp hRun).2
    unfold CPI.tokenTransferChecked at hRun'
    simp only [bind_ok_iff] at hRun'
    obtain ⟨aPtr, s1, hAlloc, _, s2, hW0, _, s3, hW1, _, s4, hW2, _, sA, hW3, hExec⟩ := hRun'
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hSpLo' : 377 ≤ mid.stackSp.toNat := by
      simp only [SplAuthKind.minStack] at hSpLo
      omega
    obtain ⟨hAPtr, hAHi, hs1⟩ := SplTokenSpecs.stackAlloc_ok (n := 32) (by decide) (by omega) hAlloc
    have hAPtrNat : aPtr.toNat = mid.stackSp.toNat - 32 := by
      rw [hAPtr]
      exact u64_sub_toNat_noWrap (by omega)
    have hsAEq : sA = writePubkey s1 aPtr ⟨b.slotPtr (idx spl.src).val, b.slotPtr (idx spl.mint).val,
        b.slotPtr (idx spl.dst).val, b.slotPtr (idx spl.authAcct).val⟩ := by
      rw [SplTokenSpecs.storeU64_ok_elim hW3, SplTokenSpecs.storeU64_ok_elim hW2,
        SplTokenSpecs.storeU64_ok_elim hW1, SplTokenSpecs.storeU64_ok_elim hW0, u64_add_0]
      rfl
    have hS4 := SplTokenSpecs.store4_u64_spec (a := aPtr) (v0 := b.slotPtr (idx spl.src).val)
      (v1 := b.slotPtr (idx spl.mint).val) (v2 := b.slotPtr (idx spl.dst).val)
      (v3 := b.slotPtr (idx spl.authAcct).val) (s := s1) (by omega)
    have hASp : sA.stackSp = aPtr := by
      rw [hsAEq, hs1]
      rfl
    obtain ⟨hWS, hWD, hInSg, hBL, hNO⟩ := mirrorExec_tok22_back_req b hHand hPre hPriv
      (hNd spl.tokProg) (hNd spl.src) (hNd spl.mint) (hNd spl.dst) (hNd spl.authAcct)
      hNeSD hCleanSrc hCleanDst hTok22 hSrcGe hDstGe hMintSz
      (by
        rw [hsAEq, hs1]
        rfl)
      (by
        rw [hsAEq, hs1]
        rfl)
      (by
        rw [hASp]
        omega)
      (by
        rw [hASp]
        omega)
      (fun x hx => by
        rw [hsAEq, SplTokenSpecs.stack_preserves_above_accLo (by omega) hS4.2.2.2.2 x hx, hs1])
      (hsAEq ▸ hS4.1) (hsAEq ▸ hS4.2.1) (hsAEq ▸ hS4.2.2.1) (hsAEq ▸ hS4.2.2.2.1) hExec
    exact ⟨hWS, hWD, Or.inl (hInSg rfl), hBL, hNO⟩
  | pda auth tag seedAcct bump =>
    rw [hAuth] at hSpLo hPdaOk
    have hAuthEq : spl.authAcct = auth := by simp [SplTransferCall.authAcct, hAuth, SplAuthKind.acct]
    subst hAuthEq
    have hPdaTrue : pda pid (b.key (idx spl.authAcct)) :=
      hPda v ((Query.inputs c ms sg ix pid idx).key spl.authAcct) (by
        rw [hAuth]
        exact hPdaOk.1)
    have hRun' : CPI.tokenTransferCheckedSigned (b.slotPtr (idx spl.tokProg).val) (b.slotPtr (idx spl.src).val)
        (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.dst).val) (b.slotPtr (idx spl.authAcct).val)
        (spl.amount v res) (spl.decimals v) tag (AccountView.keyPtr (b.slotPtr (idx seedAcct).val))
        (bump v) mid = .ok () t := by
      simpa [SplTransferCall.send, hAuth, Query.slotCursor] using (spl.run_ok_iff.mp hRun).2
    have hSpLo' : 449 ≤ mid.stackSp.toNat := by
      simp only [SplAuthKind.minStack] at hSpLo
      omega
    have h104 : (104 : UInt64).toNat = 104 := rfl
    unfold CPI.tokenTransferCheckedSigned at hRun'
    simp only [bind_ok_iff] at hRun'
    obtain ⟨aPtr, s1, hAlloc, _, s2, hW0, _, s3, hW1, _, s4, hW2, _, sA0, hW3,
      _, s5, hU0, _, s6, hU1, _, s7, hU2, _, s8, hU3, _, s9, hU4, _, s10, hU5,
      _, s11, hU6, _, s12, hU7, _, s13, hU8, _, sA, hU9, hExec⟩ := hRun'
    obtain ⟨hAPtr, hAHi, hs1⟩ := SplTokenSpecs.stackAlloc_ok (n := 104) (by decide) (by omega) hAlloc
    have hAPtrNat : aPtr.toNat = mid.stackSp.toNat - 104 := by
      rw [hAPtr]
      exact u64_sub_toNat_noWrap (by omega)
    have hsA0Eq : sA0 = writePubkey s1 aPtr ⟨b.slotPtr (idx spl.src).val, b.slotPtr (idx spl.mint).val,
        b.slotPtr (idx spl.dst).val, b.slotPtr (idx spl.authAcct).val⟩ := by
      rw [SplTokenSpecs.storeU64_ok_elim hW3, SplTokenSpecs.storeU64_ok_elim hW2,
        SplTokenSpecs.storeU64_ok_elim hW1, SplTokenSpecs.storeU64_ok_elim hW0, u64_add_0]
      rfl
    have hS4 := SplTokenSpecs.store4_u64_spec (a := aPtr) (v0 := b.slotPtr (idx spl.src).val)
      (v1 := b.slotPtr (idx spl.mint).val) (v2 := b.slotPtr (idx spl.dst).val)
      (v3 := b.slotPtr (idx spl.authAcct).val) (s := s1) (by omega)
    have hW0e := SplTokenSpecs.storeU32_ok_elim hU0
    have hW1e := SplTokenSpecs.storeU8_ok_elim hU1
    have hW2e := SplTokenSpecs.storeU64_ok_elim hU2
    have hW3e := SplTokenSpecs.storeU64_ok_elim hU3
    have hW4e := SplTokenSpecs.storeU64_ok_elim hU4
    have hW5e := SplTokenSpecs.storeU64_ok_elim hU5
    have hW6e := SplTokenSpecs.storeU64_ok_elim hU6
    have hW7e := SplTokenSpecs.storeU64_ok_elim hU7
    have hW8e := SplTokenSpecs.storeU64_ok_elim hU8
    have hW9e := SplTokenSpecs.storeU64_ok_elim hU9
    have hOut32 : ∀ x : UInt64, x.toNat < (aPtr + 32).toNat ∨ (aPtr + 104).toNat ≤ x.toNat →
        sA.mem x = sA0.mem x := fun x hx => by
      have ha32 := u64_add_k_toNat (p := aPtr) (c := 32) (k := 32) rfl (by omega)
      have ha40 := u64_add_k_toNat (p := aPtr) (c := 40) (k := 40) rfl (by omega)
      have ha88 := u64_add_k_toNat (p := aPtr) (c := 88) (k := 88) rfl (by omega)
      have ha104 := u64_add_k_toNat (p := aPtr) (c := 104) (k := 104) rfl (by omega)
      have hStepU64 : ∀ {s : SvmState} (base off val : UInt64) (kb ko : Nat),
          base.toNat = aPtr.toNat + kb → off.toNat = ko → 32 ≤ kb + ko → kb + ko + 8 ≤ 104 →
          (s.writeU64 (base + off) val).mem x = s.mem x := fun {s} base off val kb ko hkb hko hlo hhi => by
        have h1 := u64_add_k_toNat (p := base) (c := off) (k := ko) hko (by omega)
        have h8 : (8 : UInt64).toNat = 8 := rfl
        exact mem_writeU64_outside_span s _ x val (by omega) fun hin => by
          unfold inSpan at hin
          omega
      rw [hW9e, hStepU64 (aPtr + 88) 8 _ 88 8 ha88 rfl (by omega) (by omega),
          hW8e, hStepU64 (aPtr + 88) 0 _ 88 0 ha88 rfl (by omega) (by omega),
          hW7e, hStepU64 (aPtr + 40) 40 _ 40 40 ha40 rfl (by omega) (by omega),
          hW6e, hStepU64 (aPtr + 40) 32 _ 40 32 ha40 rfl (by omega) (by omega),
          hW5e, hStepU64 (aPtr + 40) 24 _ 40 24 ha40 rfl (by omega) (by omega),
          hW4e, hStepU64 (aPtr + 40) 16 _ 40 16 ha40 rfl (by omega) (by omega),
          hW3e, hStepU64 (aPtr + 40) 8 _ 40 8 ha40 rfl (by omega) (by omega),
          hW2e, hStepU64 (aPtr + 40) 0 _ 40 0 ha40 rfl (by omega) (by omega), hW1e]
      have hNeA : ∀ (c : UInt64) (k : Nat), c.toNat = k → 32 ≤ k → k < 37 → x ≠ aPtr + c :=
        fun c k hc h1 h2 hEq => by
          have hk := u64_add_k_toNat (p := aPtr) (c := c) (k := k) hc (by omega)
          have := congrArg UInt64.toNat hEq
          omega
      have hNe4 : x ≠ aPtr + 32 + 4 := by
        rw [u64_add_assoc]
        exact hNeA 36 36 rfl (by omega) (by omega)
      have hNe0 : x ≠ aPtr + 32 := hNeA 32 32 rfl (by omega) (by omega)
      have hNe1 : x ≠ aPtr + 33 := hNeA 33 33 rfl (by omega) (by omega)
      have hNe2 : x ≠ aPtr + 34 := hNeA 34 34 rfl (by omega) (by omega)
      have hNe3 : x ≠ aPtr + 35 := hNeA 35 35 rfl (by omega) (by omega)
      simp only [SvmState.writeU8, beq_eq_false_iff_ne.mpr hNe4, Bool.false_eq_true, ↓reduceIte]
      rw [hW0e, u64_add_0]
      simp only [SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, u64_add_assoc, UInt64.reduceAdd,
        beq_eq_false_iff_ne.mpr hNe0, beq_eq_false_iff_ne.mpr hNe1,
        beq_eq_false_iff_ne.mpr hNe2, beq_eq_false_iff_ne.mpr hNe3, Bool.false_eq_true, ↓reduceIte]
    have hReadA : ∀ (off : UInt64) (k : Nat), off.toNat = k → k + 8 ≤ 32 →
        sA.readU64 (aPtr + off) = sA0.readU64 (aPtr + off) := fun off k hk hle => by
      have ha32 := u64_add_k_toNat (p := aPtr) (c := 32) (k := 32) rfl (by omega)
      have ho := u64_add_k_toNat (p := aPtr) (c := off) (k := k) hk (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      exact readU64_eq_of_memEqRange (by omega) fun z hz => hOut32 z (Or.inl (by
        unfold inSpan at hz
        omega))
    have hFields : sA.cpiHandler = mid.cpiHandler ∧ sA.callerSlotPrivileges = mid.callerSlotPrivileges ∧
        sA.stackSp = aPtr := by
      rw [hW9e, hW8e, hW7e, hW6e, hW5e, hW4e, hW3e, hW2e, hW1e, hW0e, hsA0Eq, hs1]
      exact ⟨rfl, rfl, rfl⟩
    obtain ⟨hWS, hWD, _, hBL, hNO⟩ := mirrorExec_tok22_back_req b hHand hPre hPriv
      (hNd spl.tokProg) (hNd spl.src) (hNd spl.mint) (hNd spl.dst) (hNd spl.authAcct)
      hNeSD hCleanSrc hCleanDst hTok22 hSrcGe hDstGe hMintSz
      hFields.1 hFields.2.1
      (by
        rw [hFields.2.2]
        omega)
      (by
        rw [hFields.2.2]
        omega)
      (fun x hx => by
        have ha104 := u64_add_k_toNat (p := aPtr) (c := 104) (k := 104) rfl (by omega)
        rw [hOut32 x (Or.inr (by omega)), hsA0Eq,
          SplTokenSpecs.stack_preserves_above_accLo (by omega) hS4.2.2.2.2 x hx, hs1])
      (by simpa [u64_add_0] using (hReadA 0 0 rfl (by omega)).trans (by simpa [u64_add_0] using hsA0Eq ▸ hS4.1))
      ((hReadA 8 8 rfl (by omega)).trans (hsA0Eq ▸ hS4.2.1))
      ((hReadA 16 16 rfl (by omega)).trans (hsA0Eq ▸ hS4.2.2.1))
      ((hReadA 24 24 rfl (by omega)).trans (hsA0Eq ▸ hS4.2.2.2.1)) hExec
    exact ⟨hWS, hWD, Or.inr hPdaTrue, hBL, hNO⟩

/-- Backward precondition extraction for `CpiEffect.runSplTransfer2022` under `token2022CpiHandler`:
    automatically proves writable flags, signer/PDA authorization, balance sufficiency, and no-overflow
    directly from `runSplTransfer2022 = .ok () t` (eliminating any manual `hBackReq` obligation!). -/
theorem splCall_run2022_back_req {ι α β : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {dirty : List (Fin ms.length)} {mid t : SvmState} {v : α} {res : β} {pda : Pubkey → Pubkey → Prop}
    (hHand : mid.cpiHandler = token2022CpiHandler)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots (dirty.map Fin.val)))
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack + 1 ≤ mid.stackSp.toNat) (hSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hCleanSrc : idx spl.src ∉ dirty) (hCleanDst : idx spl.dst ∉ dirty)
    (hChain : SplChainPre2022 spl allowKyc (Query.inputs c ms sg ix pid idx) v pid)
    (hPda : ∀ a k, spl.auth.pdaPred (Query.inputs c ms sg ix pid idx) a pid k → pda pid k)
    (hRun22 : CpiEffect.runSplTransfer2022 spl allowKyc v res (Query.slotCursor b idx) mid = .ok () t) :
    metaIsWritable ms (b.key (idx spl.src)) = true ∧
    metaIsWritable ms (b.key (idx spl.dst)) = true ∧
    (b.key (idx spl.authAcct) ∈ sg ∨ pda pid (b.key (idx spl.authAcct))) ∧
    spl.amount v res ≤ (b.acct (idx spl.src)).splAmount ∧
    (b.acct (idx spl.dst)).splAmount.toNat + (spl.amount v res).toNat < 2 ^ 64 :=
  splCall_run2022_back_req_geom spl allowKyc b idx hHand hPre hPriv hSpLo hSpHi hNd hNeSD
    hCleanSrc hCleanDst hChain.tokKey hChain.srcLayout.size_ge_165 hChain.dstLayout.size_ge_165
    hChain.mintSz hChain.pdaOk hPda hRun22

end LeanSVM.Verify.DslSplForward
