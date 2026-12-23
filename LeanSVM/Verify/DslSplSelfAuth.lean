import LeanSVM.Verify.DslSplSelfAuthV1Iff
import LeanSVM.Verify.DslCpiEffectExt

/-!
Top-level self-authority (`auth = src`) dynamic SPL v1 / Token-2022 170B ATA and
`VerifiedCpiClockHandler` `iff` theorems (`lean-svm#128` Blocker `#34`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplSelfAuth

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.Token2022Cpi
open LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslCpiEffectExt
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward TxCommitFrame

/-- **THEOREM (`verifiedCpiEffect_splDyn_selfAuth_iff`)**: `ι`-generic, dynamic SPL v1 ∨ Token-2022
    165B/170B `ImmutableOwner` ATA `iff` for `VerifiedCpiEffectHandler` with self-authority
    (`auth = src`), NO `srcNoDel`, and ZERO `hBackReq` under `token2022CpiHandler`! -/
theorem verifiedCpiEffect_splDyn_selfAuth_iff {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (h : VerifiedCpiEffectHandler ι len α β) (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (hAuthSelf : spl.authAcct = spl.src) (hEff : h.effect = .splTransfer2022 spl allowKyc)
    (safe : SafeDistinct h.toCpiUpdate2) (bound : h.toCpiUpdate2.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {st : SvmState} (hMem : st.mem = b.sPre.mem) (slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hRoute : prog st = h.toCpiUpdate2.run clock (Query.slotCursor b idx) st)
    (hHand : w.cpiHandler = token2022CpiHandler)
    (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hOrig : w.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (hTxOk : w.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : w.cpiBaselineMem = none)
    (hUnlinkedV1 : pubkeyToBytes splTokenProgId ∉ w.linkedCalleeProgs)
    (hUnlinked22 : pubkeyToBytes splToken2022ProgId ∉ w.linkedCalleeProgs)
    (hSpLo : spl.auth.minStack + 1 ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true)
    (hNeTarget : idx h.first ≠ idx h.second)
    (hNodup4 : ([idx spl.tokProg, idx spl.src, idx spl.mint, idx spl.dst] : List (Fin ms.length)).Nodup)
    (hCleanSrc₁ : idx spl.src ≠ idx h.first) (hCleanSrc₂ : idx spl.src ≠ idx h.second)
    (hCleanDst₁ : idx spl.dst ≠ idx h.first) (hCleanDst₂ : idx spl.dst ≠ idx h.second)
    (hCleanMint₁ : idx spl.mint ≠ idx h.first) (hCleanMint₂ : idx spl.mint ≠ idx h.second)
    (hPda : ∀ a k, spl.auth.pdaPred (Query.inputs c ms sg ix pid idx) a pid k → pda pid k)
    (hSignerNoPda : match spl.auth with
      | .signer auth => ¬ pda pid (b.key (idx auth))
      | .pda _ _ _ _ => True)
    (hChain : ∀ v res fs₁ fs₂,
      h.eval (Query.inputs c ms sg ix pid idx) slot = .ok (v, res, fs₁, fs₂) →
      SplChainPreDynSelfAuth spl allowKyc (Query.inputs c ms sg ix pid idx) v pid)
    (hProg : spl.programs.allows splToken2022ProgId = true := by rfl) :
    let x := Query.inputs c ms sg ix pid idx
    let s : Scope := ⟨pid, ms, sg⟩
    let r := prog st
    let P := SplModelPred h.toCpiHandler spl x slot s pda
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (h.model x slot c.acctOrEmpty).commit s c) := by
  let x := Query.inputs c ms sg ix pid idx
  let s : Scope := ⟨pid, ms, sg⟩
  have hKeyNe : ∀ {k₁ k₂ : ι}, idx k₁ ≠ idx k₂ → x.key k₁ ≠ x.key k₂ := fun hNe =>
    b.key_ne hNe (hNd _) (hNd _)
  have hNodup3 : ([idx spl.src, idx spl.mint, idx spl.dst] : List (Fin ms.length)).Nodup :=
    (List.nodup_cons.mp hNodup4).2
  have hNeSD : idx spl.src ≠ idx spl.dst := (nodup3_ne hNodup3).2.1
  have hWMem : MemStackOr b.sPre w (fun _ => False) := fun z hz => (time.mem z hz).trans (congrFun hMem z)
  have hCleanOf : ∀ {k : ι}, idx k ≠ idx h.first → idx k ≠ idx h.second →
      idx k ∉ [idx h.first, idx h.second] := fun h1 h2 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (hEq | hEq)
    · exact h1 hEq
    · exact h2 hEq
  have hMidAcctOf : ∀ {v res fs₁ fs₂}, h.eval x slot = .ok (v, res, fs₁, fs₂) →
      ∀ {k : ι}, idx k ≠ idx h.first → idx k ≠ idx h.second →
        (h.localModel x slot).apply c.acctOrEmpty (x.key k) = x.acct k := fun {_ _ _ _} hEv {_} h1 h2 =>
    midAcct_clean_gen h.toCpiHandler idx hEv (hKeyNe h1) (hKeyNe h2)
  have hAllowed : ∀ {v res fs₁ fs₂}, h.eval x slot = .ok (v, res, fs₁, fs₂) →
      spl.programs.allows (x.key spl.tokProg) = true := fun hEv =>
    TokenPrograms.allows_either hProg ((hChain _ _ _ _ hEv).imp (fun h1 => h1.1.tokKey) (fun h2 => h2.tokKey))
  have hDynFacts : ∀ {v res fs₁ fs₂}, h.eval x slot = .ok (v, res, fs₁, fs₂) →
      (x.acct spl.src).owner = x.key spl.tokProg ∧
      (x.acct spl.dst).owner = x.key spl.tokProg ∧
      165 ≤ (x.acct spl.src).data.size ∧ 165 ≤ (x.acct spl.dst).data.size ∧
      (tokAcct2022BytesOk ((h.localModel x slot).apply c.acctOrEmpty (x.key spl.src)) (x.key spl.tokProg) &&
        tokAcct2022BytesOk ((h.localModel x slot).apply c.acctOrEmpty (x.key spl.dst)) (x.key spl.tokProg) &&
        mint2022BytesOk ((h.localModel x slot).apply c.acctOrEmpty (x.key spl.mint))
          (x.key spl.tokProg) (spl.decimals v) allowKyc) = true := fun {v res fs₁ fs₂} hEv => by
    rw [hMidAcctOf hEv hCleanSrc₁ hCleanSrc₂, hMidAcctOf hEv hCleanDst₁ hCleanDst₂,
        hMidAcctOf hEv hCleanMint₁ hCleanMint₂]
    rcases hChain _ _ _ _ hEv with ⟨hV1, hFrz⟩ | h22
    · refine ⟨hV1.srcOwn.trans hV1.tokKey.symm, hV1.dstOwn.trans hV1.tokKey.symm,
        by
          rw [hV1.srcSz]
          decide,
        by
          rw [hV1.dstSz]
          decide, ?_⟩
      have hOkS : tokAcct2022BytesOk (x.acct spl.src) (x.key spl.tokProg) = true := by
        unfold tokAcct2022BytesOk
        rw [hV1.srcOwn, hV1.tokKey, hV1.srcSz]
        simp [BASE_ACCOUNT_SIZE]
      have hOkD : tokAcct2022BytesOk (x.acct spl.dst) (x.key spl.tokProg) = true := by
        unfold tokAcct2022BytesOk
        rw [hV1.dstOwn, hV1.tokKey, hV1.dstSz]
        simp [BASE_ACCOUNT_SIZE]
      have hOkM : mint2022BytesOk (x.acct spl.mint) (x.key spl.tokProg) (spl.decimals v) allowKyc = true := by
        unfold mint2022BytesOk
        rw [hV1.mintOwn, hV1.tokKey, hV1.mintInit, hV1.mintDec, hV1.mintSz]
        rcases hFrz with hKyc | h0
        · rw [hKyc]
          simp [BASE_MINT_SIZE]
        · rw [h0]
          simp [BASE_MINT_SIZE]
      rw [hOkS, hOkD, hOkM]
      rfl
    · refine ⟨h22.srcOwn.trans h22.tokKey.symm, h22.dstOwn.trans h22.tokKey.symm,
        h22.srcLayout.size_ge_165, h22.dstLayout.size_ge_165, ?_⟩
      rw [h22.tokKey, h22.srcLayout.tokAcctBytesOk h22.srcOwn, h22.dstLayout.tokAcctBytesOk h22.dstOwn]
      have hM := h22.mintBytesOk
      rw [h22.tokKey] at hM
      rw [hM]
      rfl
  let body22 : Contract :=
    VerifiedCpiHandler.ofExcept (h.eval x slot) fun r =>
      let midDb := (h.localModel x slot).apply c.acctOrEmpty
      let ok22 := tokAcct2022BytesOk (midDb (x.key spl.src)) (x.key spl.tokProg) &&
        tokAcct2022BytesOk (midDb (x.key spl.dst)) (x.key spl.tokProg) &&
        mint2022BytesOk (midDb (x.key spl.mint)) (x.key spl.tokProg) (spl.decimals r.1) allowKyc
      guardContract ok22 (spl.contract midDb x r.1 r.2.1)
  have hModEq : h.model x slot c.acctOrEmpty =
      Contract.seq (h.toCpiUpdate2.localModel x slot) (.invoke (spl.childScope x) body22) := by
    simp [VerifiedCpiEffectHandler.model, hEff, VerifiedCpiHandler2.cpiModel, VerifiedCpiEffectHandler.localModel,
      VerifiedCpiHandler2.localModel, VerifiedCpiEffectHandler.toCpiUpdate2, body22]
  have hVal : (h.model x slot c.acctOrEmpty).Validates pda s c (prog st) := by
    rw [hModEq]
    refine verify_cpi_state_distinct h.toCpiUpdate2 safe bound b idx hNd hNeTarget hMem slot time hRoute ?_ ?_
    · intro v res fs₁ fs₂ t hEv hRun
      change h.eval x slot = .ok (v, res, fs₁, fs₂) at hEv
      have hCh := hChain v res fs₁ fs₂ hEv
      obtain ⟨hOwnS, hOwnD, hSrcGe, hDstGe, hOk22⟩ := hDynFacts hEv
      have hRun22 : CpiEffect.runSplTransfer2022 spl allowKyc v res (Query.slotCursor b idx)
          (h.toCpiUpdate2.midState b idx w fs₁ fs₂) = .ok () t := by
        simpa [VerifiedCpiEffectHandler.toCpiUpdate2, VerifiedCpiEffectHandler.toCpiHandler,
          VerifiedCpiHandler2.toCpiUpdate2, hEff, CpiEffect.toAfter] using hRun
      obtain ⟨_, _, hFit₁, _, _, hFit₂⟩ := safe x slot v res fs₁ fs₂ (hKeyNe hNeTarget) hEv
      obtain ⟨hPreB, hH, hC, hP, hS, _, _, _, _⟩ :=
        midState_memStackOr_gen h.toCpiUpdate2 b idx hNd hWMem hFit₁ hFit₂
      obtain ⟨hWrS, hWrD, hAu, hBalLe, hNoOv⟩ := splCall_run2022_back_req_dyn spl allowKyc b idx
        (hH.trans hHand) hPreB (hC.trans hCaller) (hP.trans hPriv) (hS.symm ▸ hSpLo) (hS.symm ▸ hSpHi)
        hNd hNeSD (hCleanOf hCleanSrc₁ hCleanSrc₂) (hCleanOf hCleanDst₁ hCleanDst₂) hCh hPda hRun22
      refine ⟨(spl.childScope_grants_iff x s pda).mpr ⟨hWrS, hWrD, hAu⟩, ?_⟩
      unfold body22 VerifiedCpiHandler.ofExcept guardContract
      rw [hEv]
      dsimp only
      rw [hOk22]
      simp only [Contract.Enabled, true_and]
      change (spl.contract ((h.localModel x slot).apply c.acctOrEmpty) x v res).Enabled
        pda (spl.childScope x) ((h.localModel x slot).apply c.acctOrEmpty)
      rw [spl.contract_enabled_of (hAllowed hEv), Contract.splTransfer_enabled, hMidAcctOf hEv hCleanSrc₁ hCleanSrc₂,
          hMidAcctOf hEv hCleanDst₁ hCleanDst₂]
      refine ⟨hKeyNe hNeSD, hBalLe, hNoOv, ?_, hOwnS, by omega, ?_, hOwnD, by omega⟩
      · simp [SplTransferCall.childScope, metaIsWritable]
      · simp [SplTransferCall.childScope, metaIsWritable]
    · intro v res fs₁ fs₂ hEv hGr hEn
      change h.eval x slot = .ok (v, res, fs₁, fs₂) at hEv
      have hCh := hChain v res fs₁ fs₂ hEv
      obtain ⟨_, _, hSrcGe, hDstGe, _⟩ := hDynFacts hEv
      obtain ⟨_, _, hFit₁, _, _, hFit₂⟩ := safe x slot v res fs₁ fs₂ (hKeyNe hNeTarget) hEv
      obtain ⟨hPreB, hH, hC, hP, hS, hOr, hTx, hBs, hLn⟩ :=
        midState_memStackOr_gen h.toCpiUpdate2 b idx hNd hWMem hFit₁ hFit₂
      obtain ⟨_, hMidEnc⟩ :=
        run_to_mid_state_distinct h.toCpiUpdate2 safe bound b idx hNd hNeTarget hMem slot time hEv
      obtain ⟨hWrS, hWrD, hAuthGr⟩ := (spl.childScope_grants_iff x s pda).mp hGr
      have hEn' : (spl.contract ((h.localModel x slot).apply c.acctOrEmpty) x v res).Enabled
          pda (spl.childScope x) ((h.localModel x slot).apply c.acctOrEmpty) := by
        unfold body22 VerifiedCpiHandler.ofExcept guardContract at hEn
        rw [hEv] at hEn
        exact hEn.2
      rw [spl.contract_enabled_of (hAllowed hEv), Contract.splTransfer_enabled,
          hMidAcctOf hEv hCleanSrc₁ hCleanSrc₂, hMidAcctOf hEv hCleanDst₁ hCleanDst₂] at hEn'
      obtain ⟨_, hBalLe, hNoOv, _⟩ := hEn'
      have hAuthSig : match spl.auth with | .signer auth => b.key (idx auth) ∈ sg | .pda _ _ _ _ => True := by
        cases hA : spl.auth with
        | pda _ _ _ _ => trivial
        | signer auth =>
          rw [hA] at hSignerNoPda
          have hEqA : spl.authAcct = auth := by simp [SplTransferCall.authAcct, hA, SplAuthKind.acct]
          rw [hEqA] at hAuthGr
          exact hAuthGr.elim id (fun hp => absurd hp hSignerNoPda)
      obtain ⟨post, stackUsed, hRun22, hPost⟩ := splCall_run_fwd_dyn_selfAuth spl allowKyc b idx hAuthSelf
        (hH.trans hHand) hPreB (hC.trans hCaller) (hP.trans hPriv) (hOr.trans hOrig) (hTx ▸ hTxOk)
        (hBs.trans hBaseNone) (hLn.symm ▸ hUnlinkedV1) (hLn.symm ▸ hUnlinked22)
        (hS.symm ▸ hSpLo) (hS.symm ▸ hSpHi) hNd hNodup4
        (hCleanOf hCleanSrc₁ hCleanSrc₂) (hCleanOf hCleanDst₁ hCleanDst₂) (hCleanOf hCleanMint₁ hCleanMint₂)
        hWrS hWrD hCh (UInt64.le_iff_toNat_le.mp hBalLe) hNoOv hAuthSig hProg
      obtain ⟨_, _, hSrcSz, hDstSz, _⟩ := hDynFacts hEv
      change 165 ≤ (b.acct (idx spl.src)).data.size at hSrcSz
      change 165 ≤ (b.acct (idx spl.dst)).data.size at hDstSz
      have hSrcBalMid : splBalance (h.toCpiUpdate2.midState b idx w fs₁ fs₂) (b.slotPtr (idx spl.src).val) =
          ((h.localModel x slot).apply c.acctOrEmpty (b.key (idx spl.src))).splAmount := by
        change _ = ((h.localModel x slot).apply c.acctOrEmpty (x.key spl.src)).splAmount
        rw [hMidAcctOf hEv hCleanSrc₁ hCleanSrc₂]
        exact clean_slot_u64 b (hNd spl.src) (hCleanOf hCleanSrc₁ hCleanSrc₂) hPreB (off := 64) (by omega)
      have hDstBalMid : splBalance (h.toCpiUpdate2.midState b idx w fs₁ fs₂) (b.slotPtr (idx spl.dst).val) =
          ((h.localModel x slot).apply c.acctOrEmpty (b.key (idx spl.dst))).splAmount := by
        change _ = ((h.localModel x slot).apply c.acctOrEmpty (x.key spl.dst)).splAmount
        rw [hMidAcctOf hEv hCleanDst₁ hCleanDst₂]
        exact clean_slot_u64 b (hNd spl.dst) (hCleanOf hCleanDst₁ hCleanDst₂) hPreB (off := 64) (by omega)
      have hWb := CpiWriteback.of_splTransferFwdPost (child := spl.childScope x) b hMidEnc hPreB
        (hNd spl.src) (hNd spl.dst) hNeSD hSrcBalMid hDstBalMid (by omega) (by omega) hPost
      refine ⟨post, ?_, ?_⟩
      · simpa [VerifiedCpiEffectHandler.toCpiUpdate2, VerifiedCpiEffectHandler.toCpiHandler,
          VerifiedCpiHandler2.toCpiUpdate2, hEff, CpiEffect.toAfter] using hRun22
      · intro q hq k wr nd
        rcases hWb q hq wr nd with hL | hR
        · exact Or.inl hL
        · refine Or.inr (hR.trans ?_)
          unfold body22 VerifiedCpiHandler.ofExcept guardContract
          rw [hEv]
          rfl
  have hEx : Exact (h.model x slot c.acctOrEmpty)
      (SplModelPred h.toCpiHandler spl x slot s pda) pda s c.acctOrEmpty := by
    rw [hModEq]
    unfold Exact
    simp only [Contract.Enabled]
    have hLocEn := localModel_enabled_distinct (pda := pda) h.toCpiUpdate2 safe idx slot (hKeyNe hNeTarget)
    dsimp only at hLocEn
    rw [hLocEn, spl.childScope_grants_iff x s pda]
    constructor
    · rintro ⟨⟨⟨v, res, fs₁, fs₂⟩, hEv⟩, ⟨hWrS, hWrD, hAu⟩, hBody⟩
      change h.eval x slot = .ok (v, res, fs₁, fs₂) at hEv
      have hEn' : (spl.contract ((h.localModel x slot).apply c.acctOrEmpty) x v res).Enabled
          pda (spl.childScope x) ((h.localModel x slot).apply c.acctOrEmpty) := by
        unfold body22 VerifiedCpiHandler.ofExcept guardContract at hBody
        rw [hEv] at hBody
        exact hBody.2
      rw [spl.contract_enabled_of (hAllowed hEv), Contract.splTransfer_enabled,
          hMidAcctOf hEv hCleanSrc₁ hCleanSrc₂, hMidAcctOf hEv hCleanDst₁ hCleanDst₂] at hEn'
      exact ⟨v, res, fs₁, fs₂, hEv, hWrS, hWrD, hAu, hEn'.2.1, hEn'.2.2.1⟩
    · rintro ⟨v, res, fs₁, fs₂, hEv, hWrS, hWrD, hAu, hBalLe, hNoOv⟩
      change h.eval x slot = .ok (v, res, fs₁, fs₂) at hEv
      obtain ⟨hOwnS, hOwnD, hSrcGe, hDstGe, hOk22⟩ := hDynFacts hEv
      refine ⟨⟨(v, res, fs₁, fs₂), hEv⟩, ⟨hWrS, hWrD, hAu⟩, ?_⟩
      unfold body22 VerifiedCpiHandler.ofExcept guardContract
      rw [hEv]
      dsimp only
      rw [hOk22]
      simp only [Contract.Enabled, true_and]
      change (spl.contract ((h.localModel x slot).apply c.acctOrEmpty) x v res).Enabled
        pda (spl.childScope x) ((h.localModel x slot).apply c.acctOrEmpty)
      rw [spl.contract_enabled_of (hAllowed hEv), Contract.splTransfer_enabled, hMidAcctOf hEv hCleanSrc₁ hCleanSrc₂,
          hMidAcctOf hEv hCleanDst₁ hCleanDst₂]
      refine ⟨hKeyNe hNeSD, hBalLe, hNoOv, ?_, hOwnS, by omega, ?_, hOwnD, by omega⟩
      · simp [SplTransferCall.childScope, metaIsWritable]
      · simp [SplTransferCall.childScope, metaIsWritable]
  exact Exact.outcome_iff hEx (outcome_of_validates hVal)

/-- Specialization of `verifiedCpiEffect_splDyn_selfAuth_iff` to pure Token-2022 165B / 170B
    `ImmutableOwner` ATAs (`SplChainPre2022SelfAuth`). -/
theorem verifiedCpiEffect_spl2022_selfAuth_iff {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (h : VerifiedCpiEffectHandler ι len α β) (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (hAuthSelf : spl.authAcct = spl.src) (hEff : h.effect = .splTransfer2022 spl allowKyc)
    (safe : SafeDistinct h.toCpiUpdate2) (bound : h.toCpiUpdate2.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {st : SvmState} (hMem : st.mem = b.sPre.mem) (slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hRoute : prog st = h.toCpiUpdate2.run clock (Query.slotCursor b idx) st)
    (hHand : w.cpiHandler = token2022CpiHandler)
    (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hOrig : w.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (hTxOk : w.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : w.cpiBaselineMem = none)
    (hUnlinkedV1 : pubkeyToBytes splTokenProgId ∉ w.linkedCalleeProgs)
    (hUnlinked22 : pubkeyToBytes splToken2022ProgId ∉ w.linkedCalleeProgs)
    (hSpLo : spl.auth.minStack + 1 ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true)
    (hNeTarget : idx h.first ≠ idx h.second)
    (hNodup4 : ([idx spl.tokProg, idx spl.src, idx spl.mint, idx spl.dst] : List (Fin ms.length)).Nodup)
    (hCleanSrc₁ : idx spl.src ≠ idx h.first) (hCleanSrc₂ : idx spl.src ≠ idx h.second)
    (hCleanDst₁ : idx spl.dst ≠ idx h.first) (hCleanDst₂ : idx spl.dst ≠ idx h.second)
    (hCleanMint₁ : idx spl.mint ≠ idx h.first) (hCleanMint₂ : idx spl.mint ≠ idx h.second)
    (hPda : ∀ a k, spl.auth.pdaPred (Query.inputs c ms sg ix pid idx) a pid k → pda pid k)
    (hSignerNoPda : match spl.auth with
      | .signer auth => ¬ pda pid (b.key (idx auth))
      | .pda _ _ _ _ => True)
    (hChain : ∀ v res fs₁ fs₂,
      h.eval (Query.inputs c ms sg ix pid idx) slot = .ok (v, res, fs₁, fs₂) →
      SplChainPre2022SelfAuth spl allowKyc (Query.inputs c ms sg ix pid idx) v pid)
    (hProg : spl.programs.allows splToken2022ProgId = true := by rfl) :
    let x := Query.inputs c ms sg ix pid idx
    let s : Scope := ⟨pid, ms, sg⟩
    let r := prog st
    let P := SplModelPred h.toCpiHandler spl x slot s pda
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (h.model x slot c.acctOrEmpty).commit s c) :=
  verifiedCpiEffect_splDyn_selfAuth_iff h spl allowKyc hAuthSelf hEff safe bound b idx hMem slot
    time hRoute hHand hCaller hPriv hOrig hTxOk hBaseNone hUnlinkedV1 hUnlinked22 hSpLo hSpHi
    hNd hNeTarget hNodup4 hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ hCleanMint₁ hCleanMint₂
    hPda hSignerNoPda (fun v res fs₁ fs₂ hEv => Or.inr (hChain v res fs₁ fs₂ hEv)) hProg

/-! ### 3. `VerifiedCpiClockHandler` Self-Authority Dynamic SPL v1 / Token-2022 `iff` -/

/-- Combined clock-guard + CPI semantic enabledness predicate for `VerifiedCpiClockHandler`. -/
def SplClockModelPred {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiClockHandler ι len α β) (spl : SplTransferCall ι α β)
    (x : Query.Inputs ι) (slot : UInt64) (s : Scope) (pda : Pubkey → Pubkey → Prop) : Prop :=
  (h.guard slot).eval x = .ok () ∧ SplModelPred h.base.toCpiHandler spl x slot s pda

private theorem clock_run_eq_base_of_guard_ok {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiClockHandler ι len α β) (bound : h.Bounded)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : p.ix.len.toNat = x.ix.size)
    (readsS : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (readsW : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p w)
    (time : clock s = .ok slot w) (hG : (h.guard slot).eval x = .ok ()) :
    h.run clock p s = h.base.toCpiUpdate2.run clock p s := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  unfold VerifiedCpiClockHandler.run VerifiedCpiEffectHandler.toCpiUpdate2
    VerifiedCpiEffectHandler.toCpiHandler VerifiedCpiHandler2.toCpiUpdate2 Query.CpiUpdate2.run
  dsimp only
  by_cases hIx : len.toNat ≤ x.ix.size
  · have hReq : decide (p.ix.len ≥ len) = true := enough.mpr hIx
    have hReadValid := (guardedRead h.base.specs h.base.errAlias h.base.distinct h.base.read).valid
      (readsS hIx) (bound.1 x hIx)
    simp only [SolanaM.require, hReq, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure, hReadValid]
    cases hGR : (guardedRead h.base.specs h.base.errAlias h.base.distinct h.base.read).eval x with
    | error e => simp [Query.result]
    | ok a =>
      have hSatDist := (guardedRead_eval_ok_iff h.base.specs h.base.errAlias h.base.distinct
        h.base.read x a).mp hGR
      have hGuardValid := (h.guard slot).valid (readsW hIx) (bound.2 x slot hIx hSatDist.1 hSatDist.2.1)
      simp only [Query.result, time, hGuardValid, hG]
  · have hReq : decide (p.ix.len ≥ len) = false := Bool.eq_false_iff.mpr (mt enough.mp hIx)
    simp [SolanaM.require, hReq, SolanaM.fail, Bind.bind, SolanaM.bind]

private theorem clock_run_err_of_guard_err_any {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiClockHandler ι len α β) (bound : h.Bounded)
    {x : Query.Inputs ι} {p : Query.Cursor ι} {s w : SvmState} {clock : SolanaM UInt64}
    {slot e : UInt64} (packet : p.ix.len.toNat = x.ix.size)
    (readsS : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p s)
    (readsW : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x p w)
    (time : clock s = .ok slot w) (hG : (h.guard slot).eval x = .error e) :
    ∃ e' t, h.run clock p s = .err e' t := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  by_cases hIx : len.toNat ≤ x.ix.size
  · cases hGR : (guardedRead h.base.specs h.base.errAlias h.base.distinct h.base.read).eval x with
    | error eR =>
      have hReq : decide (p.ix.len ≥ len) = true := enough.mpr hIx
      have hReadValid := (guardedRead h.base.specs h.base.errAlias h.base.distinct h.base.read).valid
        (readsS hIx) (bound.1 x hIx)
      exact ⟨eR, s, by
        unfold VerifiedCpiClockHandler.run
        simp [SolanaM.require, hReq, Bind.bind, SolanaM.bind, SolanaM.pure, hReadValid, hGR, Query.result]⟩
    | ok a =>
      exact ⟨e, w, h.run_err_of_guard_err bound packet readsS readsW time hIx ⟨a, hGR⟩ hG⟩
  · have hReq : decide (p.ix.len ≥ len) = false := Bool.eq_false_iff.mpr (mt enough.mp hIx)
    exact ⟨Err.invalidInstructionData, s, by
      unfold VerifiedCpiClockHandler.run
      simp [SolanaM.require, hReq, SolanaM.fail, Bind.bind, SolanaM.bind]⟩

/-- **THEOREM (`verifiedCpiClock_splDyn_selfAuth_iff`)**: `ι`-generic, clock-guarded
    `VerifiedCpiClockHandler` `iff` for self-authority (`auth = src`) dynamic SPL v1 ∨ Token-2022
    165B/170B `ImmutableOwner` ATAs (unblocks Core Op 7 `WithdrawCollateral`!). -/
theorem verifiedCpiClock_splDyn_selfAuth_iff {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (h : VerifiedCpiClockHandler ι len α β) (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (hAuthSelf : spl.authAcct = spl.src) (hEff : h.base.effect = .splTransfer2022 spl allowKyc)
    (safe : SafeDistinct h.base.toCpiUpdate2) (bound : h.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {st : SvmState} (hMem : st.mem = b.sPre.mem) (slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hRoute : prog st = h.run clock (Query.slotCursor b idx) st)
    (hHand : w.cpiHandler = token2022CpiHandler)
    (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hOrig : w.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (hTxOk : w.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : w.cpiBaselineMem = none)
    (hUnlinkedV1 : pubkeyToBytes splTokenProgId ∉ w.linkedCalleeProgs)
    (hUnlinked22 : pubkeyToBytes splToken2022ProgId ∉ w.linkedCalleeProgs)
    (hSpLo : spl.auth.minStack + 1 ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true)
    (hNeTarget : idx h.base.first ≠ idx h.base.second)
    (hNodup4 : ([idx spl.tokProg, idx spl.src, idx spl.mint, idx spl.dst] : List (Fin ms.length)).Nodup)
    (hCleanSrc₁ : idx spl.src ≠ idx h.base.first) (hCleanSrc₂ : idx spl.src ≠ idx h.base.second)
    (hCleanDst₁ : idx spl.dst ≠ idx h.base.first) (hCleanDst₂ : idx spl.dst ≠ idx h.base.second)
    (hCleanMint₁ : idx spl.mint ≠ idx h.base.first) (hCleanMint₂ : idx spl.mint ≠ idx h.base.second)
    (hPda : ∀ a k, spl.auth.pdaPred (Query.inputs c ms sg ix pid idx) a pid k → pda pid k)
    (hSignerNoPda : match spl.auth with
      | .signer auth => ¬ pda pid (b.key (idx auth))
      | .pda _ _ _ _ => True)
    (hChain : ∀ v res fs₁ fs₂,
      h.base.eval (Query.inputs c ms sg ix pid idx) slot = .ok (v, res, fs₁, fs₂) →
      SplChainPreDynSelfAuth spl allowKyc (Query.inputs c ms sg ix pid idx) v pid)
    (hProg : spl.programs.allows splToken2022ProgId = true := by rfl) :
    let x := Query.inputs c ms sg ix pid idx
    let s : Scope := ⟨pid, ms, sg⟩
    let r := prog st
    let P := SplClockModelPred h spl x slot s pda
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (h.model x slot c.acctOrEmpty).commit s c) := by
  let x := Query.inputs c ms sg ix pid idx
  let s : Scope := ⟨pid, ms, sg⟩
  have hReadsS : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x (Query.slotCursor b idx) st :=
    fun hIx => Query.decodeSlots b idx hNd (fun z _ => congrFun hMem z) hIx
  have hReadsW : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x (Query.slotCursor b idx) w :=
    fun hIx => VerifiedCpiClockHandler.decodeSlots_of_txExec b idx hNd hMem time hIx
  cases hG : (h.guard slot).eval x with
  | error e =>
    obtain ⟨e', t, hErr⟩ := clock_run_err_of_guard_err_any h bound b.ixSlice_len_toNat hReadsS hReadsW time.run hG
    have hProgErr : prog st = .err e' t := hRoute.trans hErr
    have hNotP : ¬ SplClockModelPred h spl x slot s pda := fun hP => by
      have h1 := hP.1
      rw [hG] at h1
      cases h1
    refine ⟨?_, ?_, ?_, fun hP => absurd hP hNotP⟩
    · rw [hProgErr]
      exact ⟨fun hC => Bool.noConfusion hC, fun hP => absurd hP hNotP⟩
    · rw [hProgErr]
      exact ⟨fun _ => hNotP, fun _ => rfl⟩
    · intro _
      simp [hProgErr, commitStep]
  | ok u =>
    cases u
    have hRouteBase : prog st = h.base.toCpiUpdate2.run clock (Query.slotCursor b idx) st :=
      hRoute.trans (clock_run_eq_base_of_guard_ok (x := x) h bound b.ixSlice_len_toNat hReadsS hReadsW time.run hG)
    obtain ⟨hOk, hFail, hRoll, hCom⟩ := verifiedCpiEffect_splDyn_selfAuth_iff h.base spl allowKyc
      hAuthSelf hEff safe bound.1 b idx hMem slot time hRouteBase hHand hCaller hPriv hOrig hTxOk
      hBaseNone hUnlinkedV1 hUnlinked22 hSpLo hSpHi hNd hNeTarget hNodup4
      hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ hCleanMint₁ hCleanMint₂ hPda hSignerNoPda hChain hProg
    have hModCom : (h.model x slot c.acctOrEmpty).commit s c = (h.base.model x slot c.acctOrEmpty).commit s c := by
      unfold VerifiedCpiClockHandler.model guardContract
      rw [hG]
      funext key
      rfl
    have hPEq : SplClockModelPred h spl x slot s pda ↔ SplModelPred h.base.toCpiHandler spl x slot s pda := by
      simp [SplClockModelPred, hG]
    refine ⟨hOk.trans hPEq.symm, hFail.trans (not_congr hPEq).symm,
      fun hN => hRoll (mt hPEq.mpr hN), fun hP => by
        rw [hModCom]
        exact hCom (hPEq.mp hP)⟩

/-- `Fin n` `StrictInput.Prefix` convenience wrapper for `verifiedCpiClock_splDyn_selfAuth_iff`. -/
theorem verifiedCpiClock_splDyn_selfAuth_prefix_iff {n : Nat} {α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (h : VerifiedCpiClockHandler (Fin n) len α β) (spl : SplTransferCall (Fin n) α β) (allowKyc : Bool)
    (hAuthSelf : spl.authAcct = spl.src) (hEff : h.base.effect = .splTransfer2022 spl allowKyc)
    (safe : SafeDistinct h.base.toCpiUpdate2) (bound : h.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) {st : SvmState}
    (hMem : st.mem = S.slots.sPre.mem) (dupErr slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {w : SvmState} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = token2022CpiHandler)
    (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hOrig : w.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens)
    (hTxOk : w.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : w.cpiBaselineMem = none)
    (hUnlinkedV1 : pubkeyToBytes splTokenProgId ∉ w.linkedCalleeProgs)
    (hUnlinked22 : pubkeyToBytes splToken2022ProgId ∉ w.linkedCalleeProgs)
    (hSpLo : spl.auth.minStack + 1 ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNeTarget : h.base.first ≠ h.base.second)
    (hNodup4 : ([spl.tokProg, spl.src, spl.mint, spl.dst] : List (Fin n)).Nodup)
    (hCleanSrc₁ : spl.src ≠ h.base.first) (hCleanSrc₂ : spl.src ≠ h.base.second)
    (hCleanDst₁ : spl.dst ≠ h.base.first) (hCleanDst₂ : spl.dst ≠ h.base.second)
    (hCleanMint₁ : spl.mint ≠ h.base.first) (hCleanMint₂ : spl.mint ≠ h.base.second)
    (hPda : ∀ a k, spl.auth.pdaPred (Query.inputs c ms sg ix pid (prefixIndex n hLen)) a pid k → pda pid k)
    (hSignerNoPda : match spl.auth with
      | .signer auth => ¬ pda pid (S.slots.key (prefixIndex n hLen auth))
      | .pda _ _ _ _ => True)
    (hChain : ∀ v res fs₁ fs₂,
      h.base.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot = .ok (v, res, fs₁, fs₂) →
      SplChainPreDynSelfAuth spl allowKyc (Query.inputs c ms sg ix pid (prefixIndex n hLen)) v pid)
    (hProg : spl.programs.allows splToken2022ProgId = true := by rfl) :
    let idx := prefixIndex n hLen
    let x := Query.inputs c ms sg ix pid idx
    let s : Scope := ⟨pid, ms, sg⟩
    let r := h.entry clock dupErr ACC_MEM_LO st
    let P := SplClockModelPred h spl x slot s pda
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (h.model x slot c.acctOrEmpty).commit s c) := by
  let idx := prefixIndex n hLen
  have hInj : ∀ {a b : Fin n}, idx a = idx b → a = b := fun hEq =>
    Fin.ext (by simpa [idx, prefixIndex] using congrArg Fin.val hEq)
  have hNd : ∀ j : Fin n, S.slots.nonDup (idx j) = true := fun j => S.full _ j.isLt
  have hRoute : h.entry clock dupErr ACC_MEM_LO st = h.run clock (Query.slotCursor S.slots idx) st := by
    dsimp only [VerifiedCpiClockHandler.entry]
    rw [bind_step_eq (parsePrefixStrict_valid_mem n dupErr S.slots hLen hNd hMem)]
  have hNodupIdx4 : ([idx spl.tokProg, idx spl.src, idx spl.mint, idx spl.dst] : List (Fin ms.length)).Nodup := by
    change ([spl.tokProg, spl.src, spl.mint, spl.dst].map idx).Nodup
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ hNodup4
    intro a b _ _ hNe hEq
    exact hNe (hInj hEq)
  exact verifiedCpiClock_splDyn_selfAuth_iff h spl allowKyc hAuthSelf hEff safe bound S.slots idx
    hMem slot time hRoute hHand hCaller hPriv hOrig hTxOk hBaseNone hUnlinkedV1 hUnlinked22
    hSpLo hSpHi hNd (fun hE => hNeTarget (hInj hE)) hNodupIdx4
    (fun hE => hCleanSrc₁ (hInj hE)) (fun hE => hCleanSrc₂ (hInj hE))
    (fun hE => hCleanDst₁ (hInj hE)) (fun hE => hCleanDst₂ (hInj hE))
    (fun hE => hCleanMint₁ (hInj hE)) (fun hE => hCleanMint₂ (hInj hE))
    hPda (by
      cases hA : spl.auth with
      | signer auth => simpa [idx, hA] using hSignerNoPda
      | pda _ _ _ _ => trivial) hChain hProg


end LeanSVM.Verify.DslSplSelfAuth
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslSplSelfAuth."
