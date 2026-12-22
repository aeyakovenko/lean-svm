import LeanSVM.Verify.DslSplSelfAuthCall

/-!
`ι`-generic mid-state helpers, dynamic backward extraction (`splCall_run2022_back_req_dyn`),
and SPL Token v1 self-authority (`auth = src`) `iff` theorems.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplSelfAuth

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.Token2022Cpi
open LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward TxCommitFrame

/-! ### 1. `ι`-Generic Mid-State & Dynamic Backward Extraction Helpers -/

theorem midAcct_clean_gen {ι α β : Type} {len : UInt64} {c : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (h : VerifiedCpiHandler2 ι len α β) (idx : ι → Fin ms.length) {slot : UInt64}
    {v : α} {res : β} {fs₁ fs₂ : Contract.Words}
    (hEv : h.eval (Query.inputs c ms sg ix pid idx) slot = .ok (v, res, fs₁, fs₂))
    {k : ι} (hNe1 : (Query.inputs c ms sg ix pid idx).key k ≠ (Query.inputs c ms sg ix pid idx).key h.first)
    (hNe2 : (Query.inputs c ms sg ix pid idx).key k ≠ (Query.inputs c ms sg ix pid idx).key h.second) :
    let x := Query.inputs c ms sg ix pid idx
    (h.localModel x slot).apply c.acctOrEmpty (x.key k) = x.acct k := by
  let x := Query.inputs c ms sg ix pid idx
  unfold VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel
  change (CpiUpdate2.localContract (x.key h.first) (x.key h.second) (h.eval x slot)).apply c.acctOrEmpty (x.key k) = _
  rw [hEv]
  simp only [Query.CpiUpdate2.localContract, Contract.apply]
  rw [Query.Update2.words_other (x.key h.second) (x.key k) fs₂ _ hNe2,
      Query.Update2.words_other (x.key h.first) (x.key k) fs₁ _ hNe1]
  rfl

theorem midState_memStackOr_gen {ι α β : Type} {len : UInt64} {c : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (u : Query.CpiUpdate2 ι len α β) (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {w : SvmState} {fs₁ fs₂ : Contract.Words}
    (hNd : ∀ j : ι, b.nonDup (idx j) = true)
    (hWMem : MemStackOr b.sPre w (fun _ => False))
    (hFit₁ : Contract.Fits (b.acct (idx u.first)).data.size fs₁)
    (hFit₂ : Contract.Fits (b.acct (idx u.second)).data.size fs₂) :
    let mid := u.midState b idx w fs₁ fs₂
    MemStackOr b.sPre mid (b.inDirtyDataSlots ([idx u.first, idx u.second].map Fin.val)) ∧
    mid.cpiHandler = w.cpiHandler ∧ mid.callerProgramId = w.callerProgramId ∧
    mid.callerSlotPrivileges = w.callerSlotPrivileges ∧ mid.stackSp = w.stackSp ∧
    mid.callerSlotOrigDataLens = w.callerSlotOrigDataLens ∧ mid.txDataAllocated = w.txDataAllocated ∧
    mid.cpiBaselineMem = w.cpiBaselineMem ∧ mid.linkedCalleeProgs = w.linkedCalleeProgs := by
  have hStep : ∀ (i : Fin ms.length) (s : SvmState) (fs : Contract.Words),
      i ∈ ([idx u.first, idx u.second] : List (Fin ms.length)) → b.nonDup i = true →
      Contract.Fits (b.acct i).data.size fs →
      MemStackOr s (Contract.writeWords (b.dataPtr i.val) s fs)
        (b.inDirtyDataSlots ([idx u.first, idx u.second].map Fin.val)) ∧
      (Contract.writeWords (b.dataPtr i.val) s fs).cpiHandler = s.cpiHandler ∧
      (Contract.writeWords (b.dataPtr i.val) s fs).callerProgramId = s.callerProgramId ∧
      (Contract.writeWords (b.dataPtr i.val) s fs).callerSlotPrivileges = s.callerSlotPrivileges ∧
      (Contract.writeWords (b.dataPtr i.val) s fs).stackSp = s.stackSp ∧
      (Contract.writeWords (b.dataPtr i.val) s fs).callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧
      (Contract.writeWords (b.dataPtr i.val) s fs).txDataAllocated = s.txDataAllocated ∧
      (Contract.writeWords (b.dataPtr i.val) s fs).cpiBaselineMem = s.cpiBaselineMem ∧
      (Contract.writeWords (b.dataPtr i.val) s fs).linkedCalleeProgs = s.linkedCalleeProgs := by
    intro i s fs hi hnd hFit
    induction fs generalizing s with
    | nil => exact ⟨MemStackOr.refl s _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons f rest ih =>
      have hF := hFit f List.mem_cons_self
      have hInfo := (b.slot_info hnd).2.1
      have hEqD : b.dataPtr i.val = AccountView.dataPtr (b.slotPtr i.val) := rfl
      have hD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
      have hOff := u64_add_toNat_noWrap (a := b.dataPtr i.val) (b := f.1) (by
        rw [hEqD]
        omega)
      have hOne : MemStackOr s (s.writeU64 (b.dataPtr i.val + f.1) f.2)
          (b.inDirtyDataSlots ([idx u.first, idx u.second].map Fin.val)) := fun x hx =>
        mem_writeU64_outside_span s _ x f.2 (by
          rw [hOff, hEqD]
          omega) fun hin => hx (Or.inr
          ⟨i, List.mem_map_of_mem hi, hnd, by
            have h8 : (8 : UInt64).toNat = 8 := rfl
            unfold inSpan at hin
            unfold inSpanNat
            rw [hEqD] at hOff
            rw [hEqD] at hin
            rw [hEqD]
            omega⟩)
      obtain ⟨hR, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih (s.writeU64 (b.dataPtr i.val + f.1) f.2)
        (fun g hg => hFit g (List.mem_cons_of_mem f hg))
      exact ⟨(hOne.trans hR).weaken (fun _ h => h.elim id id), h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨hM1, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hStep (idx u.first) w fs₁ (by simp) (hNd u.first) hFit₁
  obtain ⟨hM2, h21, h22, h23, h24, h25, h26, h27, h28⟩ := hStep (idx u.second) _ fs₂ (by simp) (hNd u.second) hFit₂
  exact ⟨((hWMem.weaken fun _ h => False.elim h).trans (hM1.trans hM2)).weaken
    (fun _ h => h.elim id (fun h' => h'.elim id id)),
    h21.trans h11, h22.trans h12, h23.trans h13, h24.trans h14, h25.trans h15, h26.trans h16,
    h27.trans h17, h28.trans h18⟩

/-- `ι`-generic backward precondition extraction for classic SPL Token v1 `spl.run` under
    `defaultCpiHandler ∨ token2022CpiHandler` (works for `auth = src`, no `srcNoDel`!). -/
theorem splCall_run_back_v1_gen {ι α β : Type} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (spl : SplTransferCall ι α β)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {dirty : List (Fin ms.length)} {mid t : SvmState} {v : α} {res : β} {pda : Pubkey → Pubkey → Prop}
    (hHand : mid.cpiHandler = defaultCpiHandler ∨ mid.cpiHandler = token2022CpiHandler)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots (dirty.map Fin.val)))
    (hCaller : mid.callerProgramId = pubkeyToBytes pid)
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack + 1 ≤ mid.stackSp.toNat) (hSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hCleanSrc : idx spl.src ∉ dirty) (hCleanDst : idx spl.dst ∉ dirty)
    (hTokV1 : b.key (idx spl.tokProg) = splTokenProgId)
    (hSrcSz : (b.acct (idx spl.src)).data.size = 165)
    (hDstSz : (b.acct (idx spl.dst)).data.size = 165)
    (hPda : ∀ a k, spl.auth.pdaPred (Query.inputs c ms sg ix pid idx) a pid k → pda pid k)
    (hRun : spl.run v res (Query.slotCursor b idx) mid = .ok () t) :
    metaIsWritable ms (b.key (idx spl.src)) = true ∧
    metaIsWritable ms (b.key (idx spl.dst)) = true ∧
    (b.key (idx spl.authAcct) ∈ sg ∨ pda pid (b.key (idx spl.authAcct))) ∧
    spl.amount v res ≤ (b.acct (idx spl.src)).splAmount ∧
    (b.acct (idx spl.dst)).splAmount.toNat + (spl.amount v res).toNat < 2 ^ 64 := by
  have hPol : CpiPolicyAgave pid mid.cpiHandler := by
    rcases hHand with hD | h22
    · rw [hD]
      exact defaultCpiHandler_satisfies_cpiPolicyAgave pid
    · rw [h22]
      exact token2022CpiHandler_satisfies_cpiPolicyAgave pid
  let slots : TxCommitFrame.TransferSlots b :=
    { token := idx spl.tokProg, source := idx spl.src, mint := idx spl.mint,
      destination := idx spl.dst, authority := idx spl.authAcct,
      token_nonDup := hNd spl.tokProg, source_nonDup := hNd spl.src, mint_nonDup := hNd spl.mint,
      destination_nonDup := hNd spl.dst, authority_nonDup := hNd spl.authAcct,
      source_ne_destination := hNeSD, token_key := hTokV1 }
  obtain ⟨hTokLo, hTokNW, hTokKeyMid, hSrcLo, hSrcNW, hDstLo, hDstNW, hMintLo, hMintNW,
    hAuthLo, hAuthNW, hKeySD, hDisjSD⟩ := TxCommitFrame.transfer_geometry slots hPre
  dsimp only [slots] at hTokLo hTokNW hTokKeyMid hSrcLo hSrcNW hDstLo hDstNW
  dsimp only [slots] at hMintLo hMintNW hAuthLo hAuthNW hKeySD hDisjSD
  have hSrcBal : splBalance mid (b.slotPtr (idx spl.src).val) = (b.acct (idx spl.src)).splAmount := by
    simpa [splBalance, ChainAcct.splAmount, SPL_TOKEN_AMOUNT_OFF] using
      clean_slot_u64 b (hNd spl.src) hCleanSrc hPre (off := 64) (by omega)
  have hDstBal : splBalance mid (b.slotPtr (idx spl.dst).val) = (b.acct (idx spl.dst)).splAmount := by
    simpa [splBalance, ChainAcct.splAmount, SPL_TOKEN_AMOUNT_OFF] using
      clean_slot_u64 b (hNd spl.dst) hCleanDst hPre (off := 64) (by omega)
  have hWrOf : ∀ i, b.nonDup i = true →
      SplTokenSpecs.accCallerWritable mid (b.slotPtr i.val) = true →
      metaIsWritable ms (b.key i) = true := fun i hi hw =>
    (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB hPriv
      i.isLt (b.hNonDup i hi)).mp hw
  cases hAuth : spl.auth with
  | signer auth =>
    rw [hAuth] at hSpLo
    obtain ⟨_, _, _, _, hBalLe, hNoOv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hSW, hDW, hSig, _, _, _, _, _, _, _, _⟩ :=
      SplTokenSpecs.tokenTransferChecked_general_ok hPol rfl
        (by
          simp only [SplAuthKind.minStack] at hSpLo
          omega) hSpHi
        hTokLo hTokNW hTokKeyMid hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW hKeySD hDisjSD
        (by simpa [SplTransferCall.send, hAuth, SplTransferCall.authAcct, SplAuthKind.acct, slotCursor] using
          (spl.run_ok_iff.mp hRun).2)
    rcases hSig with ⟨a, hMemA, hKeyEq, hSigA⟩
    rw [TxCommitFrame.transfer_slot_key_eq_authority slots hPre (a := a)
      (by simpa [slots, SplTransferCall.authAcct, SplAuthKind.acct, hAuth] using hMemA)
      (by simpa [slots, SplTransferCall.authAcct, SplAuthKind.acct, hAuth] using hKeyEq)] at hSigA
    have hInSg : b.key (idx spl.authAcct) ∈ sg :=
      (SplTokenSpecs.accCallerSigner_iff_mem_signers c ms sg ix pid b.hB hPriv
        (idx spl.authAcct).isLt (b.hNonDup _ (hNd spl.authAcct))).mp hSigA
    rw [hSrcBal] at hBalLe
    rw [hDstBal] at hNoOv
    exact ⟨hWrOf _ (hNd spl.src) hSW, hWrOf _ (hNd spl.dst) hDW, Or.inl hInSg,
      UInt64.le_iff_toNat_le.mpr hBalLe, hNoOv⟩
  | pda auth tag seedAcct bump =>
    rw [hAuth] at hSpLo
    have hSeedK := accPtr_key_bounds (slot_accPtrOk b (hNd seedAcct))
    have hSeedKey : readPubkey mid (AccountView.keyPtr (b.slotPtr (idx seedAcct).val)) = b.key (idx seedAcct) :=
      slot_key_mid b (hNd seedAcct) hPre
    obtain ⟨_, _, _, _, hBalLe, hNoOv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hSW, hDW, hDerPda, _, _, _, _, _, _, _, _⟩ :=
      SplTokenSpecs.tokenTransferCheckedSigned_general_ok hPol rfl
        (by
          simp only [SplAuthKind.minStack] at hSpLo
          omega) hSpHi
        hTokLo hTokNW hTokKeyMid hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW
        hSeedK.1 hSeedK.2 hKeySD hDisjSD
        (by simpa [SplTransferCall.send, hAuth, SplTransferCall.authAcct, SplAuthKind.acct, slotCursor] using
          (spl.run_ok_iff.mp hRun).2)
    have hAuthKeyMid : accKey mid (b.slotPtr (idx spl.authAcct).val) = b.key (idx spl.authAcct) :=
      slot_key_mid b (hNd spl.authAcct) hPre
    have hAuthOk : b.key (idx spl.authAcct) ∈ sg ∨ pda pid (b.key (idx spl.authAcct)) := by
      by_cases hInSg : b.key (idx spl.authAcct) ∈ sg
      · exact Or.inl hInSg
      · refine Or.inr (hPda v ((Query.inputs c ms sg ix pid idx).key spl.authAcct) ?_)
        have hNoSig : ∀ a ∈ [b.slotPtr (idx spl.src).val, b.slotPtr (idx spl.mint).val,
            b.slotPtr (idx spl.dst).val, b.slotPtr (idx spl.authAcct).val],
            accKey mid a = accKey mid (b.slotPtr (idx spl.authAcct).val) →
            SplTokenSpecs.accCallerSigner mid a = false := by
          intro a hMem hKeyEq
          have hEq := TxCommitFrame.transfer_slot_key_eq_authority slots hPre (a := a)
            (by simpa [slots] using hMem) (by simpa [slots] using hKeyEq)
          rw [hEq]
          cases hS : SplTokenSpecs.accCallerSigner mid (b.slotPtr (idx spl.authAcct).val) with
          | false => rfl
          | true =>
            exact False.elim (hInSg ((SplTokenSpecs.accCallerSigner_iff_mem_signers c ms sg ix pid
              b.hB hPriv (idx spl.authAcct).isLt (b.hNonDup _ (hNd spl.authAcct))).mp hS))
        have hD := hDerPda hNoSig
        rw [hCaller, hSeedKey, hAuthKeyMid] at hD
        rw [hAuth]
        exact hD
    rw [hSrcBal] at hBalLe
    rw [hDstBal] at hNoOv
    exact ⟨hWrOf _ (hNd spl.src) hSW, hWrOf _ (hNd spl.dst) hDW, hAuthOk,
      UInt64.le_iff_toNat_le.mpr hBalLe, hNoOv⟩

/-- Dynamic `ι`-generic backward extraction for `CpiEffect.runSplTransfer2022` under
    `token2022CpiHandler`: handles BOTH SPL Token v1 (`splTokenProgId`) AND Token-2022
    (`splToken2022ProgId`) without `srcNoDel` or `src ≠ auth`! -/
theorem splCall_run2022_back_req_dyn {ι α β : Type} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {dirty : List (Fin ms.length)} {mid t : SvmState} {v : α} {res : β} {pda : Pubkey → Pubkey → Prop}
    (hHand : mid.cpiHandler = token2022CpiHandler)
    (hPre : MemStackOr b.sPre mid (b.inDirtyDataSlots (dirty.map Fin.val)))
    (hCaller : mid.callerProgramId = pubkeyToBytes pid)
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack + 1 ≤ mid.stackSp.toNat) (hSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hCleanSrc : idx spl.src ∉ dirty) (hCleanDst : idx spl.dst ∉ dirty)
    (hChain : SplChainPreDynSelfAuth spl allowKyc (Query.inputs c ms sg ix pid idx) v pid)
    (hPda : ∀ a k, spl.auth.pdaPred (Query.inputs c ms sg ix pid idx) a pid k → pda pid k)
    (hRun22 : CpiEffect.runSplTransfer2022 spl allowKyc v res (Query.slotCursor b idx) mid = .ok () t) :
    metaIsWritable ms (b.key (idx spl.src)) = true ∧
    metaIsWritable ms (b.key (idx spl.dst)) = true ∧
    (b.key (idx spl.authAcct) ∈ sg ∨ pda pid (b.key (idx spl.authAcct))) ∧
    spl.amount v res ≤ (b.acct (idx spl.src)).splAmount ∧
    (b.acct (idx spl.dst)).splAmount.toNat + (spl.amount v res).toNat < 2 ^ 64 := by
  rcases hChain with ⟨hV1, _⟩ | h22
  · obtain ⟨_, _, _, hRun⟩ := CpiEffect.runSplTransfer2022_ok hRun22
    exact splCall_run_back_v1_gen spl b idx (Or.inr hHand) hPre hCaller hPriv hSpLo hSpHi
      hNd hNeSD hCleanSrc hCleanDst hV1.tokKey hV1.srcSz hV1.dstSz hPda hRun
  · exact splCall_run2022_back_req_geom spl allowKyc b idx hHand hPre hPriv hSpLo hSpHi hNd
      hNeSD hCleanSrc hCleanDst h22.tokKey h22.srcLayout.size_ge_165 h22.dstLayout.size_ge_165
      h22.mintSz h22.pdaOk hPda hRun22

/-! ### 2. `ι`-Generic Self-Authority (`auth = src`) `iff` Theorems -/

/-- Shared `ι`-generic SPL v1 `Contract.Validates` & `iff` for any `VerifiedCpiHandler2` with
    self-authority (`auth = src`, NO `srcNoDel`, works for arbitrary `ι : Type`). -/
theorem verifiedCpiHandler2_spl_selfAuth_iff {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (h : VerifiedCpiHandler2 ι len α β) (spl : SplTransferCall ι α β)
    (hAuthSelf : spl.authAcct = spl.src) (hAfter : h.after = splAfter spl)
    (safe : SafeDistinct h.toCpiUpdate2) (bound : h.toCpiUpdate2.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {st : SvmState} (hMem : st.mem = b.sPre.mem) (slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hRoute : prog st = h.toCpiUpdate2.run clock (Query.slotCursor b idx) st)
    (hHand : w.cpiHandler = defaultCpiHandler ∨ w.cpiHandler = token2022CpiHandler)
    (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hOrig : w.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (hTxOk : w.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : w.cpiBaselineMem = none)
    (hUnlinked : pubkeyToBytes splTokenProgId ∉ w.linkedCalleeProgs)
    (hSpLo : spl.auth.minStack + 1 ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true)
    (hNeTarget : idx h.first ≠ idx h.second)
    (hNodup3 : ([idx spl.src, idx spl.mint, idx spl.dst] : List (Fin ms.length)).Nodup)
    (hCleanSrc₁ : idx spl.src ≠ idx h.first) (hCleanSrc₂ : idx spl.src ≠ idx h.second)
    (hCleanDst₁ : idx spl.dst ≠ idx h.first) (hCleanDst₂ : idx spl.dst ≠ idx h.second)
    (hCleanMint₁ : idx spl.mint ≠ idx h.first) (hCleanMint₂ : idx spl.mint ≠ idx h.second)
    (hPda : ∀ a k, spl.auth.pdaPred (Query.inputs c ms sg ix pid idx) a pid k → pda pid k)
    (hSignerNoPda : match spl.auth with
      | .signer auth => ¬ pda pid (b.key (idx auth))
      | .pda _ _ _ _ => True)
    (hChain : ∀ v res fs₁ fs₂,
      h.eval (Query.inputs c ms sg ix pid idx) slot = .ok (v, res, fs₁, fs₂) →
      SplChainPreV1SelfAuth spl (Query.inputs c ms sg ix pid idx) v pid) :
    let x := Query.inputs c ms sg ix pid idx
    let s : Scope := ⟨pid, ms, sg⟩
    let r := prog st
    let P := SplModelPred h spl x slot s pda
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (h.splModel spl x slot c.acctOrEmpty).commit s c) := by
  let x := Query.inputs c ms sg ix pid idx
  let s : Scope := ⟨pid, ms, sg⟩
  have hKeyNe : ∀ {k₁ k₂ : ι}, idx k₁ ≠ idx k₂ → x.key k₁ ≠ x.key k₂ := fun hNe =>
    b.key_ne hNe (hNd _) (hNd _)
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
    midAcct_clean_gen h idx hEv (hKeyNe h1) (hKeyNe h2)
  have hVal : (h.splModel spl x slot c.acctOrEmpty).Validates pda s c (prog st) := by
    unfold VerifiedCpiHandler2.splModel VerifiedCpiHandler2.cpiModel
    refine verify_cpi_state_distinct h.toCpiUpdate2 safe bound b idx hNd hNeTarget hMem slot time hRoute ?_ ?_
    · intro v res fs₁ fs₂ t hEv hRun
      change h.eval x slot = .ok (v, res, fs₁, fs₂) at hEv
      have hCh := hChain v res fs₁ fs₂ hEv
      obtain ⟨_, _, hFit₁, _, _, hFit₂⟩ := safe x slot v res fs₁ fs₂ (hKeyNe hNeTarget) hEv
      obtain ⟨hPreB, hH, hC, hP, hS, _, _, _, _⟩ :=
        midState_memStackOr_gen h.toCpiUpdate2 b idx hNd hWMem hFit₁ hFit₂
      have hRun' : spl.run v res (Query.slotCursor b idx) (h.toCpiUpdate2.midState b idx w fs₁ fs₂) = .ok () t := by
        simpa [VerifiedCpiHandler2.toCpiUpdate2, hAfter, splAfter, SplTransferCall.after] using hRun
      obtain ⟨hWrS, hWrD, hAu, hBalLe, hNoOv⟩ := splCall_run_back_v1_gen spl b idx
        (hHand.elim (fun hD => Or.inl (hH.trans hD)) (fun h22 => Or.inr (hH.trans h22)))
        hPreB (hC.trans hCaller) (hP.trans hPriv) (hS.symm ▸ hSpLo) (hS.symm ▸ hSpHi)
        hNd hNeSD (hCleanOf hCleanSrc₁ hCleanSrc₂) (hCleanOf hCleanDst₁ hCleanDst₂)
        hCh.tokKey hCh.srcSz hCh.dstSz hPda hRun'
      refine ⟨(spl.childScope_grants_iff x s pda).mpr ⟨hWrS, hWrD, hAu⟩, ?_⟩
      unfold VerifiedCpiHandler2.splBody VerifiedCpiHandler.ofExcept
      rw [hEv]
      have hSrcMid : (h.toCpiUpdate2.localModel x slot).apply c.acctOrEmpty (x.key spl.src) =
          x.acct spl.src := hMidAcctOf hEv hCleanSrc₁ hCleanSrc₂
      have hDstMid : (h.toCpiUpdate2.localModel x slot).apply c.acctOrEmpty (x.key spl.dst) =
          x.acct spl.dst := hMidAcctOf hEv hCleanDst₁ hCleanDst₂
      dsimp only [VerifiedCpiHandler2.localModel]
      rw [spl.contract_enabled_token (x := x) hCh.tokKey, Contract.splTransfer_enabled, hSrcMid, hDstMid]
      have hSrcSz : (x.acct spl.src).data.size = 165 := hCh.srcSz
      have hDstSz : (x.acct spl.dst).data.size = 165 := hCh.dstSz
      refine ⟨hKeyNe hNeSD, hBalLe, hNoOv, ?_, ?_, by omega, ?_, ?_, by omega⟩
      · simp [SplTransferCall.childScope, metaIsWritable]
      · exact hCh.srcOwn.trans hCh.tokKey.symm
      · simp [SplTransferCall.childScope, metaIsWritable]
      · exact hCh.dstOwn.trans hCh.tokKey.symm
    · intro v res fs₁ fs₂ hEv hGr hEn
      change h.eval x slot = .ok (v, res, fs₁, fs₂) at hEv
      have hCh := hChain v res fs₁ fs₂ hEv
      obtain ⟨_, _, hFit₁, _, _, hFit₂⟩ := safe x slot v res fs₁ fs₂ (hKeyNe hNeTarget) hEv
      obtain ⟨hPreB, hH, hC, hP, hS, hOr, hTx, hBs, hLn⟩ :=
        midState_memStackOr_gen h.toCpiUpdate2 b idx hNd hWMem hFit₁ hFit₂
      obtain ⟨_, hMidEnc⟩ :=
        run_to_mid_state_distinct h.toCpiUpdate2 safe bound b idx hNd hNeTarget hMem slot time hEv
      obtain ⟨hWrS, hWrD, hAuthGr⟩ := (spl.childScope_grants_iff x s pda).mp hGr
      have hEn' : (spl.contract ((h.localModel x slot).apply c.acctOrEmpty) x v res).Enabled
          pda (spl.childScope x) ((h.localModel x slot).apply c.acctOrEmpty) := by
        unfold VerifiedCpiHandler2.splBody VerifiedCpiHandler.ofExcept at hEn
        rw [hEv] at hEn
        exact hEn
      rw [spl.contract_enabled_token (x := x) hCh.tokKey, Contract.splTransfer_enabled,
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
      obtain ⟨post, stackUsed, hRun, hPost⟩ := splCall_run_fwd_v1_selfAuth spl b idx hAuthSelf
        (hHand.elim (fun hD => Or.inl (hH.trans hD)) (fun h22 => Or.inr (hH.trans h22)))
        hPreB (hC.trans hCaller) (hP.trans hPriv) (hOr.trans hOrig) (hTx ▸ hTxOk)
        (hBs.trans hBaseNone) (hLn.symm ▸ hUnlinked) (hS.symm ▸ hSpLo) (hS.symm ▸ hSpHi) hNd hNodup3
        (hCleanOf hCleanSrc₁ hCleanSrc₂) (hCleanOf hCleanDst₁ hCleanDst₂) (hCleanOf hCleanMint₁ hCleanMint₂)
        hWrS hWrD hCh (UInt64.le_iff_toNat_le.mp hBalLe) hNoOv hAuthSig
      have hSrcSz : (b.acct (idx spl.src)).data.size = 165 := hCh.srcSz
      have hDstSz : (b.acct (idx spl.dst)).data.size = 165 := hCh.dstSz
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
      · simpa [VerifiedCpiHandler2.toCpiUpdate2, hAfter, splAfter, SplTransferCall.after] using hRun
      · intro q hq k wr nd
        rcases hWb q hq wr nd with hL | hR
        · exact Or.inl hL
        · refine Or.inr (hR.trans ?_)
          unfold VerifiedCpiHandler2.splBody VerifiedCpiHandler.ofExcept
          rw [hEv]
          rfl
  have hEx : Exact (h.splModel spl x slot c.acctOrEmpty) (SplModelPred h spl x slot s pda) pda s c.acctOrEmpty := by
    unfold VerifiedCpiHandler2.splModel VerifiedCpiHandler2.cpiModel Exact
    simp only [Contract.Enabled]
    have hLocEn := localModel_enabled_distinct (pda := pda) h.toCpiUpdate2 safe idx slot (hKeyNe hNeTarget)
    dsimp only [VerifiedCpiHandler2.localModel] at hLocEn ⊢
    rw [hLocEn, spl.childScope_grants_iff x s pda]
    constructor
    · rintro ⟨⟨⟨v, res, fs₁, fs₂⟩, hEv⟩, ⟨hWrS, hWrD, hAu⟩, hBody⟩
      change h.eval x slot = .ok (v, res, fs₁, fs₂) at hEv
      have hCh := hChain v res fs₁ fs₂ hEv
      have hSrcMid : (h.toCpiUpdate2.localModel x slot).apply c.acctOrEmpty (x.key spl.src) =
          x.acct spl.src := hMidAcctOf hEv hCleanSrc₁ hCleanSrc₂
      have hDstMid : (h.toCpiUpdate2.localModel x slot).apply c.acctOrEmpty (x.key spl.dst) =
          x.acct spl.dst := hMidAcctOf hEv hCleanDst₁ hCleanDst₂
      unfold VerifiedCpiHandler2.splBody VerifiedCpiHandler.ofExcept at hBody
      rw [hEv] at hBody
      dsimp only at hBody
      rw [spl.contract_enabled_token (x := x) hCh.tokKey, Contract.splTransfer_enabled, hSrcMid, hDstMid] at hBody
      exact ⟨v, res, fs₁, fs₂, hEv, hWrS, hWrD, hAu, hBody.2.1, hBody.2.2.1⟩
    · rintro ⟨v, res, fs₁, fs₂, hEv, hWrS, hWrD, hAu, hBalLe, hNoOv⟩
      change h.eval x slot = .ok (v, res, fs₁, fs₂) at hEv
      have hCh := hChain v res fs₁ fs₂ hEv
      refine ⟨⟨(v, res, fs₁, fs₂), hEv⟩, ⟨hWrS, hWrD, hAu⟩, ?_⟩
      unfold VerifiedCpiHandler2.splBody VerifiedCpiHandler.ofExcept
      rw [hEv]
      have hSrcMid : (h.toCpiUpdate2.localModel x slot).apply c.acctOrEmpty (x.key spl.src) =
          x.acct spl.src := hMidAcctOf hEv hCleanSrc₁ hCleanSrc₂
      have hDstMid : (h.toCpiUpdate2.localModel x slot).apply c.acctOrEmpty (x.key spl.dst) =
          x.acct spl.dst := hMidAcctOf hEv hCleanDst₁ hCleanDst₂
      dsimp only [VerifiedCpiHandler2.localModel]
      rw [spl.contract_enabled_token (x := x) hCh.tokKey, Contract.splTransfer_enabled, hSrcMid, hDstMid]
      have hSrcSz : (x.acct spl.src).data.size = 165 := hCh.srcSz
      have hDstSz : (x.acct spl.dst).data.size = 165 := hCh.dstSz
      refine ⟨hKeyNe hNeSD, hBalLe, hNoOv, ?_, ?_, by omega, ?_, ?_, by omega⟩
      · simp [SplTransferCall.childScope, metaIsWritable]
      · exact hCh.srcOwn.trans hCh.tokKey.symm
      · simp [SplTransferCall.childScope, metaIsWritable]
      · exact hCh.dstOwn.trans hCh.tokKey.symm
  exact Exact.outcome_iff hEx (outcome_of_validates hVal)

/-- `ι`-generic SPL v1 `iff` for `VerifiedCpiEffectHandler` with self-authority (`auth = src`). -/
theorem verifiedCpiEffect_spl_selfAuth_iff {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (h : VerifiedCpiEffectHandler ι len α β) (spl : SplTransferCall ι α β)
    (hAuthSelf : spl.authAcct = spl.src) (hEff : h.effect = .splTransfer spl)
    (safe : SafeDistinct h.toCpiUpdate2) (bound : h.toCpiUpdate2.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {st : SvmState} (hMem : st.mem = b.sPre.mem) (slot : UInt64)
    {clock : SolanaM UInt64} {w : SvmState} {prog : SolanaM Unit} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hRoute : prog st = h.toCpiUpdate2.run clock (Query.slotCursor b idx) st)
    (hHand : w.cpiHandler = defaultCpiHandler ∨ w.cpiHandler = token2022CpiHandler)
    (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hOrig : w.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (hTxOk : w.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : w.cpiBaselineMem = none)
    (hUnlinked : pubkeyToBytes splTokenProgId ∉ w.linkedCalleeProgs)
    (hSpLo : spl.auth.minStack + 1 ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true)
    (hNeTarget : idx h.first ≠ idx h.second)
    (hNodup3 : ([idx spl.src, idx spl.mint, idx spl.dst] : List (Fin ms.length)).Nodup)
    (hCleanSrc₁ : idx spl.src ≠ idx h.first) (hCleanSrc₂ : idx spl.src ≠ idx h.second)
    (hCleanDst₁ : idx spl.dst ≠ idx h.first) (hCleanDst₂ : idx spl.dst ≠ idx h.second)
    (hCleanMint₁ : idx spl.mint ≠ idx h.first) (hCleanMint₂ : idx spl.mint ≠ idx h.second)
    (hPda : ∀ a k, spl.auth.pdaPred (Query.inputs c ms sg ix pid idx) a pid k → pda pid k)
    (hSignerNoPda : match spl.auth with
      | .signer auth => ¬ pda pid (b.key (idx auth))
      | .pda _ _ _ _ => True)
    (hChain : ∀ v res fs₁ fs₂,
      h.eval (Query.inputs c ms sg ix pid idx) slot = .ok (v, res, fs₁, fs₂) →
      SplChainPreV1SelfAuth spl (Query.inputs c ms sg ix pid idx) v pid) :
    let x := Query.inputs c ms sg ix pid idx
    let s : Scope := ⟨pid, ms, sg⟩
    let r := prog st
    let P := SplModelPred h.toCpiHandler spl x slot s pda
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (h.model x slot c.acctOrEmpty).commit s c) := by
  have hAfter : h.toCpiHandler.after = splAfter spl := by
    simp [VerifiedCpiEffectHandler.toCpiHandler, hEff, CpiEffect.toAfter, splAfter]
  have hMod : h.model (Query.inputs c ms sg ix pid idx) slot c.acctOrEmpty =
      h.toCpiHandler.splModel spl (Query.inputs c ms sg ix pid idx) slot c.acctOrEmpty := by
    simp [VerifiedCpiEffectHandler.model, hEff]
  simpa only [hMod] using verifiedCpiHandler2_spl_selfAuth_iff h.toCpiHandler spl hAuthSelf hAfter safe
    bound b idx hMem slot time hRoute hHand hCaller hPriv hOrig hTxOk hBaseNone hUnlinked hSpLo hSpHi
    hNd hNeTarget hNodup3 hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ hCleanMint₁ hCleanMint₂
    hPda hSignerNoPda hChain


end LeanSVM.Verify.DslSplSelfAuth
