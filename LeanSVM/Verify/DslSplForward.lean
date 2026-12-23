import LeanSVM.Verify.DslSplForwardBack2022

/-!
Top-level DSL wiring for Item `#22` (generic forward SPL v1 & Token-2022 165B / 170B `ImmutableOwner`
ATA `TransferChecked` wired as `after_ok` for `VerifiedCpiHandler2` / `VerifiedCpiEffectHandler`)
and Item `#24` (`SafeDistinct` / `verify_cpi_state_distinct` using parse-level slot distinctness).
Main user-facing theorems: `verifiedCpiHandler2_spl_validates`, `verifiedCpiHandler2_spl_iff`,
`verifiedCpiEffect_spl_iff`, and `verifiedCpiEffect_spl2022_iff` (zero `hBackReq`, TLV `165..169` preserved).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslSplForward

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.Token2022Cpi
open LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

private theorem prefixIdx_inj {ms : List TxAccMeta} {n : Nat} {h : n ≤ ms.length} {a b : Fin n}
    (hEq : prefixIndex n h a = prefixIndex n h b) : a = b :=
  Fin.ext (by simpa [prefixIndex] using congrArg Fin.val hEq)

private theorem midAcct_clean {ι α β : Type} {len : UInt64} {c : Chain}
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

private theorem midState_memStackOr_distinct {ι α β : Type} {len : UInt64} {c : Chain}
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

/-- **THEOREM (`verifiedCpiHandler2_spl_validates`, Items #22 + #24)**:
    Full bidirectional `Contract.Validates` composition for ANY `VerifiedCpiHandler2` executing
    a classic SPL Token v1 transfer (`defaultCpiHandler` OR `token2022CpiHandler`, deposit `.signer`
    OR PDA-signed withdraw `.pda`), using parse-level `SafeDistinct` (no dead runtime alias check!). -/
theorem verifiedCpiHandler2_spl_validates {n : Nat} {α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (h : VerifiedCpiHandler2 (Fin n) len α β) (spl : SplTransferCall (Fin n) α β)
    (hAfter : h.after = splAfter spl)
    (safe : SafeDistinct h.toCpiUpdate2) (bound : h.toCpiUpdate2.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) {st : SvmState}
    (hMem : st.mem = S.slots.sPre.mem) (dupErr slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {w : SvmState} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = defaultCpiHandler ∨ w.cpiHandler = token2022CpiHandler)
    (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hOrig : w.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens)
    (hTxOk : w.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : w.cpiBaselineMem = none)
    (hUnlinked : pubkeyToBytes splTokenProgId ∉ w.linkedCalleeProgs)
    (hSpLo : spl.auth.minStack + 1 ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNeTarget : h.first ≠ h.second)
    (hNodup4 : ([spl.src, spl.mint, spl.dst, spl.authAcct] : List (Fin n)).Nodup)
    (hCleanSrc₁ : spl.src ≠ h.first) (hCleanSrc₂ : spl.src ≠ h.second)
    (hCleanDst₁ : spl.dst ≠ h.first) (hCleanDst₂ : spl.dst ≠ h.second)
    (hCleanMint₁ : spl.mint ≠ h.first) (hCleanMint₂ : spl.mint ≠ h.second)
    (hPda : ∀ a k, spl.auth.pdaPred (Query.inputs c ms sg ix pid (prefixIndex n hLen)) a pid k → pda pid k)
    (hSignerNoPda : match spl.auth with
      | .signer auth => ¬ pda pid (S.slots.key (prefixIndex n hLen auth))
      | .pda _ _ _ _ => True)
    (hChain : ∀ v res fs₁ fs₂,
      h.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot = .ok (v, res, fs₁, fs₂) →
      SplChainPreV1 spl (Query.inputs c ms sg ix pid (prefixIndex n hLen)) v pid) :
    (h.splModel spl (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot c.acctOrEmpty).Validates
      pda ⟨pid, ms, sg⟩ c (h.entry clock dupErr ACC_MEM_LO st) := by
  let idx := prefixIndex n hLen
  let x := Query.inputs c ms sg ix pid idx
  have hNd : ∀ j : Fin n, S.slots.nonDup (idx j) = true := fun j => S.full _ j.isLt
  have hNeIdx : idx h.first ≠ idx h.second := fun hEq => hNeTarget (prefixIdx_inj hEq)
  have hKeyNeTarget : x.key h.first ≠ x.key h.second := S.slots.key_ne hNeIdx (hNd h.first) (hNd h.second)
  have hNodupIdx : ([idx spl.src, idx spl.mint, idx spl.dst, idx spl.authAcct] : List (Fin ms.length)).Nodup := by
    change ([spl.src, spl.mint, spl.dst, spl.authAcct].map idx).Nodup
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ hNodup4
    intro a b _ _ hNe hEq
    exact hNe (prefixIdx_inj hEq)
  have hNeSD : spl.src ≠ spl.dst := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hNodup4
    exact hNodup4.1.2.1
  have hNeSDIdx : idx spl.src ≠ idx spl.dst := fun hEq => hNeSD (prefixIdx_inj hEq)
  have hKeyNe : ∀ {k₁ k₂ : Fin n}, k₁ ≠ k₂ → x.key k₁ ≠ x.key k₂ := fun hNe =>
    S.slots.key_ne (fun hEq => hNe (prefixIdx_inj hEq)) (hNd _) (hNd _)
  have hWMem : MemStackOr S.slots.sPre w (fun _ => False) := fun z hz => (time.mem z hz).trans (congrFun hMem z)
  have hCleanOf : ∀ {k : Fin n}, k ≠ h.first → k ≠ h.second → idx k ∉ [idx h.first, idx h.second] :=
    fun h1 h2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (hEq | hEq)
      · exact h1 (prefixIdx_inj hEq)
      · exact h2 (prefixIdx_inj hEq)
  have hPol : CpiPolicyAgave pid w.cpiHandler := by
    rcases hHand with hD | h22
    · rw [hD]
      exact defaultCpiHandler_satisfies_cpiPolicyAgave pid
    · rw [h22]
      exact token2022CpiHandler_satisfies_cpiPolicyAgave pid
  have hRoute : h.entry clock dupErr ACC_MEM_LO st = h.toCpiUpdate2.run clock (Query.slotCursor S.slots idx) st := by
    dsimp only [VerifiedCpiHandler2.entry, VerifiedCpiHandler2.run]
    rw [bind_step_eq (parsePrefixStrict_valid_mem n dupErr S.slots hLen hNd hMem)]
  refine verify_cpi_state_distinct h.toCpiUpdate2 safe bound S.slots idx hNd hNeIdx hMem slot time hRoute ?_ ?_
  · intro v res fs₁ fs₂ t hEv hRun
    change h.eval x slot = .ok (v, res, fs₁, fs₂) at hEv
    have hCh := hChain v res fs₁ fs₂ hEv
    have hTokKey : S.slots.key (idx spl.tokProg) = splTokenProgId := hCh.tokKey
    obtain ⟨_, _, hFit₁, _, _, hFit₂⟩ := safe x slot v res fs₁ fs₂ hKeyNeTarget hEv
    obtain ⟨hPreB, hH, hC, hP, hS, _, _, _, _⟩ :=
      midState_memStackOr_distinct h.toCpiUpdate2 S.slots idx hNd hWMem hFit₁ hFit₂
    let mid := h.toCpiUpdate2.midState S.slots idx w fs₁ fs₂
    let slots := spl.transferSlots S.slots hLen hNd hNeSD hTokKey
    obtain ⟨hTokLo, hTokNW, hTokKeyMid, hSrcLo, hSrcNW, hDstLo, hDstNW, hMintLo, hMintNW,
      hAuthLo, hAuthNW, hKeySD, hDisjSD⟩ := TxCommitFrame.transfer_geometry slots hPreB
    dsimp only [slots, SplTransferCall.transferSlots] at hTokLo hTokNW hTokKeyMid hSrcLo hSrcNW hDstLo hDstNW
    dsimp only [slots, SplTransferCall.transferSlots] at hMintLo hMintNW hAuthLo hAuthNW hKeySD hDisjSD
    have hMidAcctEq : ∀ {k : Fin n}, k ≠ h.first → k ≠ h.second →
        (h.localModel x slot).apply c.acctOrEmpty (x.key k) = x.acct k := fun {k} h1 h2 =>
      midAcct_clean h idx hEv (hKeyNe h1) (hKeyNe h2)
    have hBalEq : ∀ {k : Fin n}, k ≠ h.first → k ≠ h.second → (x.acct k).data.size = 165 →
        splBalance mid (S.slots.slotPtr (idx k).val) = (x.acct k).splAmount := fun {k} h1 h2 hSz => by
      have hSz' : (S.slots.acct (idx k)).data.size = 165 := hSz
      exact clean_slot_u64 S.slots (hNd k) (hCleanOf h1 h2) hPreB (off := 64) (by omega)
    have hPrivMid : mid.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := hP.trans hPriv
    have hMkGoal : (spl.amount v res).toNat ≤ (splBalance mid (S.slots.slotPtr (idx spl.src).val)).toNat →
        (splBalance mid (S.slots.slotPtr (idx spl.dst).val)).toNat + (spl.amount v res).toNat < 2 ^ 64 →
        SplTokenSpecs.accCallerWritable mid (S.slots.slotPtr (idx spl.src).val) = true →
        SplTokenSpecs.accCallerWritable mid (S.slots.slotPtr (idx spl.dst).val) = true →
        (x.key spl.authAcct ∈ sg ∨ pda pid (x.key spl.authAcct)) →
        (⟨pid, ms, sg⟩ : Scope).grants (spl.childScope x) pda ∧
          (h.splBody spl x slot ((h.localModel x slot).apply c.acctOrEmpty)).Enabled pda
            (spl.childScope x) ((h.localModel x slot).apply c.acctOrEmpty) := by
      intro hBalLe hNoOv hSW hDW hAuthOr
      have hWrSrc : metaIsWritable ms (x.key spl.src) = true :=
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.slots.hB hPrivMid
          (idx spl.src).isLt (S.slots.hNonDup _ (hNd spl.src))).mp hSW
      have hWrDst : metaIsWritable ms (x.key spl.dst) = true :=
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.slots.hB hPrivMid
          (idx spl.dst).isLt (S.slots.hNonDup _ (hNd spl.dst))).mp hDW
      rw [hBalEq hCleanSrc₁ hCleanSrc₂ hCh.srcSz] at hBalLe
      rw [hBalEq hCleanDst₁ hCleanDst₂ hCh.dstSz] at hNoOv
      refine ⟨(spl.childScope_grants_iff x ⟨pid, ms, sg⟩ pda).mpr ⟨hWrSrc, hWrDst, hAuthOr⟩, ?_⟩
      unfold VerifiedCpiHandler2.splBody VerifiedCpiHandler.ofExcept
      rw [hEv]
      dsimp only
      rw [spl.contract_enabled_token (x := x) hCh.tokKey,
        Contract.splTransfer_enabled, hMidAcctEq hCleanSrc₁ hCleanSrc₂, hMidAcctEq hCleanDst₁ hCleanDst₂]
      have hSrcSz : (x.acct spl.src).data.size = 165 := hCh.srcSz
      have hDstSz : (x.acct spl.dst).data.size = 165 := hCh.dstSz
      refine ⟨hKeyNe hNeSD, UInt64.le_iff_toNat_le.mpr hBalLe, hNoOv, ?_, ?_, by omega, ?_, ?_, by omega⟩
      · simp [SplTransferCall.childScope, metaIsWritable]
      · exact hCh.srcOwn.trans hTokKey.symm
      · simp [SplTransferCall.childScope, metaIsWritable]
      · exact hCh.dstOwn.trans hTokKey.symm
    change h.after v slot res (Query.slotCursor S.slots idx) mid = .ok () t at hRun
    rw [hAfter] at hRun
    change spl.run v res (Query.slotCursor S.slots idx) mid = .ok () t at hRun
    cases hAuth : spl.auth with
    | signer auth =>
      rw [hAuth] at hSpLo
      obtain ⟨_, _, _, _, hBalLe, hNoOv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hSW, hDW, hSig, _, _, _, _, _, _, _, _⟩ :=
        SplTokenSpecs.tokenTransferChecked_general_ok hPol hH
          (by rw [hS]
              simp only [SplAuthKind.minStack] at hSpLo
              omega) (hS.symm ▸ hSpHi)
          hTokLo hTokNW hTokKeyMid hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW hKeySD hDisjSD
          (by simpa [SplTransferCall.send, hAuth, SplTransferCall.authAcct, SplAuthKind.acct, slotCursor] using
            (spl.run_ok_iff.mp hRun).2)
      rcases hSig with ⟨a, hMemA, hKeyEq, hSigA⟩
      rw [TxCommitFrame.transfer_slot_key_eq_authority slots hPreB (a := a)
        (by simpa [slots, SplTransferCall.transferSlots, SplTransferCall.authAcct, SplAuthKind.acct, hAuth] using hMemA)
        (by simpa [slots, SplTransferCall.transferSlots, SplTransferCall.authAcct, SplAuthKind.acct, hAuth] using
          hKeyEq)]
        at hSigA
      have hInSg : x.key spl.authAcct ∈ sg :=
        (SplTokenSpecs.accCallerSigner_iff_mem_signers c ms sg ix pid S.slots.hB hPrivMid
          (idx spl.authAcct).isLt (S.slots.hNonDup _ (hNd spl.authAcct))).mp hSigA
      exact hMkGoal hBalLe hNoOv hSW hDW (Or.inl hInSg)
    | pda auth tag seedAcct bump =>
      rw [hAuth] at hSpLo
      have hSeedK := accPtr_key_bounds (slot_accPtrOk S.slots (hNd seedAcct))
      have hSeedKey : readPubkey mid (AccountView.keyPtr (S.slots.slotPtr (idx seedAcct).val)) = x.key seedAcct :=
        slot_key_mid S.slots (hNd seedAcct) hPreB
      obtain ⟨_, _, _, _, hBalLe, hNoOv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hSW, hDW, hDerPda, _, _, _, _, _, _, _, _⟩ :=
        SplTokenSpecs.tokenTransferCheckedSigned_general_ok hPol hH
          (by rw [hS]
              simp only [SplAuthKind.minStack] at hSpLo
              omega) (hS.symm ▸ hSpHi)
          hTokLo hTokNW hTokKeyMid hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW
          hSeedK.1 hSeedK.2 hKeySD hDisjSD
          (by simpa [SplTransferCall.send, hAuth, SplTransferCall.authAcct, SplAuthKind.acct, slotCursor] using
            (spl.run_ok_iff.mp hRun).2)
      have hAuthOr : x.key spl.authAcct ∈ sg ∨ pda pid (x.key spl.authAcct) := by
        by_cases hMemSg : x.key spl.authAcct ∈ sg
        · exact Or.inl hMemSg
        · refine Or.inr (hPda v (x.key spl.authAcct) ?_)
          have hD := hDerPda fun a ha hEq => by
            rw [TxCommitFrame.transfer_slot_key_eq_authority slots hPreB (a := a)
              (by simpa [slots, SplTransferCall.transferSlots, SplTransferCall.authAcct, SplAuthKind.acct,
                hAuth] using ha)
              (by simpa [slots, SplTransferCall.transferSlots, SplTransferCall.authAcct, SplAuthKind.acct,
                hAuth] using hEq)]
            exact Bool.eq_false_iff.mpr fun hT => hMemSg
              ((SplTokenSpecs.accCallerSigner_iff_mem_signers c ms sg ix pid S.slots.hB hPrivMid
                (idx spl.authAcct).isLt (S.slots.hNonDup _ (hNd spl.authAcct))).mp hT)
          rw [hSeedKey, hC, hCaller, slot_key_mid S.slots (hNd spl.authAcct) hPreB] at hD
          simpa [SplAuthKind.pdaPred, hAuth, SplTransferCall.authAcct, SplAuthKind.acct, x, Query.inputs,
            TxSlotBundle.key, TxSlotBundle.accMeta] using hD
      exact hMkGoal hBalLe hNoOv hSW hDW hAuthOr
  · intro v res fs₁ fs₂ hEv hGr hEn
    change h.eval x slot = .ok (v, res, fs₁, fs₂) at hEv
    have hCh := hChain v res fs₁ fs₂ hEv
    obtain ⟨_, _, hFit₁, _, _, hFit₂⟩ := safe x slot v res fs₁ fs₂ hKeyNeTarget hEv
    obtain ⟨hPreB, hH, hC, hP, hS, hOr, hTx, hBs, hLn⟩ :=
      midState_memStackOr_distinct h.toCpiUpdate2 S.slots idx hNd hWMem hFit₁ hFit₂
    obtain ⟨_, hMidEnc⟩ := run_to_mid_state_distinct h.toCpiUpdate2 safe bound S.slots idx hNd hNeIdx hMem slot time hEv
    have hMidAcctEq : ∀ {k : Fin n}, k ≠ h.first → k ≠ h.second →
        (h.localModel x slot).apply c.acctOrEmpty (x.key k) = x.acct k := fun {k} h1 h2 =>
      midAcct_clean h idx hEv (hKeyNe h1) (hKeyNe h2)
    obtain ⟨hWrSrc, hWrDst, hAuthGr⟩ := (spl.childScope_grants_iff x ⟨pid, ms, sg⟩ pda).mp hGr
    have hEn' : (spl.contract ((h.localModel x slot).apply c.acctOrEmpty) x v res).Enabled
        pda (spl.childScope x) ((h.localModel x slot).apply c.acctOrEmpty) := by
      unfold VerifiedCpiHandler2.splBody VerifiedCpiHandler.ofExcept at hEn
      rw [hEv] at hEn
      exact hEn
    rw [spl.contract_enabled_token (x := x) hCh.tokKey, Contract.splTransfer_enabled,
        hMidAcctEq hCleanSrc₁ hCleanSrc₂, hMidAcctEq hCleanDst₁ hCleanDst₂] at hEn'
    obtain ⟨_, hBalLe, hNoOv, _⟩ := hEn'
    have hAuthSig : match spl.auth with | .signer auth => S.slots.key (idx auth) ∈ sg | .pda _ _ _ _ => True := by
      cases hA : spl.auth with
      | pda _ _ _ _ => trivial
      | signer auth =>
        rw [hA] at hSignerNoPda
        have hEqA : spl.authAcct = auth := by simp [SplTransferCall.authAcct, hA, SplAuthKind.acct]
        rw [hEqA] at hAuthGr
        rcases hAuthGr with hInSg | hPdaF
        · exact hInSg
        · exact absurd hPdaF hSignerNoPda
    have hHandMid : (h.toCpiUpdate2.midState S.slots idx w fs₁ fs₂).cpiHandler = defaultCpiHandler ∨
        (h.toCpiUpdate2.midState S.slots idx w fs₁ fs₂).cpiHandler = token2022CpiHandler := by
      rw [hH]
      exact hHand
    obtain ⟨post, stackUsed, hRun, hPost⟩ := splCall_run_fwd_v1 spl S.slots idx hHandMid hPreB
      (hC.trans hCaller) (hP.trans hPriv) (hOr.trans hOrig) (hTx ▸ hTxOk) (hBs.trans hBaseNone)
      (hLn.symm ▸ hUnlinked) (hS.symm ▸ hSpLo) (hS.symm ▸ hSpHi) hNd hNodupIdx
      (hCleanOf hCleanSrc₁ hCleanSrc₂) (hCleanOf hCleanDst₁ hCleanDst₂) (hCleanOf hCleanMint₁ hCleanMint₂)
      hWrSrc hWrDst hCh (UInt64.le_iff_toNat_le.mp hBalLe) hNoOv (by
        cases hA : spl.auth with
        | pda _ _ _ _ => trivial
        | signer auth =>
          rw [hA] at hAuthSig
          exact hAuthSig)
    have hSrcSz : (S.slots.acct (idx spl.src)).data.size = 165 := hCh.srcSz
    have hDstSz : (S.slots.acct (idx spl.dst)).data.size = 165 := hCh.dstSz
    have hSrcBalMid : splBalance (h.toCpiUpdate2.midState S.slots idx w fs₁ fs₂) (S.slots.slotPtr (idx spl.src).val) =
        ((h.localModel x slot).apply c.acctOrEmpty (S.slots.key (idx spl.src))).splAmount := by
      change _ = ((h.localModel x slot).apply c.acctOrEmpty (x.key spl.src)).splAmount
      rw [hMidAcctEq hCleanSrc₁ hCleanSrc₂]
      exact clean_slot_u64 S.slots (hNd spl.src) (hCleanOf hCleanSrc₁ hCleanSrc₂) hPreB (off := 64) (by omega)
    have hDstBalMid : splBalance (h.toCpiUpdate2.midState S.slots idx w fs₁ fs₂) (S.slots.slotPtr (idx spl.dst).val) =
        ((h.localModel x slot).apply c.acctOrEmpty (S.slots.key (idx spl.dst))).splAmount := by
      change _ = ((h.localModel x slot).apply c.acctOrEmpty (x.key spl.dst)).splAmount
      rw [hMidAcctEq hCleanDst₁ hCleanDst₂]
      exact clean_slot_u64 S.slots (hNd spl.dst) (hCleanOf hCleanDst₁ hCleanDst₂) hPreB (off := 64) (by omega)
    have hWb := CpiWriteback.of_splTransferFwdPost (child := spl.childScope x) S.slots hMidEnc hPreB
      (hNd spl.src) (hNd spl.dst) hNeSDIdx hSrcBalMid hDstBalMid (by omega) (by omega) hPost
    refine ⟨post, ?_, ?_⟩
    · simpa [VerifiedCpiHandler2.toCpiUpdate2, hAfter, splAfter, SplTransferCall.after] using hRun
    · intro q hq k wr nd
      rcases hWb q hq wr nd with hL | hR
      · exact Or.inl hL
      · refine Or.inr (hR.trans ?_)
        unfold VerifiedCpiHandler2.splBody VerifiedCpiHandler.ofExcept
        rw [hEv]
        rfl

/-- Exact enabledness characterization of `h.splModel` for `VerifiedCpiHandler2` with `SafeDistinct`. -/
def SplModelPred {ι α β : Type} {len : UInt64} (h : VerifiedCpiHandler2 ι len α β)
    (spl : SplTransferCall ι α β) (x : Query.Inputs ι) (slot : UInt64)
    (s : Scope) (pda : Pubkey → Pubkey → Prop) : Prop :=
  ∃ v res fs₁ fs₂,
    h.eval x slot = .ok (v, res, fs₁, fs₂) ∧
    metaIsWritable s.metas (x.key spl.src) = true ∧
    metaIsWritable s.metas (x.key spl.dst) = true ∧
    (x.key spl.authAcct ∈ s.signers ∨ pda s.program (x.key spl.authAcct)) ∧
    spl.amount v res ≤ (x.acct spl.src).splAmount ∧
    (x.acct spl.dst).splAmount.toNat + (spl.amount v res).toNat < 2 ^ 64

/-- **THEOREM (`verifiedCpiHandler2_spl_iff`, Items #22 + #24)**:
    One-call **iff promise** for ANY `VerifiedCpiHandler2` executing a classic SPL Token v1 transfer
    (deposit `.signer` OR PDA-signed withdraw `.pda`) using parse-level `SafeDistinct`:
    `(succeeded ↔ eval.isOk ∧ writable ∧ auth ∧ amt ≤ srcBal ∧ dstBal + amt < 2^64)` PLUS exact
    rollback on failure and exact post-state commit on success! -/
theorem verifiedCpiHandler2_spl_iff {n : Nat} {α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (h : VerifiedCpiHandler2 (Fin n) len α β) (spl : SplTransferCall (Fin n) α β)
    (hAfter : h.after = splAfter spl)
    (safe : SafeDistinct h.toCpiUpdate2) (bound : h.toCpiUpdate2.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) {st : SvmState}
    (hMem : st.mem = S.slots.sPre.mem) (dupErr slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {w : SvmState} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = defaultCpiHandler ∨ w.cpiHandler = token2022CpiHandler)
    (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hOrig : w.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens)
    (hTxOk : w.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : w.cpiBaselineMem = none)
    (hUnlinked : pubkeyToBytes splTokenProgId ∉ w.linkedCalleeProgs)
    (hSpLo : spl.auth.minStack + 1 ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNeTarget : h.first ≠ h.second)
    (hNodup4 : ([spl.src, spl.mint, spl.dst, spl.authAcct] : List (Fin n)).Nodup)
    (hCleanSrc₁ : spl.src ≠ h.first) (hCleanSrc₂ : spl.src ≠ h.second)
    (hCleanDst₁ : spl.dst ≠ h.first) (hCleanDst₂ : spl.dst ≠ h.second)
    (hCleanMint₁ : spl.mint ≠ h.first) (hCleanMint₂ : spl.mint ≠ h.second)
    (hPda : ∀ a k, spl.auth.pdaPred (Query.inputs c ms sg ix pid (prefixIndex n hLen)) a pid k → pda pid k)
    (hSignerNoPda : match spl.auth with
      | .signer auth => ¬ pda pid (S.slots.key (prefixIndex n hLen auth))
      | .pda _ _ _ _ => True)
    (hChain : ∀ v res fs₁ fs₂,
      h.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot = .ok (v, res, fs₁, fs₂) →
      SplChainPreV1 spl (Query.inputs c ms sg ix pid (prefixIndex n hLen)) v pid) :
    let idx := prefixIndex n hLen
    let x := Query.inputs c ms sg ix pid idx
    let s : Scope := ⟨pid, ms, sg⟩
    let r := h.entry clock dupErr ACC_MEM_LO st
    let P := SplModelPred h spl x slot s pda
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (h.splModel spl x slot c.acctOrEmpty).commit s c) := by
  let idx := prefixIndex n hLen
  let x := Query.inputs c ms sg ix pid idx
  let s : Scope := ⟨pid, ms, sg⟩
  have hVal := verifiedCpiHandler2_spl_validates h spl hAfter safe bound S hMem dupErr slot hLen time
    hHand hCaller hPriv hOrig hTxOk hBaseNone hUnlinked hSpLo hSpHi hNeTarget hNodup4
    hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ hCleanMint₁ hCleanMint₂ hPda hSignerNoPda hChain
  have hOut := outcome_of_validates hVal
  have hNd : ∀ j : Fin n, S.slots.nonDup (idx j) = true := fun j => S.full _ j.isLt
  have hKeyNe : ∀ {k₁ k₂ : Fin n}, k₁ ≠ k₂ → x.key k₁ ≠ x.key k₂ := fun hNe =>
    S.slots.key_ne (fun hEq => hNe (prefixIdx_inj hEq)) (hNd _) (hNd _)
  have hNeSD : spl.src ≠ spl.dst := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hNodup4
    exact hNodup4.1.2.1
  have hEx : Exact (h.splModel spl x slot c.acctOrEmpty) (SplModelPred h spl x slot s pda) pda s c.acctOrEmpty := by
    unfold Exact VerifiedCpiHandler2.splModel VerifiedCpiHandler2.cpiModel
    simp only [Contract.Enabled]
    have hLocEn := localModel_enabled_distinct (pda := pda) h.toCpiUpdate2 safe idx slot (hKeyNe hNeTarget)
    dsimp only at hLocEn
    change ((h.toCpiUpdate2.localModel x slot).Enabled pda s c.acctOrEmpty ∧ _) ↔ _
    rw [hLocEn, spl.childScope_grants_iff x s pda]
    constructor
    · rintro ⟨⟨⟨v, res, fs₁, fs₂⟩, hEv⟩, ⟨hWrS, hWrD, hAu⟩, hBody⟩
      change h.eval x slot = .ok (v, res, fs₁, fs₂) at hEv
      have hCh := hChain v res fs₁ fs₂ hEv
      have hMidAcctEq : ∀ {k : Fin n}, k ≠ h.first → k ≠ h.second →
          (h.localModel x slot).apply c.acctOrEmpty (x.key k) = x.acct k := fun {k} h1 h2 =>
        midAcct_clean h idx hEv (hKeyNe h1) (hKeyNe h2)
      have hEn' : (spl.contract ((h.localModel x slot).apply c.acctOrEmpty) x v res).Enabled
          pda (spl.childScope x) ((h.localModel x slot).apply c.acctOrEmpty) := by
        unfold VerifiedCpiHandler2.splBody VerifiedCpiHandler.ofExcept at hBody
        rw [hEv] at hBody
        exact hBody
      rw [spl.contract_enabled_token (x := x) hCh.tokKey, Contract.splTransfer_enabled,
          hMidAcctEq hCleanSrc₁ hCleanSrc₂, hMidAcctEq hCleanDst₁ hCleanDst₂] at hEn'
      exact ⟨v, res, fs₁, fs₂, hEv, hWrS, hWrD, hAu, hEn'.2.1, hEn'.2.2.1⟩
    · rintro ⟨v, res, fs₁, fs₂, hEv, hWrS, hWrD, hAu, hBalLe, hNoOv⟩
      have hCh := hChain v res fs₁ fs₂ hEv
      have hMidAcctEq : ∀ {k : Fin n}, k ≠ h.first → k ≠ h.second →
          (h.localModel x slot).apply c.acctOrEmpty (x.key k) = x.acct k := fun {k} h1 h2 =>
        midAcct_clean h idx hEv (hKeyNe h1) (hKeyNe h2)
      refine ⟨⟨(v, res, fs₁, fs₂), hEv⟩, ⟨hWrS, hWrD, hAu⟩, ?_⟩
      unfold VerifiedCpiHandler2.splBody VerifiedCpiHandler.ofExcept
      rw [hEv]
      dsimp only
      rw [spl.contract_enabled_token (x := x) hCh.tokKey,
        Contract.splTransfer_enabled, hMidAcctEq hCleanSrc₁ hCleanSrc₂, hMidAcctEq hCleanDst₁ hCleanDst₂]
      have hSrcSz : (x.acct spl.src).data.size = 165 := hCh.srcSz
      have hDstSz : (x.acct spl.dst).data.size = 165 := hCh.dstSz
      refine ⟨hKeyNe hNeSD, hBalLe, hNoOv, ?_, ?_, by omega, ?_, ?_, by omega⟩
      · simp [SplTransferCall.childScope, metaIsWritable]
      · exact hCh.srcOwn.trans hCh.tokKey.symm
      · simp [SplTransferCall.childScope, metaIsWritable]
      · exact hCh.dstOwn.trans hCh.tokKey.symm
  exact Exact.outcome_iff hEx hOut

/-- **THEOREM (`verifiedCpiEffect_spl_iff`, Items #22 + #24)**:
    One-call **iff promise** for `VerifiedCpiEffectHandler` with `h.effect = .splTransfer spl`
    (classic SPL Token v1, deposit `.signer` OR PDA-signed withdraw `.pda`). -/
theorem verifiedCpiEffect_spl_iff {n : Nat} {α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (h : VerifiedCpiEffectHandler (Fin n) len α β) (spl : SplTransferCall (Fin n) α β)
    (hEff : h.effect = .splTransfer spl)
    (safe : SafeDistinct h.toCpiUpdate2) (bound : h.toCpiUpdate2.Bounded)
    (S : StrictInput.Prefix n c ms sg ix pid) {st : SvmState}
    (hMem : st.mem = S.slots.sPre.mem) (dupErr slot : UInt64) (hLen : n ≤ ms.length)
    {clock : SolanaM UInt64} {w : SvmState} {pda : Pubkey → Pubkey → Prop}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = defaultCpiHandler ∨ w.cpiHandler = token2022CpiHandler)
    (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hOrig : w.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens)
    (hTxOk : w.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hBaseNone : w.cpiBaselineMem = none)
    (hUnlinked : pubkeyToBytes splTokenProgId ∉ w.linkedCalleeProgs)
    (hSpLo : spl.auth.minStack + 1 ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNeTarget : h.first ≠ h.second)
    (hNodup4 : ([spl.src, spl.mint, spl.dst, spl.authAcct] : List (Fin n)).Nodup)
    (hCleanSrc₁ : spl.src ≠ h.first) (hCleanSrc₂ : spl.src ≠ h.second)
    (hCleanDst₁ : spl.dst ≠ h.first) (hCleanDst₂ : spl.dst ≠ h.second)
    (hCleanMint₁ : spl.mint ≠ h.first) (hCleanMint₂ : spl.mint ≠ h.second)
    (hPda : ∀ a k, spl.auth.pdaPred (Query.inputs c ms sg ix pid (prefixIndex n hLen)) a pid k → pda pid k)
    (hSignerNoPda : match spl.auth with
      | .signer auth => ¬ pda pid (S.slots.key (prefixIndex n hLen auth))
      | .pda _ _ _ _ => True)
    (hChain : ∀ v res fs₁ fs₂,
      h.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot = .ok (v, res, fs₁, fs₂) →
      SplChainPreV1 spl (Query.inputs c ms sg ix pid (prefixIndex n hLen)) v pid) :
    let idx := prefixIndex n hLen
    let x := Query.inputs c ms sg ix pid idx
    let s : Scope := ⟨pid, ms, sg⟩
    let r := h.entry clock dupErr ACC_MEM_LO st
    let P := SplModelPred h.toCpiHandler spl x slot s pda
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (h.model x slot c.acctOrEmpty).commit s c) := by
  have hMod : h.model (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot c.acctOrEmpty =
      h.toCpiHandler.splModel spl (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot c.acctOrEmpty := by
    simp [VerifiedCpiEffectHandler.model, hEff]
  have hAfter : h.toCpiHandler.after = splAfter spl := by
    simp [VerifiedCpiEffectHandler.toCpiHandler, hEff, CpiEffect.toAfter, splAfter]
  have hRes := verifiedCpiHandler2_spl_iff h.toCpiHandler spl hAfter safe bound S hMem dupErr slot hLen
    time hHand hCaller hPriv hOrig hTxOk hBaseNone hUnlinked hSpLo hSpHi hNeTarget hNodup4
    hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ hCleanMint₁ hCleanMint₂ hPda hSignerNoPda hChain
  simpa only [hMod, VerifiedCpiEffectHandler.entry] using hRes

/-- **THEOREM (`verifiedCpiEffect_spl2022_iff`, Items #22 + #24)**:
    One-call **iff promise** for `VerifiedCpiEffectHandler` with `h.effect = .splTransfer2022 spl allowKyc`
    over 165B base OR 170B `ImmutableOwner` ATAs and 82B base Token-2022 mints under `token2022CpiHandler`
    (deposit `.signer` OR PDA-signed withdraw `.pda`, using parse-level `SafeDistinct`):
    - `(succeeded ↔ eval.isOk ∧ writable ∧ auth ∧ amt ≤ srcBal ∧ dstBal + amt < 2^64)`
    - exact rollback on failure, exact post-state commit on success (preserving TLV bytes `165..169`!). -/
theorem verifiedCpiEffect_spl2022_iff {n : Nat} {α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (h : VerifiedCpiEffectHandler (Fin n) len α β) (spl : SplTransferCall (Fin n) α β) (allowKyc : Bool)
    (hEff : h.effect = .splTransfer2022 spl allowKyc)
    (safe : SafeDistinct h.toCpiUpdate2) (bound : h.toCpiUpdate2.Bounded)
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
    (hUnlinked : pubkeyToBytes splToken2022ProgId ∉ w.linkedCalleeProgs)
    (hSpLo : spl.auth.minStack + 1 ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNeTarget : h.first ≠ h.second)
    (hNodup5 : ([spl.tokProg, spl.src, spl.mint, spl.dst, spl.authAcct] : List (Fin n)).Nodup)
    (hCleanSrc₁ : spl.src ≠ h.first) (hCleanSrc₂ : spl.src ≠ h.second)
    (hCleanDst₁ : spl.dst ≠ h.first) (hCleanDst₂ : spl.dst ≠ h.second)
    (hCleanMint₁ : spl.mint ≠ h.first) (hCleanMint₂ : spl.mint ≠ h.second)
    (hPda : ∀ a k, spl.auth.pdaPred (Query.inputs c ms sg ix pid (prefixIndex n hLen)) a pid k → pda pid k)
    (hSignerNoPda : match spl.auth with
      | .signer auth => ¬ pda pid (S.slots.key (prefixIndex n hLen auth))
      | .pda _ _ _ _ => True)
    (hChain : ∀ v res fs₁ fs₂,
      h.eval (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot = .ok (v, res, fs₁, fs₂) →
      SplChainPre2022 spl allowKyc (Query.inputs c ms sg ix pid (prefixIndex n hLen)) v pid)
    (hProg : spl.programs.allows splToken2022ProgId = true := by rfl) :
    let idx := prefixIndex n hLen
    let x := Query.inputs c ms sg ix pid idx
    let s : Scope := ⟨pid, ms, sg⟩
    let r := h.entry clock dupErr ACC_MEM_LO st
    let P := SplModelPred h.toCpiHandler spl x slot s pda
    (Contract.succeeded r = true ↔ P) ∧
    (Contract.succeeded r = false ↔ ¬ P) ∧
    (¬ P → (commitStep c s r).accts = c.accts) ∧
    (P → (commitStep c s r).accts = (h.model x slot c.acctOrEmpty).commit s c) := by
  let idx := prefixIndex n hLen
  let x := Query.inputs c ms sg ix pid idx
  let s : Scope := ⟨pid, ms, sg⟩
  have hNd : ∀ j : Fin n, S.slots.nonDup (idx j) = true := fun j => S.full _ j.isLt
  have hNeIdx : idx h.first ≠ idx h.second := fun hEq => hNeTarget (prefixIdx_inj hEq)
  have hKeyNe : ∀ {k₁ k₂ : Fin n}, k₁ ≠ k₂ → x.key k₁ ≠ x.key k₂ := fun hNe =>
    S.slots.key_ne (fun hEq => hNe (prefixIdx_inj hEq)) (hNd _) (hNd _)
  have hNodupIdx5 : [idx spl.tokProg, idx spl.src, idx spl.mint, idx spl.dst, idx spl.authAcct].Nodup := by
    change ([spl.tokProg, spl.src, spl.mint, spl.dst, spl.authAcct].map idx).Nodup
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ hNodup5
    intro a b _ _ hNe hEq
    exact hNe (prefixIdx_inj hEq)
  have hNeSD : spl.src ≠ spl.dst := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hNodup5
    exact hNodup5.2.1.2.1
  have hNeSDIdx : idx spl.src ≠ idx spl.dst := fun hEq => hNeSD (prefixIdx_inj hEq)
  have hWMem : MemStackOr S.slots.sPre w (fun _ => False) := fun z hz => (time.mem z hz).trans (congrFun hMem z)
  have hCleanOf : ∀ {k : Fin n}, k ≠ h.first → k ≠ h.second → idx k ∉ [idx h.first, idx h.second] :=
    fun h1 h2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (hEq | hEq)
      · exact h1 (prefixIdx_inj hEq)
      · exact h2 (prefixIdx_inj hEq)
  have hMidAcctOf : ∀ {v res fs₁ fs₂}, h.eval x slot = .ok (v, res, fs₁, fs₂) →
      ∀ {k : Fin n}, k ≠ h.first → k ≠ h.second →
        (h.localModel x slot).apply c.acctOrEmpty (x.key k) = x.acct k := fun {v res fs₁ fs₂} hEv {k} h1 h2 =>
    midAcct_clean h.toCpiHandler idx hEv (hKeyNe h1) (hKeyNe h2)
  have hOk22True : ∀ {v res fs₁ fs₂}, h.eval x slot = .ok (v, res, fs₁, fs₂) →
      let midDb := (h.localModel x slot).apply c.acctOrEmpty
      (tokAcct2022BytesOk (midDb (x.key spl.src)) (x.key spl.tokProg) &&
        tokAcct2022BytesOk (midDb (x.key spl.dst)) (x.key spl.tokProg) &&
        mint2022BytesOk (midDb (x.key spl.mint)) (x.key spl.tokProg) (spl.decimals v) allowKyc) = true :=
    fun hEv => by
      have hCh := hChain _ _ _ _ hEv
      dsimp only
      rw [hMidAcctOf hEv hCleanSrc₁ hCleanSrc₂, hMidAcctOf hEv hCleanDst₁ hCleanDst₂,
          hMidAcctOf hEv hCleanMint₁ hCleanMint₂, hCh.tokKey,
          hCh.srcLayout.tokAcctBytesOk hCh.srcOwn, hCh.dstLayout.tokAcctBytesOk hCh.dstOwn]
      have hM := hCh.mintBytesOk
      rw [hCh.tokKey] at hM
      rw [hM]
      rfl
  have hRoute : h.entry clock dupErr ACC_MEM_LO st = h.toCpiUpdate2.run clock (Query.slotCursor S.slots idx) st := by
    dsimp only [VerifiedCpiEffectHandler.entry, VerifiedCpiHandler2.entry, VerifiedCpiHandler2.run]
    rw [bind_step_eq (parsePrefixStrict_valid_mem n dupErr S.slots hLen hNd hMem)]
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
  have hVal : (h.model x slot c.acctOrEmpty).Validates pda s c (h.entry clock dupErr ACC_MEM_LO st) := by
    rw [hModEq]
    refine verify_cpi_state_distinct h.toCpiUpdate2 safe bound S.slots idx hNd hNeIdx hMem slot time hRoute ?_ ?_
    · intro v res fs₁ fs₂ t hEv hRun
      change h.eval x slot = .ok (v, res, fs₁, fs₂) at hEv
      have hCh := hChain v res fs₁ fs₂ hEv
      have hRun22 : CpiEffect.runSplTransfer2022 spl allowKyc v res (Query.slotCursor S.slots idx)
          (h.toCpiUpdate2.midState S.slots idx w fs₁ fs₂) = .ok () t := by
        simpa [VerifiedCpiEffectHandler.toCpiUpdate2, VerifiedCpiEffectHandler.toCpiHandler,
          VerifiedCpiHandler2.toCpiUpdate2, hEff, CpiEffect.toAfter] using hRun
      obtain ⟨_, _, hFit₁, _, _, hFit₂⟩ := safe x slot v res fs₁ fs₂ (hKeyNe hNeTarget) hEv
      obtain ⟨hPreB, hH, _, hP, hS, _, _, _, _⟩ :=
        midState_memStackOr_distinct h.toCpiUpdate2 S.slots idx hNd hWMem hFit₁ hFit₂
      obtain ⟨hWrS, hWrD, hAu, hBalLe, hNoOv⟩ := splCall_run2022_back_req spl allowKyc S.slots idx
        (hH.trans hHand) hPreB (hP.trans hPriv) (hS.symm ▸ hSpLo) (hS.symm ▸ hSpHi) hNd hNeSDIdx
        (hCleanOf hCleanSrc₁ hCleanSrc₂) (hCleanOf hCleanDst₁ hCleanDst₂) hCh hPda hRun22
      refine ⟨(spl.childScope_grants_iff x s pda).mpr ⟨hWrS, hWrD, hAu⟩, ?_⟩
      unfold body22 VerifiedCpiHandler.ofExcept guardContract
      rw [hEv]
      dsimp only
      rw [hOk22True hEv]
      simp only [Contract.Enabled, true_and]
      change (spl.contract ((h.localModel x slot).apply c.acctOrEmpty) x v res).Enabled
        pda (spl.childScope x) ((h.localModel x slot).apply c.acctOrEmpty)
      rw [spl.contract_enabled_of (x := x) (TokenPrograms.allows_either hProg (Or.inr hCh.tokKey)),
        Contract.splTransfer_enabled, hMidAcctOf hEv hCleanSrc₁ hCleanSrc₂, hMidAcctOf hEv hCleanDst₁ hCleanDst₂]
      have hSrcGe : 165 ≤ (x.acct spl.src).data.size := hCh.srcLayout.size_ge_165
      have hDstGe : 165 ≤ (x.acct spl.dst).data.size := hCh.dstLayout.size_ge_165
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
        midState_memStackOr_distinct h.toCpiUpdate2 S.slots idx hNd hWMem hFit₁ hFit₂
      obtain ⟨_, hMidEnc⟩ :=
        run_to_mid_state_distinct h.toCpiUpdate2 safe bound S.slots idx hNd hNeIdx hMem slot time hEv
      obtain ⟨hWrS, hWrD, hAuthGr⟩ := (spl.childScope_grants_iff x s pda).mp hGr
      have hEn' : (spl.contract ((h.localModel x slot).apply c.acctOrEmpty) x v res).Enabled
          pda (spl.childScope x) ((h.localModel x slot).apply c.acctOrEmpty) := by
        unfold body22 VerifiedCpiHandler.ofExcept guardContract at hEn
        rw [hEv] at hEn
        exact hEn.2
      rw [spl.contract_enabled_of (x := x) (TokenPrograms.allows_either hProg (Or.inr hCh.tokKey)),
        Contract.splTransfer_enabled,
          hMidAcctOf hEv hCleanSrc₁ hCleanSrc₂, hMidAcctOf hEv hCleanDst₁ hCleanDst₂] at hEn'
      obtain ⟨_, hBalLe, hNoOv, _⟩ := hEn'
      have hAuthSig : match spl.auth with | .signer auth => S.slots.key (idx auth) ∈ sg | .pda _ _ _ _ => True := by
        cases hA : spl.auth with
        | pda _ _ _ _ => trivial
        | signer auth =>
          rw [hA] at hSignerNoPda
          have hEqA : spl.authAcct = auth := by simp [SplTransferCall.authAcct, hA, SplAuthKind.acct]
          rw [hEqA] at hAuthGr
          rcases hAuthGr with hInSg | hPdaF
          · exact hInSg
          · exact absurd hPdaF hSignerNoPda
      obtain ⟨post, stackUsed, hRun22, hPost⟩ := splCall_run_fwd_2022 spl allowKyc S.slots idx
        (hH.trans hHand) hPreB (hC.trans hCaller) (hP.trans hPriv) (hOr.trans hOrig) (hTx ▸ hTxOk)
        (hBs.trans hBaseNone) (hLn.symm ▸ hUnlinked) (hS.symm ▸ hSpLo) (hS.symm ▸ hSpHi) hNd hNodupIdx5
        (hCleanOf hCleanSrc₁ hCleanSrc₂) (hCleanOf hCleanDst₁ hCleanDst₂) (hCleanOf hCleanMint₁ hCleanMint₂)
        hWrS hWrD hCh (UInt64.le_iff_toNat_le.mp hBalLe) hNoOv (by
          cases hA : spl.auth with
          | pda _ _ _ _ => trivial
          | signer auth =>
            rw [hA] at hAuthSig
            exact hAuthSig) hProg
      have hSrcSzGe : 165 ≤ (S.slots.acct (idx spl.src)).data.size := hCh.srcLayout.size_ge_165
      have hDstSzGe : 165 ≤ (S.slots.acct (idx spl.dst)).data.size := hCh.dstLayout.size_ge_165
      have hSrcBalMid : splBalance (h.toCpiUpdate2.midState S.slots idx w fs₁ fs₂) (S.slots.slotPtr (idx spl.src).val) =
          ((h.localModel x slot).apply c.acctOrEmpty (S.slots.key (idx spl.src))).splAmount := by
        change _ = ((h.localModel x slot).apply c.acctOrEmpty (x.key spl.src)).splAmount
        rw [hMidAcctOf hEv hCleanSrc₁ hCleanSrc₂]
        exact clean_slot_u64 S.slots (hNd spl.src) (hCleanOf hCleanSrc₁ hCleanSrc₂) hPreB (off := 64) (by omega)
      have hDstBalMid : splBalance (h.toCpiUpdate2.midState S.slots idx w fs₁ fs₂) (S.slots.slotPtr (idx spl.dst).val) =
          ((h.localModel x slot).apply c.acctOrEmpty (S.slots.key (idx spl.dst))).splAmount := by
        change _ = ((h.localModel x slot).apply c.acctOrEmpty (x.key spl.dst)).splAmount
        rw [hMidAcctOf hEv hCleanDst₁ hCleanDst₂]
        exact clean_slot_u64 S.slots (hNd spl.dst) (hCleanOf hCleanDst₁ hCleanDst₂) hPreB (off := 64) (by omega)
      have hWb := CpiWriteback.of_splTransferFwdPost (child := spl.childScope x) S.slots hMidEnc hPreB
        (hNd spl.src) (hNd spl.dst) hNeSDIdx hSrcBalMid hDstBalMid (by omega) (by omega) hPost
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
  have hEx :
      Exact (h.model x slot c.acctOrEmpty) (SplModelPred h.toCpiHandler spl x slot s pda) pda s c.acctOrEmpty := by
    rw [hModEq]
    unfold Exact
    simp only [Contract.Enabled]
    have hLocEn := localModel_enabled_distinct (pda := pda) h.toCpiUpdate2 safe idx slot (hKeyNe hNeTarget)
    dsimp only at hLocEn
    rw [hLocEn, spl.childScope_grants_iff x s pda]
    constructor
    · rintro ⟨⟨⟨v, res, fs₁, fs₂⟩, hEv⟩, ⟨hWrS, hWrD, hAu⟩, hBody⟩
      change h.eval x slot = .ok (v, res, fs₁, fs₂) at hEv
      have hCh := hChain v res fs₁ fs₂ hEv
      have hEn' : (spl.contract ((h.localModel x slot).apply c.acctOrEmpty) x v res).Enabled
          pda (spl.childScope x) ((h.localModel x slot).apply c.acctOrEmpty) := by
        unfold body22 VerifiedCpiHandler.ofExcept guardContract at hBody
        rw [hEv] at hBody
        exact hBody.2
      rw [spl.contract_enabled_of (x := x) (TokenPrograms.allows_either hProg (Or.inr hCh.tokKey)),
        Contract.splTransfer_enabled,
          hMidAcctOf hEv hCleanSrc₁ hCleanSrc₂, hMidAcctOf hEv hCleanDst₁ hCleanDst₂] at hEn'
      exact ⟨v, res, fs₁, fs₂, hEv, hWrS, hWrD, hAu, hEn'.2.1, hEn'.2.2.1⟩
    · rintro ⟨v, res, fs₁, fs₂, hEv, hWrS, hWrD, hAu, hBalLe, hNoOv⟩
      change h.eval x slot = .ok (v, res, fs₁, fs₂) at hEv
      have hCh := hChain v res fs₁ fs₂ hEv
      refine ⟨⟨(v, res, fs₁, fs₂), hEv⟩, ⟨hWrS, hWrD, hAu⟩, ?_⟩
      unfold body22 VerifiedCpiHandler.ofExcept guardContract
      rw [hEv]
      dsimp only
      rw [hOk22True hEv]
      simp only [Contract.Enabled, true_and]
      change (spl.contract ((h.localModel x slot).apply c.acctOrEmpty) x v res).Enabled
        pda (spl.childScope x) ((h.localModel x slot).apply c.acctOrEmpty)
      rw [spl.contract_enabled_of (x := x) (TokenPrograms.allows_either hProg (Or.inr hCh.tokKey)),
        Contract.splTransfer_enabled, hMidAcctOf hEv hCleanSrc₁ hCleanSrc₂, hMidAcctOf hEv hCleanDst₁ hCleanDst₂]
      have hSrcGe : 165 ≤ (x.acct spl.src).data.size := hCh.srcLayout.size_ge_165
      have hDstGe : 165 ≤ (x.acct spl.dst).data.size := hCh.dstLayout.size_ge_165
      refine ⟨hKeyNe hNeSD, hBalLe, hNoOv, ?_, ?_, by omega, ?_, ?_, by omega⟩
      · simp [SplTransferCall.childScope, metaIsWritable]
      · exact hCh.srcOwn.trans hCh.tokKey.symm
      · simp [SplTransferCall.childScope, metaIsWritable]
      · exact hCh.dstOwn.trans hCh.tokKey.symm
  exact Exact.outcome_iff hEx (outcome_of_validates hVal)

end LeanSVM.Verify.DslSplForward
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslSplForward."
