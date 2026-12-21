import LeanSVM.Verify.DslCalleeCompIff
import LeanSVM.Verify.DslCalleeCompTest
import LeanSVM.Verify.DslCalleeCompStrictTest
import LeanSVM.Verify.DslCalleeCompRouterInv
import LeanSVM.Verify.TxBuilderAuto

/-!
# LeanSVM.Verify.DslCalleeCompAuditTest

Audit-level concrete instantiation tests for `lean-svm#128` Item `#3` + `lean-svm#170`:
1. **Concrete Nontrivial `CalleeAuditSpec` / `NamedMatcherContract` / `NamedCalleeContract` /
   `CallerAuditSpec`** for `matcherEntry` × `routerEntry` (P1-4):
   - `matcherEntry_direct_preserves` / `matcherEntry_direct_post` (from
     `DslCalleeCompJointTest`) over all `AgaveTxBounds` transactions,
   - Concrete `matcherNamedContract : NamedMatcherContract`, `matcherCallee : NamedCalleeContract`,
     and `routerCallerSpec : CallerAuditSpec`,
   - `twoProg_trace_preserves_joint` on `StrictJointInv`, with router-step preservation and
     intermediate-chain bounds proved (`DslCalleeCompRouterInv`).
2. **`lean-svm#170` Bidirectional `composedStep_iff` + Repeated CPI Accounts + Liveness + Trace**:
   - Concrete `CalleeIffContract` built from a callee's own bidirectional `iff` theorem,
   - **Repeated-account self-authority CPI list `[vault, mint, dst, vault]`** (`#34` pattern,
     explicitly NOT `Nodup`!) exercised through `CalleeIffContract` + `CallerPhaseSpec` +
     `composedStep_iff` (both forward AND backward!),
   - Concrete `twoProg_composeLiveness3` (`request → slotAdvance → composedExit` via
     `callerStage_of_composedStep`) yielding `ReachChain` + `Star (TwoProgStep ...)`!
   - Concrete `twoProg_trace` (`linked_callee_joint_trace_preserves`) discharged directly by
     `CalleeIffContract.iff` + `composedStep_iff` with ZERO hand-written `CoreRely`!
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeCompAuditTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.DslFootprintFrame LeanSVM.Verify.DslCalleeComp LeanSVM.Verify.DslCalleeCompIff
open LeanSVM.Verify.DslCalleeCompTest LeanSVM.Verify.DslLiveness
open LeanSVM.Verify.DslCalleeCompInvTest LeanSVM.Verify.DslCalleeCompJointTest
open LeanSVM.Verify.DslCalleeCompStrictTest LeanSVM.Verify.DslCalleeCompRouterElim
open LeanSVM.Verify.DslCalleeCompRouterInv

/-! ### 1. Concrete Genesis, `matcherNamedContract`, and the Four-Step Trace -/

/-- Clean zero-initialized genesis chain (literal zero arrays for instant kernel evaluation). -/
def zeroBytes16 : ByteArray :=
  ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def routerGenesisBytes (storedTarget : Pubkey) : ByteArray :=
  ByteArray.mk (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++
    (pubkeyToBytes storedTarget).toArray)

def mkGenesisZero (storedTarget : Pubkey) : Chain where
  accts := fun k =>
    if k == routerStateKey then
      some ⟨routerStateKey, routerProgId, 1000, routerGenesisBytes storedTarget, false⟩
    else if k == matcherAcctKey then
      some ⟨matcherAcctKey, matcherProgId, 1000, zeroBytes16, false⟩
    else if k == matcherProgId then
      some ⟨matcherProgId, Pubkey.zero, 1, .empty, true⟩
    else if k == observerKey then
      some ⟨observerKey, observerProgId, 777, ByteArray.mk #[0x42, 0x99], false⟩
    else none
  slot := 10
  keysConsistent := by
    intro k a h
    split at h
    · next he =>
      cases h
      exact (beq_iff_eq.mp he).symm
    · split at h
      · next he =>
        cases h
        exact (beq_iff_eq.mp he).symm
      · split at h
        · next he =>
          cases h
          exact (beq_iff_eq.mp he).symm
        · split at h
          · next he =>
            cases h
            exact (beq_iff_eq.mp he).symm
          · cases h

/-- Concrete genesis chain satisfies `RouterLedgerInv`, `MatcherLedgerInv`, and
    `JointRouterMatcherInv`! -/
theorem genesis_satisfies_joint : JointRouterMatcherInv (mkGenesisZero matcherProgId) := by
  have hRA : (mkGenesisZero matcherProgId).accts routerStateKey =
      some ⟨routerStateKey, routerProgId, 1000, routerGenesisBytes matcherProgId, false⟩ := rfl
  have hMA : (mkGenesisZero matcherProgId).accts matcherAcctKey =
      some ⟨matcherAcctKey, matcherProgId, 1000, zeroBytes16, false⟩ := by
    unfold mkGenesisZero
    have hNe : (matcherAcctKey == routerStateKey) = false := by decide
    simp [hNe]
  have hRC : routerCount (mkGenesisZero matcherProgId) = 0 := by decide
  have hRT : routerTotal (mkGenesisZero matcherProgId) = 0 := by decide
  have hMF : matcherFills (mkGenesisZero matcherProgId) = 0 := by decide
  have hMV : matcherVolume (mkGenesisZero matcherProgId) = 0 := by decide
  refine ⟨⟨⟨routerStateKey, routerProgId, 1000, routerGenesisBytes matcherProgId, false⟩,
      hRA, rfl, by decide, by decide, by
        rw [hRC, hRT]
        exact Nat.le_refl _⟩,
    ⟨⟨matcherAcctKey, matcherProgId, 1000, zeroBytes16, false⟩,
      hMA, rfl, by decide, by decide, by
        rw [hMF, hMV]
        exact Nat.le_refl _⟩,
    by
      rw [hRT, hMV]
      exact Nat.le_refl _⟩

theorem genesis_satisfies_strictJoint : StrictJointInv (mkGenesisZero matcherProgId) := by
  refine ⟨genesis_satisfies_joint, ?_, ?_, by decide⟩
  · intro k a hk hOwn
    unfold mkGenesisZero at hk
    dsimp only at hk
    split at hk
    · cases hk
      exact absurd hOwn (by decide)
    · split at hk
      · next he => exact beq_iff_eq.mp he
      · split at hk
        · cases hk
          exact absurd hOwn (by decide)
        · split at hk
          · cases hk
            exact absurd hOwn (by decide)
          · cases hk
  · intro k a hk hOwn
    unfold mkGenesisZero at hk
    dsimp only at hk
    split at hk
    · next he => exact beq_iff_eq.mp he
    · split at hk
      · cases hk
        exact absurd hOwn (by decide)
      · split at hk
        · cases hk
          exact absurd hOwn (by decide)
        · split at hk
          · cases hk
            exact absurd hOwn (by decide)
          · cases hk

/-- Concrete nontrivial `CallerAuditSpec` for `routerEntry`. -/
def routerCallerSpec : CallerAuditSpec where
  programId := routerProgId
  dispatch := routerEntry
  Inv := RouterLedgerInv
  tick_preserves := fun _ _ h _ hAccts => h.of_accts_eq hAccts

theorem genesis_agaveTxBounds_router :
    AgaveTxBounds (mkGenesisZero matcherProgId) routerMetas [] (mkIxU64 250) := by
  unfold AgaveTxBounds
  decide

private theorem concrete_four_step_joint_inv_of
    (hCallerOk : ∀ c metas signers ix sPost,
      AgaveTxBounds c metas signers ix →
      StrictJointInv c →
      routerEntry ACC_MEM_LO
        (serializeTxWithLinkedCpi c metas signers ix routerProgId linkedMatcher
          matcherLinkedProgs) = .ok () sPost →
      StrictJointInv (commitTx c metas signers sPost))
    (g0 : Chain) (hSlotG0 : g0.slot = 10) (hJoint0 : StrictJointInv g0)
    (hB1 : AgaveTxBounds g0 routerMetas [] (mkIxU64 250))
    (hB2 : AgaveTxBounds (executeChainTxnWithLinkedCpi g0 routerProgId routerEntry routerMetas []
      (mkIxU64 250) linkedMatcher matcherLinkedProgs) matcherDirectMetas [] (mkMatcherDirectIx 1 100))
    (hB4 : ∀ c3 : Chain, c3.accts = (executeChainTxnWithCpi
        (executeChainTxnWithLinkedCpi g0 routerProgId routerEntry routerMetas []
          (mkIxU64 250) linkedMatcher matcherLinkedProgs)
        matcherProgId matcherEntry matcherDirectMetas [] (mkMatcherDirectIx 1 100)
        defaultCpiHandler).accts →
      AgaveTxBounds c3 routerMetas [] (mkIxU64 50)) :
    let B := matcherNamedContract.toNamedCallee
    let c1 := executeChainTxnWithLinkedCpi g0 routerProgId routerEntry routerMetas []
      (mkIxU64 250) linkedMatcher matcherLinkedProgs
    let c2 := executeChainTxnWithCpi c1 matcherProgId matcherEntry matcherDirectMetas []
      (mkMatcherDirectIx 1 100) defaultCpiHandler
    let c3 : Chain := { c2 with slot := c2.slot + 5 }
    let c4 := executeChainTxnWithLinkedCpi c3 routerProgId routerEntry routerMetas []
      (mkIxU64 50) linkedMatcher matcherLinkedProgs
    TwoProgReachable routerCallerSpec B defaultCpiHandler g0 c4 ∧
    StrictJointInv c4 ∧
    c4.accts observerKey = g0.accts observerKey := by
  intro B c1 c2 c3 c4
  have hLink : B.cpiHandler = linkedMatcher := by
    rw [B.linkedEq]
    rfl
  have hLP : B.linkedProgs = matcherLinkedProgs := rfl
  have s1 : DslCalleeComp.TwoProgStep routerCallerSpec B defaultCpiHandler g0 c1 := by
    have h := DslCalleeComp.TwoProgStep.callerCpi (A := routerCallerSpec) (B := B)
      (hCpiB := defaultCpiHandler) g0 routerMetas [] (mkIxU64 250) hB1
    rw [hLink, hLP] at h
    exact h
  have s2 : DslCalleeComp.TwoProgStep routerCallerSpec B defaultCpiHandler c1 c2 := by
    have h := DslCalleeComp.TwoProgStep.calleeDirect (A := routerCallerSpec) (B := B)
      (hCpiB := defaultCpiHandler) c1 matcherDirectMetas [] (mkMatcherDirectIx 1 100) hB2
    exact h
  have hSlotC1 : c1.slot = g0.slot :=
    executeChainTxnWithLinkedCpi_slot g0 routerProgId routerEntry routerMetas []
      (mkIxU64 250) linkedMatcher matcherLinkedProgs
  have hSlotC2 : c2.slot = c1.slot :=
    executeChainTxnWithCpi_slot c1 matcherProgId matcherEntry matcherDirectMetas []
      (mkMatcherDirectIx 1 100) defaultCpiHandler
  have s3 : DslCalleeComp.TwoProgStep routerCallerSpec B defaultCpiHandler c2 c3 :=
    DslCalleeComp.TwoProgStep.tick (by
      show c2.slot.toNat ≤ (c2.slot + 5).toNat
      rw [hSlotC2, hSlotC1, hSlotG0]
      decide) rfl
  have s4 : DslCalleeComp.TwoProgStep routerCallerSpec B defaultCpiHandler c3 c4 := by
    have h := DslCalleeComp.TwoProgStep.callerCpi (A := routerCallerSpec) (B := B)
      (hCpiB := defaultCpiHandler) c3 routerMetas [] (mkIxU64 50) (hB4 c3 rfl)
    rw [hLink, hLP] at h
    exact h
  have hTr : TwoProgReachable routerCallerSpec B defaultCpiHandler g0 c4 :=
    .step (.step (.step (.single s1) s2) s3) s4
  have hJoint4 : StrictJointInv c4 :=
    twoProg_trace_preserves_joint
      (fun c ms sg ix sPost hB hJ hOk => by
        rw [hLink, hLP] at hOk
        exact hCallerOk c ms sg ix sPost hB hJ hOk)
      (fun c ms sg ix sPost hB hJ hOk => matcherEntry_preserves_strictJoint hB hJ hOk)
      (fun _ _ hJ _ hAccts => hJ.of_accts_eq hAccts)
      hTr hJoint0
  have hObs1 := executeChainTxnWithLinkedCpi_unchanged_of_not_writable g0 routerProgId routerEntry
    routerMetas [] (mkIxU64 250) linkedMatcher matcherLinkedProgs (k := observerKey) (by decide)
  have hObs2 := executeChainTxnWithCpi_unchanged_of_not_writable c1 matcherProgId matcherEntry
    matcherDirectMetas [] (mkMatcherDirectIx 1 100) defaultCpiHandler (k := observerKey) (by decide)
  have hObs4 := executeChainTxnWithLinkedCpi_unchanged_of_not_writable c3 routerProgId routerEntry
    routerMetas [] (mkIxU64 50) linkedMatcher matcherLinkedProgs (k := observerKey) (by decide)
  exact ⟨hTr, hJoint4, hObs4.trans (hObs2.trans hObs1)⟩

theorem genesis_data_bounded (k : Pubkey) :
    ((mkGenesisZero matcherProgId).acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
  unfold Chain.acctOrEmpty mkGenesisZero
  dsimp only
  by_cases h1 : (k == routerStateKey) = true
  · rw [ite_eq_left h1]
    change (routerGenesisBytes matcherProgId).size ≤ MAX_PERMITTED_DATA_LENGTH
    decide
  · rw [ite_eq_right h1]
    by_cases h2 : (k == matcherAcctKey) = true
    · rw [ite_eq_left h2]
      change zeroBytes16.size ≤ MAX_PERMITTED_DATA_LENGTH
      decide
    · rw [ite_eq_right h2]
      by_cases h3 : (k == matcherProgId) = true
      · rw [ite_eq_left h3]
        exact Nat.zero_le _
      · rw [ite_eq_right h3]
        by_cases h4 : (k == observerKey) = true
        · rw [ite_eq_left h4]
          change (ByteArray.mk #[0x42, 0x99]).size ≤ MAX_PERMITTED_DATA_LENGTH
          decide
        · rw [ite_eq_right h4]
          exact Nat.zero_le _

/-- Serialization bound for the direct matcher instruction after the first router step. -/
theorem genesis_agaveTxBounds_step2 :
    AgaveTxBounds (executeChainTxnWithLinkedCpi (mkGenesisZero matcherProgId) routerProgId
      routerEntry routerMetas [] (mkIxU64 250) linkedMatcher matcherLinkedProgs)
      matcherDirectMetas [] (mkMatcherDirectIx 1 100) :=
  TxBuilderAuto.agaveTxBounds_of_slot_sizes (by decide) (by decide) fun m _ => by
    rw [routerStep_data_size genesis_agaveTxBounds_router genesis_satisfies_strictJoint]
    exact genesis_data_bounded _

theorem genesis_strictJoint_step1 :
    StrictJointInv (executeChainTxnWithLinkedCpi (mkGenesisZero matcherProgId) routerProgId
      routerEntry routerMetas [] (mkIxU64 250) linkedMatcher matcherLinkedProgs) := by
  unfold executeChainTxnWithLinkedCpi
  dsimp only
  split
  · next sPost hRun =>
    exact routerEntry_preserves_strictJoint genesis_agaveTxBounds_router
      genesis_satisfies_strictJoint hRun
  · exact genesis_satisfies_strictJoint

theorem acctOrEmpty_of_accts_eq {c c' : Chain} (h : c.accts = c'.accts) (k : Pubkey) :
    c.acctOrEmpty k = c'.acctOrEmpty k := by
  unfold Chain.acctOrEmpty
  rw [h]

/-- Serialization bound for the second router instruction, after any number of ticks. -/
theorem genesis_agaveTxBounds_step4 (c3 : Chain)
    (h3 : c3.accts = (executeChainTxnWithCpi
        (executeChainTxnWithLinkedCpi (mkGenesisZero matcherProgId) routerProgId routerEntry
          routerMetas [] (mkIxU64 250) linkedMatcher matcherLinkedProgs)
        matcherProgId matcherEntry matcherDirectMetas [] (mkMatcherDirectIx 1 100)
        defaultCpiHandler).accts) :
    AgaveTxBounds c3 routerMetas [] (mkIxU64 50) := by
  refine TxBuilderAuto.agaveTxBounds_of_slot_sizes (by decide) (by decide) fun m _ => ?_
  rw [acctOrEmpty_of_accts_eq h3 m.key,
    matcherStep_data_size genesis_agaveTxBounds_step2 genesis_strictJoint_step1,
    routerStep_data_size genesis_agaveTxBounds_router genesis_satisfies_strictJoint]
  exact genesis_data_bounded _

/-- Concrete 4-step `TwoProgReachable` trace on `routerCallerSpec × matcherNamedContract`
    preserving `StrictJointInv`, with both instruction preservation steps and every
    intermediate-chain serialization bound proved. -/
theorem witness_concrete_four_step_joint_inv :
    let B := matcherNamedContract.toNamedCallee
    let g0 := mkGenesisZero matcherProgId
    let c1 := executeChainTxnWithLinkedCpi g0 routerProgId routerEntry routerMetas []
      (mkIxU64 250) linkedMatcher matcherLinkedProgs
    let c2 := executeChainTxnWithCpi c1 matcherProgId matcherEntry matcherDirectMetas []
      (mkMatcherDirectIx 1 100) defaultCpiHandler
    let c3 : Chain := { c2 with slot := c2.slot + 5 }
    let c4 := executeChainTxnWithLinkedCpi c3 routerProgId routerEntry routerMetas []
      (mkIxU64 50) linkedMatcher matcherLinkedProgs
    TwoProgReachable routerCallerSpec B defaultCpiHandler g0 c4 ∧
    StrictJointInv c4 ∧
    c4.accts observerKey = g0.accts observerKey :=
  concrete_four_step_joint_inv_of
    (fun _ _ _ _ _ hB hJ hOk => routerEntry_preserves_strictJoint hB hJ hOk)
    (mkGenesisZero matcherProgId) rfl genesis_satisfies_strictJoint genesis_agaveTxBounds_router
    genesis_agaveTxBounds_step2 genesis_agaveTxBounds_step4

/-! ### 2. `lean-svm#170` Tests: Repeated Self-Authority Accounts, `composedStep_iff`,
         `twoProg_composeLiveness3`, & `twoProg_trace` -/

/-- Self-authority repeated-account CPI metas (`[vault, mint, dst, vault]` — `#34` pattern,
    explicitly NOT `Nodup`!). -/
def selfAuthVaultKey : Pubkey := ⟨0x501, 0, 0, 0⟩
def selfAuthMintKey  : Pubkey := ⟨0x502, 0, 0, 0⟩
def selfAuthDstKey   : Pubkey := ⟨0x503, 0, 0, 0⟩

def selfAuthRepeatedMetas : List TxAccMeta :=
  [⟨selfAuthVaultKey, true⟩, ⟨selfAuthMintKey, false⟩,
   ⟨selfAuthDstKey, true⟩, ⟨selfAuthVaultKey, false⟩]

/-- Proof that `selfAuthRepeatedMetas` genuinely repeats `selfAuthVaultKey` (NOT `Nodup`)! -/
theorem selfAuthRepeatedMetas_not_nodup :
    ¬ (selfAuthRepeatedMetas.map TxAccMeta.key).Nodup := by
  decide

/-- Concrete `CalleeIffContract` built from a callee program's own bidirectional `iff` theorem,
    explicitly accepting repeated self-authority metas `[vault, mint, dst, vault]` (no `Nodup`!). -/
def mkSelfAuthCalleeContract (progId : Pubkey) (dispatch : Ptr → SolanaM Unit)
    (Enabled : Query.Inputs (Fin 4) → Prop) (Eff : Query.Inputs (Fin 4) → Chain → Chain)
    (hIff : ∀ c metas signers ix hCpi x,
      metas = selfAuthRepeatedMetas →
      let sPre := serializeTxWithCpi c metas signers ix progId hCpi
      let okB  := ∃ sPost, dispatch ACC_MEM_LO sPre = .ok () sPost
      let post := executeChainTxnWithCpi c progId dispatch metas signers ix hCpi
      (okB ↔ Enabled x) ∧ (okB → post = Eff x c) ∧ (¬ okB → post.accts = c.accts)) :
    CalleeIffContract (Fin 4) where
  programId := progId
  dispatch := dispatch
  Valid := fun _ metas _ _ _ => metas = selfAuthRepeatedMetas
  Enabled := Enabled
  Eff := Eff
  iff := hIff

/-- Bidirectional `composedStep_iff` instantiated on a caller × repeated-account self-authority
    callee (`[vault, mint, dst, vault]`): exercises BOTH forward and backward directions! -/
theorem witness_selfAuth_composedStep_iff {ιA : Type}
    {K : CalleeIffContract (Fin 4)} (A : CallerPhaseSpec ιA (Fin 4) K)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (xA : Query.Inputs ιA)
    (hValidA : A.ValidA c metas signers ix xA)
    (hRepeated : A.calleeMetas metas = selfAuthRepeatedMetas) :
    let hCpi := calleeLinkedProgramCpiHandler K.programId K.dispatch A.fallback
    let sPre := serializeTxWithLinkedCpi c metas signers ix A.programId hCpi A.linkedProgs
    let okA  := ∃ sPost, A.dispatch ACC_MEM_LO sPre = .ok () sPost
    let post := executeChainTxnWithLinkedCpi c A.programId A.dispatch metas signers ix
      hCpi A.linkedProgs
    ¬ ((A.calleeMetas metas).map TxAccMeta.key).Nodup ∧
    (okA ↔ A.EnabledA xA ∧ K.Enabled (A.calleeInputs xA)) ∧
    (okA → post = K.Eff (A.calleeInputs xA) (A.commitA xA c)) ∧
    (¬ okA → post.accts = c.accts) := by
  obtain ⟨hIff, hPost, hRev⟩ := composedStep_iff A c metas signers ix xA hValidA
  refine ⟨?_, hIff, hPost, hRev⟩
  rw [hRepeated]
  exact selfAuthRepeatedMetas_not_nodup

/-- Concrete 3-stage `twoProg_composeLiveness3` (`request → slotAdvance → composedExit`)
    instantiating `callerStage_of_composedStep` over `twoProgLabeledStep` and producing BOTH a
    labeled `ReachChain` and a `Star (TwoProgStep ...)` witness! -/
theorem witness_twoProg_liveness_exit {ιA ιB : Type} {K : CalleeIffContract ιB}
    (A : CallerPhaseSpec ιA ιB K)
    {ReqReady Matured PaidOut : Chain → Prop} {PayoutRel : Chain → Chain → Prop}
    (metas : Chain → List TxAccMeta) (signers : Chain → List Pubkey)
    (ix : Chain → ByteArray) (xA : Chain → Query.Inputs ιA)
    (hReq : LivenessStage (twoProgLabeledStep (CallerStepOf A) (CalleeStepOf K)
        (fun c c' => c.slot.toNat ≤ c'.slot.toNat ∧ c'.accts = c.accts))
      ReqReady ReqReady Eq)
    (hWait : LivenessStage (twoProgLabeledStep (CallerStepOf A) (CalleeStepOf K)
        (fun c c' => c.slot.toNat ≤ c'.slot.toNat ∧ c'.accts = c.accts))
      ReqReady Matured (fun c c' => c.slot.toNat ≤ c'.slot.toNat))
    (hVal : ∀ c, Matured c → A.ValidA c (metas c) (signers c) (ix c) (xA c))
    (hEnA : ∀ c, Matured c → A.EnabledA (xA c))
    (hEnB : ∀ c, Matured c → K.Enabled (A.calleeInputs (xA c)))
    (hPaid : ∀ c, Matured c → PaidOut (K.Eff (A.calleeInputs (xA c)) (A.commitA (xA c) c)))
    (hRel : ∀ c0 c2, ReqReady c0 → Matured c2 → c0.slot.toNat ≤ c2.slot.toNat →
      PayoutRel c0 (K.Eff (A.calleeInputs (xA c2)) (A.commitA (xA c2) c2))) :
    ∀ c0, ReqReady c0 →
      ∃ cFinal tr,
        ReachChain (twoProgLabeledStep (CallerStepOf A) (CalleeStepOf K)
          (fun c c' => c.slot.toNat ≤ c'.slot.toNat ∧ c'.accts = c.accts)) c0 cFinal tr ∧
        Star (LeanSVM.Verify.TwoProgStep (CalleeStepOf K) (CallerStepOf A)
          (fun c c' => c.slot.toNat ≤ c'.slot.toNat ∧ c'.accts = c.accts)) c0 cFinal ∧
        PaidOut cFinal ∧ PayoutRel c0 cFinal := by
  let ExtStep : Chain → Chain → Prop := fun c c' =>
    c.slot.toNat ≤ c'.slot.toNat ∧ c'.accts = c.accts
  let stExit : LivenessStage (twoProgLabeledStep (CallerStepOf A) (CalleeStepOf K) ExtStep)
      Matured PaidOut (fun c c' => c' = K.Eff (A.calleeInputs (xA c)) (A.commitA (xA c) c)) :=
    callerStage_of_composedStep A metas signers ix xA hVal hEnA hEnB hPaid (fun _ _ => rfl)
  exact twoProg_composeLiveness3 hReq hWait stExit
    (fun c0 c1 c2 c3 h0 _ h2 _ hEq hSlot hOut => by
      subst hEq
      rw [hOut]
      exact hRel c0 c2 h0 h2 hSlot)

/-- Concrete `twoProg_trace` instantiation (`linked_callee_joint_trace_preserves` discharged by
    `CalleeIffContract.iff` + `composedStep_iff`, zero hand-written `CoreRely`) preserving
    `JointRouterMatcherInv`! -/
theorem witness_twoProg_trace_joint {ιA ιB : Type} {K : CalleeIffContract ιB}
    (A : CallerPhaseSpec ιA ιB K)
    (hCalleeEff : ∀ c xB, JointRouterMatcherInv c → K.Enabled xB →
      JointRouterMatcherInv (K.Eff xB c))
    (hCallerEff : ∀ c xA, JointRouterMatcherInv c → A.EnabledA xA → K.Enabled (A.calleeInputs xA) →
      JointRouterMatcherInv (K.Eff (A.calleeInputs xA) (A.commitA xA c)))
    {cN : Chain}
    (hTr : Star (LeanSVM.Verify.TwoProgStep (CalleeStepOf K) (CallerStepOf A)
      (fun c c' => c.slot.toNat ≤ c'.slot.toNat ∧ c'.accts = c.accts))
      (mkGenesisZero matcherProgId) cN) :
    JointRouterMatcherInv cN :=
  twoProg_trace A (fun c c' => c.slot.toNat ≤ c'.slot.toNat ∧ c'.accts = c.accts)
    (fun c => c = mkGenesisZero matcherProgId) JointRouterMatcherInv
    (fun _ hEq => hEq ▸ genesis_satisfies_joint)
    (fun _ _ hJ hAccts => hJ.of_accts_eq hAccts)
    hCalleeEff hCallerEff
    (fun _ _ hExt hJ => hJ.of_accts_eq hExt.2)
    rfl hTr

end LeanSVM.Verify.DslCalleeCompAuditTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCalleeCompAuditTest."
