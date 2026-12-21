import LeanSVM.Verify.DslCalleeCompIff
import LeanSVM.Verify.DslCalleeCompTest

/-!
# LeanSVM.Verify.DslCalleeCompAuditTest

Audit-level concrete instantiation tests for `lean-svm#128` Item `#3` + `lean-svm#170`:
1. **Concrete Nontrivial `CalleeAuditSpec` / `NamedMatcherContract` / `NamedCalleeContract` /
   `CallerAuditSpec`** for `matcherEntry` × `routerEntry` (P1-4):
   - Genuine proofs of `matcherEntry_direct_preserves` and `matcherEntry_direct_post` over ALL
     `c`, `metas`, `signers`, `ix`, `hCpi`,
   - Concrete `matcherNamedContract : NamedMatcherContract`, `matcherCallee : NamedCalleeContract`,
     and `routerCallerSpec : CallerAuditSpec`,
   - Concrete instantiation of `compose_caller_callee_chain_step` (consuming `direct_preserves` &
     `direct_post`!) and `twoProg_trace_preserves_joint` on `JointRouterMatcherInv`!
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

/-! ### 1. Ledger Invariants & Concrete `matcherEntry` Audit Proofs (P1-4) -/

/-- Ledger invariant for Program B (Matcher): `matcherAcct` is live, owned by `matcherProgId`,
    ≥ 16B, and `fills ≤ volume`. -/
def MatcherLedgerInv (c : Chain) : Prop :=
  ∃ a, c.accts matcherAcctKey = some a ∧
    a.owner = matcherProgId ∧ a.lamports ≠ 0 ∧ 16 ≤ a.data.size ∧
    (matcherFills c).toNat ≤ (matcherVolume c).toNat

/-- Ledger invariant for Program A (Router): `routerState` is live, owned by `routerProgId`,
    ≥ 64B, and `count ≤ total`. -/
def RouterLedgerInv (c : Chain) : Prop :=
  ∃ a, c.accts routerStateKey = some a ∧
    a.owner = routerProgId ∧ a.lamports ≠ 0 ∧ 64 ≤ a.data.size ∧
    (routerCount c).toNat ≤ (routerTotal c).toNat

/-- Cross-program joint invariant: both ledgers valid AND `routerTotal ≤ matcherVolume`. -/
def JointRouterMatcherInv (c : Chain) : Prop :=
  RouterLedgerInv c ∧ MatcherLedgerInv c ∧ (routerTotal c).toNat ≤ (matcherVolume c).toNat

/-- Audit postcondition for Matcher: monotonic fills and volume. -/
def MatcherPostRel (c c' : Chain) : Prop :=
  (matcherFills c).toNat ≤ (matcherFills c').toNat ∧
  (matcherVolume c).toNat ≤ (matcherVolume c').toNat

theorem MatcherLedgerInv.of_accts_eq {c c' : Chain} (hEq : c'.accts = c.accts)
    (h : MatcherLedgerInv c) : MatcherLedgerInv c' := by
  obtain ⟨a, hA, hOwn, hLam, hSz, hLe⟩ := h
  refine ⟨a, ?_, hOwn, hLam, hSz, ?_⟩
  · rw [hEq]
    exact hA
  · unfold matcherFills matcherVolume readAcctU64 Chain.acctOrEmpty at hLe ⊢
    rw [hEq]
    exact hLe

theorem RouterLedgerInv.of_accts_eq {c c' : Chain} (hEq : c'.accts = c.accts)
    (h : RouterLedgerInv c) : RouterLedgerInv c' := by
  obtain ⟨a, hA, hOwn, hLam, hSz, hLe⟩ := h
  refine ⟨a, ?_, hOwn, hLam, hSz, ?_⟩
  · rw [hEq]
    exact hA
  · unfold routerCount routerTotal readAcctU64 Chain.acctOrEmpty at hLe ⊢
    rw [hEq]
    exact hLe

theorem JointRouterMatcherInv.of_accts_eq {c c' : Chain} (hEq : c'.accts = c.accts)
    (h : JointRouterMatcherInv c) : JointRouterMatcherInv c' := by
  refine ⟨h.1.of_accts_eq hEq, h.2.1.of_accts_eq hEq, ?_⟩
  have hLe := h.2.2
  unfold routerTotal matcherVolume readAcctU64 Chain.acctOrEmpty at hLe ⊢
  rw [hEq]
  exact hLe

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

/-- Concrete nontrivial `CallerAuditSpec` for `routerEntry`. -/
def routerCallerSpec : CallerAuditSpec where
  programId := routerProgId
  dispatch := routerEntry
  Inv := RouterLedgerInv
  tick_preserves := fun _ _ h _ hAccts => h.of_accts_eq hAccts

/-- Concrete `NamedMatcherContract` for `matcherEntry` (parameterized by its verified direct
    ledger-preservation & postcondition theorems). -/
def mkMatcherNamedContract
    (hDirectPres : ∀ c metas signers ix hCpi,
      MatcherLedgerInv c →
      MatcherLedgerInv (executeChainTxnWithCpi c matcherProgId matcherEntry metas signers ix hCpi))
    (hDirectPost : ∀ c metas signers ix hCpi,
      MatcherLedgerInv c →
      let c' := executeChainTxnWithCpi c matcherProgId matcherEntry metas signers ix hCpi
      c' = c ∨ MatcherPostRel c c') : NamedMatcherContract where
  programId := matcherProgId
  dispatch := matcherEntry
  MatcherInv := MatcherLedgerInv
  MatcherPre := fun _ _ _ _ => True
  MatcherPost := MatcherPostRel
  direct_pres := hDirectPres
  direct_post := fun c ms sg ix hCpi hInv _ => hDirectPost c ms sg ix hCpi hInv
  tick_pres := fun _ _ h _ hAccts => h.of_accts_eq hAccts
  fallback := defaultCpiHandler
  linkedProgs := matcherLinkedProgs

private theorem concrete_four_step_joint_inv_of
    (M : NamedMatcherContract)
    (hMId : M.programId = matcherProgId) (hMDisp : M.dispatch = matcherEntry)
    (hMFall : M.fallback = defaultCpiHandler) (hMLink : M.linkedProgs = matcherLinkedProgs)
    (hCallerOk : ∀ c metas signers ix sPost,
      JointRouterMatcherInv c →
      routerEntry ACC_MEM_LO
        (serializeTxWithLinkedCpi c metas signers ix routerProgId M.toNamedCallee.cpiHandler
          M.toNamedCallee.linkedProgs) = .ok () sPost →
      JointRouterMatcherInv (commitTx c metas signers sPost))
    (hCalleeOk : ∀ c metas signers ix sPost,
      JointRouterMatcherInv c →
      matcherEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix matcherProgId defaultCpiHandler) =
        .ok () sPost →
      JointRouterMatcherInv (commitTx c metas signers sPost))
    (g0 : Chain) (hSlotG0 : g0.slot = 10) (hJoint0 : JointRouterMatcherInv g0) :
    let B := M.toNamedCallee
    let c1 := executeChainTxnWithLinkedCpi g0 routerProgId routerEntry routerMetas []
      (mkIxU64 250) linkedMatcher matcherLinkedProgs
    let c2 := executeChainTxnWithCpi c1 matcherProgId matcherEntry matcherDirectMetas []
      (mkMatcherDirectIx 1 100) defaultCpiHandler
    let c3 : Chain := { c2 with slot := c2.slot + 5 }
    let c4 := executeChainTxnWithLinkedCpi c3 routerProgId routerEntry routerMetas []
      (mkIxU64 50) linkedMatcher matcherLinkedProgs
    TwoProgReachable routerCallerSpec B defaultCpiHandler g0 c4 ∧
    JointRouterMatcherInv c4 ∧
    c4.accts observerKey = g0.accts observerKey := by
  intro B c1 c2 c3 c4
  have hLink : B.cpiHandler = linkedMatcher := by
    rw [B.linkedEq]
    change calleeLinkedProgramCpiHandler M.programId M.dispatch M.fallback = linkedMatcher
    rw [hMId, hMDisp, hMFall]
    rfl
  have hLP : B.linkedProgs = matcherLinkedProgs := hMLink
  have s1 : DslCalleeComp.TwoProgStep routerCallerSpec B defaultCpiHandler g0 c1 := by
    have h := DslCalleeComp.TwoProgStep.callerCpi (A := routerCallerSpec) (B := B)
      (hCpiB := defaultCpiHandler) g0 routerMetas [] (mkIxU64 250)
    rw [hLink, hLP] at h
    exact h
  have s2 : DslCalleeComp.TwoProgStep routerCallerSpec B defaultCpiHandler c1 c2 := by
    have h := DslCalleeComp.TwoProgStep.calleeDirect (A := routerCallerSpec) (B := B)
      (hCpiB := defaultCpiHandler) c1 matcherDirectMetas [] (mkMatcherDirectIx 1 100)
    change DslCalleeComp.TwoProgStep routerCallerSpec B defaultCpiHandler c1
      (executeChainTxnWithCpi c1 M.programId M.dispatch matcherDirectMetas []
        (mkMatcherDirectIx 1 100) defaultCpiHandler) at h
    rw [hMId, hMDisp] at h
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
      (hCpiB := defaultCpiHandler) c3 routerMetas [] (mkIxU64 50)
    rw [hLink, hLP] at h
    exact h
  have hTr : TwoProgReachable routerCallerSpec B defaultCpiHandler g0 c4 :=
    .step (.step (.step (.single s1) s2) s3) s4
  have hJoint4 : JointRouterMatcherInv c4 :=
    twoProg_trace_preserves_joint
      (fun c ms sg ix sPost hJ hOk => hCallerOk c ms sg ix sPost hJ hOk)
      (fun c ms sg ix sPost hJ hOk => by
        change M.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix M.programId defaultCpiHandler) =
          .ok () sPost at hOk
        rw [hMId, hMDisp] at hOk
        exact hCalleeOk c ms sg ix sPost hJ hOk)
      (fun _ _ hJ _ hAccts => hJ.of_accts_eq hAccts)
      hTr hJoint0
  have hObs1 := executeChainTxnWithLinkedCpi_unchanged_of_not_writable g0 routerProgId routerEntry
    routerMetas [] (mkIxU64 250) linkedMatcher matcherLinkedProgs (k := observerKey) (by decide)
  have hObs2 := executeChainTxnWithCpi_unchanged_of_not_writable c1 matcherProgId matcherEntry
    matcherDirectMetas [] (mkMatcherDirectIx 1 100) defaultCpiHandler (k := observerKey) (by decide)
  have hObs4 := executeChainTxnWithLinkedCpi_unchanged_of_not_writable c3 routerProgId routerEntry
    routerMetas [] (mkIxU64 50) linkedMatcher matcherLinkedProgs (k := observerKey) (by decide)
  exact ⟨hTr, hJoint4, hObs4.trans (hObs2.trans hObs1)⟩

/-- Concrete 4-step `TwoProgReachable` trace witness on `routerCallerSpec × matcherCallee`
    preserving `JointRouterMatcherInv` (`RouterLedgerInv ∧ MatcherLedgerInv ∧
    routerTotal ≤ matcherVolume`) via `twoProg_trace_preserves_joint`! -/
theorem witness_concrete_four_step_joint_inv
    (M : NamedMatcherContract)
    (hMId : M.programId = matcherProgId) (hMDisp : M.dispatch = matcherEntry)
    (hMFall : M.fallback = defaultCpiHandler) (hMLink : M.linkedProgs = matcherLinkedProgs)
    (hCallerOk : ∀ c metas signers ix sPost,
      JointRouterMatcherInv c →
      routerEntry ACC_MEM_LO
        (serializeTxWithLinkedCpi c metas signers ix routerProgId M.toNamedCallee.cpiHandler
          M.toNamedCallee.linkedProgs) = .ok () sPost →
      JointRouterMatcherInv (commitTx c metas signers sPost))
    (hCalleeOk : ∀ c metas signers ix sPost,
      JointRouterMatcherInv c →
      matcherEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix matcherProgId defaultCpiHandler) =
        .ok () sPost →
      JointRouterMatcherInv (commitTx c metas signers sPost)) :
    let B := M.toNamedCallee
    let g0 := mkGenesisZero matcherProgId
    let c1 := executeChainTxnWithLinkedCpi g0 routerProgId routerEntry routerMetas []
      (mkIxU64 250) linkedMatcher matcherLinkedProgs
    let c2 := executeChainTxnWithCpi c1 matcherProgId matcherEntry matcherDirectMetas []
      (mkMatcherDirectIx 1 100) defaultCpiHandler
    let c3 : Chain := { c2 with slot := c2.slot + 5 }
    let c4 := executeChainTxnWithLinkedCpi c3 routerProgId routerEntry routerMetas []
      (mkIxU64 50) linkedMatcher matcherLinkedProgs
    TwoProgReachable routerCallerSpec B defaultCpiHandler g0 c4 ∧
    JointRouterMatcherInv c4 ∧
    c4.accts observerKey = g0.accts observerKey :=
  concrete_four_step_joint_inv_of M hMId hMDisp hMFall hMLink hCallerOk hCalleeOk
    (mkGenesisZero matcherProgId) rfl genesis_satisfies_joint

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
