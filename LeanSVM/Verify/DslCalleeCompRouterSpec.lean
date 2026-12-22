import LeanSVM.Verify.DslCalleeCompAuditTest

/-!
# LeanSVM.Verify.DslCalleeCompRouterSpec

`routerHandler` × `matcherCalleeIff` as a `CallerPhaseSpec`.

* `routerCalleeValid` and `routerForward` hold for EVERY chain and amount satisfying
  `RouterValid`: an accepted `routerEntry` implies the caller and callee preconditions and commits
  exactly the caller's local commit followed by the direct matcher instruction.
* The backward direction (success from the preconditions) is established only on the genesis
  chain: by kernel evaluation for amount `250`, and vacuously for amount `0`, which
  `RouterEnabled` excludes. `routerPinnedSpec` is therefore an instantiation of
  `callerPhaseSpec_of_verifiedCpi` on two concrete transactions. A universal backward proof
  would need forward execution of the linked CPI syscall and is not provided.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeCompRouterSpec

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslFootprintFrame LeanSVM.Verify.DslCalleeComp LeanSVM.Verify.DslCalleeCompIff
open LeanSVM.Verify.DslCalleeCompTest LeanSVM.Verify.DslCalleeCompInvTest
open LeanSVM.Verify.DslCalleeCompJointTest LeanSVM.Verify.DslCalleeCompRouterElim
open LeanSVM.Verify.DslCalleeCompRouterInv LeanSVM.Verify.DslCalleeCompAuditTest

/-! ### 1. The caller's preconditions, local commit and CPI arguments -/

/-- The router transaction shape and account state, universal in the chain and instruction. -/
def RouterValid (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (x : Query.Inputs (Fin 3)) : Prop :=
  AgaveTxBounds c routerMetas [] ix ∧
  metas = routerMetas ∧
  signers = [] ∧
  (∃ aR, c.accts routerStateKey = some aR ∧ aR.owner = routerProgId ∧ aR.lamports ≠ 0 ∧
    64 ≤ aR.data.size ∧ byteArrayReadPubkey aR.data 32 = matcherProgId) ∧
  (∃ aM, c.accts matcherAcctKey = some aM ∧ aM.owner = matcherProgId ∧ aM.lamports ≠ 0 ∧
    16 ≤ aM.data.size ∧ aM.data.size ≤ MAX_PERMITTED_DATA_LENGTH) ∧
  x = Query.inputs c routerMetas [] ix routerProgId (prefixIndex 3 (by decide))

def routerAmt (x : Query.Inputs (Fin 3)) : UInt64 := byteArrayReadU64 x.ix 0

def RouterEnabled (x : Query.Inputs (Fin 3)) : Prop :=
  0 < routerAmt x ∧
  (byteArrayReadU64 (x.acct 0).data 0).toNat + 1 < 2 ^ 64 ∧
  (byteArrayReadU64 (x.acct 0).data 8).toNat + (routerAmt x).toNat < 2 ^ 64

def routerCommit (x : Query.Inputs (Fin 3)) (c : Chain) : Chain :=
  updateAcctU64Pair c routerStateKey (byteArrayReadU64 (x.acct 0).data 0 + 1)
    (byteArrayReadU64 (x.acct 0).data 8 + routerAmt x)

def routerCalleeIx (ix : ByteArray) : ByteArray :=
  mkMatcherDirectIx 1 (byteArrayReadU64 ix 0)

def routerCalleeInputs (x : Query.Inputs (Fin 3)) : Query.Inputs (Fin 1) :=
  ⟨fun _ => matcherAcctKey, fun _ => x.acct 1, fun _ => true, fun _ => false,
    routerCalleeIx x.ix, matcherProgId, []⟩

/-! ### 2. The forwarded instruction bytes -/

theorem routerCalleeIx_size (ix : ByteArray) : (routerCalleeIx ix).size = 9 := rfl

theorem routerCalleeIx_tag (ix : ByteArray) : byteArrayRead (routerCalleeIx ix) 0 = 1 := rfl

theorem routerCalleeIx_amt (ix : ByteArray) :
    byteArrayReadU64 (routerCalleeIx ix) 1 = byteArrayReadU64 ix 0 := by
  refine byteArrayReadU64_of_word fun k hk => ?_
  let v := byteArrayReadU64 ix 0
  let s0 : SvmState := { mem := fun _ => 0 }
  have h := HandlerCpiWriteback.u64ToLeBytes_readU64_get (s0.writeU64 ACC_MEM_LO v) ACC_MEM_LO
    k hk
  rw [SvmState.readU64_writeU64_same, MemBytes.writeU64_mem_byte s0 ACC_MEM_LO v hk] at h
  have h2 : (#[(1 : UInt8)] ++ (u64ToLeBytes v).toArray)[1 + k]? = some (u64Byte v k) := by
    rw [Array.getElem?_append_right (by
      change 1 ≤ 1 + k
      omega)]
    change (u64ToLeBytes v).toArray[1 + k - 1]? = some (u64Byte v k)
    rw [Nat.add_sub_cancel_left, List.getElem?_toArray]
    exact h
  obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp h2
  unfold byteArrayRead
  rw [dite_eq_left (show 1 + k < (routerCalleeIx ix).size from hlt)]
  exact hget

/-! ### 3. Both account updates leave the other account alone -/

theorem routerCommit_matcher (x : Query.Inputs (Fin 3)) (c : Chain) :
    (routerCommit x c).accts matcherAcctKey = c.accts matcherAcctKey := by
  have h : matcherAcctKey ≠ routerStateKey := by decide
  simp [routerCommit, updateAcctU64Pair, h]

theorem routerCalleeValid (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (x : Query.Inputs (Fin 3)) (hV : RouterValid c metas signers ix x) :
    matcherCalleeIff.Valid (routerCommit x c) matcherDirectMetas [] (routerCalleeIx ix)
      (routerCalleeInputs x) := by
  obtain ⟨_, _, _, _, ⟨aM, hMA, hMOwn, hMLam, hMSz, hMMax⟩, hx⟩ := hV
  have hMA' : (routerCommit x c).accts matcherAcctKey = some aM :=
    (routerCommit_matcher x c).trans hMA
  have hB : AgaveTxBounds (routerCommit x c) matcherDirectMetas [] (routerCalleeIx ix) :=
    TxBuilderAuto.agaveTxBounds_of_slot_sizes (by decide)
      (by
        rw [routerCalleeIx_size]
        decide)
      fun m hm => by
        have hk : m.key = matcherAcctKey := by
          rw [List.mem_singleton.mp hm]
        rw [hk, acctOrEmpty_of_some hMA']
        exact hMMax
  refine ⟨hB, rfl, rfl, routerCalleeIx_size ix, routerCalleeIx_tag ix,
    ⟨aM, hMA', hMOwn, hMLam, hMSz⟩, ?_⟩
  have h1 : x.acct 1 = aM := by
    rw [hx]
    change c.acctOrEmpty matcherAcctKey = aM
    exact acctOrEmpty_of_some hMA
  have h2 : x.ix = ix := by
    rw [hx]
    rfl
  unfold routerCalleeInputs Query.inputs
  refine Query.Inputs.mk.injEq .. ▸ ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · funext i
    match i with
    | ⟨0, _⟩ => rfl
  · funext i
    match i with
    | ⟨0, _⟩ =>
      change x.acct 1 = (routerCommit x c).acctOrEmpty matcherAcctKey
      rw [h1, acctOrEmpty_of_some hMA']
  · funext i
    match i with
    | ⟨0, _⟩ => rfl
  · funext i
    match i with
    | ⟨0, _⟩ => rfl
  · rw [h2]

/-! ### 4. Forward direction for every valid transaction -/

theorem chain_ext {a b : Chain} (ha : a.accts = b.accts) (hs : a.slot = b.slot)
    (h : { a with accts := b.accts, keysConsistent := b.keysConsistent } = b) : a = b := by
  refine Eq.trans ?_ h
  cases a
  cases b
  dsimp only at ha hs
  subst ha
  rfl

theorem routerForward (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (x : Query.Inputs (Fin 3)) (sPost : SvmState)
    (hV : RouterValid c metas signers ix x)
    (hRun : routerEntry ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas signers ix routerProgId linkedMatcher
        matcherLinkedProgs) = .ok () sPost) :
    RouterEnabled x ∧
    (∃ sPostB, matcherEntry ACC_MEM_LO (serializeTxWithCpi (routerCommit x c) matcherDirectMetas
      [] (routerCalleeIx ix) matcherProgId defaultCpiHandler) = .ok () sPostB) ∧
    commitTx c metas signers sPost =
      executeChainTxnWithCpi (routerCommit x c) matcherProgId matcherEntry matcherDirectMetas []
        (routerCalleeIx ix) defaultCpiHandler := by
  have hVB := routerCalleeValid c metas signers ix x hV
  obtain ⟨hB, rfl, rfl, ⟨aR, hRA, hROwn, hRLam, hRSz, hStored⟩,
    ⟨aM, hMA, hMOwn, hMLam, hMSz, _⟩, hx⟩ := hV
  obtain ⟨h3, R⟩ := routerEntry_ok_elim hB
    (fun _ => Or.inl (by
      change byteArrayReadPubkey (c.acctOrEmpty routerStateKey).data 32 = matcherProgId
      rw [acctOrEmpty_of_some hRA]
      exact hStored)) hRun
  have h0 : x.acct 0 = aR := by
    rw [hx]
    change c.acctOrEmpty routerStateKey = aR
    exact acctOrEmpty_of_some hRA
  have h1 : x.acct 1 = aM := by
    rw [hx]
    change c.acctOrEmpty matcherAcctKey = aM
    exact acctOrEmpty_of_some hMA
  have hIx : x.ix = ix := by
    rw [hx]
    rfl
  have hE0 : c.acctOrEmpty (routerMetas[0]'(by decide)).key = aR := acctOrEmpty_of_some hRA
  have hE1 : c.acctOrEmpty (routerMetas[1]'(by decide)).key = aM := acctOrEmpty_of_some hMA
  have hCnt := R.cntLt
  have hTot := R.totLt
  have hFills := R.fillsLt
  have hVol := R.volLt
  rw [hE0] at hCnt hTot
  rw [hE1] at hFills hVol
  have hAmt : 0 < byteArrayReadU64 ix 0 := by
    refine UInt64.pos_iff_ne_zero.mpr R.amtNe
  have hEn : RouterEnabled x := by
    unfold RouterEnabled routerAmt
    rw [h0, hIx]
    exact ⟨hAmt, hCnt, hTot⟩
  have hEnB : matcherCalleeIff.Enabled (routerCalleeInputs x) := by
    change 0 < byteArrayReadU64 (routerCalleeIx x.ix) 1 ∧
      (byteArrayReadU64 (x.acct 1).data 0).toNat + 1 < 2 ^ 64 ∧
      (byteArrayReadU64 (x.acct 1).data 8).toNat +
        (byteArrayReadU64 (routerCalleeIx x.ix) 1).toNat < 2 ^ 64
    rw [routerCalleeIx_amt, h1, hIx]
    exact ⟨hAmt, hFills, hVol⟩
  obtain ⟨hIff, hPost, _⟩ := matcherCalleeIff.iff (routerCommit x c) matcherDirectMetas []
    (routerCalleeIx ix) defaultCpiHandler (routerCalleeInputs x) trivial hVB
  have hOkB := hIff.mpr hEnB
  refine ⟨hEn, hOkB, ?_⟩
  refine Eq.trans ?_ (hPost hOkB).symm
  have hRW := routerOk_commit_slot hB R (j := 0) (by decide) (a := aR) hRA hRLam R.nonDup0
    R.wrt0 (by omega) R.cnt R.tot
  have hMW := routerOk_commit_slot hB R (j := 1) (by decide) (a := aM) hMA hMLam R.nonDup1
    R.wrt1 hMSz R.fills R.vol
  change (commitTx c routerMetas [] sPost).accts routerStateKey = some _ at hRW
  change (commitTx c routerMetas [] sPost).accts matcherAcctKey = some _ at hMW
  rw [hE0] at hRW
  rw [hE1] at hMW
  change commitTx c routerMetas [] sPost =
    updateAcctU64Pair (routerCommit x c) matcherAcctKey
      (byteArrayReadU64 (x.acct 1).data 0 + 1)
      (byteArrayReadU64 (x.acct 1).data 8 + byteArrayReadU64 (routerCalleeIx x.ix) 1)
  rw [routerCalleeIx_amt, h1, hIx]
  refine chain_ext (funext fun k => ?_) rfl rfl
  have hNe : matcherAcctKey ≠ routerStateKey := by decide
  have hNe' : routerStateKey ≠ matcherAcctKey := by decide
  have hM' : (routerCommit x c).accts matcherAcctKey = some aM :=
    (routerCommit_matcher x c).trans hMA
  by_cases hkM : k = matcherAcctKey
  · subst hkM
    rw [hMW]
    simp [updateAcctU64Pair, hM']
  · by_cases hkR : k = routerStateKey
    · subst hkR
      rw [hRW]
      simp [updateAcctU64Pair, routerCommit, routerAmt, hNe', hRA, h0, hIx]
    · have hR : (commitTx c routerMetas [] sPost).accts k = c.accts k := by
        rcases commitTx_accts_cases c routerMetas [] sPost k with h | ⟨j, hj, hKey, hW, _⟩
        · exact h
        · have h1' : (routerStateKey == k) = false := beq_false_of_ne fun h => hkR h.symm
          have h2' : (matcherAcctKey == k) = false := beq_false_of_ne fun h => hkM h.symm
          simp [metaIsWritable, routerMetas, h1', h2'] at hW
      rw [hR]
      simp [updateAcctU64Pair, routerCommit, hkM, hkR]

/-! ### 5. The pinned instantiation and its bidirectional composed step -/

def routerGenesis : Chain := mkGenesisZero matcherProgId

def PinnedValid (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (x : Query.Inputs (Fin 3)) : Prop :=
  RouterValid c metas signers ix x ∧ c = routerGenesis ∧ (ix = mkIxU64 250 ∨ ix = mkIxU64 0)

/-- The genesis router transaction succeeds through the real linked CPI (kernel evaluation). -/
theorem routerGenesis_runs :
    (match routerEntry ACC_MEM_LO (serializeTxWithLinkedCpi routerGenesis routerMetas []
        (mkIxU64 250) routerProgId linkedMatcher matcherLinkedProgs) with
      | .ok _ _ => true
      | .err _ _ => false) = true := by
  decide +kernel

theorem routerGenesis_ok :
    ∃ sPost, routerEntry ACC_MEM_LO (serializeTxWithLinkedCpi routerGenesis routerMetas []
      (mkIxU64 250) routerProgId linkedMatcher matcherLinkedProgs) = .ok () sPost := by
  have h := routerGenesis_runs
  split at h
  · next u sPost hRun =>
    exact ⟨sPost, hRun⟩
  · cases h

def routerPinnedSpec : CallerPhaseSpec (Fin 3) (Fin 1) matcherCalleeIff :=
  callerPhaseSpec_of_verifiedCpi routerHandler routerCpiSpec rfl routerProgId routerEntry
    getClockSlot Err.invalidAccountData routerEntry_eq matcherCalleeIff
    PinnedValid RouterEnabled routerCommit routerCalleeInputs
    (fun _ => matcherDirectMetas) (fun _ => []) routerCalleeIx defaultCpiHandler
    matcherLinkedProgs defaultCpiHandler trivial
    (fun c metas signers ix x h => routerCalleeValid c metas signers ix x h.1)
    (fun c metas signers ix x sPost h hRun =>
      routerForward c metas signers ix x sPost h.1 (by
        rw [routerEntry_eq]
        exact hRun))
    (fun c metas signers ix x h hEn _ => by
      obtain ⟨⟨_, rfl, rfl, _, _, hx⟩, rfl, hIx⟩ := h
      rcases hIx with rfl | rfl
      · rw [← routerEntry_eq]
        exact routerGenesis_ok
      · have hZero : routerAmt x = 0 := by
          rw [hx]
          change byteArrayReadU64 (mkIxU64 0) 0 = 0
          decide +kernel
        have hPos := hEn.1
        rw [hZero] at hPos
        exact absurd hPos (by decide))

theorem routerGenesis_valid :
    PinnedValid routerGenesis routerMetas [] (mkIxU64 250)
      (Query.inputs routerGenesis routerMetas [] (mkIxU64 250) routerProgId
        (prefixIndex 3 (by decide))) := by
  refine ⟨⟨genesis_agaveTxBounds_router, rfl, rfl, ?_, ?_, rfl⟩, rfl, Or.inl rfl⟩
  · refine ⟨⟨routerStateKey, routerProgId, 1000, routerGenesisBytes matcherProgId, false⟩,
      rfl, rfl, by decide, by decide, by decide +kernel⟩
  · refine ⟨⟨matcherAcctKey, matcherProgId, 1000, zeroBytes16, false⟩, ?_, rfl, by decide,
      by decide, by decide⟩
    have h : matcherAcctKey ≠ routerStateKey := by decide
    simp [routerGenesis, mkGenesisZero, h]

/-- `composedStep_iff` on the genesis transaction: both sides hold, and the committed chain is
    the direct matcher effect applied after the router's local commit. -/
theorem routerGenesis_composed :
    let x := Query.inputs routerGenesis routerMetas [] (mkIxU64 250) routerProgId
      (prefixIndex 3 (by decide))
    let post := executeChainTxnWithLinkedCpi routerGenesis routerProgId routerEntry routerMetas
      [] (mkIxU64 250) linkedMatcher matcherLinkedProgs
    RouterEnabled x ∧ matcherCalleeIff.Enabled (routerCalleeInputs x) ∧
      post = matcherCalleeIff.Eff (routerCalleeInputs x) (routerCommit x routerGenesis) := by
  intro x post
  have h := composedStep_iff routerPinnedSpec routerGenesis routerMetas [] (mkIxU64 250) x
    routerGenesis_valid
  have hOk := routerGenesis_ok
  have hEn := h.1.mp hOk
  exact ⟨hEn.1, hEn.2, h.2.1 hOk⟩

theorem routerGenesis_valid_zero :
    PinnedValid routerGenesis routerMetas [] (mkIxU64 0)
      (Query.inputs routerGenesis routerMetas [] (mkIxU64 0) routerProgId
        (prefixIndex 3 (by decide))) := by
  have hB : AgaveTxBounds routerGenesis routerMetas [] (mkIxU64 0) := by
    unfold AgaveTxBounds
    decide
  obtain ⟨⟨_, _, _, hR, hM, _⟩, _, _⟩ := routerGenesis_valid
  exact ⟨⟨hB, rfl, rfl, hR, hM, rfl⟩, rfl, Or.inr rfl⟩

/-- A zero amount is rejected and the chain's accounts are unchanged. -/
theorem routerGenesis_rejects_zero :
    let post := executeChainTxnWithLinkedCpi routerGenesis routerProgId routerEntry routerMetas
      [] (mkIxU64 0) linkedMatcher matcherLinkedProgs
    (¬ ∃ sPost, routerEntry ACC_MEM_LO (serializeTxWithLinkedCpi routerGenesis routerMetas []
      (mkIxU64 0) routerProgId linkedMatcher matcherLinkedProgs) = .ok () sPost) ∧
    post.accts = routerGenesis.accts := by
  intro post
  have h := composedStep_iff routerPinnedSpec routerGenesis routerMetas [] (mkIxU64 0) _
    routerGenesis_valid_zero
  have hNo : ¬ ∃ sPost, routerEntry ACC_MEM_LO (serializeTxWithLinkedCpi routerGenesis
      routerMetas [] (mkIxU64 0) routerProgId linkedMatcher matcherLinkedProgs) =
      .ok () sPost := by
    intro hOk
    have hPos := (h.1.mp hOk).1.1
    have hZero : byteArrayReadU64 (mkIxU64 0) 0 = 0 := by decide +kernel
    change 0 < byteArrayReadU64 (mkIxU64 0) 0 at hPos
    rw [hZero] at hPos
    exact absurd hPos (by decide)
  exact ⟨hNo, h.2.2 hNo⟩

end LeanSVM.Verify.DslCalleeCompRouterSpec

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCalleeCompRouterSpec."
