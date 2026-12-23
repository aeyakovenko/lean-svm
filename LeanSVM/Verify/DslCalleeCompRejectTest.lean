import LeanSVM.Verify.DslCalleeCompTest

/-!
# LeanSVM.Verify.DslCalleeCompRejectTest

Closed P2-1 rejection + full `Chain` rollback witnesses for `routerEntry`
(`lean-svm#138` / `lean-svm#128` Item `#3`):
- `witness_zero_amt_full_rollback`: proves BOTH `.err Err.invalidInstructionData` AND full
  `Chain` rollback equality (`executeChainTxnWithLinkedCpi ... = mkGenesis matcherProgId`),
- `witness_wrong_stored_key_full_rollback`: proves BOTH `.err Err.incorrectProgramId` AND full
  `Chain` rollback equality (`executeChainTxnWithLinkedCpi ... = mkGenesis wrongProgId`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeCompRejectTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslFootprintFrame LeanSVM.Verify.DslCalleeComp
open LeanSVM.Verify.DslCalleeCompTest

theorem mkGenesis_acct0 (pk : Pubkey) :
    (mkGenesis pk).acctOrEmpty routerStateKey =
      ⟨routerStateKey, routerProgId, 1000, mkRouterData 0 0 pk, false⟩ := rfl

theorem mkGenesis_size0 (pk : Pubkey) :
    ((mkGenesis pk).acctOrEmpty routerStateKey).data.size = 64 := by
  rw [mkGenesis_acct0]
  simp only [mkRouterData, ByteArray.size, Array.size_append, List.size_toArray, u64ToLeBytes,
    pubkeyToBytes, List.length_cons, List.length_nil]
  rfl

theorem mkGenesis_size1 (pk : Pubkey) :
    ((mkGenesis pk).acctOrEmpty matcherAcctKey).data.size = 16 := by
  unfold mkGenesis Chain.acctOrEmpty
  have hNe : (matcherAcctKey == routerStateKey) = false := by decide
  simp only [hNe, Bool.false_eq_true, ↓reduceIte, BEq.rfl, mkMatcherData, ByteArray.size,
    Array.size_append, List.size_toArray, u64ToLeBytes, List.length_cons, List.length_nil]

theorem mkGenesis_size2 (pk : Pubkey) :
    ((mkGenesis pk).acctOrEmpty matcherProgId).data.size = 0 := by
  unfold mkGenesis Chain.acctOrEmpty
  have h1 : (matcherProgId == routerStateKey) = false := by decide
  have h2 : (matcherProgId == matcherAcctKey) = false := by decide
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, BEq.rfl]
  rfl

theorem routerGenesis_prefix (storedTarget : Pubkey) (amt : UInt64) :
    StrictInput.Prefix 3 (mkGenesis storedTarget) routerMetas [] (mkIxU64 amt) routerProgId := by
  refine ⟨⟨by decide, ?_, ?_⟩, by decide⟩
  · intro m hm
    simp only [routerMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · rw [mkGenesis_size0]
      decide
    · rw [mkGenesis_size1]
      decide
    · rw [mkGenesis_size2]
      decide
  · have hIx : (mkIxU64 amt).size = 8 := by
      simp only [mkIxU64, ByteArray.size, List.size_toArray, u64ToLeBytes, List.length_cons,
        List.length_nil]
    have hNe01 : (routerStateKey == matcherAcctKey) = false := by decide
    have hNe02 : (routerStateKey == matcherProgId) = false := by decide
    have hNe12 : (matcherAcctKey == matcherProgId) = false := by decide
    have hTot : totalAccsBytes (txAccSpecs (mkGenesis storedTarget) routerMetas []) = 31088 := by
      unfold totalAccsBytes txAccSpecs routerMetas
      simp only [txAccSpecsAux, findKeyIdx, List.reverse_nil, List.reverse_cons, List.nil_append,
        List.cons_append, hNe01, hNe02, hNe12, Bool.false_eq_true, ↓reduceIte, Option.map_none,
        List.length_cons, List.length_nil, accOffsetNat, SerializedAccSpec.stride, mkGenesis_size0,
        mkGenesis_size1, mkGenesis_size2]
      decide
    rw [hTot, hIx]
    decide

theorem serializeTxWithLinkedCpi_mem_eq (c : Chain) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (hCpi : VerifyCpiHandler) (lp : List (List UInt8)) :
    (serializeTxWithLinkedCpi c ms sg ix pid hCpi lp).mem =
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler).mem := rfl

theorem solana_bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s s' : SvmState} (h : m s = .ok a s') : (m >>= f) s = f a s' := by
  dsimp only [Bind.bind, SolanaM.bind]
  rw [h]

theorem writeWords_nil (base : Ptr) (st : SvmState) :
    Contract.writeWords base st [] = st := rfl

theorem routerEntry_on_prefix {storedTarget : Pubkey} {amt : UInt64}
    (S : StrictInput.Prefix 3 (mkGenesis storedTarget) routerMetas [] (mkIxU64 amt) routerProgId) :
    let sPre := serializeTxWithLinkedCpi (mkGenesis storedTarget) routerMetas [] (mkIxU64 amt)
      routerProgId linkedMatcher matcherLinkedProgs
    routerEntry ACC_MEM_LO sPre =
      routerHandler.toCpiUpdate2.run getClockSlot
        (Query.slotCursor S.slots (prefixIndex 3 (by decide))) sPre := by
  intro sPre
  rw [routerEntry_eq]
  have hMem : sPre.mem = S.slots.sPre.mem :=
    serializeTxWithLinkedCpi_mem_eq (mkGenesis storedTarget) routerMetas [] (mkIxU64 amt)
      routerProgId linkedMatcher matcherLinkedProgs
  unfold VerifiedCpiHandler2.entry VerifiedCpiHandler2.run
  exact solana_bind_ok (parsePrefixStrict_valid_mem 3 Err.invalidAccountData S.slots (by decide)
    (fun j => S.full _ j.isLt) hMem)

theorem getClockSlot_on_stackHi {s : SvmState} (hSp : s.stackSp = STACK_MEM_HI) :
    ∃ w, getClockSlot s = .ok s.slot w ∧
      ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → w.mem a = s.mem a := by
  have h1 : 40 ≤ s.stackSp.toNat := hSp ▸ (by decide)
  have h2 : s.stackSp - 40 ≠ 0 := hSp ▸ (by decide)
  have h3 : s.stackSp.toNat < ACC_MEM_LO.toNat := hSp ▸ (by decide)
  have h4 : s.stackSp.toNat % 8 = 0 := hSp ▸ (by decide)
  obtain ⟨w, hT, _, hM⟩ := getClockSlot_succeeds s h1 h2 h3 h4
  refine ⟨w, hT, fun a ha => hM a ?_⟩
  unfold inSpan
  rw [hSp]
  have hLo : (STACK_MEM_HI - 40).toNat + 40 < ACC_MEM_LO.toNat := by decide
  have h40 : (40 : UInt64).toNat = 40 := rfl
  omega

theorem readU64_of_acc_mem_eq {s₁ s₂ : SvmState}
    (hMem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s₁.mem a = s₂.mem a)
    {a : UInt64} (ha : ACC_MEM_LO.toNat ≤ a.toNat) (hnw : a.toNat + 8 < 2 ^ 64) :
    s₁.readU64 a = s₂.readU64 a := by
  have hb : ∀ k : Nat, k < 8 → s₁.mem (a + UInt64.ofNat k) = s₂.mem (a + UInt64.ofNat k) := by
    intro k hk
    apply hMem
    rw [add_ofNat_toNat_ext (a := a) (k := k) (by omega)]
    omega
  have h0 : s₁.mem a = s₂.mem a := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : s₁.mem (a + 1) = s₂.mem (a + 1) := hb 1 (by decide)
  have h2 : s₁.mem (a + 2) = s₂.mem (a + 2) := hb 2 (by decide)
  have h3 : s₁.mem (a + 3) = s₂.mem (a + 3) := hb 3 (by decide)
  have h4 : s₁.mem (a + 4) = s₂.mem (a + 4) := hb 4 (by decide)
  have h5 : s₁.mem (a + 4 + 1) = s₂.mem (a + 4 + 1) := by simpa [UInt64.add_assoc] using hb 5 (by decide)
  have h6 : s₁.mem (a + 4 + 2) = s₂.mem (a + 4 + 2) := by simpa [UInt64.add_assoc] using hb 6 (by decide)
  have h7 : s₁.mem (a + 4 + 3) = s₂.mem (a + 4 + 3) := by simpa [UInt64.add_assoc] using hb 7 (by decide)
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem wordStores_eq_tail (p : Ptr) (fs : Contract.Words) (tail : SolanaM Unit)
    (s : SvmState) : wordStores p fs tail s = tail (Contract.writeWords p s fs) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih =>
    simp only [wordStores, storeU64, rawStoreU64, Bind.bind, SolanaM.bind, Contract.writeWords]
    exact ih _

theorem readPubkey_of_acc_mem_eq {s₁ s₂ : SvmState}
    (hMem : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → s₁.mem a = s₂.mem a)
    {a : UInt64} (ha : ACC_MEM_LO.toNat ≤ a.toNat) (hnw : a.toNat + 32 < 2 ^ 64) :
    readPubkey s₁ a = readPubkey s₂ a := by
  unfold readPubkey
  have h8 : ∀ k : Nat, k + 8 ≤ 32 →
      s₁.readU64 (a + UInt64.ofNat k) = s₂.readU64 (a + UInt64.ofNat k) :=
    fun k hk => readU64_of_acc_mem_eq hMem
      (by
        rw [add_ofNat_toNat_ext (a := a) (k := k) (by omega)]
        omega)
      (by
        rw [add_ofNat_toNat_ext (a := a) (k := k) (by omega)]
        omega)
  have h0 : s₁.readU64 a = s₂.readU64 a := by simpa [u64_add_0] using h8 0 (by decide)
  have h1 : s₁.readU64 (a + 8) = s₂.readU64 (a + 8) := h8 8 (by decide)
  have h2 : s₁.readU64 (a + 16) = s₂.readU64 (a + 16) := h8 16 (by decide)
  have h3 : s₁.readU64 (a + 24) = s₂.readU64 (a + 24) := h8 24 (by decide)
  rw [h0, h1, h2, h3]

private theorem routerGenesis_read_ok (pk : Pubkey) (amt : UInt64)
    (hCnt : byteArrayReadU64 ((mkGenesis pk).acctOrEmpty routerStateKey).data 0 = 0)
    (hTot : byteArrayReadU64 ((mkGenesis pk).acctOrEmpty routerStateKey).data 8 = 0) :
    (guardedRead routerHandler.specs routerHandler.errAlias routerHandler.distinct
      routerHandler.read).eval
      (Query.inputs (mkGenesis pk) routerMetas [] (mkIxU64 amt) routerProgId
        (prefixIndex 3 (by decide))) = .ok (byteArrayReadU64 (mkIxU64 amt) 0, 0, 0) := by
  rw [guardedRead_eval_ok_iff]
  have hLen0 : ((mkGenesis pk).acctOrEmpty routerStateKey).data.size = 64 := mkGenesis_size0 pk
  have hLen1 : ((mkGenesis pk).acctOrEmpty matcherAcctKey).data.size = 16 := mkGenesis_size1 pk
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [routerHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine {
        writable := fun _ => ?_, signer := fun h => ?_, owner := rfl, minSize := fun _ => ?_
        magic := fun _ _ h => ?_, tag := fun _ _ h => ?_, lamports := fun _ => show (1000 : UInt64) ≠ 0 by decide }
      · dsimp only [Query.inputs, prefixIndex, routerMetas]
        decide
      · cases h
      · change (64 : UInt64) ≤ UInt64.ofNat ((mkGenesis pk).acctOrEmpty routerStateKey).data.size
        rw [hLen0]
        decide
      · cases h
      · cases h
    · refine {
        writable := fun _ => ?_, signer := fun h => ?_, owner := trivial, minSize := fun _ => ?_
        magic := fun _ _ h => ?_, tag := fun _ _ h => ?_, lamports := fun h => nomatch h }
      · dsimp only [Query.inputs, prefixIndex, routerMetas]
        decide
      · cases h
      · change (16 : UInt64) ≤ UInt64.ofNat ((mkGenesis pk).acctOrEmpty matcherAcctKey).data.size
        rw [hLen1]
        decide
      · cases h
      · cases h
  · intro p hp
    simp only [routerHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    dsimp only [Query.inputs, prefixIndex, routerMetas]
    decide
  · dsimp only [routerHandler, Query.inputs, Query.arg, Query.word, Query.pure, Query.bind,
      Bind.bind, Except.bind, Pure.pure, Except.pure, prefixIndex, routerMetas]
    change Except.ok (byteArrayReadU64 (mkIxU64 amt) 0,
      byteArrayReadU64 ((mkGenesis pk).acctOrEmpty routerStateKey).data 0,
      byteArrayReadU64 ((mkGenesis pk).acctOrEmpty routerStateKey).data 8) = _
    rw [hCnt, hTot]

/-- Closed zero-amount rejection witness (zero hypotheses!): proves BOTH exact error code
    `Err.invalidInstructionData` AND full `Chain` rollback equality (`c' = g0`). -/
theorem witness_zero_amt_full_rollback :
    (∃ sErr, routerEntry ACC_MEM_LO
      (serializeTxWithLinkedCpi (mkGenesis matcherProgId) routerMetas [] (mkIxU64 0)
        routerProgId linkedMatcher matcherLinkedProgs) = .err Err.invalidInstructionData sErr) ∧
    executeChainTxnWithLinkedCpi (mkGenesis matcherProgId) routerProgId routerEntry routerMetas []
      (mkIxU64 0) linkedMatcher matcherLinkedProgs = mkGenesis matcherProgId := by
  let S := routerGenesis_prefix matcherProgId 0
  let sPre := serializeTxWithLinkedCpi (mkGenesis matcherProgId) routerMetas [] (mkIxU64 0)
    routerProgId linkedMatcher matcherLinkedProgs
  let x := Query.inputs (mkGenesis matcherProgId) routerMetas [] (mkIxU64 0) routerProgId
    (prefixIndex 3 (by decide))
  have hMem : sPre.mem = S.slots.sPre.mem :=
    serializeTxWithLinkedCpi_mem_eq (mkGenesis matcherProgId) routerMetas [] (mkIxU64 0)
      routerProgId linkedMatcher matcherLinkedProgs
  obtain ⟨w, hTime, _⟩ := getClockSlot_on_stackHi (s := sPre) rfl
  have hEval : routerHandler.toCpiUpdate2.eval x sPre.slot = .error Err.invalidInstructionData := by
    unfold Query.CpiUpdate2.eval VerifiedCpiHandler2.toCpiUpdate2
    have hIx : x.ix.size = 8 := by decide
    have hAmt : byteArrayReadU64 (mkIxU64 0) 0 = 0 := by decide
    have hR := routerGenesis_read_ok matcherProgId 0
      (by
        rw [mkGenesis_acct0]
        decide)
      (by
        rw [mkGenesis_acct0]
        decide)
    rw [hAmt] at hR
    change (if x.ix.size < (8 : UInt64).toNat then _ else _) = _
    simp only [hIx, show ¬ (8 < (8 : UInt64).toNat) by decide, ↓reduceIte, Bind.bind, Except.bind]
    rw [hR]
    dsimp only [routerHandler, requirePos, DslArith.requirePos, Scalar.bind, Scalar.require,
      Scalar.pure, Bind.bind, Pure.pure]
    rfl
  have hErr : ∃ sErr, routerEntry ACC_MEM_LO sPre = .err Err.invalidInstructionData sErr := by
    rw [routerEntry_on_prefix S]
    exact routerHandler.toCpiUpdate2.run_error (x := x) routerHandler_bounded
      S.slots.ixSlice_len_toNat
      (fun hIx => Query.decodeSlots S.slots (prefixIndex 3 (by decide))
        (fun j => S.full _ j.isLt) (Query.Update.memStackOr_of_mem_eq hMem) hIx)
      hTime hEval
  obtain ⟨sErr, hE⟩ := hErr
  exact ⟨⟨sErr, hE⟩, executeChainTxnWithLinkedCpi_err_eq hE⟩

/-- Closed wrong-stored-key rejection witness (zero hypotheses!): proves BOTH exact error code
    `Err.incorrectProgramId` AND full `Chain` rollback equality (`c' = gWrong`). -/
theorem witness_wrong_stored_key_full_rollback :
    (∃ sErr, routerEntry ACC_MEM_LO
      (serializeTxWithLinkedCpi (mkGenesis wrongProgId) routerMetas [] (mkIxU64 250)
        routerProgId linkedMatcher matcherLinkedProgs) = .err Err.incorrectProgramId sErr) ∧
    executeChainTxnWithLinkedCpi (mkGenesis wrongProgId) routerProgId routerEntry routerMetas []
      (mkIxU64 250) linkedMatcher matcherLinkedProgs = mkGenesis wrongProgId := by
  let S := routerGenesis_prefix wrongProgId 250
  let sPre := serializeTxWithLinkedCpi (mkGenesis wrongProgId) routerMetas [] (mkIxU64 250)
    routerProgId linkedMatcher matcherLinkedProgs
  let p := Query.slotCursor S.slots (prefixIndex 3 (by decide))
  let x := Query.inputs (mkGenesis wrongProgId) routerMetas [] (mkIxU64 250) routerProgId
    (prefixIndex 3 (by decide))
  have hMem : sPre.mem = S.slots.sPre.mem :=
    serializeTxWithLinkedCpi_mem_eq (mkGenesis wrongProgId) routerMetas [] (mkIxU64 250)
      routerProgId linkedMatcher matcherLinkedProgs
  obtain ⟨w, hTime, hWMem⟩ := getClockSlot_on_stackHi (s := sPre) rfl
  have hEval : routerHandler.toCpiUpdate2.eval x sPre.slot =
      .ok ((250, 0, 0), (1, 250), [(0, 1), (8, 250)], []) := by
    unfold Query.CpiUpdate2.eval VerifiedCpiHandler2.toCpiUpdate2
    have hIx : x.ix.size = 8 := by decide
    have hAmt : byteArrayReadU64 (mkIxU64 250) 0 = 250 := by decide
    have hR := routerGenesis_read_ok wrongProgId 250
      (by
        rw [mkGenesis_acct0]
        decide)
      (by
        rw [mkGenesis_acct0]
        decide)
    rw [hAmt] at hR
    change (if x.ix.size < (8 : UInt64).toNat then _ else _) = _
    simp only [hIx, show ¬ (8 < (8 : UInt64).toNat) by decide, ↓reduceIte, Bind.bind, Except.bind]
    rw [hR]
    dsimp only [routerHandler, requirePos, checkedAdd, DslArith.requirePos, DslArith.checkedAdd,
      Scalar.bind, Scalar.require, Scalar.pure, Writes.words, Writes.put, Writes.nil,
      Bind.bind, Pure.pure]
    rfl
  have hPerf := routerHandler.toCpiUpdate2.performs (x := x) routerHandler_bounded
    S.slots.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots S.slots (prefixIndex 3 (by decide))
      (fun j => S.full _ j.isLt) (Query.Update.memStackOr_of_mem_eq hMem) hIx)
    hTime
  rw [hEval] at hPerf
  dsimp only [Query.CpiUpdate2.Performs] at hPerf
  let mid := Contract.writeWords (AccountView.dataPtr (p.slot 1))
    (Contract.writeWords (AccountView.dataPtr (p.slot 0)) w [(0, 1), (8, 250)]) []
  have hP0 : p.slot 0 = ACC_MEM_LO + 8 := rfl
  have hP2 : p.slot 2 = ACC_MEM_LO + 8 + 20752 := by
    have hNe01 : (routerStateKey == matcherAcctKey) = false := by decide
    have hNe02 : (routerStateKey == matcherProgId) = false := by decide
    have hNe12 : (matcherAcctKey == matcherProgId) = false := by decide
    show accPtr ACC_MEM_LO (txAccSpecs (mkGenesis wrongProgId) routerMetas []) 2 =
      ACC_MEM_LO + 8 + 20752
    unfold accPtr accOffsetNat txAccSpecs routerMetas
    simp only [txAccSpecsAux, findKeyIdx, List.reverse_nil, List.reverse_cons, List.nil_append,
      List.cons_append, hNe01, hNe02, hNe12, Bool.false_eq_true, ↓reduceIte, Option.map_none,
      SerializedAccSpec.stride, mkGenesis_size0, mkGenesis_size1, mkGenesis_size2]
    decide
  have hWMemAcc : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat → w.mem a = S.slots.sPre.mem a :=
    fun a ha => (hWMem a ha).trans (congrFun hMem a)
  have hTgtMid : routerMatcherTarget.read mid p = routerMatcherTarget.read w p :=
    routerHandler_preserves_storedTarget (a := (250, 0, 0)) (b := (1, 250))
      (fs₁ := [(0, 1), (8, 250)]) (fs₂ := []) hEval (by
        rw [hP0]
        decide)
  have hStoredW : routerMatcherTarget.read w p = wrongProgId := by
    dsimp only [routerMatcherTarget, CpiTarget.storedKey, TargetKey.read, Query.Key.ptr]
    have hF0 := ConstructiveChainAuto.slotFacts S.slots (k := 0) (by decide)
      (S.full ⟨0, by decide⟩ (by decide))
    have hRP := hF0.readPubkey 32 (by
      change 32 + 32 ≤ ((mkGenesis wrongProgId).acctOrEmpty routerStateKey).data.size
      rw [mkGenesis_size0]
      decide)
    rw [readPubkey_of_acc_mem_eq hWMemAcc
      (by
        rw [hP0]
        decide)
      (by
        rw [hP0]
        decide)]
    change readPubkey S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0) + 32) = wrongProgId
    rw [hRP]
    change byteArrayReadPubkey ((mkGenesis wrongProgId).acctOrEmpty routerStateKey).data 32 =
      wrongProgId
    rw [mkGenesis_acct0]
    decide
  have hProgKey : accKey mid (p.slot 2) = matcherProgId := by
    have hEq := readPubkey_writeWords_disj (AccountView.dataPtr (p.slot 0))
      (p.slot 2).keyPtr w [(0, 1), (8, 250)] (by
        rw [hP2]
        decide) (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · rw [hP0, hP2]
          decide
        · rw [hP0, hP2]
          decide)
    change readPubkey mid (p.slot 2).keyPtr = matcherProgId
    dsimp only [mid]
    rw [writeWords_nil, hEq,
      readPubkey_of_acc_mem_eq hWMemAcc
        (by
          rw [hP2]
          decide)
        (by
          rw [hP2]
          decide)]
    have hF2 := ConstructiveChainAuto.slotFacts S.slots (k := 2) (by decide)
      (S.full ⟨2, by decide⟩ (by decide))
    exact hF2.key
  have hRej : requireProgTarget (p.slot 2) routerMatcherTarget p Err.incorrectProgramId mid =
      .err Err.incorrectProgramId mid :=
    requireProgTarget_reject (p.slot 2) routerMatcherTarget p Err.incorrectProgramId mid (by
      rw [hProgKey, hTgtMid, hStoredW]
      decide)
  have hErr : routerEntry ACC_MEM_LO sPre = .err Err.incorrectProgramId mid := by
    rw [routerEntry_on_prefix S]
    refine hPerf.trans ?_
    dsimp only [routerHandler, VerifiedCpiHandler2.toCpiUpdate2]
    rw [wordStores_eq_tail, wordStores_eq_tail]
    dsimp only [routerCpiSpec, BoundCpiSpecExt.toAfter, BoundCpiSpecExt.unsigned, invokeBoundExt,
      Bind.bind, SolanaM.bind]
    rw [hRej]
  exact ⟨⟨mid, hErr⟩, executeChainTxnWithLinkedCpi_err_eq hErr⟩

end LeanSVM.Verify.DslCalleeCompRejectTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCalleeCompRejectTest."
