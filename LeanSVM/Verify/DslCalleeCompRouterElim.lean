import LeanSVM.Verify.DslCalleeCompCommit

/-!
# LeanSVM.Verify.DslCalleeCompRouterElim

Success elimination for `routerEntry` through the linked `matcherEntry` CPI with `.committed`
writeback: every accepted transaction yields the exact guards and the exact post memory above
`ACC_MEM_LO`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeCompRouterElim

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslFootprintFrame LeanSVM.Verify.DslCalleeComp
open LeanSVM.Verify.DslCalleeCompTest LeanSVM.Verify.DslCalleeCompRejectTest
open LeanSVM.Verify.DslCalleeCompInvTest LeanSVM.Verify.DslCalleeCompSpecTest
open LeanSVM.Verify.DslCalleeCompJointTest LeanSVM.Verify.DslCalleeCompCommit
open LeanSVM.Verify.MemBytes (byteArrayReadU64_eq_of_readU64)

/-! ### 2. Scalar semantics of `routerHandler` -/

theorem routerHandler_eval_ok_elim {x : Query.Inputs RSlot} {slot : UInt64}
    {a : UInt64 × UInt64 × UInt64} {b : UInt64 × UInt64} {fs₁ fs₂ : Contract.Words}
    (hEv : routerHandler.eval x slot = .ok (a, b, fs₁, fs₂)) :
    8 ≤ x.ix.size ∧
    (guardedRead routerHandler.specs routerHandler.errAlias routerHandler.distinct
      routerHandler.read).eval x = .ok a ∧
    a.1 ≠ 0 ∧ a.2.1.toNat + 1 < 2 ^ 64 ∧ a.2.2.toNat + a.1.toNat < 2 ^ 64 ∧
    b = (a.2.1 + 1, a.2.2 + a.1) ∧ fs₁ = [(0, b.1), (8, b.2)] ∧ fs₂ = [] := by
  unfold VerifiedCpiHandler2.eval VerifiedCpiHandler2.toCpiUpdate2 Query.CpiUpdate2.eval at hEv
  change (if x.ix.size < (8 : UInt64).toNat then _ else _) = _ at hEv
  split at hEv
  · cases hEv
  rename_i hLen
  have h8 : 8 ≤ x.ix.size := Nat.le_of_not_lt hLen
  simp only [Bind.bind, Except.bind] at hEv
  split at hEv
  · cases hEv
  rename_i a' hRead
  dsimp only [routerHandler] at hEv
  have hPos : (a'.1 != 0) = true := by
    cases hF : (a'.1 != 0)
    · simp [requirePos, DslArith.requirePos, Scalar.bind, Scalar.require, Bind.bind,
        Except.bind, hF] at hEv
    · rfl
  have hC : a'.2.1.toNat + 1 < 2 ^ 64 := by
    refine Classical.byContradiction fun hC => ?_
    have hC' : ¬ a'.2.1.toNat + (1 : UInt64).toNat < 2 ^ 64 := hC
    simp [requirePos, DslArith.requirePos, checkedAdd, DslArith.checkedAdd, Scalar.bind,
      Scalar.require, Scalar.pure, Bind.bind, Except.bind, Pure.pure, hPos] at hEv
    rw [ite_eq_right (show ¬ a'.2.1.toNat + 1 < 18446744073709551616 from hC)] at hEv
    cases hEv
  have hT : a'.2.2.toNat + a'.1.toNat < 2 ^ 64 := by
    refine Classical.byContradiction fun hT => ?_
    have hC' : a'.2.1.toNat + (1 : UInt64).toNat < 2 ^ 64 := hC
    simp [requirePos, DslArith.requirePos, checkedAdd, DslArith.checkedAdd, Scalar.bind,
      Scalar.require, Scalar.pure, Bind.bind, Except.bind, Pure.pure, hPos] at hEv
    rw [ite_eq_left (show a'.2.1.toNat + 1 < 18446744073709551616 from hC),
      ite_eq_right (show ¬ a'.2.2.toNat + a'.1.toNat < 18446744073709551616 from hT)] at hEv
    cases hEv
  have hC' : a'.2.1.toNat + (1 : UInt64).toNat < 2 ^ 64 := hC
  simp only [requirePos, DslArith.requirePos, checkedAdd, DslArith.checkedAdd, Scalar.bind,
    Scalar.require, Scalar.pure, Bind.bind, Except.bind, Pure.pure, hPos, hC', hT, ↓reduceIte,
    Writes.put, Writes.nil] at hEv
  cases hEv
  exact ⟨h8, hRead, by simpa using hPos, hC, hT, rfl, rfl, rfl⟩

/-- Concrete `NamedMatcherContract` for `matcherEntry`: direct ledger preservation and the
    postcondition are the proved `matcherEntry_direct_preserves` / `matcherEntry_direct_post`. -/
def matcherNamedContract : NamedMatcherContract where
  programId := matcherProgId
  dispatch := matcherEntry
  MatcherInv := MatcherLedgerInv
  MatcherPre := fun _ _ _ _ => True
  MatcherPost := MatcherPostRel
  direct_pres := matcherEntry_direct_preserves
  direct_post := fun c ms sg ix hCpi hB hInv _ => matcherEntry_direct_post c ms sg ix hCpi hB hInv
  tick_pres := fun _ _ h _ hAccts => h.of_accts_eq hAccts
  fallback := defaultCpiHandler
  linkedProgs := matcherLinkedProgs

abbrev matcherNamed : NamedCalleeContract := matcherNamedContract.toNamedCallee

/-! ### 3. Success elimination for `routerEntry` through the linked CPI -/

/-- Everything an accepted `routerEntry` transaction implies, including its exact post memory. -/
structure RouterOk (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (h3 : 3 ≤ metas.length) : Prop where
  nonDup0 : ((txAccSpecs c metas signers)[0]'(by
    rw [txAccSpecs_length]
    omega)).isDup = false
  nonDup1 : ((txAccSpecs c metas signers)[1]'(by
    rw [txAccSpecs_length]
    omega)).isDup = false
  nonDup2 : ((txAccSpecs c metas signers)[2]'(by
    rw [txAccSpecs_length]
    omega)).isDup = false
  wrt0 : metaIsWritable metas (metas[0]'(by omega)).key = true
  wrt1 : metaIsWritable metas (metas[1]'(by omega)).key = true
  own0 : (c.acctOrEmpty (metas[0]'(by omega)).key).owner = routerProgId
  own1 : (c.acctOrEmpty (metas[1]'(by omega)).key).owner = matcherProgId
  size0 : 64 ≤ (c.acctOrEmpty (metas[0]'(by omega)).key).data.size
  size1 : 16 ≤ (c.acctOrEmpty (metas[1]'(by omega)).key).data.size
  ixSize : 8 ≤ ix.size
  amtNe : byteArrayReadU64 ix 0 ≠ 0
  cntLt : (byteArrayReadU64 (c.acctOrEmpty (metas[0]'(by omega)).key).data 0).toNat + 1 < 2 ^ 64
  totLt : (byteArrayReadU64 (c.acctOrEmpty (metas[0]'(by omega)).key).data 8).toNat +
    (byteArrayReadU64 ix 0).toNat < 2 ^ 64
  fillsLt : (byteArrayReadU64 (c.acctOrEmpty (metas[1]'(by omega)).key).data 0).toNat + 1 < 2 ^ 64
  volLt : (byteArrayReadU64 (c.acctOrEmpty (metas[1]'(by omega)).key).data 8).toNat +
    (byteArrayReadU64 ix 0).toNat < 2 ^ 64
  frame : ∀ y : Ptr, ACC_MEM_LO.toNat ≤ y.toNat →
    ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) 16 y →
    ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) 16 y →
    sPost.mem y = (serializeTx c metas signers ix routerProgId).mem y
  cnt : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 0) =
    byteArrayReadU64 (c.acctOrEmpty (metas[0]'(by omega)).key).data 0 + 1
  tot : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 8) =
    byteArrayReadU64 (c.acctOrEmpty (metas[0]'(by omega)).key).data 8 + byteArrayReadU64 ix 0
  fills : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 0) =
    byteArrayReadU64 (c.acctOrEmpty (metas[1]'(by omega)).key).data 0 + 1
  vol : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + 8) =
    byteArrayReadU64 (c.acctOrEmpty (metas[1]'(by omega)).key).data 8 + byteArrayReadU64 ix 0

theorem routerEntry_ok_elim {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hStored : ∀ h0 : 0 < metas.length,
      byteArrayReadPubkey (c.acctOrEmpty (metas[0]'h0).key).data 32 = matcherProgId ∨
      (c.acctOrEmpty (metas[0]'h0).key).owner ≠ routerProgId)
    (hRun : routerEntry ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas signers ix routerProgId linkedMatcher
        matcherLinkedProgs) = .ok () sPost) :
    ∃ h3 : 3 ≤ metas.length, RouterOk c metas signers ix sPost h3 := by
  let sPre := serializeTxWithLinkedCpi c metas signers ix routerProgId linkedMatcher
    matcherLinkedProgs
  have hv : ValidSerializedInput sPre ACC_MEM_LO (txAccSpecs c metas signers)
      (UInt64.ofNat ix.size) :=
    serializeTxWithLinkedCpi_valid_input_of_bounds c metas signers ix routerProgId linkedMatcher
      matcherLinkedProgs hB
  change routerEntry ACC_MEM_LO sPre = .ok () sPost at hRun
  rw [routerEntry_eq] at hRun
  unfold VerifiedCpiHandler2.entry at hRun
  obtain ⟨p, s1, hParse, hRun1⟩ := (bind_ok_iff _ _ _ _ _).mp hRun
  obtain ⟨h3, hNd, rfl, rfl⟩ := parsePrefixStrict_ok_elim Err.invalidAccountData hB
    (by decide) hv hParse
  refine ⟨h3, ?_⟩
  let S := HandlerContract.canonical hB routerProgId
  have hFull : ∀ j : RSlot, S.nonDup (prefixIndex 3 h3 j) = true := by
    intro j
    have h := hNd j
    change (!((txAccSpecs c metas signers)[j.val]'(by
      rw [txAccSpecs_length]
      omega)).isDup) = true
    rw [h]
    rfl
  let x := Query.inputs c metas signers ix routerProgId (prefixIndex 3 h3)
  let p := Query.slotCursor S (prefixIndex 3 h3)
  change routerHandler.run getClockSlot p sPre = .ok () sPost at hRun1
  have hSpPre : sPre.stackSp = STACK_MEM_HI := rfl
  obtain ⟨w, hTime, hExec, hSpW, _⟩ :=
    LeanSVM.Verify.SlotFrameAuto.getClockSlot_succeeds sPre
      (by
          rw [MathSpecs.StackRoom, hSpPre]
          decide) (by
          rw [hSpPre]
          decide)
  have hMemW : ∀ y : Ptr, STACK_MEM_HI.toNat ≤ y.toNat → w.mem y = S.sPre.mem y :=
    fun y hy => (hExec.memEq y hy (fun h => h)).trans rfl
  have hHiLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have packet : p.ix.len.toNat = x.ix.size := S.ixSlice_len_toNat
  have reads : (8 : UInt64).toNat ≤ x.ix.size → Query.Decodes (8 : UInt64).toNat x p sPre :=
    fun hIx => Query.decodeSlots S (prefixIndex 3 h3) hFull
      (Query.Update.memStackOr_of_mem_eq (show sPre.mem = S.sPre.mem from rfl)) hIx
  have hSpWn : w.stackSp.toNat = STACK_MEM_HI.toNat - 40 := by
    rw [hSpW, hSpPre]
  have hSlotB : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by
          rw [txAccSpecs_length]
          exact hj)).isDup = false →
      ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ∧
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 +
        (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 < 2 ^ 64 := by
    intro j hj hnd
    have hI := serializeTx_slot_info c metas signers ix routerProgId hB hj hnd
    have hP := hv.accPtr_toNat (k := j) (by
        rw [txAccSpecs_length]
        omega)
    exact ⟨by
        rw [hP]
        omega, hI.2.1⟩
  have hB0 := hSlotB 0 (by omega) (hNd 0)
  have hB1 := hSlotB 1 (by omega) (hNd 1)
  have hB2 := hSlotB 2 (by omega) (hNd 2)
  have hRoomN : STACK_MEM_LO.toNat + 16 + 0 + 128 ≤ w.stackSp.toNat ∧
      w.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSpWn]
    decide
  have hP2key : ACC_MEM_LO.toNat ≤ (p.slot 2).keyPtr.toNat ∧ (p.slot 2).keyPtr.toNat + 32 ≤ 2 ^ 64 := by
    change ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + 8).toNat ∧
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 + 8).toNat + 32 ≤ 2 ^ 64
    have h8n : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega), h8n]
    omega
  obtain ⟨a, b, fs₁, fs₂, groups, count, sPre', uPost, hEv, hTrace, hData, _, _, _, hUHand,
      hULink, hAbove⟩ :=
    DslBoundCpiExt.VerifiedCpiHandler2.only_invokes_bound_ext routerHandler routerCpiSpec rfl
      routerHandler_bounded packet reads hTime (by decide)
      (fun _ _ => by
          change 9 ≤ 16
          decide) (by decide)
      (fun _ _ => by
          change 40 + 72 * 1 ≤ 128
          decide) (fun _ _ => hRoomN)
      (fun _ _ e he => by
        simp only [routerCpiSpec, BoundCpiSpecExt.unsigned, routerCpiEntries,
          BoundEntries.cons, BoundEntries.nil, List.mem_singleton] at he
        subst he
        change ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat ∧
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1).toNat + 88 ≤ 2 ^ 64
        omega)
      (Nat.le_trans (by
          rw [hSpWn]
          decide) (Nat.le_trans hHiLo hP2key.1))
      hP2key.2 hRun1
  obtain ⟨hIxSz, hGuard, hAmt, hCnt, hTot, hb, hfs1, hfs2⟩ := routerHandler_eval_ok_elim hEv
  obtain ⟨hSat, _, hReadA⟩ := (guardedRead_eval_ok_iff _ _ _ _ _ _).mp hGuard
  have hS0 : routerStateSpec.Sat x 0 := hSat (0, routerStateSpec) (by simp [routerHandler])
  have hS1 : matcherAcctSpec.Sat x 1 := hSat (1, matcherAcctSpec) (by simp [routerHandler])
  have ha : a = (byteArrayReadU64 ix 0,
      byteArrayReadU64 (c.acctOrEmpty (metas[0]'(by omega)).key).data 0,
      byteArrayReadU64 (c.acctOrEmpty (metas[0]'(by omega)).key).data 8) := by
    dsimp only [routerHandler, Query.arg, Query.word, Query.pure, Query.bind, Bind.bind,
      Except.bind, Pure.pure, Except.pure] at hReadA
    exact (Except.ok.inj hReadA).symm
  have hwrt0 : metaIsWritable metas (metas[0]'(by omega)).key = true := hS0.writable rfl
  have hwrt1 : metaIsWritable metas (metas[1]'(by omega)).key = true := hS1.writable rfl
  have hown0 : (c.acctOrEmpty (metas[0]'(by omega)).key).owner = routerProgId := hS0.owner
  have hsz0 : 64 ≤ (c.acctOrEmpty (metas[0]'(by omega)).key).data.size := hS0.minSize_le
  have hsz1 : 16 ≤ (c.acctOrEmpty (metas[1]'(by omega)).key).data.size := hS1.minSize_le
  have hKey : byteArrayReadPubkey (c.acctOrEmpty (metas[0]'(by omega)).key).data 32 =
      matcherProgId := (hStored (by omega)).resolve_right (fun h => h hown0)
  have hI0 := serializeTx_slot_info c metas signers ix routerProgId hB
    (show 0 < metas.length by omega) (hNd 0)
  have hI1 := serializeTx_slot_info c metas signers ix routerProgId hB
    (show 1 < metas.length by omega) (hNd 1)
  let q0 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0
  let q1 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1
  let d0 := AccountView.dataPtr q0
  let d1 := AccountView.dataPtr q1
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hq0 : q0.toNat + 88 + (c.acctOrEmpty (metas[0]'(by omega)).key).data.size + 10240 <
      2 ^ 64 := hB0.2
  have hq1 : q1.toNat + 88 + (c.acctOrEmpty (metas[1]'(by omega)).key).data.size + 10240 <
      2 ^ 64 := hB1.2
  have hd0 : d0.toNat = q0.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hd1 : d1.toNat = q1.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hDisj01 : q0.toNat + 88 + (c.acctOrEmpty (metas[0]'(by omega)).key).data.size + 10240 ≤
        q1.toNat ∨
      q1.toNat + 88 + (c.acctOrEmpty (metas[1]'(by omega)).key).data.size + 10240 ≤ q0.toNat := by
    rcases serializeTx_nonDup_disj_slots c metas signers ix routerProgId hB
      (show 0 < metas.length by omega) (show 1 < metas.length by omega) (by decide)
      (hNd 0) (hNd 1) with h | h
    · change q0.toNat + 88 + _ + _ ≤ q1.toNat at h
      exact Or.inl (by omega)
    · change q1.toNat + 88 + _ + _ ≤ q0.toNat at h
      exact Or.inr (by omega)
  -- router writes
  let mid := Contract.writeWords (AccountView.dataPtr (p.slot routerHandler.second))
    (Contract.writeWords (AccountView.dataPtr (p.slot routerHandler.first)) w fs₁) fs₂
  have hMidEq : mid = (w.writeU64 (d0 + 0) b.1).writeU64 (d0 + 8) b.2 := by
    dsimp only [mid]
    rw [hfs1, hfs2]
    rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hd8 : (d0 + 8).toNat = d0.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hMidOut : ∀ y : Ptr, ¬ inSpanNat d0 16 y → mid.mem y = w.mem y := by
    intro y hy
    unfold inSpanNat at hy
    rw [hMidEq, mem_writeU64_outside_span _ (d0 + 8) y _ (by omega)
        (by
            unfold inSpan
            rw [hd8]
            omega),
      mem_writeU64_outside_span _ (d0 + 0) y _ (by
          rw [u64_add_0]
          omega)
        (by
            unfold inSpan
            rw [u64_add_0]
            omega)]
  have hSpMid : mid.stackSp = w.stackSp := by
    rw [hMidEq]
    rfl
  have hUAcc : ∀ y : Ptr, ACC_MEM_LO.toNat ≤ y.toNat → uPost.mem y = mid.mem y :=
    fun y hy => hAbove y (by
        rw [hSpWn]
        exact Nat.le_trans (by decide) (Nat.le_trans hHiLo hy))
  have hUSer : ∀ y : Ptr, ACC_MEM_LO.toNat ≤ y.toNat → ¬ inSpanNat d0 16 y →
      uPost.mem y = (serializeTx c metas signers ix routerProgId).mem y := by
    intro y hy hout
    rw [hUAcc y hy, hMidOut y hout, hMemW y (Nat.le_trans hHiLo hy)]
    rfl
  -- the CPI target is the registered matcher
  have hTgt : routerCpiSpec.target.read mid p = matcherProgId := by
    have hPres := routerHandler_preserves_storedTarget (w := w) (p := p) hEv
      (by
          change d0.toNat + 64 < 2 ^ 64
          omega)
    change routerMatcherTarget.read mid p = routerMatcherTarget.read w p at hPres
    change routerMatcherTarget.read mid p = matcherProgId
    rw [hPres]
    dsimp only [routerMatcherTarget, CpiTarget.storedKey, TargetKey.read, Query.Key.ptr]
    change readPubkey w (d0 + 32) = matcherProgId
    have hF0 := ConstructiveChainAuto.slotFacts S (k := 0) (by omega) (hFull 0)
    have hRP := hF0.readPubkey 32 (by
      change 32 + 32 ≤ (c.acctOrEmpty (metas[0]'(by omega)).key).data.size
      omega)
    have h32n : (32 : UInt64).toNat = 32 := rfl
    have h32 : (d0 + 32).toNat = d0.toNat + 32 := u64_add_toNat_noWrap (by omega)
    rw [readPubkey_of_acc_mem_eq (s₂ := S.sPre)
      (fun y hy => hMemW y (Nat.le_trans hHiLo hy))
      (by
          rw [h32, hd0]
          have := hB0.1
          change ACC_MEM_LO.toNat ≤ q0.toNat at this
          omega)
      (by
          rw [h32, hd0]
          omega)]
    change readPubkey S.sPre (AccountView.dataPtr (S.slotPtr 0) + 32) = matcherProgId
    exact hRP.trans hKey
  rw [hTgt] at hTrace
  have hUCpi : uPost.cpiHandler = matcherNamed.cpiHandler :=
    hUHand.trans hExec.cpiEq
  obtain ⟨hProg, cs, cs', hMar, hDisp, hProp⟩ :=
    matcherNamed.boundTrace_runs_callee hTrace hUCpi
  change isProgInv matcherProgId uPost.mem _ at hProg
  change marshalCpiCalleeState matcherProgId uPost.mem _ = some cs at hMar
  change matcherEntry ACC_MEM_LO cs = .ok () cs' at hDisp
  have hReg : pubkeyToBytes matcherNamed.programId ∈ uPost.linkedCalleeProgs := by
    rw [hULink, hExec.linkEq]
    change pubkeyToBytes matcherProgId ∈ [pubkeyToBytes matcherProgId]
    exact List.mem_singleton.mpr rfl
  have hMode := matcherNamed.cpiModeOf_committed hTrace hReg
  change BoundCpiTrace matcherProgId (p.slot 2) ⟨mid.stackSp - 16, UInt64.ofNat 9⟩
    (toMetaEntries p routerCpiEntries.list) (toAccountViews p routerCpiEntries.list)
    groups count sPre' uPost sPost
    (callArgs (mid.stackSp - 16 - 0 - 128) (toMetaEntries p routerCpiEntries.list)
      (toAccountViews p routerCpiEntries.list) groups count) at hTrace
  change memReadBytes uPost.mem (CpiCallArgs.inv
    (callArgs (mid.stackSp - 16 - 0 - 128) (toMetaEntries p routerCpiEntries.list)
      (toAccountViews p routerCpiEntries.list) groups count) uPost).dataPtr 9 =
    (matchFillIx a.1).toBytes at hData
  change marshalCpiCalleeState matcherProgId uPost.mem (CpiCallArgs.inv
    (callArgs (mid.stackSp - 16 - 0 - 128) (toMetaEntries p routerCpiEntries.list)
      (toAccountViews p routerCpiEntries.list) groups count) uPost) = some cs at hMar
  change proposal
    (callArgs (mid.stackSp - 16 - 0 - 128) (toMetaEntries p routerCpiEntries.list)
      (toAccountViews p routerCpiEntries.list) groups count) uPost =
    commitCpiCalleeWritable uPost.mem (CpiCallArgs.inv
      (callArgs (mid.stackSp - 16 - 0 - 128) (toMetaEntries p routerCpiEntries.list)
        (toAccountViews p routerCpiEntries.list) groups count) uPost) cs' at hProp
  have hMetas := hTrace.metasEq
  have hInfos := hTrace.infosEq
  have hWB := hTrace.signed.writeback
  have hLens := hTrace.signed.dataLens
  let call := callArgs (mid.stackSp - 16 - 0 - 128) (toMetaEntries p routerCpiEntries.list)
    (toAccountViews p routerCpiEntries.list) groups count
  let inv := call.inv uPost
  let info := expectedCpiInfo sPre' call.infosPtr (p.slot 1)
  have hInfos' : inv.infos = [info] := by
    change (call.inv uPost).infos = _
    rw [hInfos]
    rfl
  have hMetas' : decodeCpiMetas uPost.mem inv.metasPtr inv.metasLen.toNat =
      [expectedCpiMeta (p.slot 1) 1 0] := hMetas
  have hRes : resolveCpiInfos uPost.mem inv = some [info] := by
    unfold resolveCpiInfos cpiInfoPool
    rw [hInfos', hMetas']
    have hK : cpiInfoKey uPost.mem info =
        cpiMetaKey uPost.mem (expectedCpiMeta (p.slot 1) 1 0) := rfl
    simp [resolveKeys, resolveKey, hK]
  have hSpecsOf : cpiCalleeAccSpecsOf uPost.mem inv [info] =
      [cpiCalleeAccSpec uPost.mem inv info] := rfl
  have hSpecs : cpiCalleeAccSpecs uPost.mem inv = [cpiCalleeAccSpec uPost.mem inv info] := by
    unfold cpiCalleeAccSpecs
    rw [hRes]
    exact hSpecsOf
  have hMar' : marshalCpiCalleeStateWith matcherProgId uPost.mem inv defaultCpiHandler = some cs :=
    hMar
  have hvc := marshalCpiCalleeState_valid_input hMar'
  have hPid := marshalCpiCalleeState_progId hMar'
  rw [hSpecs] at hvc hPid
  let spec := cpiCalleeAccSpec uPost.mem inv info
  have hndc : spec.isDup = false := rfl
  let qc := accPtr ACC_MEM_LO [spec] 0
  have hSlotC := hvc.slotsValid 0 Nat.zero_lt_one
  unfold ValidAccSlot at hSlotC
  simp only [List.getElem_cons_zero] at hSlotC
  change _ ∧ _ at hSlotC
  obtain ⟨_, _, hSW, _, _, hSOwn, hSLam, hSLen, _⟩ := hSlotC
  have hWB1 := matcherEntry_cpi_writable hvc hDisp
  have hAllows : cpiMetaAllowsWrite uPost.mem inv info = true := by
    rw [hSW] at hWB1
    change (if cpiMetaAllowsWrite uPost.mem inv info then (1 : UInt8) else 0) ≠ 0 at hWB1
    cases h : cpiMetaAllowsWrite uPost.mem inv info
    · rw [h] at hWB1
      exact absurd rfl hWB1
    · rfl
  have hElim := matcherEntry_cpi_elim hvc hndc hDisp
  obtain ⟨hOwnEq, hSzC, _, _, hAmtC, hFC, hVC, hCs'⟩ := hElim
  -- caller-side views of the matcher account
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have h72n : (72 : UInt64).toNat = 72 := rfl
  have h80n : (80 : UInt64).toNat = 80 := rfl
  have hq1Lo : ACC_MEM_LO.toNat ≤ q1.toNat := hB1.1
  have hq140 : (q1 + 40).toNat = q1.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have hq172 : (q1 + 72).toNat = q1.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hq180 : (q1 + 80).toNat = q1.toNat + 80 := u64_add_toNat_noWrap (by omega)
  have hOut0 : ∀ y : Ptr, q1.toNat ≤ y.toNat →
      y.toNat < q1.toNat + 88 + (c.acctOrEmpty (metas[1]'(by omega)).key).data.size + 10240 →
      ¬ inSpanNat d0 16 y := by
    intro y h1 h2
    unfold inSpanNat
    rcases hDisj01 with h | h
    all_goals omega
  have hUQ1 : ∀ y : Ptr, q1.toNat ≤ y.toNat →
      y.toNat < q1.toNat + 88 + (c.acctOrEmpty (metas[1]'(by omega)).key).data.size + 10240 →
      uPost.mem y = (serializeTx c metas signers ix routerProgId).mem y :=
    fun y h1 h2 => hUSer y (Nat.le_trans hq1Lo h1) (hOut0 y h1 h2)
  have hR64 : ∀ a : Ptr, q1.toNat ≤ a.toNat →
      a.toNat + 8 ≤ q1.toNat + 88 + (c.acctOrEmpty (metas[1]'(by omega)).key).data.size →
      memReadU64 uPost.mem a = (serializeTx c metas signers ix routerProgId).readU64 a := by
    intro a h1 h2
    rw [memReadU64_eq_readU64]
    exact readU64_eq_of_memEqRange (by omega) fun x ⟨hx1, hx2⟩ => hUQ1 x (by omega) (by omega)
  have hLenO : memReadU64 uPost.mem (q1 + 80) =
      UInt64.ofNat (c.acctOrEmpty (metas[1]'(by omega)).key).data.size := by
    rw [hR64 (q1 + 80) (by omega) (by omega)]
    exact hI1.2.2.2.2.2.2.1
  have hOwnO : memReadPubkey uPost.mem (q1 + 40) =
      (c.acctOrEmpty (metas[1]'(by omega)).key).owner := by
    rw [memReadPubkey_eq_readPubkey uPost]
    refine (readPubkey_eq_of_bytes32 (s1 := uPost)
      (s2 := serializeTx c metas signers ix routerProgId) (by omega)
      (fun x h1 h2 => hUQ1 x (by omega) (by omega))).trans ?_
    exact hI1.2.2.2.2.1
  have hInfoOwner : info.ownerPtr = q1 + 40 := rfl
  have hInfoLam : info.lamportsPtr = q1 + 72 := rfl
  have hInfoData : info.dataPtr = d1 := rfl
  have hPidV : matcherProgId = memReadPubkey uPost.mem (q1 + 40) := by
    rw [← hPid, ← hOwnEq]
    exact hSOwn
  have hown1 : (c.acctOrEmpty (metas[1]'(by omega)).key).owner = matcherProgId := by
    rw [← hOwnO, ← hPidV]
  have hMemEq : memEq32 uPost.mem info.ownerPtr inv.progKeyPtr = true := by
    rw [memEq32_iff_memReadPubkey, hInfoOwner, ← hPidV,
      memReadPubkey_eq_readPubkey uPost]
    exact hTrace.targetEq.symm
  have hFind : inv.infos.find? (fun j => memEq32 uPost.mem j.keyPtr info.keyPtr) = some info := by
    rw [hInfos']
    have hRefl : memEq32 uPost.mem info.keyPtr info.keyPtr = true := by
      rw [memEq32_iff_memReadPubkey]
    simp only [List.find?_cons, hRefl]
  have hActive : info ∈ cpiActiveInfos uPost.mem inv :=
    mem_cpiActiveInfos_of_writable_find? uPost.mem inv info hTrace.privValid hAllows hFind
  have hLensI := List.all_eq_true.mp hLens info hActive
  change (if !cpiMetaAllowsWrite uPost.mem inv info then true
    else if !memEq32 uPost.mem info.ownerPtr inv.progKeyPtr then _ else _) = true at hLensI
  simp only [hAllows, hMemEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLensI
  obtain ⟨⟨⟨⟨hDL, hDLMax⟩, _⟩, _⟩, _⟩ := hLensI
  have hDLen : info.dataLen = UInt64.ofNat (c.acctOrEmpty (metas[1]'(by omega)).key).data.size := by
    rw [hDL, hInfoLam]
    have h : q1 + 72 + 8 = q1 + 80 := by
      rw [UInt64.add_assoc]
      rfl
    rw [h, hLenO]
  have hSize1 : info.dataLen.toNat = (c.acctOrEmpty (metas[1]'(by omega)).key).data.size := by
    rw [hDLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hsz1 : 16 ≤ (c.acctOrEmpty (metas[1]'(by omega)).key).data.size := hsz1
  have h16 : 16 ≤ info.dataLen.toNat := by omega
  have hqcT : qc.toNat = ACC_MEM_LO.toNat + 8 := hvc.accPtr_toNat (k := 0) (Nat.zero_le _)
  have hqcNW : qc.toNat + 88 + info.dataLen.toNat + 10240 < 2 ^ 64 := by
    have hno : ACC_MEM_LO.toNat + 8 + totalAccsBytes [spec] + 8 + inv.dataLen.toNat + 32 < 2 ^ 64 :=
      hvc.noWrap
    have hTot := accOffsetNat_add_stride_le_total (show 0 < [spec].length from Nat.zero_lt_one)
    have hbd := accStride_bounds info.dataLen (by
      rw [show ABI.accStrideRoundAdd.toNat = ABI.accStrideRoundAdd.toNat from rfl, hSize1]
      exact hB.2.1 (metas[1]'(by omega)) (List.getElem_mem _))
    have hStr : ([spec][0]'Nat.zero_lt_one).stride =
        (info.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := rfl
    rw [hStr] at hTot
    have hAccVal : ACC_MEM_LO.toNat = 17179869184 := rfl
    omega
  have hDataC : ∀ i : Nat, i < info.dataLen.toNat →
      cs.mem (qc + 88 + UInt64.ofNat i) = uPost.mem (q1 + 88 + UInt64.ofNat i) := by
    intro i hi
    have h := marshalCpiCalleeState_data_byte hMar' hRes (k := 0) Nat.zero_lt_one
      (by
          simp only [hSpecs, List.getElem_cons_zero]
          rfl) (off := i) hi
    rw [hSpecs] at h
    exact h
  have hDataW : ∀ off : Nat, off + 8 ≤ 16 →
      cs.readU64 (qc + 88 + UInt64.ofNat off) =
        byteArrayReadU64 (c.acctOrEmpty (metas[1]'(by omega)).key).data off := by
    intro off hoff
    have h := marshalCpiCalleeState_data_u64 hMar' hRes (k := 0) Nat.zero_lt_one
      (by
          simp only [hSpecs, List.getElem_cons_zero]
          rfl) (off := off) (by
        change off + 8 ≤ info.dataLen.toNat
        omega) (by
        change d1.toNat + off + 8 ≤ 2 ^ 64
        omega)
    rw [hSpecs] at h
    change cs.readU64 (qc + 88 + UInt64.ofNat off) =
      memReadU64 uPost.mem (d1 + UInt64.ofNat off) at h
    have hdo : (d1 + UInt64.ofNat off).toNat = d1.toNat + off :=
      u64_add_ofNat_toNat_noWrap (by omega)
    rw [h, hR64 _ (by omega) (by omega)]
    exact byteArrayReadU64_eq_of_readU64 (off := off) (by omega) (by omega)
      (fun i hi => hI1.2.2.2.2.2.2.2.2.2 i hi)
  have hcf : cs.readU64 (qc + 88 + 0) =
      byteArrayReadU64 (c.acctOrEmpty (metas[1]'(by omega)).key).data 0 := hDataW 0 (by decide)
  have hcv : cs.readU64 (qc + 88 + 8) =
      byteArrayReadU64 (c.acctOrEmpty (metas[1]'(by omega)).key).data 8 := hDataW 8 (by decide)
  -- instruction data
  have hIxLen9 : inv.dataLen = 9 := hTrace.wire.dataLen
  have hAmtEq : cs.readU64 (afterAccsPtr ACC_MEM_LO [spec] + 8 + 1) = a.1 := by
    let r := afterAccsPtr ACC_MEM_LO [spec] + 8 + 1
    let s0 := cs.writeU64 r a.1
    have hBytes : ∀ k : Nat, k < 8 → cs.mem (r + UInt64.ofNat k) = s0.mem (r + UInt64.ofNat k) := by
      intro k hk
      have hix := marshalCpiCalleeState_ix_byte hMar' (off := 1 + k) (by
        rw [hIxLen9]
        change 1 + k < 9
        omega)
      rw [hSpecs] at hix
      have hr : r + UInt64.ofNat k =
          afterAccsPtr ACC_MEM_LO [spec] + 8 + UInt64.ofNat (1 + k) := by
        rw [UInt64.ofNat_add, show (UInt64.ofNat 1 : UInt64) = 1 from rfl]
        simp only [r, UInt64.add_assoc]
      rw [MemBytes.writeU64_mem_byte cs r a.1 hk, hr, hix]
      have hL : memReadBytes uPost.mem inv.dataPtr 9 = 1 :: u64ToLeBytes a.1 := hData
      simp only [memReadBytes, u64ToLeBytes, List.cons.injEq, UInt64.add_assoc] at hL
      obtain ⟨_, h0, h1, h2, h3, h4, h5, h6, h7, _⟩ := hL
      rw [show (UInt64.ofNat (1 + k) : UInt64) = 1 + UInt64.ofNat k by
        rw [UInt64.ofNat_add]
        rfl]
      have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0.trans (by simp)
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
    have h := readU64_of_bytes (s1 := cs) (s2 := s0) (p := r) (q := r) hBytes
    exact h.trans (SvmState.readU64_writeU64_same cs r a.1)
  have ha1 : a.1 = byteArrayReadU64 ix 0 := by rw [ha]
  rw [hAmtEq, ha1] at hVC hCs'
  change cs' = ((cs.writeU64 (qc + 88 + 0) (cs.readU64 (qc + 88 + 0) + 1)).writeU64 (qc + 88 + 8)
    (cs.readU64 (qc + 88 + 8) + byteArrayReadU64 ix 0)) at hCs'
  rw [hcf, hcv] at hCs'
  change cs.readU64 (qc + 88 + 0) < cs.readU64 (qc + 88 + 0) + 1 at hFC
  change cs.readU64 (qc + 88 + 8) ≤ cs.readU64 (qc + 88 + 8) + byteArrayReadU64 ix 0 at hVC
  rw [hcf] at hFC
  rw [hcv] at hVC
  have hFLt := lt_add_one_toNat hFC
  have hVLt := le_add_toNat hVC
  have hc88 : (qc + 88).toNat = qc.toNat + 88 := u64_add_ofNat_toNat_noWrap (a := qc) (k := 88) (by omega)
  have hc96 : (qc + 88 + 8).toNat = qc.toNat + 96 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega), hc88, h8]
  have hCsFrame : ∀ y : Ptr, ¬ inSpanNat (qc + 88) 16 y → cs'.mem y = cs.mem y := by
    intro y hout
    unfold inSpanNat at hout
    rw [hCs', mem_writeU64_outside_span _ (qc + 88 + 8) y _ (by omega)
        (by
            unfold inSpan
            omega),
      mem_writeU64_outside_span _ (qc + 88 + 0) y _ (by
          rw [u64_add_0]
          omega)
        (by
            unfold inSpan
            rw [u64_add_0]
            omega)]
  have hCommit := commit_one_frame (q := q1) (qc := qc) (cs := cs) (cs' := cs') hRes hSpecsOf rfl
    hAllows (by omega) hqcNW h16 hInfoOwner hInfoLam rfl
    (by
      have h := hTrace.wire.infosEnd
      change call.infosPtr.toNat + 56 * 1 ≤ STACK_MEM_HI.toNat at h
      change call.infosPtr.toNat + 56 ≤ ACC_MEM_LO.toNat
      omega)
    hSOwn hSLam hSLen (hLenO.trans hDLen.symm) hDataC hCsFrame
  have hProp' : ∀ y, proposal call uPost y = commitCpiCalleeWritable uPost.mem inv cs' y :=
    fun y => congrFun hProp y
  have hMode' : cpiModeOf uPost inv = .committed := hMode
  have hd116 : ∀ y : Ptr, ACC_MEM_LO.toNat ≤ y.toNat → ¬ inSpanNat d1 16 y →
      sPost.mem y = uPost.mem y := by
    intro y hy hout
    have h := hWB y
    change sPost.mem y = if cpiAddrWritable uPost.mem (proposal call uPost) inv y
      (cpiModeOf uPost inv) then proposal call uPost y else uPost.mem y at h
    rw [h, hProp', hCommit y hy, ite_eq_right (show ¬ ((q1 + 88).toNat ≤ y.toNat ∧
      y.toNat < (q1 + 88).toNat + 16) from hout), ite_self]
  have hd1In : ∀ y : Ptr, inSpanNat d1 16 y →
      sPost.mem y = cs'.mem (qc + 88 + UInt64.ofNat (y.toNat - (q1.toNat + 88))) := by
    intro y hin
    have hin' := hin
    unfold inSpanNat at hin'
    have hWr : cpiAddrWritable uPost.mem (proposal call uPost) inv y (cpiModeOf uPost inv) =
        true := by
      refine cpiAddrWritable_mono_mode _ _ _ _ _ (cpiAddrWritable_of_owned_data _ _ _ info _
        hActive hAllows hMemEq ?_ hDLMax ?_)
      · have : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
        omega
      · rw [hInfoData, UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap (by omega)]
        omega
    have h := hWB y
    change sPost.mem y = if cpiAddrWritable uPost.mem (proposal call uPost) inv y
      (cpiModeOf uPost inv) then proposal call uPost y else uPost.mem y at h
    rw [h, ite_eq_left hWr, hProp', hCommit y (by omega),
      ite_eq_left (show (q1 + 88).toNat ≤ y.toNat ∧ y.toNat < (q1 + 88).toNat + 16 from hin)]
  have hd18 : (d1 + 8).toNat = d1.toNat + 8 := u64_add_toNat_noWrap (by
    have : (8 : UInt64).toNat = 8 := rfl
    omega)
  have hRead1 : ∀ off : Nat, off + 8 ≤ 16 →
      sPost.readU64 (d1 + UInt64.ofNat off) = cs'.readU64 (qc + 88 + UInt64.ofNat off) := by
    intro off hoff
    refine readU64_of_bytes fun k hk => ?_
    have hy : (d1 + UInt64.ofNat off + UInt64.ofNat k).toNat = d1.toNat + off + k := by
      have h1 : (d1 + UInt64.ofNat off).toNat = d1.toNat + off :=
        u64_add_ofNat_toNat_noWrap (by omega)
      rw [u64_add_ofNat_toNat_noWrap (by omega), h1]
    rw [hd1In _ (by
        unfold inSpanNat
        omega), hy,
      show d1.toNat + off + k - (q1.toNat + 88) = off + k by omega, UInt64.ofNat_add,
      ← UInt64.add_assoc]
  have hRead0 : ∀ off : Nat, off + 8 ≤ 16 →
      sPost.readU64 (d0 + UInt64.ofNat off) = mid.readU64 (d0 + UInt64.ofNat off) := by
    intro off hoff
    refine readU64_of_bytes fun k hk => ?_
    have hy : (d0 + UInt64.ofNat off + UInt64.ofNat k).toNat = d0.toNat + off + k := by
      have h1 : (d0 + UInt64.ofNat off).toNat = d0.toNat + off :=
        u64_add_ofNat_toNat_noWrap (by omega)
      rw [u64_add_ofNat_toNat_noWrap (by omega), h1]
    have hLo : ACC_MEM_LO.toNat ≤ (d0 + UInt64.ofNat off + UInt64.ofNat k).toNat := by
      have := hB0.1
      change ACC_MEM_LO.toNat ≤ q0.toNat at this
      omega
    have hN1 : ¬ inSpanNat d1 16 (d0 + UInt64.ofNat off + UInt64.ofNat k) := by
      unfold inSpanNat
      rcases hDisj01 with h | h
      all_goals omega
    rw [hd116 _ hLo hN1, hUAcc _ hLo]
  refine
    { nonDup0 := hNd 0, nonDup1 := hNd 1, nonDup2 := hNd 2, wrt0 := hwrt0, wrt1 := hwrt1
      own0 := hown0, own1 := hown1, size0 := hsz0, size1 := hsz1, ixSize := hIxSz
      amtNe := ha1 ▸ hAmt
      cntLt := by
        have h := hCnt
        rw [ha] at h
        exact h
      totLt := by
        have h := hTot
        rw [ha] at h
        exact h
      fillsLt := hFLt, volLt := hVLt
      frame := ?_, cnt := ?_, tot := ?_, fills := ?_, vol := ?_ }
  · intro y hy h0 h1
    rw [hd116 y hy h1]
    exact hUSer y hy h0
  · refine (hRead0 0 (by decide)).trans ?_
    rw [hMidEq, show (UInt64.ofNat 0 : UInt64) = 0 from rfl,
      MemBytes.readU64_writeU64_disj _ (d0 + 8) (d0 + 0) _ (by omega)
        (by
            rw [u64_add_0]
            omega) (Or.inl (by
            rw [u64_add_0]
            omega)),
      SvmState.readU64_writeU64_same, hb, ha]
  · refine (hRead0 8 (by decide)).trans ?_
    rw [hMidEq, show (UInt64.ofNat 8 : UInt64) = 8 from rfl, SvmState.readU64_writeU64_same,
      hb, ha]
  · refine (hRead1 0 (by decide)).trans ?_
    rw [hCs', show (UInt64.ofNat 0 : UInt64) = 0 from rfl,
      MemBytes.readU64_writeU64_disj _ (qc + 88 + 8) (qc + 88 + 0) _ (by omega)
        (by
            rw [u64_add_0]
            omega) (Or.inl (by
            rw [u64_add_0]
            omega)),
      SvmState.readU64_writeU64_same]
  · refine (hRead1 8 (by decide)).trans ?_
    rw [hCs', show (UInt64.ofNat 8 : UInt64) = 8 from rfl, SvmState.readU64_writeU64_same]

end LeanSVM.Verify.DslCalleeCompRouterElim

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCalleeCompRouterElim."
