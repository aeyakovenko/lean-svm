import LeanSVM.Verify.DslCalleeCompSpecTest

/-!
# LeanSVM.Verify.DslCalleeCompJointTest

Concrete `matcherEntry` preservation lemmas (direct and joint-invariant) and the concrete
`matcherCalleeIff : CalleeIffContract (Fin 1)` with its bidirectional `iff` proved.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeCompJointTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslFootprintFrame LeanSVM.Verify.DslCalleeComp LeanSVM.Verify.DslCalleeCompIff
open LeanSVM.Verify.DslCalleeCompTest LeanSVM.Verify.DslCalleeCompRejectTest
open LeanSVM.Verify.DslCalleeCompInvTest LeanSVM.Verify.DslCalleeCompSpecTest

theorem matcherEntry_direct_preserves
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix) (hInv : MatcherLedgerInv c) :
    MatcherLedgerInv (executeChainTxnWithCpi c matcherProgId matcherEntry metas signers ix hCpi) := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases hRun : matcherEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix matcherProgId hCpi) with
  | err _ _ => exact hInv
  | ok u sPost =>
    cases u
    exact (matcherEntry_ok_preserves_and_post hB hInv hRun).1

theorem matcherEntry_direct_post
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (hB : AgaveTxBounds c metas signers ix) (hInv : MatcherLedgerInv c) :
    let c' := executeChainTxnWithCpi c matcherProgId matcherEntry metas signers ix hCpi
    c' = c ∨ MatcherPostRel c c' := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases hRun : matcherEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix matcherProgId hCpi) with
  | err _ _ => exact Or.inl rfl
  | ok u sPost =>
    cases u
    exact Or.inr (matcherEntry_ok_preserves_and_post hB hInv hRun).2.1

theorem matcherEntry_preserves_joint
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hJ : JointRouterMatcherInv c)
    (hRun : matcherEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix matcherProgId defaultCpiHandler) =
      .ok () sPost) :
    JointRouterMatcherInv (commitTx c metas signers sPost) := by
  have hRes := matcherEntry_ok_preserves_and_post hB hJ.2.1 hRun
  obtain ⟨hR', hRT⟩ := hRes.2.2 hJ.1
  exact ⟨hR', hRes.1, Nat.le_trans hRT (Nat.le_trans hJ.2.2 hRes.2.1.2)⟩

theorem commitTx_acct_owner_of_mem_agree
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hHdr : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(txAccSpecs_length c metas signers ▸ hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      ∀ x : UInt64, p.toNat + 40 ≤ x.toNat → x.toNat < p.toNat + 72 →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {k : Pubkey} {a : ChainAcct} (hk : (commitTx c metas signers sPost).accts k = some a)
    (hNz : a.owner ≠ Pubkey.zero) :
    ∃ a0, c.accts k = some a0 ∧ a0.owner = a.owner := by
  rcases commitTx_accts_cases c metas signers sPost k with hEq | ⟨j, hj, hkj, _, hnd, hVal⟩
  · exact ⟨a, hEq ▸ hk, rfl⟩
  · rw [hVal] at hk
    split at hk
    · cases hk
    · cases hk
      have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
      have hP40 : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
        u64_add_toNat_noWrap (by
          have := hIj.2.1
          have : ABI.accOwnerOffset.toNat = 40 := rfl
          omega)
      have hOwEq : readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) =
          (c.acctOrEmpty k).owner := by
        rw [readPubkey_eq_of_bytes32
          (s1 := sPost) (s2 := serializeTx c metas signers ix progId)
          (by
            rw [hP40]
            have := hIj.2.1
            omega)
          (fun x hx1 hx2 => by
            rw [hP40] at hx1 hx2
            exact hHdr j hj hnd x hx1 hx2)]
        rw [hIj.2.2.2.2.1, hkj]
      have hOw : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
          (((txAccSpecs c metas signers)[j]'(txAccSpecs_length c metas signers ▸ hj)).isExecutable != 0)).owner =
          (c.acctOrEmpty k).owner := by
        rw [readChainAcctFromSlot_owner]
        exact hOwEq
      cases hC : c.accts k with
      | none =>
        have hZ : (c.acctOrEmpty k).owner = Pubkey.zero := by
          unfold Chain.acctOrEmpty
          rw [hC]
        rw [hOw, hZ] at hNz
        exact absurd rfl hNz
      | some a0 =>
        have hOr : (c.acctOrEmpty k).owner = a0.owner := by
          unfold Chain.acctOrEmpty
          rw [hC]
        exact ⟨a0, rfl, (hOw.trans hOr).symm⟩

theorem matcherEntry_preserves_strictJoint
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hSJ : StrictJointInv c)
    (hRun : matcherEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix matcherProgId defaultCpiHandler) =
      .ok () sPost) :
    StrictJointInv (commitTx c metas signers sPost) := by
  refine ⟨matcherEntry_preserves_joint hB hSJ.1 hRun, fun k a hk hOwn => ?_⟩
  obtain ⟨hLen, _, _, hSz16, _, _, _, _, _, rfl⟩ := matcherEntry_ok_elim hB hRun
  have hnd0 := txAccSpecs_zero_isDup c metas signers hLen
  have hI0 := serializeTx_slot_info c metas signers ix matcherProgId hB hLen hnd0
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    (by
      have := hI0.2.1
      omega)
  have hD0NW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat + 16 < 2 ^ 64 := by
    have := hI0.2.1
    omega
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hD8 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + 8).toNat =
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).toNat + 8 :=
    u64_add_toNat_noWrap (by
      rw [h8n]
      omega)
  obtain ⟨a0, ha0, hOw0⟩ := commitTx_acct_owner_of_mem_agree (progId := matcherProgId) hB
    (fun j hj hnd x hx1 hx2 => by
      by_cases hj0 : j = 0
      · subst hj0
        rw [mem_writeU64_outside_span _ _ x _ (by
          rw [hD8]
          omega)
          (by
            unfold inSpan
            rw [hD8]
            omega)]
        rw [mem_writeU64_outside_span _ _ x _ (by
          rw [u64_add_0]
          omega)
          (by
            unfold inSpan
            rw [u64_add_0]
            omega)]
        rfl
      · have hDisj := serializeTx_nonDup_disj_slots c metas signers ix matcherProgId hB hLen hj
          (Ne.symm hj0) hnd0 hnd
        have hIj := serializeTx_slot_info c metas signers ix matcherProgId hB hj hnd
        have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        rw [mem_writeU64_outside_span _ _ x _ (by
          rw [hD8]
          omega) (by
          unfold inSpan
          rw [hD8]
          rcases hDisj with h0LtJ | hJLt0
          · omega
          · omega)]
        rw [mem_writeU64_outside_span _ _ x _ (by
          rw [u64_add_0]
          omega) (by
          unfold inSpan
          rw [u64_add_0]
          rcases hDisj with h0LtJ | hJLt0
          · omega
          · omega)]
        rfl)
    hk (by
      rw [hOwn]
      decide)
  exact hSJ.2 k a0 ha0 (hOw0.trans hOwn)

theorem txAccSpecs_dupIdx_lt {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {j : Nat} (hj : j < metas.length)
    (hDup : ((txAccSpecs c metas signers)[j]'(txAccSpecs_length c metas signers ▸ hj)).isDup = true) :
    ((txAccSpecs c metas signers)[j]'(txAccSpecs_length c metas signers ▸ hj)).dupIdx.toNat < j := by
  have hGo : ∀ (seenRev : List Pubkey) (ms : List TxAccMeta) (k : Nat)
      (hk : k < ms.length)
      (hd : ((txAccSpecsAux c metas signers seenRev ms)[k]'(by
        rw [txAccSpecsAux_length]
        exact hk)).isDup = true),
      ((txAccSpecsAux c metas signers seenRev ms)[k]'(by
        rw [txAccSpecsAux_length]
        exact hk)).dupIdx.toNat < seenRev.length + k := by
    intro seenRev ms
    induction ms generalizing seenRev with
    | nil =>
      intro k hk
      cases hk
    | cons m rest ih =>
      intro k hk hd
      cases k with
      | zero =>
        unfold txAccSpecsAux at hd ⊢
        dsimp only at hd ⊢
        cases hF : findKeyIdx m.key seenRev.reverse with
        | none => simp [hF] at hd
        | some idx =>
          simp only [hF, List.getElem_cons_zero] at hd ⊢
          have hLt : idx < seenRev.reverse.length := findKeyIdx_lt hF
          rw [List.length_reverse] at hLt
          rw [UInt8.toNat_ofNat']
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
      | succ k' =>
        unfold txAccSpecsAux at hd ⊢
        dsimp only at hd ⊢
        simp only [List.getElem_cons_succ] at hd ⊢
        have h := ih (m.key :: seenRev) k' (Nat.lt_of_succ_lt_succ hk) hd
        simp only [List.length_cons] at h
        omega
  unfold txAccSpecs
  simpa using hGo [] metas j hj hDup

private theorem parseSlotsStrict_ok_elim {s s1 : SvmState}
    {specs : List SerializedAccSpec} {ixLen : UInt64} (dupErr : UInt64)
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    (hDupLt : ∀ j (hj : j < specs.length), (specs[j]'hj).isDup = true → (specs[j]'hj).dupIdx.toNat < j) :
    ∀ k idx (_hBound : idx + k ≤ specs.length) (_hk : idx + k ≤ 255)
      {res : (Fin k → AccountView) × Ptr},
      parseSlotsStrict k (accPtr ACC_MEM_LO specs idx) dupErr s = .ok res s1 →
      s1 = s ∧ (∀ j : Fin k, (specs[idx + j.val]'(by omega)).isDup = false) := by
  intro k
  induction k with
  | zero =>
    intro idx _ _ res h
    simp only [parseSlotsStrict, Pure.pure, SolanaM.pure] at h
    cases h
    exact ⟨rfl, fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro idx hBound hk res h
    unfold parseSlotsStrict at h
    obtain ⟨u, s', hReq, h1⟩ := (bind_ok_iff _ _ _ _ _).mp h
    cases u
    obtain ⟨hNonDup, rfl⟩ := (requireNonDup_ok_iff _ _ _ _).mp hReq
    have hNdIdx : (specs[idx]'(by omega)).isDup = false := by
      cases hD : (specs[idx]'(by omega)).isDup with
      | false => rfl
      | true =>
        have hSlot := hv.slotsValid idx (by omega)
        unfold ValidAccSlot at hSlot
        simp only [hD, ↓reduceIte] at hSlot
        have hLt := hDupLt idx (by omega) hD
        rw [show s'.mem (accPtr ACC_MEM_LO specs idx) = s'.readU8 (accPtr ACC_MEM_LO specs idx) from rfl,
          hSlot.1] at hNonDup
        have hNonDupNat := congrArg UInt8.toNat hNonDup
        have h255 : ABI.nonDupMarker.toNat = 255 := rfl
        omega
    obtain ⟨next, s2, hNext, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
    have hNextEq := hv.nextCursor_at (k := idx) (by omega)
    rw [hNextEq] at hNext
    cases hNext
    obtain ⟨rest, s3, hRest, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
    simp only [Pure.pure, SolanaM.pure] at h3
    cases h3
    obtain ⟨rfl, hRestNd⟩ := ih (idx + 1) (by omega) (by omega) hRest
    refine ⟨rfl, fun j => Fin.cases ?_ ?_ j⟩
    · simpa [Nat.add_zero] using hNdIdx
    · intro j'
      simpa [Nat.add_assoc, Nat.add_comm 1 j'.val] using hRestNd j'

theorem validSerializedInput_with_linkedCalleeProgs {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (lp : List (List UInt8)) :
    ValidSerializedInput { s with linkedCalleeProgs := lp } input accs ixLen :=
  ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64, hv.numAccsEq, hv.slotsValid, hv.ixLenEq⟩

theorem serializeTxWithLinkedCpi_valid_input_of_bounds (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler)
    (lp : List (List UInt8)) (hB : AgaveTxBounds c metas signers ix) :
    ValidSerializedInput (serializeTxWithLinkedCpi c metas signers ix progId hCpi lp)
      ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
  validSerializedInput_with_linkedCalleeProgs
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB) lp

theorem parsePrefixStrict_ok_elim {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {s : SvmState} {n : Nat} (dupErr : UInt64)
    (hB : AgaveTxBounds c metas signers ix) (hn : n ≤ 255)
    (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size))
    {p : Query.Cursor (Fin n)} {s1 : SvmState}
    (hRun : parsePrefixStrict n ACC_MEM_LO dupErr s = .ok p s1) :
    ∃ (hLen : n ≤ metas.length),
      (∀ j : Fin n, ((txAccSpecs c metas signers)[j.val]'(by
        rw [txAccSpecs_length]
        exact Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false) ∧
      s1 = s ∧
      p = ⟨fun j : Fin n => accPtr ACC_MEM_LO (txAccSpecs c metas signers) j.val,
        { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8,
          len := UInt64.ofNat ix.size },
        afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size⟩ := by
  have hRun0 := hRun
  unfold parsePrefixStrict at hRun
  obtain ⟨num, s_num, hNum, h1⟩ := (bind_ok_iff _ _ _ _ _).mp hRun
  have hNumEq : num = UInt64.ofNat (txAccSpecs c metas signers).length ∧ s_num = s := by
    change SvmStep.ok (s.readU64 ACC_MEM_LO) s = .ok num s_num at hNum
    cases hNum
    exact ⟨hv.numAccsEq, rfl⟩
  rcases hNumEq with ⟨rfl, rfl⟩
  obtain ⟨hGe, h2⟩ := SvmPeel.bind_require_ok h1
  have hLen : n ≤ metas.length := by
    have hGe' := decide_eq_true_eq.mp hGe
    have h255 := hB.1
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      txAccSpecs_length, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hGe'
    exact hGe'
  have hLenSpecs : n ≤ (txAccSpecs c metas signers).length := by
    rw [txAccSpecs_length]
    exact hLen
  obtain ⟨slotsPair, s_sl, hSlots, _⟩ := (bind_ok_iff _ _ _ _ _).mp h2
  have hFirst : Input.firstAccount ACC_MEM_LO =
      accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 := by
    unfold Input.firstAccount accPtr
    cases metas with
    | nil => rfl
    | cons m rest =>
      have h0 : accOffsetNat (txAccSpecs c (m :: rest) signers) 0 = 0 := rfl
      rw [h0, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
  rw [hFirst] at hSlots
  obtain ⟨hSlEq, hNd⟩ := parseSlotsStrict_ok_elim dupErr hv
    (fun j hj hDup => txAccSpecs_dupIdx_lt (by
      rw [← txAccSpecs_length]
      exact hj) hDup)
    n 0 (by simpa using hLenSpecs) (by omega) hSlots
  have hNd' : ∀ j : Fin n, ((txAccSpecs c metas signers)[j.val]'(by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false := by
    intro j
    simpa [Nat.zero_add] using hNd j
  rw [parsePrefixStrict_valid_specs n dupErr hv hLenSpecs hNd'] at hRun0
  cases hRun0
  exact ⟨hLen, hNd', rfl, rfl⟩

/-- Peel `matcherEntry` on ANY 1-account `ValidSerializedInput` (including marshaled CPI state). -/
theorem matcherEntry_cpi_elim {cs cs' : SvmState} {spec : SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO [spec] ixLen) (hNd : spec.isDup = false)
    (hRun : matcherEntry ACC_MEM_LO cs = .ok () cs') :
    let acc0 := accPtr ACC_MEM_LO [spec] 0
    let d0 := AccountView.dataPtr acc0
    let fills := cs.readU64 (d0 + 0)
    let vol := cs.readU64 (d0 + 8)
    let amt := cs.readU64 ((afterAccsPtr ACC_MEM_LO [spec] + 8) + 1)
    readPubkey cs (AccountView.ownerPtr acc0) =
      readPubkey cs (afterAccsPtr ACC_MEM_LO [spec] + 8 + ixLen) ∧
    (16 : UInt64) ≤ cs.readU64 (acc0 + ABI.accDataLenOffset) ∧
    ixLen = 9 ∧
    cs.readU8 (afterAccsPtr ACC_MEM_LO [spec] + 8 + 0) = 1 ∧
    0 < amt ∧ fills < fills + 1 ∧ vol ≤ vol + amt ∧
    cs' = ((cs.writeU64 (d0 + 0) (fills + 1)).writeU64 (d0 + 8) (vol + amt)) := by
  unfold matcherEntry at hRun
  obtain ⟨parsed, hParse, h1⟩ := SvmPeel.bind_pureM_ok hRun
  rcases parsed with ⟨acc, ixS, pid⟩
  obtain ⟨_, _, rfl, rfl, rfl⟩ := hv.parse1_ok hParse
  obtain ⟨_, _, h2⟩ := SvmPeel.bind_pureM_ok h1
  have h3 := SvmPeel.bind_pubkeyEq_ok h2
  obtain ⟨hOwnEq, h4⟩ := SvmPeel.bind_require_ok h3
  have hOwn := decide_eq_true_eq.mp hOwnEq
  have h5 := SvmPeel.bind_dataLen_ok h4
  obtain ⟨hSz, h6⟩ := SvmPeel.bind_require_ok h5
  have hSz' := decide_eq_true_eq.mp hSz
  obtain ⟨hIx, h7⟩ := SvmPeel.bind_require_ok h6
  have hIx' := beq_iff_eq.mp hIx
  have h8 := SvmPeel.bind_loadU8_ok h7
  obtain ⟨hTag, h9⟩ := SvmPeel.bind_require_ok h8
  have hTag' := beq_iff_eq.mp hTag
  have h10 := SvmPeel.bind_loadU64_ok h9
  obtain ⟨hAmt, h11⟩ := SvmPeel.bind_require_ok h10
  have hAmt' := decide_eq_true_eq.mp hAmt
  have h12 := SvmPeel.bind_loadU64_ok h11
  have h13 := SvmPeel.bind_loadU64_ok h12
  obtain ⟨hFills, h14⟩ := SvmPeel.bind_require_ok h13
  obtain ⟨hVol, h15⟩ := SvmPeel.bind_require_ok h14
  have h16 := SvmPeel.bind_storeU64_ok h15
  have hSlot := hv.slotsValid 0 Nat.zero_lt_one
  unfold ValidAccSlot at hSlot
  simp only [List.getElem_cons_zero, hNd, Bool.false_eq_true, ↓reduceIte] at hSlot
  have hD0NW : (AccountView.dataPtr (accPtr ACC_MEM_LO [spec] 0)).toNat + 16 < 2 ^ 64 := by
    have hP0 := hv.accPtr_toNat (k := 0) (Nat.zero_le _)
    have hOff0 : accOffsetNat [spec] 0 = 0 := rfl
    have hTot : totalAccsBytes [spec] = spec.stride.toNat := by simp [totalAccsBytes, accOffsetNat]
    have hStr : spec.stride = (spec.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      unfold SerializedAccSpec.stride
      simp [hNd]
    have hBnd := accStride_bounds spec.dataLen hSlot.2.2.2.2.2.2.2.2
    rw [← hStr] at hBnd
    have hOwnDataLen : spec.dataLen = cs.readU64 (accPtr ACC_MEM_LO [spec] 0 + ABI.accDataLenOffset) :=
      hSlot.2.2.2.2.2.2.2.1.symm
    have h16' : 16 ≤ spec.dataLen.toNat := by
      rw [hOwnDataLen]
      exact UInt64.le_iff_toNat_le.mp hSz'
    have hno := hv.noWrap
    have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO [spec] 0) (by omega)
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    omega
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hSt2 := (DoStep.do_storeU64_ok (by
    rw [u64_add_toNat_noWrap (by
      rw [h8n]
      omega), h8n]
    omega) h16).1
  exact ⟨hOwn, hSz', hIx', hTag', hAmt', decide_eq_true_eq.mp hFills,
    decide_eq_true_eq.mp hVol, hSt2⟩

/-! ### `writeU64PairToByteArray` & Concrete `matcherCalleeIff` (P1-4) -/

def writeU64PairToByteArray (ba : ByteArray) (v0 v8 : UInt64) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin ba.size =>
    if i.val < 8 then u64Byte v0 i.val
    else if i.val < 16 then u64Byte v8 (i.val - 8)
    else ba[i.val]!)

private theorem writeU64PairToByteArray_size (ba : ByteArray) (v0 v8 : UInt64) :
    (writeU64PairToByteArray ba v0 v8).size = ba.size := by
  dsimp only [writeU64PairToByteArray, ByteArray.size]
  exact Array.size_ofFn

theorem readByteArray_writeU64_twice_eq {sPre : SvmState} {d0 : Ptr} {ba : ByteArray}
    {v0 v8 : UInt64} (hSz : 16 ≤ ba.size) (hNW : d0.toNat + ba.size < 2 ^ 64)
    (hOrig : ∀ i : Nat, i < ba.size → sPre.mem (d0 + UInt64.ofNat i) = byteArrayRead ba i) :
    readByteArray ((sPre.writeU64 (d0 + 0) v0).writeU64 (d0 + 8) v8) d0 ba.size =
      writeU64PairToByteArray ba v0 v8 := by
  apply ByteArray.ext
  apply Array.ext
  · dsimp only [readByteArray, writeU64PairToByteArray, ByteArray.size]
    rw [Array.size_ofFn, Array.size_ofFn]
  · intro i hi1 hi2
    simp only [readByteArray, writeU64PairToByteArray, Array.size_ofFn] at hi1 hi2 ⊢
    simp only [Array.getElem_ofFn]
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have hD0 : (d0 + 0).toNat = d0.toNat := by rw [u64_add_0]
    have hD8 : (d0 + 8).toNat = d0.toNat + 8 := u64_add_toNat_noWrap (by
      rw [h8n]
      omega)
    have hDi : (d0 + UInt64.ofNat i).toNat = d0.toNat + i :=
      u64_add_ofNat_toNat_noWrap (by omega)
    by_cases h8 : i < 8
    · simp only [h8, ↓reduceIte]
      have hOut8 : ¬ inSpan (d0 + 8) 8 (d0 + UInt64.ofNat i) := by
        unfold inSpan
        rw [hD8, hDi]
        omega
      rw [mem_writeU64_outside_span _ (d0 + 8) (d0 + UInt64.ofNat i) v8 (by
        rw [hD8]
        omega) hOut8]
      rw [u64_add_0]
      exact MemBytes.writeU64_mem_byte sPre d0 v0 h8
    · by_cases h16 : i < 16
      · simp only [h8, ↓reduceIte, h16]
        have hPtr : d0 + UInt64.ofNat i = (d0 + 8) + UInt64.ofNat (i - 8) := by
          apply UInt64.toNat_inj.mp
          have hSub : (i - 8) < 2 ^ 64 := by omega
          have hNW8 : (d0 + 8).toNat + (i - 8) < 2 ^ 64 := by
            rw [hD8]
            omega
          rw [u64_add_ofNat_toNat_noWrap hNW8, hD8, hDi]
          omega
        rw [hPtr]
        exact MemBytes.writeU64_mem_byte (sPre.writeU64 (d0 + 0) v0) (d0 + 8) v8 (k := i - 8)
          (by omega)
      · simp only [h8, ↓reduceIte, h16]
        have hOut8 : ¬ inSpan (d0 + 8) 8 (d0 + UInt64.ofNat i) := by
          unfold inSpan
          rw [hD8, hDi]
          omega
        have hOut0 : ¬ inSpan d0 8 (d0 + UInt64.ofNat i) := by
          unfold inSpan
          rw [hDi]
          omega
        rw [mem_writeU64_outside_span _ (d0 + 8) (d0 + UInt64.ofNat i) v8 (by
          rw [hD8]
          omega) hOut8]
        rw [u64_add_0, mem_writeU64_outside_span _ d0 (d0 + UInt64.ofNat i) v0 (by omega) hOut0]
        simpa [byteArrayRead, hi1] using hOrig i hi1

def updateAcctU64Pair (c : Chain) (k : Pubkey) (v0 v8 : UInt64) : Chain :=
  { c with
    accts := fun x =>
      if x == k then
        match c.accts k with
        | some a => some { a with data := writeU64PairToByteArray a.data v0 v8 }
        | none => none
      else c.accts x
    keysConsistent := by
      intro x a hx
      split at hx
      · next he =>
        cases hC : c.accts k with
        | none => simp [hC] at hx
        | some a0 =>
          simp only [hC, Option.some.injEq] at hx
          subst hx
          exact (c.keysConsistent k a0 hC).trans (beq_iff_eq.mp he).symm
      · exact c.keysConsistent x a hx }

def matcherCalleeIff : CalleeIffContract (Fin 1) where
  programId := matcherProgId
  dispatch := matcherEntry
  Valid := fun c metas signers ix x =>
    AgaveTxBounds c metas signers ix ∧
    metas = matcherDirectMetas ∧
    signers = [] ∧
    ix.size = 9 ∧
    byteArrayRead ix 0 = 1 ∧
    (∃ aM, c.accts matcherAcctKey = some aM ∧
      aM.owner = matcherProgId ∧ aM.lamports ≠ 0 ∧ 16 ≤ aM.data.size) ∧
    x = Query.inputs c matcherDirectMetas signers ix matcherProgId (prefixIndex 1 (by decide))
  Enabled := fun x =>
    let amt := byteArrayReadU64 x.ix 1
    let fills := byteArrayReadU64 (x.acct 0).data 0
    let vol := byteArrayReadU64 (x.acct 0).data 8
    0 < amt ∧ fills.toNat + 1 < 2 ^ 64 ∧ vol.toNat + amt.toNat < 2 ^ 64
  Eff := fun x c =>
    let amt := byteArrayReadU64 x.ix 1
    let fills := byteArrayReadU64 (x.acct 0).data 0
    let vol := byteArrayReadU64 (x.acct 0).data 8
    updateAcctU64Pair c matcherAcctKey (fills + 1) (vol + amt)
  iff := by
    intro c metas signers ix hCpi x hVal
    rcases hVal with ⟨hB, rfl, rfl, hIx9, hTag, ⟨aM, hMA, hMOwn, hMLam, hMSz⟩, rfl⟩
    have hOrM : c.acctOrEmpty matcherAcctKey = aM := by
      unfold Chain.acctOrEmpty
      rw [hMA]
    have hXData : (Query.inputs c matcherDirectMetas [] ix matcherProgId
        (prefixIndex 1 (by decide))).acct 0 = aM := by
      change c.acctOrEmpty matcherAcctKey = aM
      exact hOrM
    have hXIx : (Query.inputs c matcherDirectMetas [] ix matcherProgId
        (prefixIndex 1 (by decide))).ix = ix := rfl
    have hIff : (∃ sPost, matcherEntry ACC_MEM_LO
        (serializeTxWithCpi c matcherDirectMetas [] ix matcherProgId hCpi) = .ok () sPost) ↔
        (0 < byteArrayReadU64 ix 1 ∧
         (byteArrayReadU64 aM.data 0).toNat + 1 < 2 ^ 64 ∧
         (byteArrayReadU64 aM.data 8).toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64) := by
      constructor
      · rintro ⟨sPost, hOk⟩
        obtain ⟨_, _, _, _, _, _, hAmt, hFLt, hVLt, _⟩ := matcherEntry_ok_elim hB hOk
        change (byteArrayReadU64 (c.acctOrEmpty matcherAcctKey).data 0).toNat + 1 < 2 ^ 64 at hFLt
        change (byteArrayReadU64 (c.acctOrEmpty matcherAcctKey).data 8).toNat +
          (byteArrayReadU64 ix 1).toNat < 2 ^ 64 at hVLt
        rw [hOrM] at hFLt hVLt
        exact ⟨hAmt, hFLt, hVLt⟩
      · rintro ⟨hAmt, hFLt, hVLt⟩
        refine ⟨_, matcherEntry_succeeds hCpi hB (by decide) (by decide)
          (by
            change (c.acctOrEmpty matcherAcctKey).owner = matcherProgId
            rw [hOrM]
            exact hMOwn)
          (by
            change 16 ≤ (c.acctOrEmpty matcherAcctKey).data.size
            rw [hOrM]
            exact hMSz)
          hIx9 hTag hAmt
          (by
            change (byteArrayReadU64 (c.acctOrEmpty matcherAcctKey).data 0).toNat + 1 < 2 ^ 64
            rw [hOrM]
            exact hFLt)
          (by
            change (byteArrayReadU64 (c.acctOrEmpty matcherAcctKey).data 8).toNat +
              (byteArrayReadU64 ix 1).toNat < 2 ^ 64
            rw [hOrM]
            exact hVLt)⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hXIx, hXData] using hIff
    · rintro ⟨sPost, hOk⟩
      unfold executeChainTxnWithCpi
      dsimp only
      rw [hOk]
      obtain ⟨hLen, hWrt, _, hSz16, _, _, _, _, _, rfl⟩ := matcherEntry_ok_elim hB hOk
      have hnd0 := txAccSpecs_zero_isDup c matcherDirectMetas [] hLen
      have hI0 := serializeTx_slot_info c matcherDirectMetas [] ix matcherProgId hB hLen hnd0
      let p0 := accPtr ACC_MEM_LO (txAccSpecs c matcherDirectMetas []) 0
      let d0 := AccountView.dataPtr p0
      let sEnd := ((serializeTxWithCpi c matcherDirectMetas [] ix matcherProgId hCpi).writeU64
        (d0 + 0) (byteArrayReadU64 aM.data 0 + 1)).writeU64
        (d0 + 8) (byteArrayReadU64 aM.data 8 + byteArrayReadU64 ix 1)
      have hP0_eq : p0.toNat = (accPtr ACC_MEM_LO (txAccSpecs c matcherDirectMetas []) 0).toNat := rfl
      have hD0_eq : d0.toNat = (AccountView.dataPtr p0).toNat := rfl
      have hI0_lt := hI0.2.1
      change (accPtr ACC_MEM_LO (txAccSpecs c matcherDirectMetas []) 0).toNat + 88 +
        (c.acctOrEmpty matcherAcctKey).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hI0_lt
      rw [hOrM, ← hP0_eq] at hI0_lt
      have hD0 := dataPtr_toNat_of_lt (a := p0) (by omega)
      have hD0NW : d0.toNat + 16 < 2 ^ 64 := by omega
      have h8n : (8 : UInt64).toNat = 8 := rfl
      have hD8 : (d0 + 8).toNat = d0.toNat + 8 := u64_add_toNat_noWrap (by
        rw [h8n]
        omega)
      have hLamEq : sEnd.readU64 (p0 + ABI.accLamportsOffset) = aM.lamports := by
        have hP72 : (p0 + ABI.accLamportsOffset).toNat = p0.toNat + 72 :=
          u64_add_toNat_noWrap (by
            have : ABI.accLamportsOffset.toNat = 72 := rfl
            omega)
        rw [readU64_eq_of_memEqRange (s1 := sEnd) (s2 := serializeTx c matcherDirectMetas [] ix matcherProgId)
          (by
            rw [hP72]
            omega) (fun y ⟨_, hy2⟩ => by
            rw [hP72] at hy2
            rw [mem_writeU64_outside_span _ (d0 + 8) y _ (by
              rw [hD8]
              omega)
              (by
                unfold inSpan
                rw [hD8]
                omega)]
            rw [mem_writeU64_outside_span _ (d0 + 0) y _ (by
              rw [u64_add_0]
              omega)
              (by
                unfold inSpan
                rw [u64_add_0]
                omega)]
            rfl)]
        exact hI0.2.2.2.2.2.1.trans (congrArg ChainAcct.lamports hOrM)
      have hLive : (commitTx c matcherDirectMetas [] sEnd).accts matcherAcctKey =
          some (readChainAcctFromSlot sEnd matcherAcctKey p0 aM.executable) := by
        have hc := commitTx_slot_live c matcherDirectMetas [] sEnd (k := matcherAcctKey) (by decide)
          (j := 0) (by decide) rfl hnd0 (hLamEq ▸ hMLam)
        simpa only [Chain.acctOrEmpty, hMA] using hc
      have hEqChain : commitTx c matcherDirectMetas []
          (((serializeTxWithCpi c matcherDirectMetas [] ix matcherProgId hCpi).writeU64 (d0 + 0)
            (byteArrayReadU64 (c.acctOrEmpty matcherDirectMetas[0].key).data 0 + 1)).writeU64
            (d0 + 8)
            (byteArrayReadU64 (c.acctOrEmpty matcherDirectMetas[0].key).data 8 + byteArrayReadU64 ix 1)) =
          updateAcctU64Pair c matcherAcctKey (byteArrayReadU64 aM.data 0 + 1)
            (byteArrayReadU64 aM.data 8 + byteArrayReadU64 ix 1) := by
        have hSuf : (((serializeTxWithCpi c matcherDirectMetas [] ix matcherProgId hCpi).writeU64 (d0 + 0)
            (byteArrayReadU64 (c.acctOrEmpty matcherDirectMetas[0].key).data 0 + 1)).writeU64
            (d0 + 8)
            (byteArrayReadU64 (c.acctOrEmpty matcherDirectMetas[0].key).data 8 + byteArrayReadU64 ix 1)) = sEnd := by
          dsimp only [sEnd]
          change (((serializeTxWithCpi c matcherDirectMetas [] ix matcherProgId hCpi).writeU64 (d0 + 0)
            (byteArrayReadU64 (c.acctOrEmpty matcherAcctKey).data 0 + 1)).writeU64 (d0 + 8)
            (byteArrayReadU64 (c.acctOrEmpty matcherAcctKey).data 8 + byteArrayReadU64 ix 1)) = _
          rw [hOrM]
        rw [hSuf]
        unfold commitTx updateAcctU64Pair
        dsimp only
        simp only [Chain.mk.injEq, and_true]
        funext k
        by_cases hk : k = matcherAcctKey
        · subst hk
          have hLive' : (commitTx c matcherDirectMetas [] sEnd).accts matcherAcctKey =
              some (readChainAcctFromSlot sEnd matcherAcctKey p0 aM.executable) := hLive
          unfold commitTx at hLive'
          dsimp only at hLive'
          rw [hLive']
          simp only [BEq.rfl, ↓reduceIte, hMA, Option.some.injEq]
          apply chainAcct_ext (c.keysConsistent matcherAcctKey aM hMA).symm
          · rw [readChainAcctFromSlot_owner]
            have hP40 : (AccountView.ownerPtr p0).toNat = p0.toNat + 40 :=
              u64_add_toNat_noWrap (by
                have : ABI.accOwnerOffset.toNat = 40 := rfl
                omega)
            rw [readPubkey_eq_of_bytes32 (s1 := sEnd)
              (s2 := serializeTx c matcherDirectMetas [] ix matcherProgId)
              (by
                rw [hP40]
                omega) (fun y hy1 hy2 => by
                rw [hP40] at hy2
                rw [mem_writeU64_outside_span _ (d0 + 8) y _ (by
                  rw [hD8]
                  omega)
                  (by
                    unfold inSpan
                    rw [hD8]
                    omega)]
                rw [mem_writeU64_outside_span _ (d0 + 0) y _ (by
                  rw [u64_add_0]
                  omega)
                  (by
                    unfold inSpan
                    rw [u64_add_0]
                    omega)]
                rfl)]
            exact hI0.2.2.2.2.1.trans (by
              change (c.acctOrEmpty matcherAcctKey).owner = aM.owner
              rw [hOrM])
          · exact hLamEq
          · have hP80 : (p0 + ABI.accDataLenOffset).toNat = p0.toNat + 80 :=
              u64_add_toNat_noWrap (by
                have : ABI.accDataLenOffset.toNat = 80 := rfl
                omega)
            have hDL : sEnd.readU64 (p0 + ABI.accDataLenOffset) = UInt64.ofNat aM.data.size := by
              rw [readU64_eq_of_memEqRange (s1 := sEnd)
                (s2 := serializeTx c matcherDirectMetas [] ix matcherProgId)
                (by
                  rw [hP80]
                  omega) (fun y ⟨_, hy2⟩ => by
                  rw [hP80] at hy2
                  rw [mem_writeU64_outside_span _ (d0 + 8) y _ (by
                    rw [hD8]
                    omega)
                    (by
                      unfold inSpan
                      rw [hD8]
                      omega)]
                  rw [mem_writeU64_outside_span _ (d0 + 0) y _ (by
                    rw [u64_add_0]
                    omega)
                    (by
                      unfold inSpan
                      rw [u64_add_0]
                      omega)]
                  rfl)]
              exact hI0.2.2.2.2.2.2.1.trans (congrArg ChainAcct.data hOrM |>.symm ▸ rfl)
            have hLt64 : aM.data.size < 2 ^ 64 := by
              have hB0 := hB.2.1 (matcherDirectMetas[0]'hLen) (List.getElem_mem hLen)
              change (c.acctOrEmpty matcherAcctKey).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at hB0
              rw [hOrM] at hB0
              omega
            change readByteArray sEnd d0 (sEnd.readU64 (p0 + ABI.accDataLenOffset)).toNat =
              writeU64PairToByteArray aM.data (byteArrayReadU64 aM.data 0 + 1)
                (byteArrayReadU64 aM.data 8 + byteArrayReadU64 ix 1)
            rw [hDL, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64]
            exact readByteArray_writeU64_twice_eq hMSz (by omega) fun i hi => by
              have hByte := hI0.2.2.2.2.2.2.2.2.2 i (by
                change i < (c.acctOrEmpty matcherAcctKey).data.size
                rw [hOrM]
                exact hi)
              change (serializeTx c matcherDirectMetas [] ix matcherProgId).mem (d0 + UInt64.ofNat i) =
                byteArrayRead (c.acctOrEmpty matcherAcctKey).data i at hByte
              rw [hOrM] at hByte
              exact hByte
          · rfl
        · have hNotWrt : k ∉ writableKeys matcherDirectMetas := by
            simp [writableKeys, matcherDirectMetas, hk]
          have hUnch := commitTx_unchanged_of_not_writable c matcherDirectMetas [] sEnd hNotWrt
          unfold commitTx at hUnch
          dsimp only at hUnch
          rw [hUnch]
          simp [beq_false_of_ne hk]
      simpa only [hXIx, hXData] using hEqChain
    · intro hNotOk
      unfold executeChainTxnWithCpi
      dsimp only
      cases hRun : matcherEntry ACC_MEM_LO
          (serializeTxWithCpi c matcherDirectMetas [] ix matcherProgId hCpi) with
      | err _ _ => rfl
      | ok u sPost =>
        cases u
        exact absurd ⟨sPost, hRun⟩ hNotOk

end LeanSVM.Verify.DslCalleeCompJointTest
