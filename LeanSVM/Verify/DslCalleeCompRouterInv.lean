import LeanSVM.Verify.DslCalleeCompRouterElim

/-!
# LeanSVM.Verify.DslCalleeCompRouterInv

Exact committed accounts of an accepted `routerEntry` transaction, and the resulting
`StrictJointInv` preservation for ANY account list, signer list and instruction data.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeCompRouterInv

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslCalleeComp
open LeanSVM.Verify.DslCalleeCompTest LeanSVM.Verify.DslCalleeCompRejectTest
open LeanSVM.Verify.DslCalleeCompInvTest LeanSVM.Verify.DslCalleeCompJointTest
open LeanSVM.Verify.DslCalleeCompStrictTest LeanSVM.Verify.DslCalleeCompRouterElim
open LeanSVM.Verify.DslCalleeCompCommit LeanSVM.Verify.DslCalleeCompSpecTest
open LeanSVM.Verify.DslFootprintFrame
open LeanSVM.Verify.MemBytes (byteArrayReadU64_eq_of_readU64)

/-! ### 0. Reading back a rewritten `u64` pair -/

theorem byteArrayRead_pair (ba : ByteArray) (v w : UInt64) {i : Nat} (hi : i < ba.size) :
    byteArrayRead (writeU64PairToByteArray ba v w) i =
      if i < 8 then u64Byte v i else if i < 16 then u64Byte w (i - 8) else ba[i]! := by
  have hsz : (writeU64PairToByteArray ba v w).size = ba.size := by
    dsimp only [writeU64PairToByteArray, ByteArray.size]
    exact Array.size_ofFn
  unfold byteArrayRead
  rw [dite_eq_left (show i < (writeU64PairToByteArray ba v w).size by
      rw [hsz]
      exact hi)]
  exact Array.getElem_ofFn (by
      rw [Array.size_ofFn]
      exact hi)

theorem byteArrayReadU64_of_word {ba : ByteArray} {off : Nat} {v : UInt64}
    (h : ∀ k < 8, byteArrayRead ba (off + k) = u64Byte v k) : byteArrayReadU64 ba off = v := by
  let s0 : SvmState := { mem := fun _ => 0 }
  have hR := byteArrayReadU64_eq_of_readU64 (ba := ByteArray.mk (Array.ofFn fun i : Fin 8 =>
      u64Byte v i.val)) (s := s0.writeU64 ACC_MEM_LO v) (d := ACC_MEM_LO) (off := 0)
    (show 0 + 8 ≤ 8 by omega) (by decide) (fun i hi => by
      change i < 8 at hi
      rw [MemBytes.writeU64_mem_byte s0 ACC_MEM_LO v hi]
      unfold byteArrayRead
      rw [dite_eq_left (show i < (ByteArray.mk (Array.ofFn fun i : Fin 8 => u64Byte v i.val)).size from
        by simpa [ByteArray.size] using hi)]
      exact (Array.getElem_ofFn (f := fun j : Fin 8 => u64Byte v j.val)
        (by
            rw [Array.size_ofFn]
            exact hi)).symm)
  rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0, SvmState.readU64_writeU64_same] at hR
  refine Eq.trans ?_ hR.symm
  refine MemBytes.byteArrayReadU64_eq_of_bytes fun k hk => ?_
  rw [h k hk, Nat.zero_add]
  unfold byteArrayRead
  rw [dite_eq_left (show k < (ByteArray.mk (Array.ofFn fun i : Fin 8 => u64Byte v i.val)).size from
    by simpa [ByteArray.size] using hk)]
  exact (Array.getElem_ofFn (f := fun j : Fin 8 => u64Byte v j.val)
    (by
        rw [Array.size_ofFn]
        exact hk)).symm

theorem byteArrayReadU64_pair_fst (ba : ByteArray) (v w : UInt64) (h : 16 ≤ ba.size) :
    byteArrayReadU64 (writeU64PairToByteArray ba v w) 0 = v :=
  byteArrayReadU64_of_word fun k hk => by
    rw [Nat.zero_add, byteArrayRead_pair ba v w (by omega), ite_eq_left hk]

theorem byteArrayReadU64_pair_snd (ba : ByteArray) (v w : UInt64) (h : 16 ≤ ba.size) :
    byteArrayReadU64 (writeU64PairToByteArray ba v w) 8 = w :=
  byteArrayReadU64_of_word fun k hk => by
    rw [byteArrayRead_pair ba v w (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show 8 + k - 8 = k by omega]

theorem byteArrayReadU64_pair_keep (ba : ByteArray) (v w : UInt64) {off : Nat} (h1 : 16 ≤ off)
    (h2 : off + 8 ≤ ba.size) :
    byteArrayReadU64 (writeU64PairToByteArray ba v w) off = byteArrayReadU64 ba off :=
  MemBytes.byteArrayReadU64_eq_of_bytes fun k hk => by
    rw [byteArrayRead_pair ba v w (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold byteArrayRead
    rw [dite_eq_left (show off + k < ba.size by omega)]
    exact getElem!_pos ba (off + k) (by omega)

/-! ### 1. One committed slot whose first 16 data bytes were rewritten -/

theorem readByteArray_eq_writeU64Pair {s : SvmState} {d : Ptr} {ba : ByteArray} {v0 v8 : UInt64}
    (h0 : s.readU64 (d + 0) = v0) (h8 : s.readU64 (d + 8) = v8)
    (hTail : ∀ i : Nat, 16 ≤ i → i < ba.size → s.mem (d + UInt64.ofNat i) = byteArrayRead ba i) :
    readByteArray s d ba.size = writeU64PairToByteArray ba v0 v8 := by
  apply ByteArray.ext
  apply Array.ext
  · dsimp only [readByteArray, writeU64PairToByteArray, ByteArray.size]
    rw [Array.size_ofFn, Array.size_ofFn]
  · intro i hi1 hi2
    simp only [readByteArray, writeU64PairToByteArray, Array.size_ofFn] at hi1 hi2 ⊢
    simp only [Array.getElem_ofFn]
    by_cases hlo : i < 8
    · simp only [hlo, ↓reduceIte]
      have h := MemBytes.readU64_mem_byte s (d + 0) hlo
      rw [h0, u64_add_0] at h
      exact h.symm
    · by_cases hhi : i < 16
      · simp only [hlo, ↓reduceIte, hhi]
        have h := MemBytes.readU64_mem_byte s (d + 8) (k := i - 8) (by omega)
        have hPtr : d + 8 + UInt64.ofNat (i - 8) = d + UInt64.ofNat i := by
          rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, UInt64.add_assoc,
            ← UInt64.ofNat_add, show 8 + (i - 8) = i by omega]
        rw [h8, hPtr] at h
        exact h.symm
      · simp only [hlo, ↓reduceIte, hhi]
        simpa [byteArrayRead, hi1] using hTail i (by omega) hi1

theorem commit_slot_pair {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {sPost : SvmState} {j : Nat} {k : Pubkey} {a : ChainAcct}
    {v0 v8 : UInt64} (hB : AgaveTxBounds c metas signers ix) (hj : j < metas.length)
    (hk : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false)
    (hWrt : metaIsWritable metas k = true) (hA : c.accts k = some a) (hLam : a.lamports ≠ 0)
    (h16 : 16 ≤ a.data.size)
    (hHdr : ∀ y : Ptr, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 ≤ y.toNat →
      y.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 →
      sPost.mem y = (serializeTx c metas signers ix progId).mem y)
    (hTail : ∀ i : Nat, 16 ≤ i → i < a.data.size →
      sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) +
          UInt64.ofNat i) =
        (serializeTx c metas signers ix progId).mem
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) +
            UInt64.ofNat i))
    (h0 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) +
      0) = v0)
    (h8 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) +
      8) = v8) :
    (commitTx c metas signers sPost).accts k =
      some { a with data := writeU64PairToByteArray a.data v0 v8 } := by
  let q := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by
    rw [hk]
    unfold Chain.acctOrEmpty
    rw [hA]
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hNW : q.toNat + 88 + a.data.size + 10240 < 2 ^ 64 := by
    have h := hI.2.1
    rw [hOr] at h
    exact h
  have hLt64 : a.data.size < 2 ^ 64 := by omega
  have hW : ∀ n : Nat, n ≤ 80 → (q + UInt64.ofNat n).toNat = q.toNat + n :=
    fun n hn => u64_add_ofNat_toNat_noWrap (by omega)
  have hHdr64 : ∀ n : Nat, 40 ≤ n → n ≤ 80 → sPost.readU64 (q + UInt64.ofNat n) =
      (serializeTx c metas signers ix progId).readU64 (q + UInt64.ofNat n) := by
    intro n h1 h2
    exact MemBytes.readU64_of_mem_eq (by
        rw [hW n h2]
        omega) fun y hy1 hy2 => by
      rw [hW n h2] at hy1 hy2
      exact hHdr y (show q.toNat + 40 ≤ y.toNat by omega)
        (show y.toNat < q.toNat + 88 by omega)
  have hLamEq : sPost.readU64 (q + ABI.accLamportsOffset) = a.lamports := by
    refine (hHdr64 72 (by decide) (by decide)).trans ?_
    rw [show a.lamports = (c.acctOrEmpty (metas[j]'hj).key).lamports by rw [hOr]]
    exact hI.2.2.2.2.2.1
  have hLenEq : sPost.readU64 (q + ABI.accDataLenOffset) = UInt64.ofNat a.data.size := by
    refine (hHdr64 80 (by decide) (by decide)).trans ?_
    rw [show a.data.size = (c.acctOrEmpty (metas[j]'hj).key).data.size by rw [hOr]]
    exact hI.2.2.2.2.2.2.1
  have hOwnEq : readPubkey sPost (AccountView.ownerPtr q) = a.owner := by
    have h40 : (AccountView.ownerPtr q).toNat = q.toNat + 40 := hW 40 (by decide)
    refine (readPubkey_eq_of_bytes32 (s1 := sPost)
      (s2 := serializeTx c metas signers ix progId) (by omega) (fun y hy1 hy2 => by
        rw [h40] at hy1 hy2
        exact hHdr y (show q.toNat + 40 ≤ y.toNat by omega)
          (show y.toNat < q.toNat + 88 by omega))).trans ?_
    rw [show a.owner = (c.acctOrEmpty (metas[j]'hj).key).owner by rw [hOr]]
    exact hI.2.2.2.2.1
  have hLive : (commitTx c metas signers sPost).accts k =
      some (readChainAcctFromSlot sPost k q a.executable) := by
    have h := commitTx_slot_live c metas signers sPost hWrt hj hk hnd (hLamEq ▸ hLam)
    simpa only [Chain.acctOrEmpty, hA] using h
  rw [hLive]
  refine congrArg some (chainAcct_ext (c.keysConsistent k a hA).symm ?_ hLamEq ?_ rfl)
  · rw [readChainAcctFromSlot_owner]
    exact hOwnEq
  · change readByteArray sPost (AccountView.dataPtr q)
        (sPost.readU64 (q + ABI.accDataLenOffset)).toNat =
      writeU64PairToByteArray a.data v0 v8
    rw [hLenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64]
    refine readByteArray_eq_writeU64Pair h0 h8 fun i hi1 hi2 => ?_
    refine (hTail i hi1 hi2).trans ?_
    have h := hI.2.2.2.2.2.2.2.2.2 i (by
        rw [hOr]
        exact hi2)
    rw [hOr] at h
    exact h

/-! ### 2. The two committed accounts of an accepted `routerEntry` -/

/-- Header and data-tail bytes of every full slot are untouched outside the two ledgers' first
    16 data bytes. -/
theorem routerOk_slot_frame {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {h3 : 3 ≤ metas.length}
    (hB : AgaveTxBounds c metas signers ix) (R : RouterOk c metas signers ix sPost h3)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false)
    {y : Ptr} (hlo : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 ≤ y.toNat)
    (hhi : y.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 +
      (c.acctOrEmpty (metas[j]'hj).key).data.size)
    (hData : (j = 0 ∨ j = 1) → y.toNat <
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 ∨
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 104 ≤ y.toNat) :
    sPost.mem y = (serializeTx c metas signers ix routerProgId).mem y := by
  have hI := serializeTx_slot_info c metas signers ix routerProgId hB hj hnd
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hOut : ∀ (i : Nat) (hi : i < metas.length),
      ((txAccSpecs c metas signers)[i]'(by
        rw [txAccSpecs_length]
        exact hi)).isDup = false →
      i = 0 ∨ i = 1 → 16 ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) 16 y := by
    intro i hi hndi hi01 hsz
    have hIi := serializeTx_slot_info c metas signers ix routerProgId hB hi hndi
    have hd : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 :=
      dataPtr_toNat_of_lt (by
          have := hIi.2.1
          omega)
    unfold inSpanNat
    rw [hd]
    by_cases hij : i = j
    · subst hij
      rcases hData hi01 with h | h
      all_goals omega
    · rcases serializeTx_nonDup_disj_slots c metas signers ix routerProgId hB hi hj hij hndi hnd
        with h | h
      all_goals omega
  exact R.frame y (by
      have := hI.1
      omega)
    (hOut 0 (by omega) R.nonDup0 (Or.inl rfl) (by
        have := R.size0
        omega))
    (hOut 1 (by omega) R.nonDup1 (Or.inr rfl) R.size1)

theorem routerOk_commit_slot {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {sPost : SvmState} {h3 : 3 ≤ metas.length}
    (hB : AgaveTxBounds c metas signers ix) (R : RouterOk c metas signers ix sPost h3)
    {j : Nat} (hj : j < metas.length)
    {a : ChainAcct} {v0 v8 : UInt64}
    (hA : c.accts (metas[j]'hj).key = some a) (hLam : a.lamports ≠ 0)
    (hnd : ((txAccSpecs c metas signers)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false)
    (hWrt : metaIsWritable metas (metas[j]'hj).key = true)
    (h16 : 16 ≤ a.data.size)
    (h0 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) +
      0) = v0)
    (h8 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) +
      8) = v8) :
    (commitTx c metas signers sPost).accts (metas[j]'hj).key =
      some { a with data := writeU64PairToByteArray a.data v0 v8 } := by
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by
    unfold Chain.acctOrEmpty
    rw [hA]
  have hI := serializeTx_slot_info c metas signers ix routerProgId hB hj hnd
  have hNW := hI.2.1
  rw [hOr] at hNW
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hd : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  refine commit_slot_pair (progId := routerProgId) (ix := ix) hB hj rfl hnd hWrt hA hLam h16
    (fun y hlo hhi => routerOk_slot_frame hB R hj hnd hlo (by omega) (fun _ => Or.inl hhi))
    (fun i hi1 hi2 => ?_) h0 h8
  have hAddr : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) +
      UInt64.ofNat i).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + i := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), hd]
  exact routerOk_slot_frame hB R hj hnd (by omega) (by
      rw [hOr]
      omega)
    (fun _ => Or.inr (by omega))

/-! ### 3. `StrictJointInv` preservation by `routerEntry` -/

theorem routerStored_of_strict {c : Chain} (hSJ : StrictJointInv c) (k : Pubkey) :
    byteArrayReadPubkey (c.acctOrEmpty k).data 32 = matcherProgId ∨
    (c.acctOrEmpty k).owner ≠ routerProgId := by
  by_cases hOwn : (c.acctOrEmpty k).owner = routerProgId
  · left
    have hk : k = routerStateKey := by
      cases hC : c.accts k with
      | none =>
        have hZ : (c.acctOrEmpty k).owner = Pubkey.zero := by
          unfold Chain.acctOrEmpty
          rw [hC]
        rw [hZ] at hOwn
        exact absurd hOwn (by decide)
      | some a =>
        refine hSJ.2.2.1 k a hC ?_
        unfold Chain.acctOrEmpty at hOwn
        rw [hC] at hOwn
        exact hOwn
    rw [hk]
    exact hSJ.2.2.2
  · exact Or.inr hOwn

theorem routerEntry_preserves_strictJoint
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix) (hSJ : StrictJointInv c)
    (hRun : routerEntry ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas signers ix routerProgId linkedMatcher
        matcherLinkedProgs) = .ok () sPost) :
    StrictJointInv (commitTx c metas signers sPost) := by
  obtain ⟨h3, R⟩ := routerEntry_ok_elim hB
    (fun _ => routerStored_of_strict hSJ _) hRun
  have hOwnKey : ∀ (k : Pubkey) (o : Pubkey), o ≠ Pubkey.zero → (c.acctOrEmpty k).owner = o →
      ∃ a, c.accts k = some a ∧ a.owner = o ∧ c.acctOrEmpty k = a := by
    intro k o ho h
    cases hC : c.accts k with
    | none =>
      have hZ : (c.acctOrEmpty k).owner = Pubkey.zero := by
        unfold Chain.acctOrEmpty
        rw [hC]
      exact absurd (h.symm.trans hZ) ho
    | some a =>
      have hE : c.acctOrEmpty k = a := by
        unfold Chain.acctOrEmpty
        rw [hC]
      exact ⟨a, rfl, hE ▸ h, hE⟩
  obtain ⟨aR, hA0, hO0, hE0⟩ := hOwnKey _ routerProgId (by decide) R.own0
  obtain ⟨aM, hA1, hO1, hE1⟩ := hOwnKey _ matcherProgId (by decide) R.own1
  have hk0 : (metas[0]'(by omega)).key = routerStateKey := hSJ.2.2.1 _ aR hA0 hO0
  have hk1 : (metas[1]'(by omega)).key = matcherAcctKey := hSJ.2.1 _ aM hA1 hO1
  obtain ⟨aR', hRA, _, hRLam, hRSz, hRLe⟩ := hSJ.1.1
  obtain ⟨aM', hMA, _, hMLam, hMSz, hMLe⟩ := hSJ.1.2.1
  have hRR : aR' = aR := by
    rw [hk0, hRA] at hA0
    exact Option.some.inj hA0
  have hMM : aM' = aM := by
    rw [hk1, hMA] at hA1
    exact Option.some.inj hA1
  subst hRR hMM
  have h0 := routerOk_commit_slot hB R (j := 0) (by omega) hA0 hRLam R.nonDup0
    R.wrt0 (by omega) R.cnt R.tot
  have h1 := routerOk_commit_slot hB R (j := 1) (by omega) hA1 hMLam R.nonDup1
    R.wrt1 hMSz R.fills R.vol
  rw [hk0] at h0 hE0
  rw [hk1] at h1 hE1
  rw [hE0] at h0
  rw [hE1] at h1
  have hHdr : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(txAccSpecs_length c metas signers ▸ hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      ∀ x : UInt64, p.toNat + 40 ≤ x.toNat → x.toNat < p.toNat + 72 →
        sPost.mem x = (serializeTx c metas signers ix routerProgId).mem x := by
    intro j hj hnd p x hx1 hx2
    change (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 ≤ x.toNat at hx1
    change x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 72 at hx2
    exact routerOk_slot_frame hB R hj hnd hx1 (by omega) (fun _ => Or.inl (by omega))
  have hUniq : ∀ (k : Pubkey) (a : ChainAcct), (commitTx c metas signers sPost).accts k = some a →
      a.owner ≠ Pubkey.zero → ∃ a0, c.accts k = some a0 ∧ a0.owner = a.owner :=
    fun k a hk hNz => commitTx_acct_owner_of_mem_agree (progId := routerProgId) hB hHdr hk hNz
  let d0 := writeU64PairToByteArray aR'.data
    (byteArrayReadU64 aR'.data 0 + 1) (byteArrayReadU64 aR'.data 8 + byteArrayReadU64 ix 0)
  let d1 := writeU64PairToByteArray aM'.data
    (byteArrayReadU64 aM'.data 0 + 1) (byteArrayReadU64 aM'.data 8 + byteArrayReadU64 ix 0)
  have hSzP : ∀ (ba : ByteArray) (v w : UInt64), (writeU64PairToByteArray ba v w).size = ba.size :=
    fun ba v w => by
      dsimp only [writeU64PairToByteArray, ByteArray.size]
      exact Array.size_ofFn
  have hRd : ∀ (ba : ByteArray) (v w : UInt64), 16 ≤ ba.size →
      byteArrayReadU64 (writeU64PairToByteArray ba v w) 0 = v ∧
      byteArrayReadU64 (writeU64PairToByteArray ba v w) 8 = w :=
    fun ba v w h => ⟨byteArrayReadU64_pair_fst ba v w h, byteArrayReadU64_pair_snd ba v w h⟩
  have hKeep : ∀ (ba : ByteArray) (v w : UInt64) (off : Nat), 16 ≤ off → off + 8 ≤ ba.size →
      byteArrayReadU64 (writeU64PairToByteArray ba v w) off = byteArrayReadU64 ba off :=
    fun ba v w off h1 h2 => byteArrayReadU64_pair_keep ba v w h1 h2
  have hRC : routerCount (commitTx c metas signers sPost) =
      byteArrayReadU64 aR'.data 0 + 1 := by
    unfold routerCount readAcctU64 Chain.acctOrEmpty
    rw [h0]
    exact (hRd _ _ _ (by omega)).1
  have hRT : routerTotal (commitTx c metas signers sPost) =
      byteArrayReadU64 aR'.data 8 + byteArrayReadU64 ix 0 := by
    unfold routerTotal readAcctU64 Chain.acctOrEmpty
    rw [h0]
    exact (hRd _ _ _ (by omega)).2
  have hMF : matcherFills (commitTx c metas signers sPost) =
      byteArrayReadU64 aM'.data 0 + 1 := by
    unfold matcherFills readAcctU64 Chain.acctOrEmpty
    rw [h1]
    exact (hRd _ _ _ hMSz).1
  have hMV : matcherVolume (commitTx c metas signers sPost) =
      byteArrayReadU64 aM'.data 8 + byteArrayReadU64 ix 0 := by
    unfold matcherVolume readAcctU64 Chain.acctOrEmpty
    rw [h1]
    exact (hRd _ _ _ hMSz).2
  have hCntLt := R.cntLt
  have hTotLt := R.totLt
  have hFillLt := R.fillsLt
  have hVolLt := R.volLt
  rw [hk0, hE0] at hCntLt hTotLt
  rw [hk1, hE1] at hFillLt hVolLt
  have hOld : ∀ (k : Pubkey) (a : ChainAcct) (off : Nat), c.accts k = some a →
      readAcctU64 c k off = byteArrayReadU64 a.data off := by
    intro k a off h
    unfold readAcctU64 Chain.acctOrEmpty
    rw [h]
  have eRC : routerCount c = byteArrayReadU64 aR'.data 0 := hOld _ _ 0 hRA
  have eRT : routerTotal c = byteArrayReadU64 aR'.data 8 := hOld _ _ 8 hRA
  have eMF : matcherFills c = byteArrayReadU64 aM'.data 0 := hOld _ _ 0 hMA
  have eMV : matcherVolume c = byteArrayReadU64 aM'.data 8 := hOld _ _ 8 hMA
  have hJ := hSJ.1.2.2
  rw [eRC, eRT] at hRLe
  rw [eMF, eMV] at hMLe
  rw [eRT, eMV] at hJ
  have hAdd : ∀ u v : UInt64, u.toNat + v.toNat < 2 ^ 64 → (u + v).toNat = u.toNat + v.toNat :=
    fun u v h => by rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have nRC := hAdd (byteArrayReadU64 aR'.data 0) 1 (by
      rw [h1n]
      exact hCntLt)
  have nMF := hAdd (byteArrayReadU64 aM'.data 0) 1 (by
      rw [h1n]
      exact hFillLt)
  have nRT := hAdd _ _ hTotLt
  have nMV := hAdd _ _ hVolLt
  have hAmtPos : 0 < (byteArrayReadU64 ix 0).toNat := by
    refine Nat.pos_of_ne_zero fun h => R.amtNe ?_
    exact UInt64.toNat_inj.mp h
  refine ⟨⟨⟨_, h0, hO0, hRLam, by
      rw [hSzP]
      exact hRSz, ?_⟩,
      ⟨_, h1, hO1, hMLam, by
          rw [hSzP]
          exact hMSz, ?_⟩, ?_⟩,
    fun k a hk hOwn => ?_, fun k a hk hOwn => ?_, ?_⟩
  · rw [hRC, hRT, nRC, nRT, h1n]
    omega
  · rw [hMF, hMV, nMF, nMV, h1n]
    omega
  · rw [hRT, hMV, nRT, nMV]
    omega
  · obtain ⟨a0, ha0, hw⟩ := hUniq k a hk (by
      rw [hOwn]
      decide)
    exact hSJ.2.1 k a0 ha0 (hw.trans hOwn)
  · obtain ⟨a0, ha0, hw⟩ := hUniq k a hk (by
      rw [hOwn]
      decide)
    exact hSJ.2.2.1 k a0 ha0 (hw.trans hOwn)
  · have hStored := hSJ.2.2.2
    have hS : ∀ off : Nat, 16 ≤ off → off + 8 ≤ aR'.data.size →
        readAcctU64 (commitTx c metas signers sPost) routerStateKey off =
          readAcctU64 c routerStateKey off := by
      intro off ho1 ho2
      rw [hOld _ _ off hRA]
      unfold readAcctU64 Chain.acctOrEmpty
      rw [h0]
      exact hKeep _ _ _ off ho1 ho2
    unfold routerStoredTarget at hStored ⊢
    rw [hS 32 (by decide) (by omega), hS 40 (by decide) (by omega),
      hS 48 (by decide) (by omega), hS 56 (by decide) (by omega)]
    exact hStored

/-! ### 4. Account data sizes are preserved by both fixture instructions -/

theorem acctOrEmpty_of_some {c : Chain} {k : Pubkey} {a : ChainAcct} (h : c.accts k = some a) :
    c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty
  rw [h]

theorem writeU64PairToByteArray_size (ba : ByteArray) (v w : UInt64) :
    (writeU64PairToByteArray ba v w).size = ba.size := by
  dsimp only [writeU64PairToByteArray, ByteArray.size]
  exact Array.size_ofFn

theorem routerStep_data_size {c : Chain} {ix : ByteArray}
    (hB : AgaveTxBounds c routerMetas [] ix) (hSJ : StrictJointInv c) (k : Pubkey) :
    ((executeChainTxnWithLinkedCpi c routerProgId routerEntry routerMetas [] ix linkedMatcher
      matcherLinkedProgs).acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size := by
  by_cases hk : k = routerStateKey ∨ k = matcherAcctKey
  · unfold executeChainTxnWithLinkedCpi
    dsimp only
    split
    · next sPost hRun =>
      obtain ⟨h3, R⟩ := routerEntry_ok_elim hB (fun _ => routerStored_of_strict hSJ _) hRun
      obtain ⟨aR, hRA, _, hRLam, hRSz, _⟩ := hSJ.1.1
      obtain ⟨aM, hMA, _, hMLam, hMSz, _⟩ := hSJ.1.2.1
      rcases hk with rfl | rfl
      · have h := routerOk_commit_slot hB R (j := 0) (by decide) (a := aR) hRA hRLam R.nonDup0
          R.wrt0 (by omega) R.cnt R.tot
        change (commitTx c routerMetas [] sPost).accts routerStateKey = some _ at h
        rw [acctOrEmpty_of_some h, acctOrEmpty_of_some hRA]
        exact writeU64PairToByteArray_size _ _ _
      · have h := routerOk_commit_slot hB R (j := 1) (by decide) (a := aM) hMA hMLam R.nonDup1
          R.wrt1 hMSz R.fills R.vol
        change (commitTx c routerMetas [] sPost).accts matcherAcctKey = some _ at h
        rw [acctOrEmpty_of_some h, acctOrEmpty_of_some hMA]
        exact writeU64PairToByteArray_size _ _ _
    · rfl
  · have hNW : k ∉ writableKeys routerMetas := by
      intro h
      refine hk ?_
      simpa [writableKeys, routerMetas] using h
    unfold Chain.acctOrEmpty
    rw [executeChainTxnWithLinkedCpi_unchanged_of_not_writable c routerProgId routerEntry
      routerMetas [] ix linkedMatcher matcherLinkedProgs hNW]

theorem matcherStep_data_size {c : Chain} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c matcherDirectMetas [] ix) (hSJ : StrictJointInv c) (k : Pubkey) :
    ((executeChainTxnWithCpi c matcherProgId matcherEntry matcherDirectMetas [] ix
      hCpi).acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size := by
  by_cases hk : k = matcherAcctKey
  · subst hk
    unfold executeChainTxnWithCpi
    dsimp only
    split
    · next sPost hRun =>
      obtain ⟨hLen, hWrt, _, hSz16, _, _, _, _, _, rfl⟩ := matcherEntry_ok_elim hB hRun
      obtain ⟨aM, hMA, _, hMLam, hMSz, _⟩ := hSJ.1.2.1
      have hnd := txAccSpecs_zero_isDup c matcherDirectMetas [] hLen
      have hI := serializeTx_slot_info c matcherDirectMetas [] ix matcherProgId hB hLen hnd
      have hOr : c.acctOrEmpty (matcherDirectMetas[0]'hLen).key = aM := acctOrEmpty_of_some hMA
      have hNW := hI.2.1
      rw [hOr] at hNW
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      let q := accPtr ACC_MEM_LO (txAccSpecs c matcherDirectMetas []) 0
      let d := AccountView.dataPtr q
      have hd : d.toNat = q.toNat + 88 :=
        dataPtr_toNat_of_lt (by
          change q.toNat + 88 + aM.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hNW
          omega)
      change q.toNat + 88 + aM.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hNW
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hd8 : (d + 8).toNat = d.toNat + 8 := u64_add_toNat_noWrap (by omega)
      have hOut : ∀ (s : SvmState) (v w : UInt64) (x : UInt64),
          x.toNat < d.toNat ∨ d.toNat + 16 ≤ x.toNat →
          ((s.writeU64 (d + 0) v).writeU64 (d + 8) w).mem x = s.mem x := by
        intro s v w x hx
        rw [mem_writeU64_outside_span _ (d + 8) x _ (by omega) (by
            unfold inSpan
            rw [hd8]
            omega),
          mem_writeU64_outside_span _ (d + 0) x _ (by
            rw [u64_add_0]
            omega) (by
            unfold inSpan
            rw [u64_add_0]
            omega)]
      have h := commit_slot_pair (c := c) (metas := matcherDirectMetas) (signers := [])
        (ix := ix) (progId := matcherProgId) (j := 0) (k := matcherAcctKey) (a := aM)
        (v0 := byteArrayReadU64 (c.acctOrEmpty matcherAcctKey).data 0 + 1)
        (v8 := byteArrayReadU64 (c.acctOrEmpty matcherAcctKey).data 8 + byteArrayReadU64 ix 1)
        (sPost := ((serializeTxWithCpi c matcherDirectMetas [] ix matcherProgId hCpi).writeU64
          (d + 0) (byteArrayReadU64 (c.acctOrEmpty matcherAcctKey).data 0 + 1)).writeU64 (d + 8)
          (byteArrayReadU64 (c.acctOrEmpty matcherAcctKey).data 8 + byteArrayReadU64 ix 1))
        hB hLen rfl hnd hWrt hMA hMLam hMSz
        (fun y hlo hhi => by
          change q.toNat + 40 ≤ y.toNat at hlo
          change y.toNat < q.toNat + 88 at hhi
          exact hOut _ _ _ y (Or.inl (by omega)))
        (fun i hi1 hi2 => by
          have hA : (d + UInt64.ofNat i).toNat = d.toNat + i :=
            u64_add_ofNat_toNat_noWrap (by omega)
          change ((_ : SvmState).writeU64 _ _ |>.writeU64 _ _).mem (d + UInt64.ofNat i) =
            (serializeTx c matcherDirectMetas [] ix matcherProgId).mem (d + UInt64.ofNat i)
          exact hOut _ _ _ _ (Or.inr (by omega)))
        (by
          change (SvmState.writeU64 _ (d + 8) _).readU64 (d + 0) = _
          rw [MemBytes.readU64_writeU64_disj _ (d + 8) (d + 0) _ (by omega)
            (by
                rw [u64_add_0]
                omega) (by
                rw [u64_add_0]
                omega),
            SvmState.readU64_writeU64_same])
        (by
          change (SvmState.writeU64 _ (d + 8) _).readU64 (d + 8) = _
          exact SvmState.readU64_writeU64_same _ _ _)
      refine (congrArg (fun a : ChainAcct => a.data.size) (acctOrEmpty_of_some h)).trans ?_
      rw [acctOrEmpty_of_some hMA]
      exact writeU64PairToByteArray_size _ _ _
    · rfl
  · have hNW : k ∉ writableKeys matcherDirectMetas := by
      intro h
      refine hk ?_
      simpa [writableKeys, matcherDirectMetas] using h
    unfold Chain.acctOrEmpty
    rw [executeChainTxnWithCpi_unchanged_of_not_writable c matcherProgId matcherEntry
      matcherDirectMetas [] ix hCpi hNW]

end LeanSVM.Verify.DslCalleeCompRouterInv

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCalleeCompRouterInv."
