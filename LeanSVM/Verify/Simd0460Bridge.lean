import LeanSVM.Verify.Simd0460

/-!
# LeanSVM.Verify.Simd0460Bridge

Bridges `TxSlotBundle` / `serializeTx` to the SIMD-0460 strict-read model (`Simd0460`) and
declarative `VerifiedHandler` / `VerifiedHandlerEv`:
1. `StrictDecodes.ofTxSlotBundle`: every `TxSlotBundle` (`serializeTx`) satisfies `StrictDecodes`
   on `StrictState.ofSerializeTx`.
2. `poisonSlotGrowthReserve` & `decodeSlots_poisonSlotGrowthReserve`: poisoning arbitrary bytes in
   `[dataPtr k + dataLen k, dataPtr k + dataLen k + 10240)` preserves `Query.Decodes`.
3. `VerifiedHandler.simd0460_read_safe` & `VerifiedHandlerEv.simd0460_read_safe`: every
   `VerifiedHandler` / `VerifiedHandlerEv` whose `AccountSpec`s enforce `minSize` and whose `read`
   is bounded from `AccountSpec.Sat` automatically satisfies `Bounded`, `AccountRegion.load = true`,
   and `GrowthReserveIndependent`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.Simd0460

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract

/-! ### 1. Shared Slot-Layout & Disjointness Helpers -/

private theorem afterAccsPtr_toNat {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) :
    (afterAccsPtr ACC_MEM_LO b.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 := b.hB.2.2
  have hNW8 : ACC_MEM_LO.toNat + (8 : UInt64).toNat < 2 ^ 64 := by
    rw [h8]
    omega
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap hNW8, h8]
  have hNWTot : (ACC_MEM_LO + 8).toNat + totalAccsBytes b.specs < 2 ^ 64 := by
    rw [hLo8]
    omega
  unfold afterAccsPtr accPtr
  change (ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes b.specs)).toNat = _
  rw [u64_add_ofNat_toNat_noWrap hNWTot, hLo8]

private theorem ixSlice_ptr_toNat {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) :
    b.ixSlice.ptr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 := by
  have hAfter := afterAccsPtr_toNat b
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 := b.hB.2.2
  have hNW8 : (afterAccsPtr ACC_MEM_LO b.specs).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
    rw [hAfter, h8]
    omega
  unfold TxSlotBundle.ixSlice
  rw [u64_add_toNat_noWrap hNW8, hAfter, h8]

private theorem dataPtr_toNat_of_isDup {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) {k : Nat} (hk : k < ms.length)
    (hND : ((txAccSpecs c ms sg)[k]'(txAccSpecs_length c ms sg ▸ hk)).isDup = false) :
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k).toNat + 88 := by
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hInfo := serializeTx_slot_info c ms sg ix pid b.hB hk hND
  have hNW : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k).toNat + ABI.accDataOffset.toNat < 2 ^ 64 := by
    rw [h88]
    omega
  unfold AccountView.dataPtr
  rw [u64_add_toNat_noWrap hNW, h88]

private theorem dataPtr_toNat_eq {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (k : Fin ms.length) (hkNd : b.nonDup k = true) :
    (b.dataPtr k).toNat = (b.slotPtr k).toNat + 88 :=
  dataPtr_toNat_of_isDup b k.isLt (b.hNonDup k hkNd)

private theorem slot_end_le_ixPtr_of_isDup {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) {k : Nat} (hk : k < ms.length)
    (hND : ((txAccSpecs c ms sg)[k]'(txAccSpecs_length c ms sg ▸ hk)).isDup = false) :
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k)).toNat +
      (c.acctOrEmpty (ms[k]'hk).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        b.ixSlice.ptr.toNat := by
  have hSpecsLen : b.specs.length = ms.length := txAccSpecs_length c ms sg
  have hkSpec : k < b.specs.length := hSpecsLen.symm ▸ hk
  have hLeAfter := accOffsetNat_add_stride_le_total (accs := b.specs) hkSpec
  have hPk : (accPtr ACC_MEM_LO b.specs k).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs k :=
    b.validInput.accPtr_toNat (Nat.le_of_lt hkSpec)
  have hDp := dataPtr_toNat_of_isDup b hk hND
  have hIx := ixSlice_ptr_toNat b
  have hInfo := serializeTx_slot_info c ms sg ix pid b.hB hk hND
  have hSlotV := b.validInput.slotsValid k hkSpec
  have hND' : (b.specs[k]'hkSpec).isDup = false := hND
  unfold ValidAccSlot at hSlotV
  simp only [hND', Bool.false_eq_true, ↓reduceIte] at hSlotV
  rcases hSlotV with ⟨_, _, _, _, _, _, _, hDlSpec, hNWData⟩
  have hDL : (b.specs[k]'hkSpec).dataLen.toNat = (c.acctOrEmpty (ms[k]'hk).key).data.size := by
    have hEq : (b.specs[k]'hkSpec).dataLen = UInt64.ofNat (c.acctOrEmpty (ms[k]'hk).key).data.size :=
      hDlSpec.symm.trans hInfo.2.2.2.2.2.2.1
    rw [hEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hBd := accStride_bounds (b.specs[k]'hkSpec).dataLen hNWData
  have hStrEq : (b.specs[k]'hkSpec).stride =
      ((b.specs[k]'hkSpec).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp [SerializedAccSpec.stride, hND']
  rw [hStrEq] at hLeAfter
  have hPkEq : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k).toNat = (accPtr ACC_MEM_LO b.specs k).toNat := rfl
  omega

private theorem slot_end_le_ixPtr {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (k : Fin ms.length) (hkNd : b.nonDup k = true) :
    (b.dataPtr k).toNat + (b.acct k).data.size + ABI.maxPermittedDataIncrease.toNat ≤ b.ixSlice.ptr.toNat :=
  slot_end_le_ixPtr_of_isDup b k.isLt (b.hNonDup k hkNd)

/-- Every non-duplicate serialized slot `k` (`k < ms.length ∧ isDup = false`) is tracked in
    `StrictState.regionsOfTx` with its exact `dataPtr` and initial `AccountRegion`. -/
theorem mem_regionsOfTx_of_nonDup {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {pid : Pubkey} (delta : Int) {k : Nat} (hk : k < ms.length)
    (hND : ((txAccSpecs c ms sg)[k]'(txAccSpecs_length c ms sg ▸ hk)).isDup = false) :
    (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k),
      AccountRegion.initial (c.acctOrEmpty (ms[k]'hk).key) pid
        (metaIsWritable ms (ms[k]'hk).key) delta) ∈
      StrictState.regionsOfTx c ms sg pid delta := by
  unfold StrictState.regionsOfTx
  rw [List.mem_filterMap]
  have hkSpec : k < (txAccSpecs c ms sg).length := txAccSpecs_length c ms sg ▸ hk
  have hLenZip : k < (ms.zip (txAccSpecs c ms sg)).length := by
    rw [List.length_zip, txAccSpecs_length, Nat.min_self]
    exact hk
  have hPair : (ms.zip (txAccSpecs c ms sg))[k]? =
      some (ms[k]'hk, (txAccSpecs c ms sg)[k]'hkSpec) := by
    rw [List.getElem?_eq_getElem hLenZip]
    simp [List.getElem_zip]
  refine ⟨k, ?_, ?_⟩
  · rw [List.mem_range]
    exact hLenZip
  · rw [hPair]
    simp only [hND, Bool.false_eq_true, ↓reduceIte]

/-- Exact characterization of `StrictState.regionsOfTx`: an entry belongs to `regionsOfTx`
    if and only if it is the `(dataPtr, AccountRegion.initial ...)` of a non-duplicate slot `k`. -/
theorem mem_regionsOfTx_iff {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {pid : Pubkey}
    (delta : Int) (entry : Ptr × AccountRegion) :
    entry ∈ StrictState.regionsOfTx c ms sg pid delta ↔
      ∃ (k : Nat) (hk : k < ms.length),
        ((txAccSpecs c ms sg)[k]'(txAccSpecs_length c ms sg ▸ hk)).isDup = false ∧
        entry.1 = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) ∧
        entry.2 = AccountRegion.initial (c.acctOrEmpty (ms[k]'hk).key) pid
          (metaIsWritable ms (ms[k]'hk).key) delta := by
  constructor
  · intro hMem
    unfold StrictState.regionsOfTx at hMem
    rw [List.mem_filterMap] at hMem
    rcases hMem with ⟨idx, hRange, hSome⟩
    rw [List.mem_range, List.length_zip, txAccSpecs_length, Nat.min_self] at hRange
    have hkSpec : idx < (txAccSpecs c ms sg).length := by
      rw [txAccSpecs_length]
      exact hRange
    have hLenZip : idx < (ms.zip (txAccSpecs c ms sg)).length := by
      rw [List.length_zip, txAccSpecs_length, Nat.min_self]
      exact hRange
    have hPair : (ms.zip (txAccSpecs c ms sg))[idx]? =
        some (ms[idx]'hRange, (txAccSpecs c ms sg)[idx]'hkSpec) := by
      rw [List.getElem?_eq_getElem hLenZip]
      simp [List.getElem_zip]
    rw [hPair] at hSome
    cases hDup : ((txAccSpecs c ms sg)[idx]'hkSpec).isDup with
    | true =>
      simp only [hDup, ↓reduceIte] at hSome
      cases hSome
    | false =>
      simp only [hDup, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hSome
      exact ⟨idx, hRange, hDup, (congrArg Prod.fst hSome).symm, (congrArg Prod.snd hSome).symm⟩
  · rintro ⟨k, hk, hND, h1, h2⟩
    rcases entry with ⟨e1, e2⟩
    dsimp only at h1 h2
    rw [h1, h2]
    exact mem_regionsOfTx_of_nonDup delta hk hND

/-! ### 2. `StrictDecodes` for `serializeTx` / `TxSlotBundle` -/

/-- Any `TxSlotBundle` (`serializeTx`) satisfies `StrictDecodes` on `StrictState.ofSerializeTx`:
    header reads, instruction reads, program ID reads, and in-bounds account-data reads (`Query.Fits`)
    all pass SIMD-0460 strict region checks and agree with `Query.Decodes`. -/
theorem StrictDecodes.ofTxSlotBundle {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {ι : Type} {l : Nat}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (len : l ≤ ix.size) (delta : Int := 0) :
    StrictDecodes l (Query.inputs c ms sg ix pid index) (Query.slotCursor b index)
      (StrictState.ofSerializeTx c ms sg ix pid delta) := by
  let st := StrictState.ofSerializeTx c ms sg ix pid delta
  have hBase := Query.decodeSlots b index full (MemStackOr.refl b.sPre _) len
  have hCanReadDisj {ptr : Ptr} {w : Nat}
      (hOk : ∀ (k : Nat) (hk : k < ms.length),
        ((txAccSpecs c ms sg)[k]'(txAccSpecs_length c ms sg ▸ hk)).isDup = false →
        StrictState.intersectsReserved (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k))
          ((c.acctOrEmpty (ms[k]'hk).key).data.size + ABI.maxPermittedDataIncrease.toNat) ptr w = true →
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k)).toNat ≤ ptr.toNat ∧
        ptr.toNat - (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k)).toNat + w ≤
          (c.acctOrEmpty (ms[k]'hk).key).data.size) :
      st.canRead ptr w = true := by
    unfold StrictState.canRead
    rw [StrictState.checkReadRegions_true_iff]
    intro entry hMem hInt
    obtain ⟨k, hk, hND, hE1, hE2⟩ := (mem_regionsOfTx_iff delta entry).mp hMem
    rw [hE1, hE2] at hInt ⊢
    have hRes := hOk k hk hND hInt
    exact ⟨hRes.1, (AccountRegion.load_iff ..).mpr hRes.2⟩
  have hHdrCan (i : ι) (off : UInt64) (w : Nat) (hFit : off.toNat + w ≤ 88) :
      st.canRead (b.slotPtr (index i) + off) w = true := by
    have hFi := slotFacts b (index i).isLt (full i)
    have hNW : (b.slotPtr (index i)).toNat + off.toNat < 2 ^ 64 := by
      have := hFi.fits
      omega
    have hAdd : (b.slotPtr (index i) + off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (index i).val).toNat + off.toNat :=
      u64_add_toNat_noWrap hNW
    apply hCanReadDisj
    intro k hk hND hInt
    unfold StrictState.intersectsReserved at hInt
    rw [decide_eq_true_eq, hAdd] at hInt
    have hDpK := dataPtr_toNat_of_isDup b hk hND
    by_cases hEq : (index i).val = k
    · subst hEq
      omega
    · have hDisj := serializeTx_nonDup_disj_slots c ms sg ix pid b.hB (index i).isLt hk hEq
        (b.hNonDup (index i) (full i)) hND
      rcases hDisj with hLt | hGt
      · omega
      · omega
  have hDataCan (i : ι) (o : UInt64) (w : Nat)
      (hFit : Query.Fits (Query.inputs c ms sg ix pid index) i o w) :
      st.canRead (AccountView.dataPtr (b.slotPtr (index i)) + o) w = true := by
    have hFi := slotFacts b (index i).isLt (full i)
    have hFitNat : o.toNat + w ≤ (c.acctOrEmpty (ms[(index i).val]'(index i).isLt).key).data.size := by
      unfold Query.Fits AccountRegion.fits at hFit
      rw [UInt64.toNat_ofNat'] at hFit
      exact Nat.le_trans hFit (Nat.mod_le _ _)
    have hDpI := dataPtr_toNat_of_isDup b (index i).isLt (b.hNonDup (index i) (full i))
    have hFitSlot : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (index i).val).toNat + 88 +
        (c.acctOrEmpty (ms[(index i).val]'(index i).isLt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hFi.fits
    have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (index i).val)).toNat +
        o.toNat < 2 ^ 64 := by
      omega
    have hAdd : (AccountView.dataPtr (b.slotPtr (index i)) + o).toNat =
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (index i).val)).toNat + o.toNat :=
      u64_add_toNat_noWrap hNW
    apply hCanReadDisj
    intro k hk hND hInt
    unfold StrictState.intersectsReserved at hInt
    rw [decide_eq_true_eq, hAdd] at hInt
    have hDpK := dataPtr_toNat_of_isDup b hk hND
    by_cases hEq : (index i).val = k
    · subst hEq
      rw [hAdd]
      exact ⟨by omega, by omega⟩
    · have hDisj := serializeTx_nonDup_disj_slots c ms sg ix pid b.hB (index i).isLt hk hEq
        (b.hNonDup (index i) (full i)) hND
      rcases hDisj with hLt | hGt
      · omega
      · omega
  have hAfterCan (ptr : Ptr) (w : Nat) (hGe : b.ixSlice.ptr.toNat ≤ ptr.toNat) :
      st.canRead ptr w = true := by
    apply hCanReadDisj
    intro k hk hND hInt
    unfold StrictState.intersectsReserved at hInt
    rw [decide_eq_true_eq] at hInt
    have hEnd := slot_end_le_ixPtr_of_isDup b hk hND
    omega
  have hSvm : st.svm = b.sPre := rfl
  have hLoadOk {α : Type} {w : Nat} {reader : SvmState → Ptr → α} {ptr off : Ptr} {v : α}
      (hCan : st.canRead (ptr + off) w = true) (hVal : reader b.sPre (ptr + off) = v) :
      StrictM.loadWith w reader ptr off st = .ok v st := by
    unfold StrictM.loadWith
    dsimp only
    rw [hCan, hSvm, hVal]
    rfl
  have hReadArg : ∀ o : UInt64, o.toNat + 8 ≤ ix.size →
      StrictM.loadU64 (Query.slotCursor b index).ix.ptr o st = .ok (byteArrayReadU64 ix o.toNat) st := by
    intro o ho
    have hOrig := hBase.argAt o ho
    simp only [loadU64, rawLoadU64, SvmStep.ok.injEq, and_true] at hOrig
    have hNW : b.ixSlice.ptr.toNat + o.toNat < 2 ^ 64 := by
      have hIx := ixSlice_ptr_toNat b
      have hBnd : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 := b.hB.2.2
      omega
    have hArgGe : b.ixSlice.ptr.toNat ≤ (b.ixSlice.ptr + o).toNat := by
      rw [u64_add_toNat_noWrap hNW]
      omega
    exact hLoadOk (hAfterCan (b.ixSlice.ptr + o) 8 hArgGe) hOrig
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun o ho => hReadArg o (Nat.le_trans ho len), hBase.ixLen, hReadArg, ?_⟩
  · intro key hFit
    have hOrig := hBase.key key hFit
    cases key with
    | program =>
      have hPid : b.progIdPtr = b.ixSlice.ptr + UInt64.ofNat ix.size := rfl
      have hNW : b.ixSlice.ptr.toNat + ix.size < 2 ^ 64 := by
        have hIx := ixSlice_ptr_toNat b
        have hBnd : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 := b.hB.2.2
        omega
      have hPidGe : b.ixSlice.ptr.toNat ≤ b.progIdPtr.toNat := by
        rw [hPid, u64_add_ofNat_toNat_noWrap hNW]
        omega
      have hCan : st.canRead (b.progIdPtr + 0) 32 = true := by
        rw [u64_add_0]
        exact hAfterCan b.progIdPtr 32 hPidGe
      exact hLoadOk hCan (by simpa [u64_add_0] using hOrig)
    | account i =>
      have hCan : st.canRead (AccountView.keyPtr (b.slotPtr (index i)) + 0) 32 = true := by
        rw [u64_add_0]
        exact hHdrCan i ABI.accKeyOffset 32 (by decide)
      exact hLoadOk hCan (by simpa [u64_add_0] using hOrig)
    | owner i =>
      have hCan : st.canRead (AccountView.ownerPtr (b.slotPtr (index i)) + 0) 32 = true := by
        rw [u64_add_0]
        exact hHdrCan i ABI.accOwnerOffset 32 (by decide)
      exact hLoadOk hCan (by simpa [u64_add_0] using hOrig)
    | field i o =>
      have hCan : st.canRead (AccountView.dataPtr (b.slotPtr (index i)) + o + 0) 32 = true := by
        rw [u64_add_0]
        exact hDataCan i o 32 hFit
      exact hLoadOk hCan (by simpa [u64_add_0] using hOrig)
  · intro i
    have hOrig := hBase.writable i
    simp only [AccountView.isWritable, rawLoadU8, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
      SvmStep.ok.injEq, and_true] at hOrig
    exact hLoadOk (hHdrCan i ABI.accIsWritableOffset 1 (by decide)) hOrig
  · intro i
    have hOrig := hBase.signer i
    simp only [AccountView.isSigner, rawLoadU8, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
      SvmStep.ok.injEq, and_true] at hOrig
    exact hLoadOk (hHdrCan i ABI.accIsSignerOffset 1 (by decide)) hOrig
  · intro i
    have hOrig := hBase.size i
    simp only [AccountView.dataLen, rawLoadU64, SvmStep.ok.injEq, and_true] at hOrig
    exact hLoadOk (hHdrCan i ABI.accDataLenOffset 8 (by decide)) hOrig
  · intro i o hFit
    have hOrig := hBase.byte i o hFit
    simp only [loadU8, rawLoadU8, SvmStep.ok.injEq, and_true] at hOrig
    exact hLoadOk (hDataCan i o 1 hFit) hOrig
  · intro i o hFit
    have hOrig := hBase.tag i o hFit
    simp only [loadU32, rawLoadU32, SvmStep.ok.injEq, and_true] at hOrig
    exact hLoadOk (hDataCan i o 4 hFit) hOrig
  · intro i o hFit
    have hOrig := hBase.word i o hFit
    simp only [loadU64, rawLoadU64, SvmStep.ok.injEq, and_true] at hOrig
    exact hLoadOk (hDataCan i o 8 hFit) hOrig
  · intro i
    have hOrig := hBase.lamports i
    simp only [AccountView.lamports, rawLoadU64, SvmStep.ok.injEq, and_true] at hOrig
    exact hLoadOk (hHdrCan i ABI.accLamportsOffset 8 (by decide)) hOrig

/-! ### 3. Growth-Reserve Independence & Universal `VerifiedHandler` / `VerifiedHandlerEv` Bridge -/

/-- Build a poisoned `SvmState` replacing every byte in `[dataPtr + dataLen, dataPtr + dataLen + 10240)`
    with `noise addr`, while leaving all other bytes untouched. -/
def poisonSlotGrowthReserve (s : SvmState) (dataPtr : Ptr) (dataLen : Nat)
    (noise : Ptr → UInt8) : SvmState :=
  { s with
    mem := fun addr =>
      if dataPtr.toNat + dataLen ≤ addr.toNat ∧
          addr.toNat < dataPtr.toNat + dataLen + ABI.maxPermittedDataIncrease.toNat then
        noise addr
      else s.mem addr }

theorem poisonSlotGrowthReserve_eq_outside (s : SvmState) (dataPtr : Ptr) (dataLen : Nat)
    (noise : Ptr → UInt8) {addr : Ptr}
    (hOut : ¬ (dataPtr.toNat + dataLen ≤ addr.toNat ∧
      addr.toNat < dataPtr.toNat + dataLen + ABI.maxPermittedDataIncrease.toNat)) :
    (poisonSlotGrowthReserve s dataPtr dataLen noise).mem addr = s.mem addr := by
  simp [poisonSlotGrowthReserve, hOut]

theorem poisonSlotGrowthReserve_eq_inside (s : SvmState) (dataPtr : Ptr) (dataLen : Nat)
    (noise : Ptr → UInt8) {addr : Ptr}
    (hIn : dataPtr.toNat + dataLen ≤ addr.toNat ∧
      addr.toNat < dataPtr.toNat + dataLen + ABI.maxPermittedDataIncrease.toNat) :
    (poisonSlotGrowthReserve s dataPtr dataLen noise).mem addr = noise addr := by
  simp [poisonSlotGrowthReserve, hIn]

/-- A `SolanaM` read-only computation is growth-reserve independent on `(x, p, s)` if corrupting
    bytes in `[dataPtr + dataLen, dataPtr + dataLen + 10240)` cannot change its result. -/
def GrowthReserveIndependent {ι α : Type} (len : Nat) (x : Query.Inputs ι) (p : Query.Cursor ι)
    (run : Query.Cursor ι → SolanaM α) (s : SvmState) : Prop :=
  ∀ sPoison : SvmState, Query.Decodes len x p s → Query.Decodes len x p sPoison →
    ∃ r : Except UInt64 α, run p s = Query.result s r ∧ run p sPoison = Query.result sPoison r

theorem Query.growthReserveIndependent_of_bounded {ι α : Type} {len : Nat}
    (q : Query ι len α) {x : Query.Inputs ι} {p : Query.Cursor ι} {s : SvmState}
    (hBound : q.bounded x) : GrowthReserveIndependent len x p q.run s :=
  fun _ hDec hDecP => ⟨q.eval x, q.valid hDec hBound, q.valid hDecP hBound⟩

private theorem not_in_subspan {P : Ptr → Prop} {base sz off w : UInt64}
    (hSv : SpanValid base sz) (hFit : off.toNat + w.toNat ≤ sz.toNat)
    (hAll : ∀ a, inSpan base sz a → ¬ P a) : ∀ a, inSpan (base + off) w a → ¬ P a := by
  have hNW : base.toNat + off.toNat < 2 ^ 64 := by
    have := hSv.2
    omega
  exact fun a ha => hAll a (inSpan_sub_offset hNW hFit ha)

private theorem inSpan_point {base sz off : UInt64}
    (hSv : SpanValid base sz) (hFit : off.toNat + 1 ≤ sz.toNat) : inSpan base sz (base + off) := by
  have hNW : base.toNat + off.toNat < 2 ^ 64 := by
    have := hSv.2
    omega
  unfold inSpan
  rw [u64_add_toNat_noWrap hNW]
  omega

/-- Transport `Query.Decodes` across arbitrary poisoning of any non-duplicate slot `k`'s
    growth reserve `[dataPtr k + dataLen k, dataPtr k + dataLen k + 10240)`. -/
theorem decodeSlots_poisonSlotGrowthReserve {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {ι : Type} {l : Nat}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (len : l ≤ ix.size)
    (k : Fin ms.length) (hkNd : b.nonDup k = true) (noise : Ptr → UInt8) :
    let dp := b.dataPtr k
    let dl := (b.acct k).data.size
    Query.Decodes l (Query.inputs c ms sg ix pid index) (Query.slotCursor b index)
      (poisonSlotGrowthReserve b.sPre dp dl noise) := by
  let sP := poisonSlotGrowthReserve b.sPre (b.dataPtr k) (b.acct k).data.size noise
  let resReg : Ptr → Prop := fun a =>
    (b.dataPtr k).toNat + (b.acct k).data.size ≤ a.toNat ∧
      a.toNat < (b.dataPtr k).toNat + (b.acct k).data.size + ABI.maxPermittedDataIncrease.toNat
  have hFrame : MemStackOr b.sPre sP resReg := fun a ha =>
    poisonSlotGrowthReserve_eq_outside b.sPre (b.dataPtr k) (b.acct k).data.size noise
      (fun hIn => ha (Or.inr hIn))
  have hBase := Query.decodeSlots b index full (MemStackOr.refl b.sPre _) len
  have hDpK := dataPtr_toNat_eq b k hkNd
  have hResSubFull : ∀ a, resReg a → inSlotFull (b.slotPtr k) (b.acct k).data.size a := fun _ hR =>
    ⟨by omega, by omega⟩
  have hNotResSlot (i : Fin ms.length) (hiNd : b.nonDup i = true) (a : Ptr)
      (hIn : (b.slotPtr i).toNat ≤ a.toNat ∧ a.toNat < (b.slotPtr i).toNat + 88 + (b.acct i).data.size) :
      ¬ resReg a := by
    intro hR
    by_cases hEq : i.val = k.val
    · have hik : i = k := Fin.ext hEq
      subst hik
      omega
    · have hInI : inSlotFull (b.slotPtr i) (b.acct i).data.size a := ⟨hIn.1, by omega⟩
      exact inSlotFull_disjoint_of_ne c ms sg ix pid b.hB i.isLt k.isLt hEq
        (b.hNonDup i hiNd) (b.hNonDup k hkNd) (hResSubFull a hR) hInI
  have hNotResHdr (i : ι) : ∀ a, inSpan (b.slotPtr (index i)) 88 a → ¬ resReg a := fun a ha => by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have ha2 := ha.2
    exact hNotResSlot (index i) (full i) a ⟨ha.1, by omega⟩
  have hNotResData (i : ι) : ∀ a, inSpan (b.dataPtr (index i)) (UInt64.ofNat (b.acct (index i)).data.size) a →
      ¬ resReg a := fun a ha => by
    have hDp := dataPtr_toNat_eq b (index i) (full i)
    have hToNat : (UInt64.ofNat (b.acct (index i)).data.size).toNat ≤ (b.acct (index i)).data.size := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_le _ _
    have ha1 := ha.1
    have ha2 := ha.2
    exact hNotResSlot (index i) (full i) a ⟨by omega, by omega⟩
  have hNotResAfter (a : Ptr) (hGe : b.ixSlice.ptr.toNat ≤ a.toNat) : ¬ resReg a := by
    have hEnd := slot_end_le_ixPtr b k hkNd
    intro hR
    omega
  have hHdr (i : ι) : SpanValid (b.slotPtr (index i)) 88 := by
    have hFi := slotFacts b (index i).isLt (full i)
    have hFit := hFi.fits
    have h88 : (88 : UInt64).toNat = 88 := rfl
    refine ⟨hFi.above, ?_⟩
    rw [h88]
    omega
  have hSpan (i : ι) := (slotFacts b (index i).isLt (full i)).dataSpan
  have hProgSpan : SpanValid b.ixSlice.ptr (b.ixSlice.len + 32) ∧
      b.ixSlice.len.toNat + 32 ≤ (b.ixSlice.len + 32).toNat := by
    have hIxPtr := ixSlice_ptr_toNat b
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hIxLen : b.ixSlice.len.toNat = ix.size := b.ixSlice_len_toNat
    have hBnd : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 := b.hB.2.2
    have hNW32 : (UInt64.ofNat ix.size).toNat + (32 : UInt64).toNat < 2 ^ 64 := by
      change b.ixSlice.len.toNat + (32 : UInt64).toNat < 2 ^ 64
      rw [hIxLen, h32]
      omega
    have hLen32 : (b.ixSlice.len + 32).toNat = ix.size + 32 := by
      change (UInt64.ofNat ix.size + 32).toNat = _
      rw [u64_add_toNat_noWrap hNW32, h32]
      have hIxLen' : (UInt64.ofNat ix.size).toNat = ix.size := hIxLen
      rw [hIxLen']
    refine ⟨⟨b.ixSpanValid.1, by omega⟩, ?_⟩
    rw [hLen32, hIxLen]
    exact Nat.le_refl _
  have hReadArgByte : ∀ o : UInt64, o.toNat + 1 ≤ ix.size →
      loadU8 (Query.slotCursor b index).ix.ptr o sP = .ok (byteArrayRead ix o.toNat) sP := by
    intro o ho
    have hOrig := hBase.argByteAt o ho
    have hFit : o.toNat + 1 ≤ b.ixSlice.len.toNat := b.ixSlice_len_toNat.symm ▸ ho
    have hEq := hFrame.readU8_outside b.ixSpanValid hFit
      (not_in_subspan b.ixSpanValid (w := 1) hFit (fun a ha => hNotResAfter a ha.1)
        (b.ixSlice.ptr + o) (by
          have h1 : (1 : UInt64).toNat = 1 := rfl
          unfold inSpan
          exact ⟨Nat.le_refl _, by omega⟩))
    simp only [loadU8, rawLoadU8, SvmStep.ok.injEq, and_true] at hOrig ⊢
    exact hEq.trans hOrig
  have hReadArg : ∀ o : UInt64, o.toNat + 8 ≤ ix.size →
      loadU64 (Query.slotCursor b index).ix.ptr o sP = .ok (byteArrayReadU64 ix o.toNat) sP := by
    intro o ho
    have hOrig := hBase.argAt o ho
    have hFit : o.toNat + 8 ≤ b.ixSlice.len.toNat := b.ixSlice_len_toNat.symm ▸ ho
    have hEq := hFrame.readU64_outside b.ixSpanValid hFit
      (not_in_subspan b.ixSpanValid (w := 8) hFit (fun a ha => hNotResAfter a ha.1))
    simp only [loadU64, rawLoadU64, SvmStep.ok.injEq, and_true] at hOrig ⊢
    exact hEq.trans hOrig
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun o ho => hReadArg o (Nat.le_trans ho len),
    hBase.ixLen, hReadArgByte, hReadArg, ?_, hBase.restCount, trivial⟩
  · intro key hFit
    rw [← hBase.key key hFit]
    cases key with
    | program =>
      exact hFrame.readPubkey_outside hProgSpan.1 hProgSpan.2
        (not_in_subspan hProgSpan.1 (w := 32) hProgSpan.2 (fun a ha => hNotResAfter a ha.1))
    | account i =>
      exact hFrame.readPubkey_outside (hHdr i) (off := ABI.accKeyOffset) (by decide)
        (not_in_subspan (hHdr i) (w := 32) (by decide) (hNotResHdr i))
    | owner i =>
      exact hFrame.readPubkey_outside (hHdr i) (off := ABI.accOwnerOffset) (by decide)
        (not_in_subspan (hHdr i) (w := 32) (by decide) (hNotResHdr i))
    | field i o =>
      exact hFrame.readPubkey_outside (hSpan i) hFit
        (not_in_subspan (hSpan i) (w := 32) hFit (hNotResData i))
  · intro i
    have hOrig := hBase.writable i
    have hEq := hFrame.readU8_outside (hHdr i) (off := ABI.accIsWritableOffset) (by decide)
      (hNotResHdr i _ (inSpan_point (hHdr i) (by decide)))
    simp only [AccountView.isWritable, rawLoadU8, Bind.bind, SolanaM.bind, Pure.pure,
      SolanaM.pure, SvmStep.ok.injEq, and_true] at hOrig ⊢
    change (sP.readU8 (b.slotPtr (index i) + ABI.accIsWritableOffset) != 0) = _
    rw [hEq]
    exact hOrig
  · intro i
    have hOrig := hBase.signer i
    have hEq := hFrame.readU8_outside (hHdr i) (off := ABI.accIsSignerOffset) (by decide)
      (hNotResHdr i _ (inSpan_point (hHdr i) (by decide)))
    simp only [AccountView.isSigner, rawLoadU8, Bind.bind, SolanaM.bind, Pure.pure,
      SolanaM.pure, SvmStep.ok.injEq, and_true] at hOrig ⊢
    change (sP.readU8 (b.slotPtr (index i) + ABI.accIsSignerOffset) != 0) = _
    rw [hEq]
    exact hOrig
  · intro i
    have hOrig := hBase.size i
    have hEq := hFrame.readU64_outside (hHdr i) (off := ABI.accDataLenOffset) (by decide)
      (not_in_subspan (hHdr i) (w := 8) (by decide) (hNotResHdr i))
    simp only [AccountView.dataLen, rawLoadU64, SvmStep.ok.injEq, and_true] at hOrig ⊢
    exact hEq.trans hOrig
  · intro i o hFit
    have hOrig := hBase.byte i o hFit
    have hEq := hFrame.readU8_outside (hSpan i) hFit (hNotResData i _ (inSpan_point (hSpan i) hFit))
    simp only [loadU8, rawLoadU8, SvmStep.ok.injEq, and_true] at hOrig ⊢
    exact hEq.trans hOrig
  · intro i o hFit
    have hOrig := hBase.tag i o hFit
    have hEq := hFrame.readU32_outside (hSpan i) hFit (not_in_subspan (hSpan i) (w := 4) hFit (hNotResData i))
    simp only [loadU32, rawLoadU32, SvmStep.ok.injEq, and_true] at hOrig ⊢
    exact hEq.trans hOrig
  · intro i o hFit
    have hOrig := hBase.word i o hFit
    have hEq := hFrame.readU64_outside (hSpan i) hFit (not_in_subspan (hSpan i) (w := 8) hFit (hNotResData i))
    simp only [loadU64, rawLoadU64, SvmStep.ok.injEq, and_true] at hOrig ⊢
    exact hEq.trans hOrig
  · intro i
    have hOrig := hBase.lamports i
    have hEq := hFrame.readU64_outside (hHdr i) (off := ABI.accLamportsOffset) (by decide)
      (not_in_subspan (hHdr i) (w := 8) (by decide) (hNotResHdr i))
    simp only [AccountView.lamports, rawLoadU64, SvmStep.ok.injEq, and_true] at hOrig ⊢
    exact hEq.trans hOrig

/-- **Universal `VerifiedHandler` SIMD-0460 Bridge**:
    Every `VerifiedHandler` whose `AccountSpec`s are `WellFormed` and whose `read` query is bounded
    from `AccountSpec.Sat` automatically satisfies `Bounded`, `AccountRegion.load = true` for all
    fields within `minSize`, and `GrowthReserveIndependent`. -/
theorem VerifiedHandler.simd0460_read_safe {ι α β : Type} {len : UInt64}
    (h : VerifiedHandler ι len α β)
    (hWf : ∀ q ∈ h.specs, q.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size → (∀ q ∈ h.specs, q.2.Sat x q.1) →
      (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) → h.read.bounded x) :
    h.toUpdate.Bounded ∧
    (∀ x (i : ι) (spec : AccountSpec ι) (off : UInt64) (w : Nat) (delta : Int),
      spec.Sat x i → 0 < w → off.toNat + w ≤ spec.minSize.toNat →
      (Query.region x i delta).load off.toNat w = true) ∧
    (∀ x p s, len.toNat ≤ x.ix.size →
      GrowthReserveIndependent len.toNat x p h.toUpdate.read.run s) := by
  have hBound : h.toUpdate.Bounded := h.bounded hWf hRead
  exact ⟨hBound, fun _ _ _ _ _ delta hSat hw hFit => Query.Fits.load (hSat.fits hw hFit) delta,
    fun _ _ _ hLen => Query.growthReserveIndependent_of_bounded h.toUpdate.read (hBound _ hLen)⟩

/-- **Universal `VerifiedHandlerEv` SIMD-0460 Bridge**:
    Same automatic SIMD-0460 read safety for event-declaring `VerifiedHandlerEv`. -/
theorem VerifiedHandlerEv.simd0460_read_safe {ι α β : Type} {len : UInt64}
    (h : VerifiedHandlerEv ι len α β)
    (hWf : ∀ q ∈ h.specs, q.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size → (∀ q ∈ h.specs, q.2.Sat x q.1) →
      (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) → h.read.bounded x) :
    h.toUpdateEv.Bounded ∧
    (∀ x (i : ι) (spec : AccountSpec ι) (off : UInt64) (w : Nat) (delta : Int),
      spec.Sat x i → 0 < w → off.toNat + w ≤ spec.minSize.toNat →
      (Query.region x i delta).load off.toNat w = true) ∧
    (∀ x p s, len.toNat ≤ x.ix.size →
      GrowthReserveIndependent len.toNat x p h.toUpdateEv.read.run s) := by
  have hBound : h.toUpdateEv.Bounded := h.bounded hWf hRead
  exact ⟨hBound, fun _ _ _ _ _ delta hSat hw hFit => Query.Fits.load (hSat.fits hw hFit) delta,
    fun _ _ _ hLen => Query.growthReserveIndependent_of_bounded h.toUpdateEv.read (hBound _ hLen)⟩

/-- **Generic `VerifiedHandler` `StrictDataReadSafe` Bridge**:
    For ANY `VerifiedHandler` whose `read` query is backed by a `StrictQuery` (`sq.toQuery = h.read`),
    with `WellFormed` specs and bounded `read`, its SIMD-0460 strict execution (`StrictQuery.runGuarded`)
    unconditionally satisfies `StrictDataReadSafe` on EVERY serialized transaction (`serializeTx`),
    regardless of account sizes (including 0-byte or short accounts). -/
theorem VerifiedHandler.strictDataReadSafe_of_strictQuery {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (h : VerifiedHandler ι len α β)
    (sq : StrictQuery ι len.toNat α) (hReadEq : sq.toQuery = h.read)
    (hWf : ∀ q ∈ h.specs, q.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size → (∀ q ∈ h.specs, q.2.Sat x q.1) →
      (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) → h.read.bounded x)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (delta : Int := 0) :
    StrictDataReadSafe
      (StrictQuery.runGuarded (len := len) h.specs h.errAlias h.distinct sq (Query.slotCursor b index))
      (StrictState.ofSerializeTx c ms sg ix pid delta) :=
  StrictQuery.runGuarded_strictDataReadSafe (len := len) (x := Query.inputs c ms sg ix pid index)
    h.specs h.errAlias h.distinct sq hWf
    (fun x hLen hSat hDist => hReadEq ▸ hRead x hLen hSat hDist)
    b.ixSlice_len_toNat (fun hLen => StrictDecodes.ofTxSlotBundle b index full hLen delta)

/-- **Generic `VerifiedHandlerEv` `StrictDataReadSafe` Bridge**:
    Same unconditional `StrictDataReadSafe` guarantee for event-declaring `VerifiedHandlerEv`
    whose `read` query is backed by a `StrictQuery`. -/
theorem VerifiedHandlerEv.strictDataReadSafe_of_strictQuery {ι α β : Type} {len : UInt64}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (h : VerifiedHandlerEv ι len α β)
    (sq : StrictQuery ι len.toNat α) (hReadEq : sq.toQuery = h.read)
    (hWf : ∀ q ∈ h.specs, q.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size → (∀ q ∈ h.specs, q.2.Sat x q.1) →
      (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) → h.read.bounded x)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (delta : Int := 0) :
    StrictDataReadSafe
      (StrictQuery.runGuarded (len := len) h.specs h.errAlias h.distinct sq (Query.slotCursor b index))
      (StrictState.ofSerializeTx c ms sg ix pid delta) :=
  StrictQuery.runGuarded_strictDataReadSafe (len := len) (x := Query.inputs c ms sg ix pid index)
    h.specs h.errAlias h.distinct sq hWf
    (fun x hLen hSat hDist => hReadEq ▸ hRead x hLen hSat hDist)
    b.ixSlice_len_toNat (fun hLen => StrictDecodes.ofTxSlotBundle b index full hLen delta)

end LeanSVM.Verify.Simd0460

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Simd0460."
