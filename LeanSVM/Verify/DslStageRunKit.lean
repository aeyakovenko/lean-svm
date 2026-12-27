import LeanSVM.Verify.DslPostStage
import LeanSVM.Verify.Hygiene

/-!
The accounts in the middle of a run, after some of them were written: `midAcct`, `midInputs` and `midInputsWith`, and
that a state decodes to them (`decodeSlots_of_unchanged`, `decodeSlots_dirty`, `decodeSlots_dirty_with`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslStageRunKit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPostStage LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.WireAuto.CpiBufAuto

section MidDecode

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {ι : Type} {l : Nat}

/-- Post-prefix account snapshot for slot `q`: retains original metadata (`key`, `owner`,
    `lamports`, `executable`, `data.size`) with live `sMid` data bytes. -/
def midAcct (b : TxSlotBundle c ms sg ix pid ms.length) (sMid : SvmState)
    (q : Fin ms.length) : ChainAcct :=
  { b.acct q with data := readByteArray sMid (b.dataPtr q) (b.acct q).data.size }

/-- Post-prefix `Query.Inputs` reflecting live `sMid` account data across all indexed slots. -/
def midInputs (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (sMid : SvmState) : Query.Inputs ι :=
  let key := fun i => b.key (index i)
  ⟨key, fun i => midAcct b sMid (index i), fun i => metaIsWritable ms (key i),
   fun i => decide (key i ∈ sg), ix, pid, []⟩

/-- User-supplied post-prefix `Query.Inputs` with explicit per-slot data `acctData : ι → ByteArray`. -/
def midInputsWith (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (acctData : ι → ByteArray) : Query.Inputs ι :=
  let key := fun i => b.key (index i)
  ⟨key, fun i => { b.acct (index i) with data := acctData i }, fun i => metaIsWritable ms (key i),
   fun i => decide (key i ∈ sg), ix, pid, []⟩

theorem midAcct_data_size (b : TxSlotBundle c ms sg ix pid ms.length) (sMid : SvmState)
    (q : Fin ms.length) :
    (midAcct b sMid q).data.size = (b.acct q).data.size :=
  readByteArray_size sMid (b.dataPtr q) (b.acct q).data.size

theorem midInputs_eq_with (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (sMid : SvmState) (acctData : ι → ByteArray)
    (hData : ∀ i, readByteArray sMid (b.dataPtr (index i)) (b.acct (index i)).data.size = acctData i) :
    midInputs b index sMid = midInputsWith b index acctData := by
  unfold midInputs midInputsWith midAcct
  simp only [hData]

private theorem ixProg_spanValid (b : TxSlotBundle c ms sg ix pid ms.length) :
    SpanValid b.ixSlice.ptr (b.ixSlice.len + 32) ∧
    b.ixSlice.len.toNat + 32 ≤ (b.ixSlice.len + 32).toNat := by
  have bound := b.validInput.noWrap
  have after : (afterAccsPtr ACC_MEM_LO b.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
    b.validInput.accPtr_toNat (Nat.le_refl _)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  refine ⟨⟨b.ixSpanValid.1, ?_⟩, ?_⟩
  all_goals
    simp only [TxSlotBundle.ixSlice,
      u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO b.specs) (b := 8) (by omega),
      u64_add_toNat_noWrap (a := UInt64.ofNat ix.size) (b := 32) (by omega)]
    omega

/-- Reconstruct `Query.Decodes` on `sMid` given only slot-header `AccMemUnchanged` and
    instruction + program-id `AccMemUnchanged` (works after arbitrary in-place slot data writes). -/
theorem decodeSlots_of_unchanged (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ i, b.nonDup (index i) = true) {sMid : SvmState}
    (hHdr : ∀ i, AccMemUnchanged b.sPre sMid (b.slotPtr (index i)) 88)
    (hIxProg : AccMemUnchanged b.sPre sMid b.ixSlice.ptr (b.ixSlice.len + 32))
    (hLen : l ≤ ix.size) :
    Query.Decodes l (midInputs b index sMid) (slotCursor b index) sMid := by
  have fact (i : ι) := slotFacts b (index i).isLt (full i)
  have span (i : ι) := (fact i).dataSpan
  have hdrSpan (i : ι) : SpanValid (b.slotPtr (index i)) 88 := header_span b (full i)
  have prog := ixProg_spanValid b
  have dataSize (i : ι) : (midAcct b sMid (index i)).data.size = (b.acct (index i)).data.size :=
    midAcct_data_size b sMid (index i)
  have memData (i : ι) (k : Nat) (hk : k < (UInt64.ofNat (b.acct (index i)).data.size).toNat) :
      byteArrayRead (midAcct b sMid (index i)).data k =
        sMid.mem (b.dataPtr (index i) + UInt64.ofNat k) := by
    rw [UInt64.toNat_ofNat'] at hk
    exact byteArrayRead_readByteArray sMid (b.dataPtr (index i)) (b.acct (index i)).data.size k
      (Nat.lt_of_lt_of_le hk (Nat.mod_le _ _))
  have readArgByte : ∀ o : UInt64, o.toNat + 1 ≤ ix.size →
      loadU8 (slotCursor b index).ix.ptr o sMid = .ok (byteArrayRead ix o.toNat) sMid := by
    intro o h
    have fit : o.toNat + 1 ≤ (b.ixSlice.len + 32).toNat := by
      have hLenEq : b.ixSlice.len.toNat = ix.size := b.ixSlice_len_toNat
      omega
    erw [(fwd_loadU8 ..).run, (hIxProg.readU8 prog.1 fit).symm]
    have hByte := TxBuilderAuto.readIxByte b o.toNat (by omega)
    rw [UInt64.ofNat_toNat] at hByte
    exact congrArg (fun v => SvmStep.ok v _) hByte
  have readArg : ∀ o : UInt64, o.toNat + 8 ≤ ix.size →
      loadU64 (slotCursor b index).ix.ptr o sMid = .ok (byteArrayReadU64 ix o.toNat) sMid := by
    intro o h
    have fit : o.toNat + 8 ≤ (b.ixSlice.len + 32).toNat := by
      have hLenEq : b.ixSlice.len.toNat = ix.size := b.ixSlice_len_toNat
      omega
    erw [(fwd_loadU64 ..).run, (hIxProg.readU64 prog.1 fit).symm]
    exact congrArg (fun v => SvmStep.ok v _) (TxBuilderAuto.readIxWord b o h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun o h => readArg o (Nat.le_trans h hLen), rfl,
    readArgByte, readArg, ?_, rfl, trivial⟩
  · intro k fit
    cases k with
    | program => exact (hIxProg.readPubkey prog.1 prog.2).symm.trans b.lift_progId
    | account i =>
      exact ((hHdr i).readPubkey (hdrSpan i) (off := ABI.accKeyOffset) (by decide)).symm.trans
        (fact i).key
    | owner i =>
      exact ((hHdr i).readPubkey (hdrSpan i) (off := ABI.accOwnerOffset) (by decide)).symm.trans
        (fact i).owner
    | field i o =>
      change Fits (midInputs b index sMid) i o 32 at fit
      unfold Fits AccountRegion.fits at fit
      rw [show (midInputs b index sMid).acct i = midAcct b sMid (index i) from rfl, dataSize i] at fit
      exact (rb_pubkey_of_mem (memData i) (span i) fit).symm
  · intro i
    erw [(fwd_isWritable ..).run,
      ((hHdr i).readU8 (hdrSpan i) (off := ABI.accIsWritableOffset) (by decide)).symm]
    congr 1
    exact Bool.eq_iff_iff.mpr (bne_iff_ne.trans (fact i).writable)
  · intro i
    erw [(fwd_isSigner ..).run,
      ((hHdr i).readU8 (hdrSpan i) (off := ABI.accIsSignerOffset) (by decide)).symm]
    congr 1
    exact Bool.eq_iff_iff.mpr
      (bne_iff_ne.trans ((fact i).signer.trans (iff_of_eq decide_eq_true_eq).symm))
  · intro i
    erw [(fwd_dataLen ..).run,
      ((hHdr i).readU64 (hdrSpan i) (off := ABI.accDataLenOffset) (by decide)).symm]
    rw [show ((midInputs b index sMid).acct i).data.size = (b.acct (index i)).data.size from dataSize i]
    exact congrArg (fun v => SvmStep.ok v _) (fact i).dataLen
  · intro i o h
    unfold Fits AccountRegion.fits at h
    rw [show (midInputs b index sMid).acct i = midAcct b sMid (index i) from rfl, dataSize i] at h
    erw [(fwd_loadU8 ..).run]
    exact congrArg (fun v => SvmStep.ok v _) (rb_u8_of_mem (memData i) h).symm
  · intro i o h
    unfold Fits AccountRegion.fits at h
    rw [show (midInputs b index sMid).acct i = midAcct b sMid (index i) from rfl, dataSize i] at h
    erw [(fwd_loadU32 ..).run]
    exact congrArg (fun v => SvmStep.ok v _) (rb_u32_of_mem (memData i) (span i) h).symm
  · intro i o h
    unfold Fits AccountRegion.fits at h
    rw [show (midInputs b index sMid).acct i = midAcct b sMid (index i) from rfl, dataSize i] at h
    erw [(fwd_loadU64 ..).run]
    exact congrArg (fun v => SvmStep.ok v _) (rb_u64_of_mem (memData i) (span i) h).symm
  · intro i
    erw [(fwd_lamports ..).run,
      ((hHdr i).readU64 (hdrSpan i) (off := ABI.accLamportsOffset) (by decide)).symm]
    exact congrArg (fun v => SvmStep.ok v _) (fact i).lamports

private theorem ixProg_unchanged_of_dirtyData (b : TxSlotBundle c ms sg ix pid ms.length)
    {sMid : SvmState} {preDirty : List (Fin ms.length)}
    (hMid : MemStackOr b.sPre sMid (dirtyData b preDirty)) :
    AccMemUnchanged b.sPre sMid b.ixSlice.ptr (b.ixSlice.len + 32) := by
  have prog := ixProg_spanValid b
  intro x hx
  unfold inSpan at hx
  have hStack : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans (stackHi_le_of_accLo prog.1.1) hx.1
  have hAfter : (afterAccsPtr ACC_MEM_LO b.specs).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
    b.validInput.accPtr_toNat (Nat.le_refl _)
  have hNoWrap := b.validInput.noWrap
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hPtr : b.ixSlice.ptr.toNat = (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 := by
    unfold TxSlotBundle.ixSlice
    exact u64_add_toNat_noWrap (by omega)
  refine (hMid x ?_).symm
  rintro (stk | ⟨k, _, hnd, span⟩)
  · omega
  · have hInfo := b.slot_info hnd
    have hkLt : k.val < b.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      exact k.isLt
    have hSlotAt : (b.slotPtr k).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs k.val :=
      b.validInput.accPtr_toNat (Nat.le_of_lt hkLt)
    have hTot := accOffsetNat_add_stride_le_total hkLt
    have hNd' : (b.specs[k.val]'hkLt).isDup = false := b.hNonDup k hnd
    have hSlotValid := b.validInput.slotsValid k.val hkLt
    unfold ValidAccSlot at hSlotValid
    simp only [hNd', Bool.false_eq_true, ↓reduceIte] at hSlotValid
    have hStrideBd := (accStride_bounds (b.specs[k.val]'hkLt).dataLen hSlotValid.2.2.2.2.2.2.2.2).1
    have hStrideEq : (b.specs[k.val]'hkLt).stride =
        ((b.specs[k.val]'hkLt).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      unfold SerializedAccSpec.stride
      rw [hNd']
      rfl
    have hDataLenEq : (b.specs[k.val]'hkLt).dataLen.toNat = (b.acct k).data.size := by
      have hDL : (b.specs[k.val]'hkLt).dataLen = UInt64.ofNat (b.acct k).data.size :=
        hSlotValid.2.2.2.2.2.2.2.1.symm.trans hInfo.2.2.2.2.2.2.1
      rw [hDL, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hD : (b.dataPtr k).toNat = (b.slotPtr k).toNat + 88 :=
      u64_add_toNat_noWrap (by change _ + 88 < _
                               omega)
    have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    rw [← hStrideEq] at hStrideBd
    unfold inSpanNat at span
    omega

/-- `Query.Decodes` in the middle of a pipeline, with nothing to prove: for any
    `MemStackOr b.sPre sMid (dirtyData b preDirty)`, reconstructs
    `Query.Decodes l (midInputs b index sMid) (slotCursor b index) sMid`. -/
theorem decodeSlots_dirty (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ i, b.nonDup (index i) = true)
    {sMid : SvmState} {preDirty : List (Fin ms.length)}
    (hMid : MemStackOr b.sPre sMid (dirtyData b preDirty))
    (hLen : l ≤ ix.size) :
    Query.Decodes l (midInputs b index sMid) (slotCursor b index) sMid :=
  decodeSlots_of_unchanged b index full
    (fun i => b.hdr_unchanged_of_inDirtyDataSlots hMid (full i))
    (ixProg_unchanged_of_dirtyData b hMid) hLen

/-- Reconstruct `Query.Decodes` for explicit user-supplied post-prefix data `acctData`. -/
theorem decodeSlots_dirty_with (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ i, b.nonDup (index i) = true)
    {sMid : SvmState} {preDirty : List (Fin ms.length)}
    (hMid : MemStackOr b.sPre sMid (dirtyData b preDirty))
    (acctData : ι → ByteArray)
    (hData : ∀ i, readByteArray sMid (b.dataPtr (index i)) (b.acct (index i)).data.size = acctData i)
    (hLen : l ≤ ix.size) :
    Query.Decodes l (midInputsWith b index acctData) (slotCursor b index) sMid := by
  rw [← midInputs_eq_with b index sMid acctData hData]
  exact decodeSlots_dirty b index full hMid hLen

private theorem readByteArray_eq_of_dataUnchanged (b : TxSlotBundle c ms sg ix pid ms.length)
    {sMid : SvmState} {q : Fin ms.length} (hNd : b.nonDup q = true)
    (hUnch : AccMemUnchanged b.sPre sMid (b.dataPtr q) (UInt64.ofNat (b.acct q).data.size)) :
    readByteArray sMid (b.dataPtr q) (b.acct q).data.size = (b.acct q).data := by
  have hInfo := b.slot_info hNd
  have hD : (b.dataPtr q).toNat = (b.slotPtr q).toNat + 88 :=
    u64_add_toNat_noWrap (by change _ + 88 < _
                             omega)
  have hSzEq : (UInt64.ofNat (b.acct q).data.size).toNat = (b.acct q).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  apply byteArray_ext_of_read_eq (readByteArray_size _ _ _)
  intro k hk
  rw [readByteArray_size] at hk
  rw [byteArrayRead_readByteArray _ _ _ _ hk]
  have hK : (b.dataPtr q + UInt64.ofNat k).toNat = (b.dataPtr q).toNat + k :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have hMemEq := hUnch (b.dataPtr q + UInt64.ofNat k) (by
    unfold inSpan
    omega)
  rw [← hMemEq]
  exact hInfo.2.2.2.2.2.2.2.2.2 k hk

/-- Any slot `q` not in `preDirty` retains its exact original `b.acct q` in `midAcct b sMid q`. -/
theorem midAcct_unchanged_of_not_mem (b : TxSlotBundle c ms sg ix pid ms.length)
    {sMid : SvmState} {preDirty : List (Fin ms.length)} {q : Fin ms.length}
    (hMid : MemStackOr b.sPre sMid (dirtyData b preDirty))
    (hNd : b.nonDup q = true) (hClean : q ∉ preDirty) :
    midAcct b sMid q = b.acct q := by
  have hCleanVal : q.val ∉ preDirty.map Fin.val := fun hm => by
    obtain ⟨r, hr, hEq⟩ := List.mem_map.mp hm
    exact hClean (Fin.ext hEq.symm ▸ hr)
  have hSlot := (b.slot_unchanged_of_memStackOr
    (hMid.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) hNd hCleanVal).2
  unfold midAcct
  rw [readByteArray_eq_of_dataUnchanged b hNd hSlot]

end MidDecode

end LeanSVM.Verify.DslStageRunKit

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslStageRunKit."
