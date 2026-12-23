import LeanSVM.Verify.DslPostStage
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslStageRunKit

Deliverable for `lean-svm#128` Blocker `#38` — Generic Mid-Pipeline DSL Stage Run-Level Kit:
Eliminates repeated per-op run/peel boilerplate when a declarative DSL stage
(`VerifiedHandler`, `VerifiedHandlerEv`, `VerifiedHandlerNEv`, `VerifiedPostStageN`) runs at
an intermediate state `sMid` after a prefix or CPI rather than directly at `serializeTx`:
1. **Mid-Pipeline `Query.Decodes` Reconstruction**:
   - `midAcct`, `midInputs`, `midInputsWith`: exact post-prefix `Query.Inputs` snapshot.
   - `decodeSlots_of_unchanged`, `decodeSlots_of_avoids`, `decodeSlots_dirty`,
     `decodeSlots_dirty_with`: reconstructs `Query.Decodes` on `sMid` from slot-header /
     `ix + progId` preservation or `MemStackOr b.sPre sMid (dirtyData b preDirty)`.
   - `midAcct_unchanged_of_not_mem`, `midAcct_unchanged_of_avoids`: connects untouched slots
     back to `b.acct`.
2. **Run-Level Lift Lemmas (`*_run_ok_elim`, `*_run_of_eval_ok`, `*_run_err_of_eval_err`)**:
   - Unified backward extraction, exact forward execution, exact reject lifting, `StageMetaEq`,
     and `MemStackOr sMid sPost (dirtyData ...)` for `VerifiedHandler`, `VerifiedHandlerEv`,
     `VerifiedHandlerNEv`, and `VerifiedPostStageN`.
3. **Compositional `s0 → sMid → sPost` `commitTx` Readback Bridge**:
   - Composes `MemStackOr` across `s0 → sMid → sPost`, extracts `SlotReadback` on BOTH
     prefix-written and stage-written slots, preserves prefix-written and untouched slots, and
     reads back written `u64` words directly from committed account data.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslStageRunKit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslPostStage LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.WireAuto.CpiBufAuto

/-! ### 1. Mid-Pipeline `Query.Inputs` & `Query.Decodes` Reconstruction -/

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

/-- Reconstruct `Query.Decodes` from `MemStackOr b.sPre sMid W` when `W` avoids every indexed
    slot's 88-byte header and the `ixSlice + progId` span. -/
theorem decodeSlots_of_avoids (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ i, b.nonDup (index i) = true)
    {sMid : SvmState} {W : Ptr → Prop}
    (hMid : MemStackOr b.sPre sMid W)
    (hHdr : ∀ i, Avoids (b.slotPtr (index i)) 88 W)
    (hIxProg : Avoids b.ixSlice.ptr (b.ixSlice.len + 32) W)
    (hLen : l ≤ ix.size) :
    Query.Decodes l (midInputs b index sMid) (slotCursor b index) sMid :=
  decodeSlots_of_unchanged b index full
    (fun i => accMemUnchanged_outside_writes hMid (header_span b (full i)) (hHdr i))
    (accMemUnchanged_outside_writes hMid (ixProg_spanValid b).1 hIxProg) hLen

private theorem ixProg_unchanged_of_dirtyData (b : TxSlotBundle c ms sg ix pid ms.length)
    {sMid : SvmState} {preDirty : List (Fin ms.length)}
    (hMid : MemStackOr b.sPre sMid (dirtyData b preDirty)) :
    AccMemUnchanged b.sPre sMid b.ixSlice.ptr (b.ixSlice.len + 32) := by
  have prog := ixProg_spanValid b
  intro x hx
  unfold inSpan at hx
  have hStack : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans prog.1.1 hx.1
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

/-- **Zero-Obligation Mid-Pipeline `Query.Decodes`**:
    For ANY `MemStackOr b.sPre sMid (dirtyData b preDirty)`, immediately reconstructs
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

/-- Any slot whose data region is avoided by `W` retains its exact original `b.acct q`. -/
theorem midAcct_unchanged_of_avoids (b : TxSlotBundle c ms sg ix pid ms.length)
    {sMid : SvmState} {W : Ptr → Prop} {q : Fin ms.length}
    (hMid : MemStackOr b.sPre sMid W) (hNd : b.nonDup q = true)
    (hAvoid : Avoids (b.dataPtr q) (UInt64.ofNat (b.acct q).data.size) W) :
    midAcct b sMid q = b.acct q := by
  have hUnch := accMemUnchanged_outside_writes hMid (b.slot_spanValid hNd).1 hAvoid
  unfold midAcct
  rw [readByteArray_eq_of_dataUnchanged b hNd hUnch]

end MidDecode

/-! ### 2. Run-Level Lift Kit (`VerifiedHandler`, `VerifiedHandlerEv`, `VerifiedHandlerNEv`, `VerifiedPostStageN`) -/

section RunKit

variable {ι α β : Type} {len : UInt64}

/-! #### 2a. Canonical `VerifiedHandlerNEv` Engine at `sMid` -/

/-- Bundled backward extraction result for `VerifiedHandlerNEv.run` at any `sMid`. -/
structure VhNEvRunOk {k : Nat} (h : VerifiedHandlerNEv k ι len α β) (x : Query.Inputs ι)
    (cur : Query.Cursor ι) (w sPost : SvmState) (slot : UInt64) (a : α) (b : β) : Prop where
  ixFits  : len.toNat ≤ x.ix.size
  specsOk : ∀ q ∈ h.specs, q.2.Sat x q.1
  distOk  : ∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2
  readOk  : h.read.eval x = .ok a
  compOk  : (h.compute a slot).eval = .ok b
  state   : sPost = (h.event a slot b).nextState
      (writeWordsN k (fun i => AccountView.dataPtr (cur.slot (h.targets i)))
        (fun i => (h.fields i a slot b).words) w)
  mem     : sPost.mem = (writeWordsN k (fun i => AccountView.dataPtr (cur.slot (h.targets i)))
      (fun i => (h.fields i a slot b).words) w).mem
  logs    : sPost.logs = (h.event a slot b).applyLogs w.logs
  metaEq  : StageMetaEq w sPost

theorem vhnev_run_ok_elim {k : Nat} (h : VerifiedHandlerNEv k ι len α β) (bound : h.toUpdateNEv.Bounded)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {sMid w sPost : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur sMid)
    (time : clock sMid = .ok slot w) (hOk : h.run clock cur sMid = .ok () sPost) :
    ∃ a b, VhNEvRunOk h x cur w sPost slot a b := by
  have hp := h.toUpdateNEv.performs bound packet reads time
  cases hEv : h.toUpdateNEv.eval x slot with
  | error e =>
    rw [hEv] at hp
    obtain ⟨_, hErr⟩ := hp
    rw [show h.toUpdateNEv.run clock cur sMid = .ok () sPost from hOk] at hErr
    cases hErr
  | ok pair =>
    rcases pair with ⟨fs, ev⟩
    rw [hEv] at hp
    dsimp only [UpdateNEv.Performs] at hp
    rw [wordStoresN_eq, DeclEvent.emit_eq,
      show h.toUpdateNEv.run clock cur sMid = .ok () sPost from hOk] at hp
    cases hp
    obtain ⟨hIx, a, hFull, b, hComp, rfl, rfl⟩ := (h.toUpdateNEv.eval_ok_iff x slot fs ev).mp hEv
    obtain ⟨hS, hD, hR⟩ :=
      (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mp hFull
    refine ⟨a, b, hIx, hS, hD, hR, hComp, rfl, rfl, ?_, ?_⟩
    · simp only [DeclEvent.nextState, writeWordsN_logs_eq]
      rfl
    · exact StageMetaEq.trans (writeWordsN_metaEq k _ _ w) (declEvent_nextState_metaEq _ _)

theorem vhnev_run_of_eval_ok {k : Nat} (h : VerifiedHandlerNEv k ι len α β) (bound : h.toUpdateNEv.Bounded)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {sMid w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} {a : α} {b : β}
    (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur sMid)
    (time : clock sMid = .ok slot w)
    (hIx : len.toNat ≤ x.ix.size) (hSpecs : ∀ q ∈ h.specs, q.2.Sat x q.1)
    (hDist : ∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2)
    (hRead : h.read.eval x = .ok a) (hComp : (h.compute a slot).eval = .ok b) :
    h.run clock cur sMid = .ok ()
      ((h.event a slot b).nextState
        (writeWordsN k (fun i => AccountView.dataPtr (cur.slot (h.targets i)))
          (fun i => (h.fields i a slot b).words) w)) := by
  have hEv : h.toUpdateNEv.eval x slot =
      .ok (fun i => (h.fields i a slot b).words, h.event a slot b) :=
    (h.toUpdateNEv.eval_ok_iff x slot _ _).mpr ⟨hIx, a,
      (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mpr ⟨hSpecs, hDist, hRead⟩,
      b, hComp, rfl, rfl⟩
  have hp := h.toUpdateNEv.performs bound packet reads time
  rw [hEv] at hp
  dsimp only [UpdateNEv.Performs] at hp
  rw [show h.run clock cur sMid = h.toUpdateNEv.run clock cur sMid from rfl, hp, wordStoresN_eq,
    DeclEvent.emit_eq]
  rfl

theorem vhnev_run_err_of_eval_err {k : Nat} (h : VerifiedHandlerNEv k ι len α β)
    (bound : h.toUpdateNEv.Bounded)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {sMid w : SvmState}
    {clock : SolanaM UInt64} {slot e : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur sMid)
    (time : clock sMid = .ok slot w) (hErr : h.toUpdateNEv.eval x slot = .error e) :
    ∃ t, h.run clock cur sMid = .err e t := by
  have hp := h.toUpdateNEv.performs bound packet reads time
  rwa [hErr] at hp

/-! #### 2b. `VerifiedHandler` & `VerifiedHandlerEv` at `sMid` (Factored via `VerifiedHandlerNEv 1`) -/

private def vhToNEv (h : VerifiedHandler ι len α β) : VerifiedHandlerNEv 1 ι len α β :=
  ⟨fun _ => h.target, h.specs, h.distinct, h.errAlias, h.read, h.compute,
   fun _ => h.fields, fun a slot b => some (h.event a slot b)⟩

private def vhEvToNEv (h : VerifiedHandlerEv ι len α β) : VerifiedHandlerNEv 1 ι len α β :=
  ⟨fun _ => h.target, h.specs, h.distinct, h.errAlias, h.read, h.compute,
   fun _ => h.fields, h.event⟩

/-- Bundled backward extraction result for `VerifiedHandler.run` at any `sMid`. -/
structure VhRunOk (h : VerifiedHandler ι len α β) (x : Query.Inputs ι)
    (cur : Query.Cursor ι) (w sPost : SvmState) (slot : UInt64) (a : α) (b : β) : Prop where
  ixFits  : len.toNat ≤ x.ix.size
  specsOk : ∀ q ∈ h.specs, q.2.Sat x q.1
  distOk  : ∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2
  readOk  : h.read.eval x = .ok a
  compOk  : (h.compute a slot).eval = .ok b
  state   : sPost = { Contract.writeWords (AccountView.dataPtr (cur.slot h.target)) w
      (h.fields a slot b).words with
      logs := w.logs ++ [DeclEvent.logEntry (h.event a slot b)] }
  mem     : sPost.mem = (Contract.writeWords (AccountView.dataPtr (cur.slot h.target)) w
      (h.fields a slot b).words).mem
  logs    : sPost.logs = w.logs ++ [DeclEvent.logEntry (h.event a slot b)]
  metaEq  : StageMetaEq w sPost

theorem vh_run_ok_elim (h : VerifiedHandler ι len α β) (bound : h.toUpdate.Bounded)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {sMid w sPost : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur sMid)
    (time : clock sMid = .ok slot w) (hOk : h.run clock cur sMid = .ok () sPost) :
    ∃ a b, VhRunOk h x cur w sPost slot a b := by
  obtain ⟨a, b, r⟩ := vhnev_run_ok_elim (vhToNEv h) bound packet reads time hOk
  refine ⟨a, b, r.ixFits, r.specsOk, r.distOk, r.readOk, r.compOk, ?_, r.mem, r.logs, r.metaEq⟩
  have hSt := r.state
  simp only [vhToNEv, writeWordsN, DeclEvent.nextState, DeclEvent.applyLogs,
    UpdateEv.writeWords_logs_eq] at hSt
  exact hSt

theorem vh_run_of_eval_ok (h : VerifiedHandler ι len α β) (bound : h.toUpdate.Bounded)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {sMid w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} {a : α} {b : β}
    (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur sMid)
    (time : clock sMid = .ok slot w)
    (hIx : len.toNat ≤ x.ix.size) (hSpecs : ∀ q ∈ h.specs, q.2.Sat x q.1)
    (hDist : ∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2)
    (hRead : h.read.eval x = .ok a) (hComp : (h.compute a slot).eval = .ok b) :
    h.run clock cur sMid = .ok ()
      { Contract.writeWords (AccountView.dataPtr (cur.slot h.target)) w (h.fields a slot b).words with
        logs := w.logs ++ [DeclEvent.logEntry (h.event a slot b)] } := by
  have hRun := vhnev_run_of_eval_ok (vhToNEv h) bound packet reads time hIx hSpecs hDist hRead hComp
  have hEq : h.run clock cur sMid = (vhToNEv h).run clock cur sMid := rfl
  rw [hEq, hRun]
  simp only [vhToNEv, writeWordsN, DeclEvent.nextState, DeclEvent.applyLogs,
    UpdateEv.writeWords_logs_eq]

theorem vh_run_err_of_eval_err (h : VerifiedHandler ι len α β) (bound : h.toUpdate.Bounded)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {sMid w : SvmState}
    {clock : SolanaM UInt64} {slot e : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur sMid)
    (time : clock sMid = .ok slot w) (hErr : h.toUpdate.eval x slot = .error e) :
    ∃ t, h.run clock cur sMid = .err e t := by
  have hp := h.toUpdate.performs bound packet reads time
  rwa [hErr] at hp

/-- Bundled backward extraction result for `VerifiedHandlerEv.run` at any `sMid`. -/
structure VhEvRunOk (h : VerifiedHandlerEv ι len α β) (x : Query.Inputs ι)
    (cur : Query.Cursor ι) (w sPost : SvmState) (slot : UInt64) (a : α) (b : β) : Prop where
  ixFits  : len.toNat ≤ x.ix.size
  specsOk : ∀ q ∈ h.specs, q.2.Sat x q.1
  distOk  : ∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2
  readOk  : h.read.eval x = .ok a
  compOk  : (h.compute a slot).eval = .ok b
  state   : sPost = (h.event a slot b).nextState
      (Contract.writeWords (AccountView.dataPtr (cur.slot h.target)) w (h.fields a slot b).words)
  mem     : sPost.mem = (Contract.writeWords (AccountView.dataPtr (cur.slot h.target)) w
      (h.fields a slot b).words).mem
  logs    : sPost.logs = (h.event a slot b).applyLogs w.logs
  metaEq  : StageMetaEq w sPost

theorem vhev_run_ok_elim (h : VerifiedHandlerEv ι len α β) (bound : h.toUpdateEv.Bounded)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {sMid w sPost : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur sMid)
    (time : clock sMid = .ok slot w) (hOk : h.run clock cur sMid = .ok () sPost) :
    ∃ a b, VhEvRunOk h x cur w sPost slot a b := by
  obtain ⟨a, b, r⟩ := vhnev_run_ok_elim (vhEvToNEv h) bound packet reads time hOk
  exact ⟨a, b, r.ixFits, r.specsOk, r.distOk, r.readOk, r.compOk, r.state, r.mem, r.logs, r.metaEq⟩

theorem vhev_run_of_eval_ok (h : VerifiedHandlerEv ι len α β) (bound : h.toUpdateEv.Bounded)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {sMid w : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} {a : α} {b : β}
    (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur sMid)
    (time : clock sMid = .ok slot w)
    (hIx : len.toNat ≤ x.ix.size) (hSpecs : ∀ q ∈ h.specs, q.2.Sat x q.1)
    (hDist : ∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2)
    (hRead : h.read.eval x = .ok a) (hComp : (h.compute a slot).eval = .ok b) :
    h.run clock cur sMid = .ok ()
      ((h.event a slot b).nextState
        (Contract.writeWords (AccountView.dataPtr (cur.slot h.target)) w (h.fields a slot b).words)) :=
  vhnev_run_of_eval_ok (vhEvToNEv h) bound packet reads time hIx hSpecs hDist hRead hComp

theorem vhev_run_err_of_eval_err (h : VerifiedHandlerEv ι len α β) (bound : h.toUpdateEv.Bounded)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {sMid w : SvmState}
    {clock : SolanaM UInt64} {slot e : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size)
    (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur sMid)
    (time : clock sMid = .ok slot w) (hErr : h.toUpdateEv.eval x slot = .error e) :
    ∃ t, h.run clock cur sMid = .err e t := by
  have hp := h.toUpdateEv.performs bound packet reads time
  rwa [hErr] at hp

/-! #### 2c. `VerifiedPostStageN` Direct Aliases -/

abbrev postStage_run_ok_elim := @VerifiedPostStageN.run_ok_elim
abbrev postStage_run_of_eval_ok := @VerifiedPostStageN.run_ok_of_postOk
abbrev postStage_run_err_of_eval_err := @VerifiedPostStageN.run_post_error

end RunKit

/-! ### 3. Stage `MemStackOr` Frames & Compositional `commitTx` Readback Bridge -/

section CommitBridge

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {ι α β : Type} {len : UInt64}

private theorem memStackOr_of_writeWords_mem {b : TxSlotBundle c ms sg ix pid ms.length}
    {i : Fin ms.length} {fs : Contract.Words} {sMid w sPost : SvmState}
    (hMem : sPost.mem = (Contract.writeWords (b.dataPtr i) w fs).mem)
    (hClockMem : MemStackOr sMid w (fun _ => False))
    (hNd : b.nonDup i = true) (hFit : Contract.Fits (b.acct i).data.size fs) :
    MemStackOr sMid sPost (dirtyData b [i]) := by
  have hWr := writeWords_memStackOr (b := b) (i := i) (fs := fs) w hNd hFit
  exact MemStackOr.stack_then hClockMem fun p hp => by
    rw [hMem]
    exact hWr p hp

/-- Extract `MemStackOr sMid sPost (dirtyData b [index h.target])` from `VhRunOk`. -/
theorem vh_memStackOr {b : TxSlotBundle c ms sg ix pid ms.length} {index : ι → Fin ms.length}
    {h : VerifiedHandler ι len α β} {x : Query.Inputs ι} {sMid w sPost : SvmState}
    {slot : UInt64} {a : α} {bVal : β}
    (res : VhRunOk h x (slotCursor b index) w sPost slot a bVal)
    (hClockMem : MemStackOr sMid w (fun _ => False))
    (hNd : b.nonDup (index h.target) = true)
    (hFit : Contract.Fits (b.acct (index h.target)).data.size (h.fields a slot bVal).words) :
    MemStackOr sMid sPost (dirtyData b [index h.target]) :=
  memStackOr_of_writeWords_mem res.mem hClockMem hNd hFit

/-- Extract `MemStackOr sMid sPost (dirtyData b [index h.target])` from `VhEvRunOk`. -/
theorem vhev_memStackOr {b : TxSlotBundle c ms sg ix pid ms.length} {index : ι → Fin ms.length}
    {h : VerifiedHandlerEv ι len α β} {x : Query.Inputs ι} {sMid w sPost : SvmState}
    {slot : UInt64} {a : α} {bVal : β}
    (res : VhEvRunOk h x (slotCursor b index) w sPost slot a bVal)
    (hClockMem : MemStackOr sMid w (fun _ => False))
    (hNd : b.nonDup (index h.target) = true)
    (hFit : Contract.Fits (b.acct (index h.target)).data.size (h.fields a slot bVal).words) :
    MemStackOr sMid sPost (dirtyData b [index h.target]) :=
  memStackOr_of_writeWords_mem res.mem hClockMem hNd hFit

/-- Extract `MemStackOr sMid sPost (dirtyData b (slotsListN k ...))` from `VhNEvRunOk`. -/
theorem vhnev_memStackOr {k : Nat} {b : TxSlotBundle c ms sg ix pid ms.length}
    {index : ι → Fin ms.length} {h : VerifiedHandlerNEv k ι len α β}
    {x : Query.Inputs ι} {sMid w sPost : SvmState} {slot : UInt64} {a : α} {bVal : β}
    (res : VhNEvRunOk h x (slotCursor b index) w sPost slot a bVal)
    (hClockMem : MemStackOr sMid w (fun _ => False))
    (hNd : ∀ i : Fin k, b.nonDup (index (h.targets i)) = true)
    (hFit : ∀ i : Fin k, Contract.Fits (b.acct (index (h.targets i))).data.size
      (h.fields i a slot bVal).words) :
    MemStackOr sMid sPost (dirtyData b (slotsListN k fun i => index (h.targets i))) := by
  have hWr := writeWordsN_memStackOr (b := b) (fun i => index (h.targets i))
    (fun i => (h.fields i a slot bVal).words) w hNd hFit
  exact MemStackOr.stack_then hClockMem fun p hp => by
    rw [res.mem]
    exact hWr p hp

/-- **Compositional `commitTx` Slot Readback (`s0 → sMid → sPost`)**:
    Yields `SlotReadback b sPost q` AND exact preserved lamports for ANY writable live slot `q`
    (whether written by the prefix, by the post-stage, or untouched). -/
theorem commitTx_slotReadback_composed {b : TxSlotBundle c ms sg ix pid ms.length}
    {sMid sPost : SvmState} {preDirty stageDirty : List (Fin ms.length)} {q : Fin ms.length}
    (hPre : MemStackOr b.sPre sMid (dirtyData b preDirty))
    (hStage : MemStackOr sMid sPost (dirtyData b stageDirty))
    (hWrt : WritableSlot b q) (hLive : (b.acct q).lamports ≠ 0) :
    SlotReadback b sPost q ∧
      ((commitTx c ms sg sPost).acctOrEmpty (b.key q)).lamports = (b.acct q).lamports :=
  readback_of_header hWrt hLive
    (b.hdr_unchanged_of_inDirtyDataSlots (memStackOr_dirty_append hPre hStage) hWrt.1)

/-- Any clean key outside `dirtyKeys b (preDirty ++ stageDirty)` commits with `c.accts key`. -/
theorem commitTx_clean_key_composed {b : TxSlotBundle c ms sg ix pid ms.length}
    {sMid sPost : SvmState} {preDirty stageDirty : List (Fin ms.length)} {key : Pubkey}
    (hPre : MemStackOr b.sPre sMid (dirtyData b preDirty))
    (hStage : MemStackOr sMid sPost (dirtyData b stageDirty))
    (hAbsent : CoversAbsentWritable b (preDirty ++ stageDirty))
    (hClean : key ∉ dirtyKeys b (preDirty ++ stageDirty))
    (hLive : metaIsWritable ms key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0) :
    (commitTx c ms sg sPost).accts key = c.accts key :=
  accts_unchanged_of_memStackOr rfl
    ((memStackOr_dirty_append hPre hStage).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    hAbsent hClean hLive

/-- **Prefix-Written Slot Preserved Across Stage**:
    If `q ∉ stageDirty`, `q`'s committed data in `sPost` equals its exact post-prefix data in `sMid`. -/
theorem commitTx_prefix_slot_preserved {b : TxSlotBundle c ms sg ix pid ms.length}
    {sMid sPost : SvmState} {preDirty stageDirty : List (Fin ms.length)} {q : Fin ms.length}
    (hPre : MemStackOr b.sPre sMid (dirtyData b preDirty))
    (hStage : MemStackOr sMid sPost (dirtyData b stageDirty))
    (hWrt : WritableSlot b q) (hLive : (b.acct q).lamports ≠ 0) (hNotStage : q ∉ stageDirty) :
    ((commitTx c ms sg sPost).acctOrEmpty (b.key q)).data =
      readByteArray sMid (b.dataPtr q) (b.acct q).data.size := by
  obtain ⟨hRb, _⟩ := commitTx_slotReadback_composed hPre hStage hWrt hLive
  rw [hRb.data_eq]
  have hCleanVal : q.val ∉ stageDirty.map Fin.val := fun hm => by
    obtain ⟨r, hr, hEq⟩ := List.mem_map.mp hm
    exact hNotStage (Fin.ext hEq.symm ▸ hr)
  have hSlot := (b.slot_unchanged_of_memStackOr
    (hStage.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) hWrt.1 hCleanVal).2
  have hInfo := b.slot_info hWrt.1
  have hD : (b.dataPtr q).toNat = (b.slotPtr q).toNat + 88 :=
    u64_add_toNat_noWrap (by change _ + 88 < _
                             omega)
  have hSzEq : (UInt64.ofNat (b.acct q).data.size).toNat = (b.acct q).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
  intro k hk
  rw [readByteArray_size] at hk
  rw [byteArrayRead_readByteArray _ _ _ _ hk, byteArrayRead_readByteArray _ _ _ _ hk]
  have hK : (b.dataPtr q + UInt64.ofNat k).toNat = (b.dataPtr q).toNat + k :=
    u64_add_ofNat_toNat_noWrap (by omega)
  exact (hSlot (b.dataPtr q + UInt64.ofNat k) (by
    unfold inSpan
    omega)).symm

/-- **Byte-Exact Committed Word Readback**:
    Reading a `u64` from committed slot data equals `sPost.readU64 (b.dataPtr q + off)`. -/
theorem commitTx_readU64_of_slotReadback {b : TxSlotBundle c ms sg ix pid ms.length}
    {sPost : SvmState} {q : Fin ms.length} (hRb : SlotReadback b sPost q) (off : UInt64)
    (hFit : off.toNat + 8 ≤ (b.acct q).data.size) :
    byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (b.key q)).data off.toNat =
      sPost.readU64 (b.dataPtr q + off) := by
  rw [hRb.data_eq]
  have hSpan : SpanValid (b.dataPtr q) (UInt64.ofNat (b.acct q).data.size) := by
    have hSz := hRb.span_valid.2
    refine ⟨hRb.span_valid.1, ?_⟩
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hSz
  have hFit' : off.toNat + 8 ≤ (UInt64.ofNat (b.acct q).data.size).toNat := by
    have hSz := hRb.span_valid.2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hFit
  have hMem : ∀ k, k < (UInt64.ofNat (b.acct q).data.size).toNat →
      byteArrayRead (readByteArray sPost (b.dataPtr q) (b.acct q).data.size) k =
        sPost.mem (b.dataPtr q + UInt64.ofNat k) := fun k hk => by
    have hSz := hRb.span_valid.2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hk
    exact byteArrayRead_readByteArray sPost (b.dataPtr q) (b.acct q).data.size k hk
  exact rb_u64_of_mem hMem hSpan hFit'

/-- **Untouched Slot Committed Data Preservation**:
    For any writable live slot `q` not in `preDirty` or `stageDirty`, committed `data`, `lamports`,
    and `owner` equal `b.acct q`. -/
theorem commitTx_untouched_slot_composed {b : TxSlotBundle c ms sg ix pid ms.length}
    {sMid sPost : SvmState} {preDirty stageDirty : List (Fin ms.length)} {q : Fin ms.length}
    (hPre : MemStackOr b.sPre sMid (dirtyData b preDirty))
    (hStage : MemStackOr sMid sPost (dirtyData b stageDirty))
    (hWrt : WritableSlot b q) (hLive : (b.acct q).lamports ≠ 0)
    (hNotPre : q ∉ preDirty) (hNotStage : q ∉ stageDirty) :
    ((commitTx c ms sg sPost).acctOrEmpty (b.key q)).data = (b.acct q).data ∧
    ((commitTx c ms sg sPost).acctOrEmpty (b.key q)).lamports = (b.acct q).lamports ∧
    ((commitTx c ms sg sPost).acctOrEmpty (b.key q)).owner = (b.acct q).owner := by
  have hAll := memStackOr_dirty_append hPre hStage
  obtain ⟨hRb, hLam⟩ := commitTx_slotReadback_composed hPre hStage hWrt hLive
  have hClean : q ∉ preDirty ++ stageDirty := fun hm =>
    (List.mem_append.mp hm).elim hNotPre hNotStage
  have hDataEq : readByteArray sPost (b.dataPtr q) (b.acct q).data.size = (b.acct q).data :=
    congrArg ChainAcct.data (midAcct_unchanged_of_not_mem b hAll hWrt.1 hClean)
  exact ⟨hRb.data_eq.trans hDataEq, hLam, hRb.owner_eq⟩

end CommitBridge

end LeanSVM.Verify.DslStageRunKit

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslStageRunKit."
