import LeanSVM.Verify.Query
import LeanSVM.Verify.HandlerGuard

namespace LeanSVM.Verify.Query
open ConstructiveChainAuto HandlerContract TxForward AccountView

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {ι : Type} {l : Nat}

def inputs (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (index : ι → Fin ms.length) : Inputs ι :=
  let key := fun i => ms[(index i).val].key
  ⟨key, fun i => c.acctOrEmpty (key i), fun i => metaIsWritable ms (key i), fun i => decide (key i ∈ sg), ix, pid, []⟩

def slotCursor (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length) : Cursor ι :=
  Cursor.fixed (fun i => b.slotPtr (index i)) (TxBuilderAuto.ixSlice b) b.progIdPtr

/-- Read the original accounts and instruction even after stack allocations or syscalls. -/
theorem decodeSlots (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (index i) = true) {t : SvmState}
    (frame : MemStackOr b.sPre t (fun _ => False)) (len : l ≤ ix.size) :
    Decodes l (inputs c ms sg ix pid index) (slotCursor b index) t := by
  have fact (i : ι) := slotFacts b (index i).isLt (full i)
  have mem (i : ι) (k : Nat) (hk : k < (UInt64.ofNat (b.acct (index i)).data.size).toNat) :
      byteArrayRead (b.acct (index i)).data k = b.sPre.mem (b.dataPtr (index i) + UInt64.ofNat k) := by
    rw [UInt64.toNat_ofNat'] at hk
    exact ((fact i).data k (Nat.lt_of_lt_of_le hk (Nat.mod_le _ _))).symm
  have span (i : ι) := (fact i).dataSpan
  have hdr (i : ι) : SpanValid (b.slotPtr (index i)) 88 := by
    have fit := (fact i).fits
    refine ⟨(fact i).above, ?_⟩
    change (b.slotPtr (index i)).toNat + 88 < _
    omega
  have program : SpanValid b.ixSlice.ptr (b.ixSlice.len + 32) ∧
      b.ixSlice.len.toNat + 32 ≤ (b.ixSlice.len + 32).toNat := by
    have bound := b.validInput.noWrap
    have after : (afterAccsPtr ACC_MEM_LO b.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
      b.validInput.accPtr_toNat (Nat.le_refl _)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    refine ⟨⟨b.ixSpanValid.1, ?_⟩, ?_⟩
    all_goals
      simp only [TxSlotBundle.ixSlice, u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO b.specs)
        (b := 8) (by omega), u64_add_toNat_noWrap (a := UInt64.ofNat ix.size) (b := 32) (by omega)]
      omega
  have readArgByte : ∀ o : UInt64, o.toNat + 1 ≤ ix.size →
      loadU8 (slotCursor b index).ix.ptr o t = .ok (byteArrayRead ix o.toNat) t := by
    intro o h
    have fit : o.toNat + 1 ≤ b.ixSlice.len.toNat := b.ixSlice_len_toNat.symm ▸ h
    erw [(fwd_loadU8 ..).run, frame.readU8_outside b.ixSpanValid fit id]
    have hByte := TxBuilderAuto.readIxByte b o.toNat (by omega)
    rw [UInt64.ofNat_toNat] at hByte
    exact congrArg (fun v => SvmStep.ok v _) hByte
  have readArg : ∀ o : UInt64, o.toNat + 8 ≤ ix.size →
      loadU64 (slotCursor b index).ix.ptr o t = .ok (byteArrayReadU64 ix o.toNat) t := by
    intro o h
    have fit : o.toNat + 8 ≤ b.ixSlice.len.toNat := b.ixSlice_len_toNat.symm ▸ h
    erw [(fwd_loadU64 ..).run, frame.readU64_outside b.ixSpanValid fit (fun _ _ => id)]
    exact congrArg (fun v => SvmStep.ok v _) (TxBuilderAuto.readIxWord b o h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun o h => readArg o (Nat.le_trans h len), rfl, readArgByte, readArg, ?_,
    rfl, trivial⟩
  · intro k fit
    cases k with
    | program => exact (frame.readPubkey_outside program.1 program.2 (fun _ _ => id)).trans b.lift_progId
    | account i =>
      exact (frame.readPubkey_outside (hdr i) (off := ABI.accKeyOffset) (by decide)
        (fun _ _ => id)).trans (fact i).key
    | owner i =>
      exact (frame.readPubkey_outside (hdr i) (off := ABI.accOwnerOffset) (by decide)
        (fun _ _ => id)).trans (fact i).owner
    | field i o =>
      change Fits (inputs c ms sg ix pid index) i o 32 at fit
      unfold Fits AccountRegion.fits at fit
      exact (frame.readPubkey_outside (span i) fit (fun _ _ => id)).trans (rb_pubkey_of_mem (mem i) (span i) fit).symm
  · intro i
    erw [(fwd_isWritable ..).run, frame.readU8_outside (hdr i) (off := ABI.accIsWritableOffset) (by decide) id]
    congr 1
    exact Bool.eq_iff_iff.mpr (bne_iff_ne.trans (fact i).writable)
  · intro i
    erw [(fwd_isSigner ..).run, frame.readU8_outside (hdr i) (off := ABI.accIsSignerOffset) (by decide) id]
    congr 1
    exact Bool.eq_iff_iff.mpr (bne_iff_ne.trans ((fact i).signer.trans (iff_of_eq decide_eq_true_eq).symm))
  · intro i
    erw [(fwd_dataLen ..).run,
      frame.readU64_outside (hdr i) (off := ABI.accDataLenOffset) (by decide) (fun _ _ => id)]
    exact congrArg (fun v => SvmStep.ok v _) (fact i).dataLen
  · intro i o h
    unfold Fits AccountRegion.fits at h
    erw [(fwd_loadU8 ..).run, frame.readU8_outside (span i) h id]
    exact congrArg (fun v => SvmStep.ok v _) (rb_u8_of_mem (mem i) h).symm
  · intro i o h
    unfold Fits AccountRegion.fits at h
    erw [(fwd_loadU32 ..).run, frame.readU32_outside (span i) h (fun _ _ => id)]
    exact congrArg (fun v => SvmStep.ok v _) (rb_u32_of_mem (mem i) (span i) h).symm
  · intro i o h
    unfold Fits AccountRegion.fits at h
    erw [(fwd_loadU64 ..).run, frame.readU64_outside (span i) h (fun _ _ => id)]
    exact congrArg (fun v => SvmStep.ok v _) (rb_u64_of_mem (mem i) (span i) h).symm
  · intro i
    erw [(fwd_lamports ..).run,
      frame.readU64_outside (hdr i) (off := ABI.accLamportsOffset) (by decide) (fun _ _ => id)]
    exact congrArg (fun v => SvmStep.ok v _) (fact i).lamports

abbrev cursor (S : LocalTxSetup c ms sg ix pid) := slotCursor (ι := ι) S.slots

theorem decode_after (S : LocalTxSetup c ms sg ix pid) (index : ι → Fin ms.length) {t : SvmState}
    (frame : MemStackOr S.slots.sPre t (fun _ => False)) (len : l ≤ ix.size) :
    Decodes l (inputs c ms sg ix pid index) (cursor S index) t :=
  decodeSlots S.slots index (fun _ => S.nonDup _) frame len

/-- The serializer supplies header, instruction and in-bounds record reads at every stack pointer. -/
theorem decode (S : LocalTxSetup c ms sg ix pid) (index : ι → Fin ms.length) (sp : UInt64) (len : l ≤ ix.size) :
    Decodes l (inputs c ms sg ix pid index) (cursor S index) { S.slots.sPre with stackSp := sp } := by
  exact decode_after S index (MemStackOr.refl S.slots.sPre _) len

/-- A bounded query on any set of named slots computes its pure result and preserves
the complete input state, on rejection as well as success. -/
theorem run_eq {α : Type} (q : Query ι l α) (S : LocalTxSetup c ms sg ix pid)
    (index : ι → Fin ms.length) (sp : UInt64) (len : l ≤ ix.size)
    (bound : q.bounded (inputs c ms sg ix pid index)) :
    let st := { S.slots.sPre with stackSp := sp }
    q.run (cursor S index) st = result st (q.eval (inputs c ms sg ix pid index)) :=
  q.valid (decode S index sp len) bound

end LeanSVM.Verify.Query
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Query."
