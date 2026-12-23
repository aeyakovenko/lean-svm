import LeanSVM.Verify.QueryTrailingDecode
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.HandlerStore

/-!
# Reading accounts after a call (`lean-svm#191`)

The queries of a handler decode the serialized accounts. After a call the called program may have changed their data,
owner, lamports and size, so the memory is not the serialization any more. `decode_after_call` says that a query still
reads what the chain holds after the write-back of that memory, when the headers, the instruction and the accounts
that were not passed writable are as before. No bound on the new sizes is needed.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.Query
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward AccountView

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {ι : Type} {l : Nat}

private theorem u32_read (s : SvmState) (p : UInt64) (n off : Nat) (fit : off + 4 ≤ n) :
    byteArrayReadU32 (readByteArray s p n) off = s.readU32 (p + UInt64.ofNat off) := by
  unfold byteArrayReadU32 SvmState.readU32
  rw [byteArrayRead_readByteArray s p n off (by omega), byteArrayRead_readByteArray s p n (off + 1) (by omega),
    byteArrayRead_readByteArray s p n (off + 2) (by omega), byteArrayRead_readByteArray s p n (off + 3) (by omega)]
  simp only [UInt64.ofNat_add, UInt64.add_assoc]
  rfl

private theorem u64_read (s : SvmState) (p : UInt64) (n off : Nat) (fit : off + 8 ≤ n) :
    byteArrayReadU64 (readByteArray s p n) off = s.readU64 (p + UInt64.ofNat off) := by
  unfold byteArrayReadU64 SvmState.readU64
  rw [u32_read s p n off (by omega), u32_read s p n (off + 4) (by omega)]
  simp only [UInt64.ofNat_add, UInt64.add_assoc]
  rfl

private theorem key_read (s : SvmState) (p : UInt64) (n off : Nat) (fit : off + 32 ≤ n) :
    byteArrayReadPubkey (readByteArray s p n) off = readPubkey s (p + UInt64.ofNat off) := by
  unfold byteArrayReadPubkey readPubkey
  rw [u64_read s p n off (by omega), u64_read s p n (off + 8) (by omega), u64_read s p n (off + 16) (by omega),
    u64_read s p n (off + 24) (by omega)]
  simp only [UInt64.ofNat_add, UInt64.add_assoc]
  rfl

/-- The record at `p` reads as the entry `e` if its fields hold what `e` says. -/
theorem readsAs_of_fields {t : SvmState} {p : Ptr} {e : TrailEntry}
    (key : readPubkey t (keyPtr p) = e.key)
    (writable : t.readU8 (p + ABI.accIsWritableOffset) ≠ 0 ↔ e.writable = true)
    (signer : t.readU8 (p + ABI.accIsSignerOffset) ≠ 0 ↔ e.signer = true)
    (owner : readPubkey t (ownerPtr p) = e.acct.owner)
    (lamports : t.readU64 (p + ABI.accLamportsOffset) = e.acct.lamports)
    (len : t.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat e.acct.data.size)
    (small : e.acct.data.size < 2 ^ 64)
    (data : e.acct.data = readByteArray t (dataPtr p) e.acct.data.size) : ReadsAs t p e := by
  have inside (o : UInt64) (w : Nat) (h : AccountRegion.fits (UInt64.ofNat e.acct.data.size).toNat o.toNat w) :
      o.toNat + w ≤ e.acct.data.size := by
    unfold AccountRegion.fits at h
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at h
  have word (o : UInt64) (h : o.toNat + 8 ≤ e.acct.data.size) :
      byteArrayReadU64 e.acct.data o.toNat = t.readU64 (dataPtr p + o) := by
    have := u64_read t (dataPtr p) e.acct.data.size o.toNat h
    rwa [← data, UInt64.ofNat_toNat] at this
  refine ⟨key, owner, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o fit
    have := key_read t (dataPtr p) e.acct.data.size o.toNat (inside o 32 fit)
    rw [← data, UInt64.ofNat_toNat] at this
    exact this.symm
  · exact congrArg (fun v => SvmStep.ok v _) lamports
  · erw [(fwd_isWritable ..).run]
    congr 1
    exact Bool.eq_iff_iff.mpr (bne_iff_ne.trans writable)
  · erw [(fwd_isSigner ..).run]
    congr 1
    exact Bool.eq_iff_iff.mpr (bne_iff_ne.trans signer)
  · erw [(fwd_dataLen ..).run]
    exact congrArg (fun v => SvmStep.ok v _) len
  · intro o fit
    erw [(fwd_loadU8 ..).run]
    have h := inside o 1 fit
    have := byteArrayRead_readByteArray t (dataPtr p) e.acct.data.size o.toNat (by omega)
    rw [← data, UInt64.ofNat_toNat] at this
    exact congrArg (fun v => SvmStep.ok v _) this.symm
  · intro o fit
    erw [(fwd_loadU32 ..).run]
    have := u32_read t (dataPtr p) e.acct.data.size o.toNat (inside o 4 fit)
    rw [← data, UInt64.ofNat_toNat] at this
    exact congrArg (fun v => SvmStep.ok v _) this.symm
  · intro o fit
    erw [(fwd_loadU64 ..).run]
    exact congrArg (fun v => SvmStep.ok v _) (word o (inside o 8 fit)).symm

/-- What the memory `t` must still hold of the serialized instruction `s`: the headers of the accounts, the marks of
the repeated ones, the accounts that are not writable or come after the first `n`, and everything behind the accounts
(the instruction data and the program id). -/
structure KeptAfterCall (bounds : AgaveTxBounds c ms sg ix) (pid : Pubkey) (n : Nat) (t : SvmState) : Prop where
  header : ∀ j : Fin ms.length, (canonical (ix := ix) (sg := sg) bounds pid).nonDup j = true → ∀ x : Ptr,
    ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr j.val).toNat ≤ x.toNat →
    x.toNat < ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr j.val).toNat + 40 →
    t.mem x = (canonical (ix := ix) (sg := sg) bounds pid).sPre.mem x
  mark : ∀ j : Fin ms.length, (canonical (ix := ix) (sg := sg) bounds pid).nonDup j = false →
    t.mem ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr j.val) =
      (canonical (ix := ix) (sg := sg) bounds pid).sPre.mem ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr j.val)
  whole : ∀ j : Fin ms.length, (canonical (ix := ix) (sg := sg) bounds pid).nonDup j = true →
    metaIsWritable ms ((canonical (ix := ix) (sg := sg) bounds pid).key j) = false ∨ n ≤ j.val → ∀ x : Ptr,
    ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr j.val).toNat ≤ x.toNat →
    x.toNat < ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr j.val).toNat + 88 +
      ((canonical (ix := ix) (sg := sg) bounds pid).acct j).data.size →
    t.mem x = (canonical (ix := ix) (sg := sg) bounds pid).sPre.mem x
  behind : ∀ x : Ptr, (afterAccsPtr ACC_MEM_LO (canonical (ix := ix) (sg := sg) bounds pid).specs).toNat ≤ x.toNat →
    t.mem x = (canonical (ix := ix) (sg := sg) bounds pid).sPre.mem x

private theorem agree_on {s t : SvmState} {P : Ptr → Prop} (same : ∀ x, P x → t.mem x = s.mem x) :
    MemStackOr s t (fun x => ¬ P x) := by
  intro x outside
  exact same x (Classical.byContradiction fun no => outside (Or.inr no))

private theorem slot_span (bounds : AgaveTxBounds c ms sg ix) {j : Fin ms.length}
    (full : (canonical (ix := ix) (sg := sg) bounds pid).nonDup j = true) :
    SpanValid ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr j.val) 88 := by
  have fact := slotFacts (canonical (ix := ix) (sg := sg) bounds pid) j.isLt full
  refine ⟨fact.above, ?_⟩
  have := fact.fits
  change ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr j.val).toNat + 88 < 2 ^ 64
  omega

/-- A full record of the instruction reads, after the call, as the chain holds it after the write-back. -/
theorem readsAs_after (bounds : AgaveTxBounds c ms sg ix) {n : Nat} {t : SvmState}
    (kept : KeptAfterCall bounds pid n t) (j : Fin ms.length)
    (full : (canonical (ix := ix) (sg := sg) bounds pid).nonDup j = true) :
    ReadsAs t ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr j.val)
      (trailingEntry (commitIx c ms sg t) ms sg j) := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  have fact := slotFacts b j.isLt full
  have hdr : SpanValid (b.slotPtr j.val) 88 := slot_span bounds full
  have frame := agree_on (s := b.sPre) (t := t)
    (P := fun x => (b.slotPtr j.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat + 40)
    (fun x h => kept.header j full x h.1 h.2)
  have inHeader : ∀ (off w : UInt64), off.toNat + w.toNat ≤ 40 → ∀ x, inSpan (b.slotPtr j.val + off) w x →
      ¬ ¬ ((b.slotPtr j.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat + 40) := by
    intro off w le x inside no
    have small : (b.slotPtr j.val).toNat + off.toNat < 2 ^ 64 := by
      have := hdr.2
      change (b.slotPtr j.val).toNat + 88 < 2 ^ 64 at this
      omega
    have at_ := u64_add_toNat_noWrap small
    unfold inSpan at inside
    exact no (by omega)
  have keyRead : readPubkey t (AccountView.keyPtr (b.slotPtr j.val)) = b.key j := by
    refine (frame.readPubkey_outside hdr (off := ABI.accKeyOffset) (by decide)
      (inHeader _ _ (by decide))).trans fact.key
  have byteAt : ∀ off : UInt64, off.toNat + 1 ≤ 40 → t.readU8 (b.slotPtr j.val + off) =
      b.sPre.readU8 (b.slotPtr j.val + off) := by
    intro off le
    refine frame.readU8_outside hdr (off := off) (by
      change _ ≤ 88
      omega) (fun no => no ?_)
    have small : (b.slotPtr j.val).toNat + off.toNat < 2 ^ 64 := by
      have := hdr.2
      change (b.slotPtr j.val).toNat + 88 < 2 ^ 64 at this
      omega
    have at_ := u64_add_toNat_noWrap small
    omega
  have writable : t.readU8 (b.slotPtr j.val + ABI.accIsWritableOffset) ≠ 0 ↔ metaIsWritable ms (b.key j) = true := by
    rw [byteAt _ (by decide)]
    exact fact.writable
  have signer : t.readU8 (b.slotPtr j.val + ABI.accIsSignerOffset) ≠ 0 ↔ decide (b.key j ∈ sg) = true := by
    rw [byteAt _ (by decide)]
    exact fact.signer.trans (iff_of_eq decide_eq_true_eq).symm
  have of (a : ChainAcct) (is : (commitIx c ms sg t).acctOrEmpty (b.key j) = a)
      (owner : readPubkey t (AccountView.ownerPtr (b.slotPtr j.val)) = a.owner)
      (lamports : t.readU64 (b.slotPtr j.val + ABI.accLamportsOffset) = a.lamports)
      (len : t.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = UInt64.ofNat a.data.size)
      (small : a.data.size < 2 ^ 64)
      (data : a.data = readByteArray t (AccountView.dataPtr (b.slotPtr j.val)) a.data.size) :
      ReadsAs t (b.slotPtr j.val) (trailingEntry (commitIx c ms sg t) ms sg j) := by
    have acct : (trailingEntry (commitIx c ms sg t) ms sg j).acct = a := is
    exact readsAs_of_fields keyRead writable signer (acct ▸ owner) (acct ▸ lamports) (acct ▸ len) (acct ▸ small)
      (acct ▸ data)
  have nodup : ((txAccSpecs c ms sg)[j.val]'((txAccSpecs_length c ms sg).symm ▸ j.isLt)).isDup = false := by
    simpa [b, canonical] using full
  cases writes : metaIsWritable ms (b.key j) with
  | true =>
    have committed : (commitIx c ms sg t).acctOrEmpty (b.key j) =
        readChainAcctFromSlot t (b.key j) (b.slotPtr j.val) (c.acctOrEmpty (b.key j)).executable := by
      have get := commitIx_slot (c := c) (ms := ms) (sg := sg) t (b.key j) writes
        (readChainAcctFromSlot t (b.key j) (b.slotPtr j.val) (c.acctOrEmpty (b.key j)).executable)
        (fun i hi ikey inodup => by
          have one : i = j.val := Classical.byContradiction fun ne =>
            absurd ikey (txAccSpecs_nonDup_key_ne c ms sg hi j.isLt ne inodup nodup)
          subst one
          rfl)
      unfold Chain.acctOrEmpty
      rw [get]
      rfl
    refine of _ committed rfl rfl ?_ ?_ ?_
    · change _ = UInt64.ofNat (readByteArray t _ _).size
      rw [readByteArray_size, UInt64.ofNat_toNat]
    · change (readByteArray t _ _).size < _
      rw [readByteArray_size]
      exact UInt64.toNat_lt _
    · change readByteArray t _ _ = readByteArray t _ (readByteArray t _ _).size
      rw [readByteArray_size]
  | false =>
    have same : (commitIx c ms sg t).acctOrEmpty (b.key j) = c.acctOrEmpty (b.key j) := by
      unfold Chain.acctOrEmpty
      rcases commitIx_accts_cases c ms sg t (b.key j) with same | ⟨_, _, _, w, _⟩
      · rw [same]
      · rw [writes] at w
        cases w
    have fits : (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
      fact.fits
    have whole := kept.whole j full (Or.inl writes)
    have all := agree_on (s := b.sPre) (t := t) (P := fun x => (b.slotPtr j.val).toNat ≤ x.toNat ∧
      x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size) (fun x h => whole x h.1 h.2)
    have inSlot : ∀ (off w : UInt64), off.toNat + w.toNat ≤ 88 → ∀ x, inSpan (b.slotPtr j.val + off) w x →
        ¬ ¬ ((b.slotPtr j.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size) := by
      intro off w le x inside no
      have at_ := u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := off) (by omega)
      unfold inSpan at inside
      exact no (by omega)
    have size : b.acct j = c.acctOrEmpty (b.key j) := rfl
    refine of _ (same.trans size.symm) ?_ ?_ ?_ (by omega) ?_
    · exact (all.readPubkey_outside hdr (off := ABI.accOwnerOffset) (by decide)
        (inSlot _ _ (by decide))).trans fact.owner
    · exact (all.readU64_outside hdr (off := ABI.accLamportsOffset) (by decide)
        (inSlot _ _ (by decide))).trans fact.lamports
    · exact (all.readU64_outside hdr (off := ABI.accDataLenOffset) (by decide)
        (inSlot _ _ (by decide))).trans fact.dataLen
    · refine ByteArray.ext (Array.ext ?_ fun k h₁ h₂ => ?_)
      · change (b.acct j).data.size = (readByteArray t _ _).size
        rw [readByteArray_size]
      · have small : k < (b.acct j).data.size := h₁
        have left : byteArrayRead (b.acct j).data k = (b.acct j).data.data[k] := by
          unfold byteArrayRead
          rw [dite_eq_left small]
          rfl
        have right : byteArrayRead (readByteArray t (AccountView.dataPtr (b.slotPtr j.val)) (b.acct j).data.size) k =
            (readByteArray t (AccountView.dataPtr (b.slotPtr j.val)) (b.acct j).data.size).data[k] := by
          unfold byteArrayRead
          rw [dite_eq_left (by
            rw [readByteArray_size]
            exact small)]
          rfl
        have data : (AccountView.dataPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 88 :=
          u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := 88) (by
            change (b.slotPtr j.val).toNat + 88 < 2 ^ 64
            omega)
        have at_ : (AccountView.dataPtr (b.slotPtr j.val) + UInt64.ofNat k).toNat =
            (b.slotPtr j.val).toNat + 88 + k := by
          have nat : (UInt64.ofNat k).toNat = k := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          rw [u64_add_toNat_noWrap (by omega), data, nat]
        refine left.symm.trans (Eq.trans ?_ right)
        rw [byteArrayRead_readByteArray _ _ _ _ small,
          whole (AccountView.dataPtr (b.slotPtr j.val) + UInt64.ofNat k)
            (show (b.slotPtr j.val).toNat ≤ (AccountView.dataPtr (b.slotPtr j.val) + UInt64.ofNat k).toNat by omega)
            (show (AccountView.dataPtr (b.slotPtr j.val) + UInt64.ofNat k).toNat <
              (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size by omega)]
        exact (fact.data k small).symm

private theorem nextCursor_after (bounds : AgaveTxBounds c ms sg ix) {n : Nat} {t : SvmState}
    (kept : KeptAfterCall bounds pid n t) {m : Nat} (lt : m < ms.length) (later : n ≤ m) :
    AccountView.nextCursor ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr m) t =
      .ok ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr (m + 1)) t := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  have before := nextCursor_slot b (t := b.sPre) (MemStackOr.refl b.sPre _) lt
  cases full : b.nonDup ⟨m, lt⟩ with
  | false =>
    have marker : t.readU8 (b.slotPtr m) = b.sPre.readU8 (b.slotPtr m) := kept.mark ⟨m, lt⟩ full
    have pre := (nextCursor_ok_iff ..).mp before
    refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
    rw [pre.2, marker]
    split
    · rename_i isFull
      have specLt : m < b.specs.length := by
        rw [TxSlotBundle.specs, txAccSpecs_length]
        exact lt
      have valid := b.validInput.slotsValid m specLt
      have dup : (b.specs[m]'specLt).isDup = true := by
        simpa [b, canonical, TxSlotBundle.specs] using full
      unfold ValidAccSlot at valid
      simp only [dup, ite_true] at valid
      change b.sPre.readU8 (b.slotPtr m) = _ ∧ _ at valid
      exact absurd (valid.1.symm.trans (beq_iff_eq.mp isFull)) valid.2
    · rfl
  | true =>
    have fact := slotFacts b lt full
    have hdr : SpanValid (b.slotPtr m) 88 := slot_span bounds (j := ⟨m, lt⟩) full
    have fits : (b.slotPtr m).toNat + 88 + (b.acct ⟨m, lt⟩).data.size + ABI.maxPermittedDataIncrease.toNat <
        2 ^ 64 := fact.fits
    have all := agree_on (s := b.sPre) (t := t) (P := fun x => (b.slotPtr m).toNat ≤ x.toNat ∧
      x.toNat < (b.slotPtr m).toNat + 88 + (b.acct ⟨m, lt⟩).data.size)
      (fun x h => kept.whole ⟨m, lt⟩ full (Or.inr later) x h.1 h.2)
    have marker : t.readU8 (b.slotPtr m) = b.sPre.readU8 (b.slotPtr m) :=
      kept.whole ⟨m, lt⟩ full (Or.inr later) (b.slotPtr m) (Nat.le_refl _) (by
        change (b.slotPtr m).toNat < (b.slotPtr m).toNat + 88 + (b.acct ⟨m, lt⟩).data.size
        omega)
    have len : t.readU64 (b.slotPtr m + ABI.accDataLenOffset) =
        b.sPre.readU64 (b.slotPtr m + ABI.accDataLenOffset) := by
      refine all.readU64_outside hdr (off := ABI.accDataLenOffset) (by decide) (fun x inside no => no ?_)
      have off : ABI.accDataLenOffset.toNat = 80 := rfl
      have eight : (8 : UInt64).toNat = 8 := rfl
      have at_ := u64_add_toNat_noWrap (a := b.slotPtr m) (b := ABI.accDataLenOffset) (by omega)
      unfold inSpan at inside
      omega
    have pre := (nextCursor_ok_iff ..).mp before
    refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
    rw [pre.2, marker, len]

private theorem walks_after (bounds : AgaveTxBounds c ms sg ix) {n : Nat} {t : SvmState}
    (kept : KeptAfterCall bounds pid n t) :
    ∀ (k m : Nat), ms.length - m = k → n ≤ m → m ≤ ms.length →
      Walks t ((canonical (ix := ix) (sg := sg) bounds pid).slotPtr m)
        (trailingEntries (commitIx c ms sg t) ms sg m) := by
  intro k
  induction k with
  | zero =>
    intro m hk _ _
    have : trailingEntries (commitIx c ms sg t) ms sg m = [] := by
      simp [trailingEntries, List.drop_eq_nil_iff, show ms.length ≤ m by omega]
    rw [this]
    trivial
  | succ k ih =>
    intro m hk later _
    let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
    have lt : m < ms.length := by omega
    have split : trailingEntries (commitIx c ms sg t) ms sg m =
        trailingEntry (commitIx c ms sg t) ms sg ⟨m, lt⟩ ::
          trailingEntries (commitIx c ms sg t) ms sg (m + 1) := by
      unfold trailingEntries
      rw [List.drop_eq_getElem_cons (by simpa using lt), List.map_cons, List.getElem_finRange]
      rfl
    rw [split]
    have dupIs : (trailingEntry (commitIx c ms sg t) ms sg ⟨m, lt⟩).dup = !b.nonDup ⟨m, lt⟩ := by
      have := isDup_eq (c := c) (sg := sg) (ms := ms) ⟨m, lt⟩ (by
        rw [txAccSpecs_length]
        exact lt)
      change (trailingEntry c ms sg ⟨m, lt⟩).dup = !(!_)
      rw [Bool.not_not, this]
    have mark : t.readU8 (b.slotPtr m) = ABI.nonDupMarker ↔ b.nonDup ⟨m, lt⟩ = true := by
      have specLt : m < b.specs.length := by
        rw [TxSlotBundle.specs, txAccSpecs_length]
        exact lt
      have valid := b.validInput.slotsValid m specLt
      cases full : b.nonDup ⟨m, lt⟩ with
      | true =>
        have marker : t.readU8 (b.slotPtr m) = b.sPre.readU8 (b.slotPtr m) := by
          have fact := slotFacts b lt full
          have fits : (b.slotPtr m).toNat + 88 + (b.acct ⟨m, lt⟩).data.size + ABI.maxPermittedDataIncrease.toNat <
              2 ^ 64 := fact.fits
          exact kept.whole ⟨m, lt⟩ full (Or.inr later) (b.slotPtr m) (Nat.le_refl _) (by
            change (b.slotPtr m).toNat < (b.slotPtr m).toNat + 88 + (b.acct ⟨m, lt⟩).data.size
            omega)
        exact iff_of_true (marker.trans (slotFacts b lt full).marker) rfl
      | false =>
        have marker : t.readU8 (b.slotPtr m) = b.sPre.readU8 (b.slotPtr m) := kept.mark ⟨m, lt⟩ full
        have dup : (b.specs[m]'specLt).isDup = true := by
          simpa [b, canonical, TxSlotBundle.specs] using full
        unfold ValidAccSlot at valid
        simp only [dup, ite_true] at valid
        change b.sPre.readU8 (b.slotPtr m) = _ ∧ _ at valid
        refine iff_of_false (fun is => ?_) Bool.false_ne_true
        exact valid.2 (valid.1.symm.trans (marker.symm.trans is))
    refine ⟨fun err => ?_, fun first => ?_, b.slotPtr (m + 1), nextCursor_after bounds kept lt later,
      ih (m + 1) (by omega) (by omega) (by omega)⟩
    · have run : AccountView.requireNonDup (b.slotPtr m) err t =
          SolanaM.require (t.readU8 (b.slotPtr m) == ABI.nonDupMarker) err t := by
        simp only [AccountView.requireNonDup, Bind.bind, SolanaM.bind, rawLoadU8]
      rw [run, dupIs]
      cases full : b.nonDup ⟨m, lt⟩ with
      | true =>
        rw [mark.mpr full]
        rfl
      | false =>
        have ne : (t.readU8 (b.slotPtr m) == ABI.nonDupMarker) = false := by
          simpa using fun is => Bool.false_ne_true (full.symm.trans (mark.mp is))
        rw [ne]
        rfl
    · have full : b.nonDup ⟨m, lt⟩ = true := by
        rw [dupIs] at first
        simpa using first
      exact readsAs_after bounds kept ⟨m, lt⟩ full

/-- After a call a query reads what the chain holds after the write-back of the memory `t`. -/
theorem decode_after_call (bounds : AgaveTxBounds c ms sg ix) {n : Nat} {t : SvmState}
    (kept : KeptAfterCall bounds pid n t) (index : ι → Fin ms.length)
    (full : ∀ i, (canonical (ix := ix) (sg := sg) bounds pid).nonDup (index i) = true)
    (len : l ≤ ix.size) (hn : n ≤ ms.length) :
    Decodes l (trailingInputs (commitIx c ms sg t) ms sg ix pid index n)
      (trailingCursor (canonical (ix := ix) (sg := sg) bounds pid) index n) t := by
  let b : TxSlotBundle c ms sg ix pid ms.length := canonical bounds pid
  have reads (i : ι) := readsAs_after bounds kept (index i) (full i)
  have frame := agree_on (s := b.sPre) (t := t)
    (P := fun x => (afterAccsPtr ACC_MEM_LO b.specs).toNat ≤ x.toNat) kept.behind
  have noWrap := b.validInput.noWrap
  have after : (afterAccsPtr ACC_MEM_LO b.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
    b.validInput.accPtr_toNat (Nat.le_refl _)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have ixAt : b.ixSlice.ptr.toNat = (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 := by
    simp only [TxSlotBundle.ixSlice, u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO b.specs)
      (b := 8) (by omega), h8]
  have program : SpanValid b.ixSlice.ptr (b.ixSlice.len + 32) ∧
      b.ixSlice.len.toNat + 32 ≤ (b.ixSlice.len + 32).toNat := by
    refine ⟨⟨b.ixSpanValid.1, ?_⟩, ?_⟩
    all_goals
      simp only [TxSlotBundle.ixSlice, u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO b.specs)
        (b := 8) (by omega), u64_add_toNat_noWrap (a := UInt64.ofNat ix.size) (b := 32) (by omega)]
      omega
  have readArgByte : ∀ o : UInt64, o.toNat + 1 ≤ ix.size →
      loadU8 b.ixSlice.ptr o t = .ok (byteArrayRead ix o.toNat) t := by
    intro o h
    have fit : o.toNat + 1 ≤ b.ixSlice.len.toNat := b.ixSlice_len_toNat.symm ▸ h
    have far : b.ixSlice.ptr.toNat ≤ (b.ixSlice.ptr + o).toNat := by
      have := b.ixSpanValid.2
      rw [u64_add_toNat_noWrap (by omega)]
      omega
    erw [(fwd_loadU8 ..).run, frame.readU8_outside b.ixSpanValid fit (fun no => no (by omega))]
    have hByte := TxBuilderAuto.readIxByte b o.toNat (by omega)
    rw [UInt64.ofNat_toNat] at hByte
    exact congrArg (fun v => SvmStep.ok v _) hByte
  have readArg : ∀ o : UInt64, o.toNat + 8 ≤ ix.size →
      loadU64 b.ixSlice.ptr o t = .ok (byteArrayReadU64 ix o.toNat) t := by
    intro o h
    have fit : o.toNat + 8 ≤ b.ixSlice.len.toNat := b.ixSlice_len_toNat.symm ▸ h
    have far : b.ixSlice.ptr.toNat ≤ (b.ixSlice.ptr + o).toNat := by
      have := b.ixSpanValid.2
      rw [u64_add_toNat_noWrap (by omega)]
      omega
    erw [(fwd_loadU64 ..).run, frame.readU64_outside b.ixSpanValid fit
      (fun x inside no => no (by
        unfold inSpan at inside
        omega))]
    exact congrArg (fun v => SvmStep.ok v _) (TxBuilderAuto.readIxWord b o h)
  refine ⟨?_, fun i => (reads i).writable, fun i => (reads i).signer, fun i => (reads i).size,
    fun i => (reads i).byte, fun i => (reads i).tag, fun i => (reads i).word,
    fun o h => readArg o (Nat.le_trans h len), rfl, readArgByte, readArg, fun i => (reads i).lamports, ?_,
    walks_after bounds kept _ n rfl (Nat.le_refl _) hn⟩
  · intro k fit
    cases k with
    | program =>
      refine (frame.readPubkey_outside program.1 program.2 (fun x inside no => no ?_)).trans b.lift_progId
      have fitsIx : b.ixSlice.ptr.toNat + b.ixSlice.len.toNat < 2 ^ 64 := b.ixSpanValid.2
      have at_ := u64_add_toNat_noWrap (a := b.ixSlice.ptr) (b := b.ixSlice.len) fitsIx
      unfold inSpan at inside
      omega
    | account i => exact (reads i).key
    | owner i => exact (reads i).owner
    | field i o => exact (reads i).field o fit
  · have small : ms.length - n < 2 ^ 64 := by
      have := b.hB.1
      omega
    simp [trailingCursor, trailingInputs, trailingEntries, Nat.mod_eq_of_lt small]

end LeanSVM.Verify.Query
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Query."
