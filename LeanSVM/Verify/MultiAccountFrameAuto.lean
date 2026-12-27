/-
  LeanSVM.Verify.MultiAccountFrameAuto
  Composable N-account range-framing (`WritesOnlyRanges`) and arbitrary-`List TxAccMeta`
  multi-slot `commitTx` readback & preservation (`MultiSlotCommitFrame`, `commitTx_multiSlot_frame`).
  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.SlotFrameAuto
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.MultiAccountFrameAuto

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SlotFrameAuto

/-! ### 1. Range Lists & `WritesOnlyRanges` -/

/-- Address `x` lies in `[r.1, r.1 + r.2)` for some `(base, len) ∈ ranges`. -/
def InAnyRange (ranges : List (Ptr × Nat)) (x : Ptr) : Prop := ∃ r ∈ ranges, inSpanNat r.1 r.2 x
@[simp] theorem inAnyRange_nil (x : Ptr) : InAnyRange [] x ↔ False := by simp [InAnyRange]
@[simp] theorem inAnyRange_cons (r : Ptr × Nat) (rs : List (Ptr × Nat)) (x : Ptr) :
    InAnyRange (r :: rs) x ↔ inSpanNat r.1 r.2 x ∨ InAnyRange rs x := by simp [InAnyRange]
@[simp] theorem inAnyRange_append (rs₁ rs₂ : List (Ptr × Nat)) (x : Ptr) :
    InAnyRange (rs₁ ++ rs₂) x ↔ InAnyRange rs₁ x ∨ InAnyRange rs₂ x := by
  simp only [InAnyRange, List.mem_append]
  exact ⟨fun ⟨r, hr, hx⟩ => hr.elim (fun h => Or.inl ⟨r, h, hx⟩) (fun h => Or.inr ⟨r, h, hx⟩),
    fun h => h.elim (fun ⟨r, hr, hx⟩ => ⟨r, Or.inl hr, hx⟩) (fun ⟨r, hr, hx⟩ => ⟨r, Or.inr hr, hx⟩)⟩
theorem inAnyRange_mono {rs₁ rs₂ : List (Ptr × Nat)} (hSub : ∀ r ∈ rs₁, r ∈ rs₂) {x : Ptr}
    (hx : InAnyRange rs₁ x) : InAnyRange rs₂ x :=
  let ⟨r, hr, hIn⟩ := hx
  ⟨r, hSub r hr, hIn⟩

/-- Exact `Nat` disjointness of span `[p, p + len)` from every range in `ranges`. -/
def SpanDisjointRanges (p : Ptr) (len : Nat) (ranges : List (Ptr × Nat)) : Prop :=
  ∀ r ∈ ranges, p.toNat + len ≤ r.1.toNat ∨ r.1.toNat + r.2 ≤ p.toNat
@[simp] theorem spanDisjointRanges_nil (p : Ptr) (len : Nat) :
    SpanDisjointRanges p len [] ↔ True := by simp [SpanDisjointRanges]
@[simp] theorem spanDisjointRanges_cons (p : Ptr) (len : Nat) (r : Ptr × Nat)
    (rs : List (Ptr × Nat)) :
    SpanDisjointRanges p len (r :: rs) ↔
      (p.toNat + len ≤ r.1.toNat ∨ r.1.toNat + r.2 ≤ p.toNat) ∧ SpanDisjointRanges p len rs := by
  simp [SpanDisjointRanges]
@[simp] theorem spanDisjointRanges_append (p : Ptr) (len : Nat) (rs₁ rs₂ : List (Ptr × Nat)) :
    SpanDisjointRanges p len (rs₁ ++ rs₂) ↔
      SpanDisjointRanges p len rs₁ ∧ SpanDisjointRanges p len rs₂ := by
  simp only [SpanDisjointRanges, List.mem_append]
  exact ⟨fun h => ⟨fun r hr => h r (Or.inl hr), fun r hr => h r (Or.inr hr)⟩,
    fun ⟨h₁, h₂⟩ r hr => hr.elim (h₁ r) (h₂ r)⟩
theorem SpanDisjointRanges.not_inAnyRange {p : Ptr} {len : Nat} {ranges : List (Ptr × Nat)}
    (hDisj : SpanDisjointRanges p len ranges) {x : Ptr} (hx : inSpanNat p len x) :
    ¬ InAnyRange ranges x := by
  rintro ⟨r, hr, hIn⟩
  unfold inSpanNat at hx hIn
  exact (hDisj r hr).elim (by omega) (by omega)
theorem SpanDisjointRanges.sub {p : Ptr} {len : Nat} {ranges : List (Ptr × Nat)}
    (hDisj : SpanDisjointRanges p len ranges) {off : UInt64} {subLen : Nat}
    (hNW : p.toNat + off.toNat < 2 ^ 64) (hFit : off.toNat + subLen ≤ len) :
    SpanDisjointRanges (p + off) subLen ranges := by
  intro r hr
  have hOff : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap hNW
  exact (hDisj r hr).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))

/-- Every account-memory byte (`≥ STACK_MEM_HI`) outside `ranges` is preserved from `s` to `s'`. -/
def WritesOnlyRanges (s s' : SvmState) (ranges : List (Ptr × Nat)) : Prop :=
  ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → ¬ InAnyRange ranges x → s'.mem x = s.mem x

namespace WritesOnlyRanges

variable {s s' t u : SvmState} {ranges rs rs₁ rs₂ : List (Ptr × Nat)} {p off : Ptr}

@[simp] theorem refl (s : SvmState) (ranges : List (Ptr × Nat)) : WritesOnlyRanges s s ranges :=
  fun _ _ _ => rfl
theorem of_eq (h : s' = s) (ranges : List (Ptr × Nat)) : WritesOnlyRanges s s' ranges :=
  h ▸ refl s ranges
theorem toMemStackOr (h : WritesOnlyRanges s s' ranges) : MemStackOr s s' (InAnyRange ranges) :=
  fun x hx => h x (Nat.le_of_not_gt fun hlt => hx (Or.inl hlt)) (fun hin => hx (Or.inr hin))
theorem ofMemStackOr (h : MemStackOr s s' (InAnyRange ranges)) : WritesOnlyRanges s s' ranges :=
  fun x hGe hOut => h x (fun hor => hor.elim (fun hlt => Nat.not_lt_of_ge hGe hlt) hOut)
theorem ofExecFrame {W : Ptr → Prop} (h : ExecFrame s s' W)
    (hSub : ∀ x, W x → InAnyRange ranges x) : WritesOnlyRanges s s' ranges :=
  fun x hGe hOut => h.memEq x hGe (fun hw => hOut (hSub x hw))
theorem mono (h : WritesOnlyRanges s s' rs₁) (hSub : ∀ r ∈ rs₁, r ∈ rs₂) :
    WritesOnlyRanges s s' rs₂ :=
  fun x hGe hOut => h x hGe (fun hin => hOut (inAnyRange_mono hSub hin))
theorem weaken (h : WritesOnlyRanges s s' rs₁)
    (hSub : ∀ x, InAnyRange rs₁ x → InAnyRange rs₂ x) : WritesOnlyRanges s s' rs₂ :=
  fun x hGe hOut => h x hGe (fun hin => hOut (hSub x hin))
theorem trans (h₁ : WritesOnlyRanges s t rs₁) (h₂ : WritesOnlyRanges t u rs₂) :
    WritesOnlyRanges s u (rs₁ ++ rs₂) := by
  intro x hGe hOut
  rw [inAnyRange_append, not_or] at hOut
  exact (h₂ x hGe hOut.2).trans (h₁ x hGe hOut.1)
theorem trans_same (h₁ : WritesOnlyRanges s t rs) (h₂ : WritesOnlyRanges t u rs) :
    WritesOnlyRanges s u rs :=
  fun x hGe hOut => (h₂ x hGe hOut).trans (h₁ x hGe hOut)

private theorem trans_adj {n : Nat} (hNW : p.toNat + (n + n) ≤ 2 ^ 64)
    (h₁ : WritesOnlyRanges s t [(p, n)]) (h₂ : WritesOnlyRanges t u [(p + UInt64.ofNat n, n)]) :
    WritesOnlyRanges s u [(p, n + n)] := by
  have hp := p.toNat_lt
  have hAdd : (p + UInt64.ofNat n).toNat = p.toNat + n := u64_add_ofNat_toNat_noWrap (by omega)
  exact (h₁.trans h₂).weaken fun x hx => by
    simp only [inAnyRange_append, inAnyRange_cons, inAnyRange_nil, or_false] at hx ⊢
    exact hx.elim (fun h => by unfold inSpanNat at h ⊢
                               omega) (fun h => by unfold inSpanNat at h ⊢
                                                   omega)

theorem writeU8 (s : SvmState) (p : Ptr) (v : UInt8) :
    WritesOnlyRanges s (s.writeU8 p v) [(p, 1)] := by
  intro x _ hOut
  have hne : x ≠ p := fun hEq => hOut ⟨(p, 1), List.mem_cons_self, by
    rw [hEq]
    exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
  simp [SvmState.writeU8, hne]
theorem writeU16 (s : SvmState) (p : Ptr) (v : UInt16) (hNW : p.toNat + 2 ≤ 2 ^ 64) :
    WritesOnlyRanges s (s.writeU16 p v) [(p, 2)] :=
  trans_adj (n := 1) hNW (writeU8 s p v.toUInt8) (writeU8 _ (p + 1) (v >>> 8).toUInt8)
theorem writeU32 (s : SvmState) (p : Ptr) (v : UInt32) (hNW : p.toNat + 4 ≤ 2 ^ 64) :
    WritesOnlyRanges s (s.writeU32 p v) [(p, 4)] :=
  have h2 : (p + 2).toNat = p.toNat + 2 := u64_add_ofNat_toNat_noWrap (k := 2) (by omega)
  trans_adj (n := 2) hNW (writeU16 s p v.toUInt16 (by omega))
    (writeU16 _ (p + 2) (v >>> 16).toUInt16 (by omega))
theorem writeU64 (s : SvmState) (p v : UInt64) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    WritesOnlyRanges s (s.writeU64 p v) [(p, 8)] :=
  have h4 : (p + 4).toNat = p.toNat + 4 := u64_add_ofNat_toNat_noWrap (k := 4) (by omega)
  trans_adj (n := 4) hNW (writeU32 s p v.toUInt32 (by omega))
    (writeU32 _ (p + 4) (v >>> 32).toUInt32 (by omega))
theorem of_storeU8 {v : UInt8} (h : storeU8 p off v s = .ok () s') :
    WritesOnlyRanges s s' [(p + off, 1)] :=
  ((storeU8_ok_iff p off v () s s').mp h) ▸ writeU8 s (p + off) v
theorem of_storeU16 {v : UInt16} (hNW : (p + off).toNat + 2 ≤ 2 ^ 64)
    (h : storeU16 p off v s = .ok () s') : WritesOnlyRanges s s' [(p + off, 2)] :=
  ((storeU16_ok_iff p off v () s s').mp h) ▸ writeU16 s (p + off) v hNW
theorem of_storeU32 {v : UInt32} (hNW : (p + off).toNat + 4 ≤ 2 ^ 64)
    (h : storeU32 p off v s = .ok () s') : WritesOnlyRanges s s' [(p + off, 4)] :=
  ((storeU32_ok_iff p off v () s s').mp h) ▸ writeU32 s (p + off) v hNW
theorem of_storeU64 {v : UInt64} (hNW : (p + off).toNat + 8 ≤ 2 ^ 64)
    (h : storeU64 p off v s = .ok () s') : WritesOnlyRanges s s' [(p + off, 8)] :=
  ((storeU64_ok_iff p off v () s s').mp h) ▸ writeU64 s (p + off) v hNW
theorem of_storePubkeyAt {pk : Pubkey} (hNW : (p + off).toNat + 32 ≤ 2 ^ 64)
    (h : storePubkeyAt p off pk s = .ok () s') : WritesOnlyRanges s s' [(p + off, 32)] := by
  rw [(storePubkeyAt_ok_iff p off pk s s').mp h]
  have h8 : (p + off + 8).toNat = (p + off).toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have h16 : (p + off + 16).toNat = (p + off).toNat + 16 := u64_add_ofNat_toNat_noWrap (k := 16) (by omega)
  have h24 : (p + off + 24).toNat = (p + off).toNat + 24 := u64_add_ofNat_toNat_noWrap (k := 24) (by omega)
  have hEq : p + off + 16 + UInt64.ofNat 8 = p + off + 24 :=
    UInt64.toNat_inj.mp (by rw [u64_add_ofNat_toNat_noWrap (k := 8) (by omega), h16, h24])
  exact trans_adj (n := 16) hNW
    (trans_adj (n := 8) (by omega) (writeU64 s (p + off) pk.w0 (by omega))
      (writeU64 _ (p + off + 8) pk.w1 (by omega)))
    (trans_adj (n := 8) (p := p + off + 16) (by omega) (writeU64 _ (p + off + 16) pk.w2 (by omega))
      (hEq.symm ▸ writeU64 _ (p + off + 24) pk.w3 (by omega)))

/-! #### Disjoint Readback Lemmas -/

theorem accMemUnchanged (h : WritesOnlyRanges s s' ranges) {sz : UInt64}
    (hGe : STACK_MEM_HI.toNat ≤ p.toNat) (hDisj : SpanDisjointRanges p sz.toNat ranges) :
    AccMemUnchanged s s' p sz := by
  intro x hx
  unfold inSpan at hx
  exact (h x (by omega) (hDisj.not_inAnyRange hx)).symm
theorem readByte_eq (h : WritesOnlyRanges s s' ranges) (hGe : STACK_MEM_HI.toNat ≤ p.toNat)
    (hDisj : SpanDisjointRanges p 1 ranges) : s'.mem p = s.mem p :=
  h p hGe (hDisj.not_inAnyRange ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)
theorem readU8_eq (h : WritesOnlyRanges s s' ranges) (hGe : STACK_MEM_HI.toNat ≤ p.toNat)
    (hDisj : SpanDisjointRanges p 1 ranges) : s'.readU8 p = s.readU8 p := h.readByte_eq hGe hDisj
theorem readU16_eq (h : WritesOnlyRanges s s' ranges) (hGe : STACK_MEM_HI.toNat ≤ p.toNat)
    (hNW : p.toNat + 2 ≤ 2 ^ 64) (hDisj : SpanDisjointRanges p 2 ranges) :
    s'.readU16 p = s.readU16 p := (readU16_eq_of_memEqRange hNW (h.accMemUnchanged hGe hDisj)).symm
theorem readU32_eq (h : WritesOnlyRanges s s' ranges) (hGe : STACK_MEM_HI.toNat ≤ p.toNat)
    (hNW : p.toNat + 4 ≤ 2 ^ 64) (hDisj : SpanDisjointRanges p 4 ranges) :
    s'.readU32 p = s.readU32 p := (readU32_eq_of_memEqRange hNW (h.accMemUnchanged hGe hDisj)).symm
theorem readU64_eq (h : WritesOnlyRanges s s' ranges) (hGe : STACK_MEM_HI.toNat ≤ p.toNat)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hDisj : SpanDisjointRanges p 8 ranges) :
    s'.readU64 p = s.readU64 p := (readU64_eq_of_memEqRange hNW (h.accMemUnchanged hGe hDisj)).symm
theorem readPubkey_eq (h : WritesOnlyRanges s s' ranges) (hGe : STACK_MEM_HI.toNat ≤ p.toNat)
    (hNW : p.toNat + 32 ≤ 2 ^ 64) (hDisj : SpanDisjointRanges p 32 ranges) :
    readPubkey s' p = readPubkey s p :=
  (readPubkey_eq_of_memEqRange hNW (h.accMemUnchanged hGe hDisj)).symm
theorem readByteArray_eq (h : WritesOnlyRanges s s' ranges) {len : Nat}
    (hGe : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + len ≤ 2 ^ 64)
    (hDisj : SpanDisjointRanges p len ranges) : readByteArray s' p len = readByteArray s p len := by
  unfold readByteArray
  congr 1
  refine Array.ext (by simp) fun i hi₁ _ => ?_
  have hi : i < len := by simpa using hi₁
  have hI : (p + UInt64.ofNat i).toNat = p.toNat + i := u64_add_ofNat_toNat_noWrap (by omega)
  simpa only [Array.getElem_ofFn] using
    h (p + UInt64.ofNat i) (by omega) (hDisj.not_inAnyRange ⟨by omega, by omega⟩)
theorem readStruct_eq {α : Type} (codec : TypedStructCodec α) (h : WritesOnlyRanges s s' ranges)
    (hSpan : SpanValid p codec.size) (hDisj : SpanDisjointRanges p codec.size.toNat ranges) :
    codec.read s' p = codec.read s p :=
  codec.read_local hSpan (h.accMemUnchanged (stackHi_le_of_accLo hSpan.1) hDisj)

end WritesOnlyRanges

/-! ### 2. Multi-Slot `commitTx` Framing for Arbitrary `List TxAccMeta` -/

section MultiSlotCommit

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {progId : Pubkey} {sPre sPost : SvmState} {dirty : List Nat}

abbrev slotBasePtr (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (i : Nat) : Ptr :=
  accPtr ACC_MEM_LO (txAccSpecs c metas signers) i
abbrev slotDataPtr (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (i : Nat) : Ptr :=
  AccountView.dataPtr (slotBasePtr c metas signers i)
theorem specIdxLt {i : Nat} (hi : i < metas.length) : i < (txAccSpecs c metas signers).length :=
  txAccSpecs_length c metas signers ▸ hi
def slotDataRange? (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (i : Nat) :
    Option (Ptr × Nat) :=
  (metas[i]?).map fun m => (slotDataPtr c metas signers i, (c.acctOrEmpty m.key).data.size)
def dirtyDataRanges (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (dirty : List Nat) : List (Ptr × Nat) := dirty.filterMap (slotDataRange? c metas signers)
def dirtyKeysOfMetas (metas : List TxAccMeta) (dirty : List Nat) : List Pubkey :=
  dirty.filterMap fun i => (metas[i]?).map TxAccMeta.key
theorem mem_dirtyKeysOfMetas_of_mem {i : Nat} (hi : i ∈ dirty) (hLt : i < metas.length) :
    (metas[i]'hLt).key ∈ dirtyKeysOfMetas metas dirty :=
  List.mem_filterMap.mpr ⟨i, hi, by simp [hLt]⟩
theorem mem_dirtyDataRanges_iff {r : Ptr × Nat} :
    r ∈ dirtyDataRanges c metas signers dirty ↔
      ∃ i ∈ dirty, ∃ (hi : i < metas.length),
        r = (slotDataPtr c metas signers i, (c.acctOrEmpty (metas[i]'hi).key).data.size) := by
  unfold dirtyDataRanges slotDataRange?
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, hEq⟩
    cases hGet : metas[i]? with
    | none => simp [hGet] at hEq
    | some m =>
      have hLt : i < metas.length := (List.getElem?_eq_some_iff.mp hGet).1
      simp only [hGet, Option.map_some, Option.some.injEq] at hEq
      exact ⟨i, hi, hLt, (List.getElem?_eq_some_iff.mp hGet).2 ▸ hEq.symm⟩
  · rintro ⟨i, hi, hLt, hEq⟩
    exact ⟨i, hi, by simp [hLt, hEq]⟩
def DirtySlotsValid (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (dirty : List Nat) : Prop :=
  ∀ i ∈ dirty, ∃ (hi : i < metas.length),
    ((txAccSpecs c metas signers)[i]'(specIdxLt hi)).isDup = false ∧
    metaIsWritable metas (metas[i]'hi).key = true
def DirtyCoversAbsent (c : Chain) (metas : List TxAccMeta) (dirty : List Nat) : Prop :=
  ∀ k, k ∉ dirtyKeysOfMetas metas dirty → c.accts k = none → metaIsWritable metas k = false

/-- Exact post-`commitTx` readback for a modified writable non-duplicate slot `i`. -/
structure ModifiedSlotReadback (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) (i : Nat) (hi : i < metas.length) : Prop where
  lookup : (commitTx c metas signers sPost).accts (metas[i]'hi).key =
    some ((commitTx c metas signers sPost).acctOrEmpty (metas[i]'hi).key)
  owner_eq : ((commitTx c metas signers sPost).acctOrEmpty (metas[i]'hi).key).owner =
    (c.acctOrEmpty (metas[i]'hi).key).owner
  lamports_eq : ((commitTx c metas signers sPost).acctOrEmpty (metas[i]'hi).key).lamports =
    (c.acctOrEmpty (metas[i]'hi).key).lamports
  executable_eq : ((commitTx c metas signers sPost).acctOrEmpty (metas[i]'hi).key).executable =
    (c.acctOrEmpty (metas[i]'hi).key).executable
  data_eq : ((commitTx c metas signers sPost).acctOrEmpty (metas[i]'hi).key).data =
    readByteArray sPost (slotDataPtr c metas signers i) (c.acctOrEmpty (metas[i]'hi).key).data.size
  span_valid :
    ACC_MEM_LO.toNat ≤ (slotDataPtr c metas signers i).toNat ∧
    (slotDataPtr c metas signers i).toNat + (c.acctOrEmpty (metas[i]'hi).key).data.size < 2 ^ 64

namespace ModifiedSlotReadback

variable {i : Nat} {hi : i < metas.length}

theorem data_size_eq (r : ModifiedSlotReadback c metas signers sPost i hi) :
    ((commitTx c metas signers sPost).acctOrEmpty (metas[i]'hi).key).data.size =
      (c.acctOrEmpty (metas[i]'hi).key).data.size := by rw [r.data_eq, readByteArray_size]
theorem readU8 (r : ModifiedSlotReadback c metas signers sPost i hi) (off : Nat)
    (hFit : off < (c.acctOrEmpty (metas[i]'hi).key).data.size) :
    byteArrayRead ((commitTx c metas signers sPost).acctOrEmpty (metas[i]'hi).key).data off =
      sPost.readU8 (slotDataPtr c metas signers i + UInt64.ofNat off) :=
  r.data_eq ▸ byteArrayRead_readByteArray _ _ _ _ hFit
theorem readU16 (r : ModifiedSlotReadback c metas signers sPost i hi) (off : Nat)
    (hFit : off + 2 ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size) :
    byteArrayReadU16 ((commitTx c metas signers sPost).acctOrEmpty (metas[i]'hi).key).data off =
      sPost.readU16 (slotDataPtr c metas signers i + UInt64.ofNat off) :=
  r.data_eq ▸ byteArrayReadU16_readByteArray _ _ _ _ hFit r.span_valid.2
theorem readU32 (r : ModifiedSlotReadback c metas signers sPost i hi) (off : Nat)
    (hFit : off + 4 ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size) :
    byteArrayReadU32 ((commitTx c metas signers sPost).acctOrEmpty (metas[i]'hi).key).data off =
      sPost.readU32 (slotDataPtr c metas signers i + UInt64.ofNat off) :=
  r.data_eq ▸ byteArrayReadU32_readByteArray _ _ _ _ hFit r.span_valid.2
theorem readU64 (r : ModifiedSlotReadback c metas signers sPost i hi) (off : Nat)
    (hFit : off + 8 ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size) :
    byteArrayReadU64 ((commitTx c metas signers sPost).acctOrEmpty (metas[i]'hi).key).data off =
      sPost.readU64 (slotDataPtr c metas signers i + UInt64.ofNat off) := by
  have hSp := r.span_valid.2
  exact r.data_eq ▸ byteArrayReadU64_readByteArray _ _ _ _ hFit (by omega)
theorem readPubkey (r : ModifiedSlotReadback c metas signers sPost i hi) (off : Nat)
    (hFit : off + 32 ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size) :
    byteArrayReadPubkey ((commitTx c metas signers sPost).acctOrEmpty (metas[i]'hi).key).data off =
      LeanSVM.Verify.readPubkey sPost (slotDataPtr c metas signers i + UInt64.ofNat off) :=
  r.data_eq ▸ byteArrayReadPubkey_readByteArray _ _ _ _ hFit r.span_valid.2
theorem readStruct {α : Type} (r : ModifiedSlotReadback c metas signers sPost i hi)
    (codec : TypedStructCodec α) (hFit : codec.size.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size) :
    codec.readBytes ((commitTx c metas signers sPost).acctOrEmpty (metas[i]'hi).key).data =
      codec.read sPost (slotDataPtr c metas signers i) :=
  codec.readBytes_eq ⟨r.span_valid.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left hFit _) r.span_valid.2⟩
    fun off hOff => r.readU8 off (Nat.lt_of_lt_of_le hOff hFit)

end ModifiedSlotReadback

/-- Bundled multi-slot `commitTx` frame preserving untouched/read-only accounts and modified readback. -/
structure MultiSlotCommitFrame (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) (dirty : List Nat) : Prop where
  untouched : ∀ k, k ∉ dirtyKeysOfMetas metas dirty → (commitTx c metas signers sPost).accts k = c.accts k
  readOnly : ∀ k, metaIsWritable metas k = false → (commitTx c metas signers sPost).accts k = c.accts k
  modified : ∀ i ∈ dirty, ∀ (hi : i < metas.length), ModifiedSlotReadback c metas signers sPost i hi

theorem MultiSlotCommitFrame.untouched_acctOrEmpty
    (fr : MultiSlotCommitFrame c metas signers sPost dirty) {k : Pubkey}
    (hk : k ∉ dirtyKeysOfMetas metas dirty) :
    (commitTx c metas signers sPost).acctOrEmpty k = c.acctOrEmpty k := by
  simp only [Chain.acctOrEmpty, fr.untouched k hk]
theorem MultiSlotCommitFrame.readOnly_acctOrEmpty
    (fr : MultiSlotCommitFrame c metas signers sPost dirty) {k : Pubkey}
    (hRO : metaIsWritable metas k = false) :
    (commitTx c metas signers sPost).acctOrEmpty k = c.acctOrEmpty k := by
  simp only [Chain.acctOrEmpty, fr.readOnly k hRO]

private theorem header_disjoint_dirtyDataRanges (hB : AgaveTxBounds c metas signers ix)
    (hValid : DirtySlotsValid c metas signers dirty) {i : Nat} (hi : i < metas.length)
    (hnd : ((txAccSpecs c metas signers)[i]'(specIdxLt hi)).isDup = false) :
    SpanDisjointRanges (slotBasePtr c metas signers i) 88 (dirtyDataRanges c metas signers dirty) := by
  intro r hr
  obtain ⟨j, hjMem, hjLt, rfl⟩ := mem_dirtyDataRanges_iff.mp hr
  obtain ⟨_, hndJ, _⟩ := hValid j hjMem
  have hInfoJ := serializeTx_slot_info c metas signers ix Pubkey.zero hB hjLt hndJ
  have hDJ : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  dsimp only [slotBasePtr, slotDataPtr]
  by_cases hEq : i = j
  · subst hEq
    exact Or.inl (by omega)
  · exact (serializeTx_nonDup_disj_slots c metas signers ix Pubkey.zero hB hi hjLt hEq hnd hndJ).elim
      (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega))

/-- **Master Multi-Slot `commitTx` Frame**: for arbitrary `List TxAccMeta`, if a handler
    `WritesOnlyRanges sPre sPost (dirtyDataRanges c metas signers dirty)` into a valid writable
    subset `dirty`, every untouched writable and read-only account is preserved verbatim and
    every slot in `dirty` has exact `ModifiedSlotReadback`. -/
theorem commitTx_multiSlot_frame (hB : AgaveTxBounds c metas signers ix)
    (hPre : sPre.mem = (serializeTx c metas signers ix progId).mem)
    (hWr : WritesOnlyRanges sPre sPost (dirtyDataRanges c metas signers dirty))
    (hValid : DirtySlotsValid c metas signers dirty) (hAbsent : DirtyCoversAbsent c metas dirty)
    (hDirtyLive : ∀ i ∈ dirty, ∀ (hi : i < metas.length),
      (c.acctOrEmpty (metas[i]'hi).key).lamports ≠ 0)
    (hLive : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0) :
    MultiSlotCommitFrame c metas signers sPost dirty := by
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hWrS : WritesOnlyRanges (serializeTx c metas signers ix progId) sPost
      (dirtyDataRanges c metas signers dirty) := fun x hGe hOut => hPre ▸ hWr x hGe hOut
  refine ⟨?_, fun k hRO => commitTx_readOnly_eq c metas signers sPost hRO, ?_⟩
  · intro k hClean
    cases hOld : c.accts k with
    | none => rw [commitTx_readOnly_eq c metas signers sPost (hAbsent k hClean hOld), hOld]
    | some oldAcct =>
      rw [commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k oldAcct hB hOld
        (fun hW => hLive k hW oldAcct hOld)]
      intro j hj hKey hnd
      dsimp only
      intro x hx
      have hInfoJ := serializeTx_slot_info c metas signers ix progId hB hj hnd
      have hOrK : c.acctOrEmpty (metas[j]'hj).key = oldAcct := by
        unfold Chain.acctOrEmpty
        rw [hKey, hOld]
      have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
        u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
      unfold inSpanNat at hx
      refine hWrS x (by omega) ?_
      rintro ⟨r, hr, hIn⟩
      obtain ⟨d, hdMem, hdLt, rfl⟩ := mem_dirtyDataRanges_iff.mp hr
      obtain ⟨_, hndD, _⟩ := hValid d hdMem
      have hNe : d ≠ j := by
        intro hEq
        subst hEq
        exact hClean (hKey ▸ mem_dirtyKeysOfMetas_of_mem hdMem hdLt)
      have hInfoD := serializeTx_slot_info c metas signers ix progId hB hdLt hndD
      have hDD : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) d)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) d).toNat + 88 :=
        dataPtr_toNat_of_lt (by omega)
      dsimp only [slotDataPtr, slotBasePtr, inSpanNat] at hIn
      rcases serializeTx_nonDup_disj_slots c metas signers ix progId hB hdLt hj hNe hndD hnd with
        hSep | hSep
      · omega
      · rw [hOrK] at hSep
        omega
  · intro i hiMem hi
    obtain ⟨_, hnd, hWrt⟩ := hValid i hiMem
    have hInfo := serializeTx_slot_info c metas signers ix progId hB hi hnd
    have hHdrDisj := header_disjoint_dirtyDataRanges hB hValid hi hnd
    dsimp only [slotBasePtr] at hHdrDisj
    have hO40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have hO72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have hO80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hP40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accOwnerOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 40 := u64_add_toNat_noWrap (by omega)
    have hP72 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accLamportsOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 72 := u64_add_toNat_noWrap (by omega)
    have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 80 := u64_add_toNat_noWrap (by omega)
    have hPD : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 := dataPtr_toNat_of_lt (by omega)
    have hOwnEq : readPubkey sPost (AccountView.ownerPtr (slotBasePtr c metas signers i)) =
        (c.acctOrEmpty (metas[i]'hi).key).owner := by
      unfold AccountView.ownerPtr slotBasePtr
      rw [hWrS.readPubkey_eq (by omega) (by omega) (hHdrDisj.sub (by omega) (by omega))]
      exact hInfo.2.2.2.2.1
    have hLamEq : sPost.readU64 (slotBasePtr c metas signers i + ABI.accLamportsOffset) =
        (c.acctOrEmpty (metas[i]'hi).key).lamports := by
      dsimp only [slotBasePtr]
      rw [hWrS.readU64_eq (by omega) (by omega) (hHdrDisj.sub (by omega) (by omega))]
      exact hInfo.2.2.2.2.2.1
    have hLenEq : sPost.readU64 (slotBasePtr c metas signers i + ABI.accDataLenOffset) =
        UInt64.ofNat (c.acctOrEmpty (metas[i]'hi).key).data.size := by
      dsimp only [slotBasePtr]
      rw [hWrS.readU64_eq (by omega) (by omega) (hHdrDisj.sub (by omega) (by omega))]
      exact hInfo.2.2.2.2.2.2.1
    have hLenNat : (sPost.readU64 (slotBasePtr c metas signers i + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty (metas[i]'hi).key).data.size := by
      rw [hLenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hPostLam : sPost.readU64
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accLamportsOffset) ≠ 0 := by
      change sPost.readU64 (slotBasePtr c metas signers i + ABI.accLamportsOffset) ≠ 0
      rw [hLamEq]
      exact hDirtyLive i hiMem hi
    have hCommit := commitTx_slot_live c metas signers sPost hWrt hi rfl hnd hPostLam
    have hAcct : (commitTx c metas signers sPost).acctOrEmpty (metas[i]'hi).key =
        readChainAcctFromSlot sPost (metas[i]'hi).key (slotBasePtr c metas signers i)
          (c.acctOrEmpty (metas[i]'hi).key).executable := by
      simp only [Chain.acctOrEmpty, hCommit]
    refine ⟨hCommit.trans (congrArg some hAcct.symm), hAcct ▸ hOwnEq, hAcct ▸ hLamEq,
      hAcct ▸ rfl, ?_, by dsimp only [slotDataPtr, slotBasePtr]
                          exact ⟨by omega, by omega⟩⟩
    rw [hAcct]
    unfold readChainAcctFromSlot
    dsimp only
    rw [hLenNat]

/-- Range-subsumption wrapper lifting `WritesOnlyRanges` over sub-ranges into `MultiSlotCommitFrame`. -/
theorem commitTx_multiSlot_frame_ranges {ranges : List (Ptr × Nat)}
    (hB : AgaveTxBounds c metas signers ix)
    (hPre : sPre.mem = (serializeTx c metas signers ix progId).mem)
    (hWr : WritesOnlyRanges sPre sPost ranges)
    (hSub : ∀ r ∈ ranges, ∃ i ∈ dirty, ∃ (hi : i < metas.length),
      (slotDataPtr c metas signers i).toNat ≤ r.1.toNat ∧
      r.1.toNat + r.2 ≤ (slotDataPtr c metas signers i).toNat +
        (c.acctOrEmpty (metas[i]'hi).key).data.size)
    (hValid : DirtySlotsValid c metas signers dirty) (hAbsent : DirtyCoversAbsent c metas dirty)
    (hDirtyLive : ∀ i ∈ dirty, ∀ (hi : i < metas.length),
      (c.acctOrEmpty (metas[i]'hi).key).lamports ≠ 0)
    (hLive : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0) :
    MultiSlotCommitFrame c metas signers sPost dirty := by
  refine commitTx_multiSlot_frame hB hPre (hWr.weaken ?_) hValid hAbsent hDirtyLive hLive
  intro x ⟨r, hr, hIn⟩
  obtain ⟨i, hiMem, hiLt, hLo, hHi⟩ := hSub r hr
  refine ⟨(slotDataPtr c metas signers i, (c.acctOrEmpty (metas[i]'hiLt).key).data.size),
    mem_dirtyDataRanges_iff.mpr ⟨i, hiMem, hiLt, rfl⟩, ?_⟩
  dsimp only
  unfold inSpanNat at hIn ⊢
  omega

/-- Pre-chain preservation of an untouched `UInt64` field inside a modified slot `i`. -/
theorem modifiedSlot_unchanged_u64 {ranges : List (Ptr × Nat)} {i : Nat} {hi : i < metas.length}
    (hB : AgaveTxBounds c metas signers ix)
    (hPre : sPre.mem = (serializeTx c metas signers ix progId).mem)
    (hnd : ((txAccSpecs c metas signers)[i]'(specIdxLt hi)).isDup = false)
    (hRB : ModifiedSlotReadback c metas signers sPost i hi)
    (hWr : WritesOnlyRanges sPre sPost ranges) {off : Nat}
    (hFit : off + 8 ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size)
    (hDisj : SpanDisjointRanges (slotDataPtr c metas signers i + UInt64.ofNat off) 8 ranges) :
    byteArrayReadU64 ((commitTx c metas signers sPost).acctOrEmpty (metas[i]'hi).key).data off =
      byteArrayReadU64 (c.acctOrEmpty (metas[i]'hi).key).data off := by
  have hSp := hRB.span_valid
  have := stackHi_le_of_accLo hSp.1
  have hOff : (slotDataPtr c metas signers i + UInt64.ofNat off).toNat =
      (slotDataPtr c metas signers i).toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
  rw [hRB.readU64 off hFit, hWr.readU64_eq (by omega) (by omega) hDisj,
    show sPre.readU64 (slotDataPtr c metas signers i + UInt64.ofNat off) =
      (serializeTx c metas signers ix progId).readU64 (slotDataPtr c metas signers i + UInt64.ofNat off) by
      simp only [SvmState.readU64, SvmState.readU32, hPre]]
  exact serializeTx_slot_readU64 c metas signers ix progId hB hi hnd off hFit

/-- Pre-chain preservation of an untouched `Pubkey` field inside a modified slot `i`. -/
theorem modifiedSlot_unchanged_pubkey {ranges : List (Ptr × Nat)} {i : Nat} {hi : i < metas.length}
    (hB : AgaveTxBounds c metas signers ix)
    (hPre : sPre.mem = (serializeTx c metas signers ix progId).mem)
    (hnd : ((txAccSpecs c metas signers)[i]'(specIdxLt hi)).isDup = false)
    (hRB : ModifiedSlotReadback c metas signers sPost i hi)
    (hWr : WritesOnlyRanges sPre sPost ranges) {off : Nat}
    (hFit : off + 32 ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size)
    (hDisj : SpanDisjointRanges (slotDataPtr c metas signers i + UInt64.ofNat off) 32 ranges) :
    byteArrayReadPubkey ((commitTx c metas signers sPost).acctOrEmpty (metas[i]'hi).key).data off =
      byteArrayReadPubkey (c.acctOrEmpty (metas[i]'hi).key).data off := by
  have hSp := hRB.span_valid
  have := stackHi_le_of_accLo hSp.1
  have hOff : (slotDataPtr c metas signers i + UInt64.ofNat off).toNat =
      (slotDataPtr c metas signers i).toNat + off := u64_add_ofNat_toNat_noWrap (by omega)
  rw [hRB.readPubkey off hFit, hWr.readPubkey_eq (by omega) (by omega) hDisj,
    show readPubkey sPre (slotDataPtr c metas signers i + UInt64.ofNat off) =
      readPubkey (serializeTx c metas signers ix progId) (slotDataPtr c metas signers i + UInt64.ofNat off) by
      simp only [readPubkey, SvmState.readU64, SvmState.readU32, hPre]]
  exact serializeTx_slot_readPubkey c metas signers ix progId hB hi hnd off hFit

end MultiSlotCommit

end LeanSVM.Verify.MultiAccountFrameAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.MultiAccountFrameAuto."
