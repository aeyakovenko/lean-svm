import LeanSVM.Verify.TypedProgramCore

/-! Transfer serialized account frames and typed readbacks to the account database. -/

namespace LeanSVM.Verify.TxCommitFrame

open LeanSVM

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat}

/-- The keys of the canonical slots whose data or headers can change. -/
def dirtyKeys (b : TxSlotBundle c metas signers ix progId n) (dirty : List (Fin n)) : List Pubkey :=
  dirty.map b.key

/-- The dirty data buffers, using the serialized layout (including its realloc padding). -/
abbrev dirtyData (b : TxSlotBundle c metas signers ix progId n) (dirty : List (Fin n)) :
    Ptr → Prop :=
  b.inDirtyDataSlots (dirty.map Fin.val)

/-- `commitTx` materializes every absent writable account. Such keys must be included
    in the dirty list to obtain equality of the account database outside it. -/
def CoversAbsentWritable (b : TxSlotBundle c metas signers ix progId n)
    (dirty : List (Fin n)) : Prop :=
  ∀ key, key ∉ dirtyKeys b dirty → c.accts key = none → metaIsWritable metas key = false

/-- The canonical slot is eligible for writeback, including when writable privilege was
    granted by a duplicate meta. -/
def WritableSlot (b : TxSlotBundle c metas signers ix progId n) (i : Fin n) : Prop :=
  b.nonDup i = true ∧ metaIsWritable metas (b.key i) = true

variable {b : TxSlotBundle c metas signers ix progId n} {dirty : List (Fin n)}
  {sPost : SvmState} {i : Fin n}

theorem slot_size_lt (b : TxSlotBundle c metas signers ix progId n) (i : Fin n) :
    (b.acct i).data.size < 2 ^ 64 := by
  have h := b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  change (b.acct i).data.size + _ < _ at h
  omega

private theorem data_span (b : TxSlotBundle c metas signers ix progId n)
    (hnd : b.nonDup i = true) :
    STACK_MEM_HI.toNat ≤ (b.dataPtr i.val).toNat ∧
    (b.dataPtr i.val).toNat + (b.acct i).data.size < 2 ^ 64 := by
  have h := (b.slot_spanValid hnd).1
  refine ⟨h.1, ?_⟩
  have hEnd := h.2
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt b i)] at hEnd

/-- A field inside a dirty account's original data belongs to the write footprint. -/
theorem in_dirtyData (hi : i ∈ dirty) (hnd : b.nonDup i = true) {off size x : UInt64}
    (hFit : off.toNat + size.toNat ≤ (b.acct i).data.size)
    (hx : inSpan (b.dataPtr i.val + off) size x) : dirtyData b dirty x := by
  have h := (data_span b hnd).2
  have hOff := u64_add_toNat_noWrap (a := b.dataPtr i.val) (b := off) (by omega)
  refine ⟨i, List.mem_map_of_mem hi, hnd, ?_⟩
  unfold inSpan at hx
  rw [hOff] at hx
  unfold inSpanNat
  omega

/-- Pairwise separation of two canonical serialized slots, including realloc padding. -/
def SlotDisjoint (b : TxSlotBundle c metas signers ix progId n) (i j : Fin n) : Prop :=
  (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
    (b.slotPtr j.val).toNat ∨
  (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
    (b.slotPtr i.val).toNat

theorem slotDisjoint {j : Fin n} (hNe : i ≠ j)
    (hi : b.nonDup i = true) (hj : b.nonDup j = true) : SlotDisjoint b i j :=
  serializeTx_nonDup_disj_slots c metas signers ix progId b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (Nat.lt_of_lt_of_le j.isLt b.hLen)
    (fun h => hNe (Fin.ext h)) (b.hNonDup i hi) (b.hNonDup j hj)

/-- A frame on account memory suffices even when non-account memory is unconstrained. -/
theorem accts_unchanged_of_slotFrame
    (hFrame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ b.inDirtySlots (dirty.map Fin.val) x → sPost.mem x = b.sPre.mem x)
    (hAbsent : CoversAbsentWritable b dirty) {key : Pubkey} (hClean : key ∉ dirtyKeys b dirty)
    (hLive : metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0) :
    (commitTx c metas signers sPost).accts key = c.accts key := by
  cases h : c.accts key with
  | none => rw [commitTx_readOnly_eq c metas signers sPost (hAbsent key hClean h), h]
  | some a =>
    rw [commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost key a b.hB h (fun hWrt => hLive hWrt a h)]
    intro j hj hKey hnd
    dsimp only
    intro x hx
    let p := accPtr ACC_MEM_LO b.specs j
    have hInfo := serializeTx_slot_info c metas signers ix progId b.hB hj hnd
    have hOld : c.acctOrEmpty (metas[j]'hj).key = a := by
      unfold Chain.acctOrEmpty
      rw [hKey, h]
    change inSpanNat (p + 40) (48 + a.data.size) x at hx
    have hp : p.toNat + 88 + a.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
      rw [← hOld]; exact hInfo.2.1
    have h40 : (p + 40).toNat = p.toNat + 40 := by
      rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)]
      rfl
    have hxFull : inSlotFull p (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      rw [hOld]
      simp only [inSlotFull, inSpanNat] at hx ⊢
      rw [h40] at hx
      omega
    have hLo := hInfo.1
    change ACC_MEM_LO.toNat ≤ p.toNat at hLo
    apply hFrame x (by unfold inSlotFull inSpanNat at hxFull; omega)
    rintro ⟨slot, hMem, hSlot, hIn⟩
    obtain ⟨d, hd, hVal⟩ := List.mem_map.mp hMem
    have hEq := Fin.ext hVal
    subst d
    have hNe : slot.val ≠ j := by
      intro he
      have hk : b.key slot = key := by
        unfold TxSlotBundle.key TxSlotBundle.accMeta
        simp only [he, hKey]
      exact hClean (hk ▸ List.mem_map_of_mem hd)
    exact inSlotFull_disjoint_of_ne c metas signers ix progId b.hB
      (Nat.lt_of_lt_of_le slot.isLt b.hLen) hj hNe (b.hNonDup slot hSlot) hnd hxFull hIn

/-- One application of the commit frame for an arbitrary list of dirty slots. -/
theorem accts_unchanged_of_memStackOr {sPre : SvmState} (hPre : sPre.mem = b.sPre.mem)
    (hFrame : MemStackOr sPre sPost (b.inDirtySlots (dirty.map Fin.val)))
    (hAbsent : CoversAbsentWritable b dirty) {key : Pubkey} (hClean : key ∉ dirtyKeys b dirty)
    (hLive : metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0) :
    (commitTx c metas signers sPost).accts key = c.accts key := by
  apply accts_unchanged_of_slotFrame _ hAbsent hClean hLive
  intro x hLo hx
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  rw [← hPre]
  exact hFrame x (fun h => h.elim (by omega) hx)

/-- Exact lookup and byte readback of a committed slot, with its original owner and length. -/
structure SlotReadback (b : TxSlotBundle c metas signers ix progId n) (sPost : SvmState)
    (i : Fin n) : Prop where
  writable : WritableSlot b i
  lookup : (commitTx c metas signers sPost).accts (b.key i) =
    some ((commitTx c metas signers sPost).acctOrEmpty (b.key i))
  data_eq : ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).data =
    readByteArray sPost (b.dataPtr i.val) (b.acct i).data.size
  owner_eq : ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).owner = (b.acct i).owner
  lamports_eq_read : ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).lamports =
    sPost.readU64 (b.slotPtr i.val + ABI.accLamportsOffset)
  executable_eq : ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).executable =
    (b.acct i).executable
  span_valid : STACK_MEM_HI.toNat ≤ (b.dataPtr i.val).toNat ∧
    (b.dataPtr i.val).toNat + (b.acct i).data.size < 2 ^ 64

theorem SlotReadback.data_size_eq (h : SlotReadback b sPost i) :
    ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).data.size = (b.acct i).data.size := by
  rw [h.data_eq, readByteArray_size]

/-- Use `svm_codec S` to read any `svm_struct S` that fits inside the account. -/
theorem SlotReadback.readStruct (h : SlotReadback b sPost i)
    {α : Type} (codec : TypedStructCodec α) (hFit : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.readBytes ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).data =
      codec.read sPost (b.dataPtr i.val) := by
  rw [h.data_eq]
  apply codec.readBytes_eq ⟨h.span_valid.1, by have := h.span_valid.2; omega⟩
  intro off hOff
  exact byteArrayRead_readByteArray _ _ _ _ (by omega)

theorem SlotReadback.readStructAt (h : SlotReadback b sPost i)
    {α : Type} (codec : TypedStructCodec α) (off : Nat)
    (hFit : off + codec.size.toNat ≤ (b.acct i).data.size) :
    codec.readBytes
        (sliceBytes ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).data
          off codec.size.toNat) =
      codec.read sPost (b.dataPtr i.val + UInt64.ofNat off) := by
  have hEnd := h.span_valid.2
  have hPtr := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := off) (by omega)
  rw [h.data_eq]
  apply codec.readBytes_eq ⟨by rw [hPtr]; have := h.span_valid.1; omega, by rw [hPtr]; omega⟩
  intro j hj
  rw [byteArrayRead_sliceBytes _ _ _ _ hj, byteArrayRead_readByteArray _ _ _ _ (by omega)]
  congr 1
  apply UInt64.toNat_inj.mp
  rw [u64_add_ofNat_toNat_noWrap (by omega),
      u64_add_ofNat_toNat_noWrap (by rw [hPtr]; omega), hPtr]
  omega

theorem SlotReadback.readArray (h : SlotReadback b sPost i)
    {H E : Type} (layout : TypedStructArray H E)
    (hFit : layout.totalSize.toNat ≤ (b.acct i).data.size) :
    let data := ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).data
    layout.readHdrBytes data = layout.readHdr sPost (b.dataPtr i.val) ∧
    (∀ j : Nat, j < layout.count.toNat →
      layout.readSlotBytes data j = layout.readSlot sPost (b.dataPtr i.val) (UInt64.ofNat j)) := by
  dsimp only
  have hTotal := layout.totalSize_toNat
  refine ⟨h.readStruct layout.hdr (by omega), fun j hj => ?_⟩
  have hEnd := h.span_valid.2
  have hf := layout.frame_of_spanValid (base := b.dataPtr i.val)
    ⟨h.span_valid.1, by omega⟩
  have hjNat : (UInt64.ofNat j).toNat = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hj layout.count.toNat_lt)]
  have hStep := Nat.mul_le_mul_right layout.stride.toNat hj
  rw [show j.succ = j + 1 by rfl, Nat.add_mul, Nat.one_mul] at hStep
  have hOffset : layout.slotOffNat j + layout.elem.size.toNat ≤ (b.acct i).data.size := by
    unfold TypedStructArray.slotOffNat
    have := layout.hElemFit
    omega
  have hp : b.dataPtr i.val + UInt64.ofNat (layout.slotOffNat j) =
      layout.slotPtr (b.dataPtr i.val) (UInt64.ofNat j) := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by omega), TypedStructArray.slotPtr,
      hf.slotPtr_toNat (by rwa [hjNat]), hjNat]
    unfold TypedStructArray.slotOffNat
    omega
  simpa only [TypedStructArray.readSlotBytes, TypedStructArray.readSlot, hp]
    using h.readStructAt layout.elem (layout.slotOffNat j) hOffset

/-- Exact committed data and metadata from the two header fields determining owner and size. -/
theorem readback_of_fields (hw : WritableSlot b i)
    (hLamNz : sPost.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) ≠ 0)
    (hOwner : accOwner sPost (b.slotPtr i.val) = (b.acct i).owner)
    (hLen : (sPost.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size) :
    SlotReadback b sPost i := by
  have hCommit := commitTx_slot_live c metas signers sPost hw.2
    (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i hw.1) hLamNz
  have hAcct : (commitTx c metas signers sPost).acctOrEmpty (b.key i) =
      readChainAcctFromSlot sPost (b.key i) (b.slotPtr i.val) (b.acct i).executable := by
    unfold Chain.acctOrEmpty
    rw [hCommit]
    rfl
  refine ⟨hw, hCommit.trans (congrArg some hAcct.symm), ?_, ?_, ?_, ?_, data_span b hw.1⟩
  · rw [hAcct]
    change readByteArray sPost (b.dataPtr i.val) _ = _
    rw [hLen]
  · rw [hAcct]; exact hOwner
  · rw [hAcct]; rfl
  · rw [hAcct]; rfl

theorem header_span (b : TxSlotBundle c metas signers ix progId n)
    (hnd : b.nonDup i = true) : SpanValid (b.slotPtr i.val) 88 := by
  have h := b.slot_info hnd
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  exact ⟨Nat.le_trans hStack h.1, by rw [h88]; omega⟩

/-- Readback when the complete serialized header agrees with the pre-state. -/
theorem readback_of_header (hw : WritableSlot b i)
    (hLive : (b.acct i).lamports ≠ 0)
    (hHeader : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88) :
    SlotReadback b sPost i ∧
      ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).lamports = (b.acct i).lamports := by
  obtain ⟨_, hOwner, hLen, _, _⟩ := b.slot_hdr_info_of_unchanged hw.1 hHeader
  have hLenNat := congrArg UInt64.toNat hLen
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (slot_size_lt b i)] at hLenNat
  have hLamPost : sPost.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) = (b.acct i).lamports := by
    rw [← hHeader.readU64 (header_span b hw.1) (by decide)]
    exact (b.slot_info hw.1).2.2.2.2.2.1
  have hRead := readback_of_fields hw (hLamPost ▸ hLive) hOwner hLenNat
  refine ⟨hRead, ?_⟩
  rw [hRead.lamports_eq_read, hLamPost]

/-- The account-database frame for a successful commit. `readback` also supplies the
    original owner, executable bit and length for every committed dirty slot. -/
structure Frame (b : TxSlotBundle c metas signers ix progId n) (dirty : List (Fin n))
    (sPost : SvmState) : Prop where
  unchanged : ∀ key ∉ dirtyKeys b dirty, (commitTx c metas signers sPost).accts key = c.accts key
  readback : ∀ i ∈ dirty, SlotReadback b sPost i

theorem Frame.acct_unchanged (h : Frame b dirty sPost) {key : Pubkey}
    (hClean : key ∉ dirtyKeys b dirty) :
    (commitTx c metas signers sPost).acctOrEmpty key = c.acctOrEmpty key := by
  unfold Chain.acctOrEmpty
  rw [h.unchanged key hClean]

/-- For a canonical slot, clean slot membership implies clean key membership.
    For duplicate aliases, use `acct_unchanged` with a key-level premise. -/
theorem Frame.slot_unchanged (h : Frame b dirty sPost)
    (hnd : b.nonDup i = true) (hClean : i ∉ dirty) :
    (commitTx c metas signers sPost).acctOrEmpty (b.key i) = b.acct i := by
  apply h.acct_unchanged
  intro hMem
  obtain ⟨j, hj, hKey⟩ := List.mem_map.mp hMem
  exact b.key_ne (fun hEq : j = i => hClean (hEq ▸ hj)) (h.readback j hj).writable.1 hnd hKey

theorem Frame.metadata_unchanged (h : Frame b dirty sPost) (key : Pubkey) :
    let pre := c.acctOrEmpty key
    let post := (commitTx c metas signers sPost).acctOrEmpty key
    post.owner = pre.owner ∧ post.executable = pre.executable ∧ post.data.size = pre.data.size := by
  by_cases hMem : key ∈ dirtyKeys b dirty
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hMem
    have hRead := h.readback j hj
    exact ⟨hRead.owner_eq, hRead.executable_eq, hRead.data_size_eq⟩
  · dsimp only
    rw [h.acct_unchanged hMem]
    exact ⟨rfl, rfl, rfl⟩

/-- The commit frame when the handler writes only stack and dirty account data. -/
structure DataFrame (b : TxSlotBundle c metas signers ix progId n) (dirty : List (Fin n))
    (sPost : SvmState) : Prop extends Frame b dirty sPost where
  lamports_unchanged : ∀ key, ((commitTx c metas signers sPost).acctOrEmpty key).lamports =
    (c.acctOrEmpty key).lamports

theorem of_memStackOr {sPre : SvmState} (hPre : sPre.mem = b.sPre.mem)
    (hFrame : MemStackOr sPre sPost (dirtyData b dirty))
    (hw : ∀ j ∈ dirty, WritableSlot b j) (hAbsent : CoversAbsentWritable b dirty)
    (hDirtyLive : ∀ j ∈ dirty, (b.acct j).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0) :
    DataFrame b dirty sPost := by
  have hMem : MemStackOr b.sPre sPost (dirtyData b dirty) := by
    intro x hx
    rw [← hPre]
    exact hFrame x hx
  have hRead := fun j hj => readback_of_header (hw j hj) (hDirtyLive j hj)
    (b.hdr_unchanged_of_inDirtyDataSlots hMem (hw j hj).1)
  have frame : Frame b dirty sPost :=
    ⟨fun _ hClean => accts_unchanged_of_memStackOr hPre
      (hFrame.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) hAbsent hClean (hLive _),
      fun j hj => (hRead j hj).1⟩
  refine ⟨frame, fun key => ?_⟩
  by_cases hk : key ∈ dirtyKeys b dirty
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    exact (hRead j hj).2
  · rw [frame.acct_unchanged hk]

/-- Lift a successful CPI-free handler's memory spec into exact database readbacks.
    The memory spec can be instantiated with either serialized CPI handler. -/
theorem handler_lift_cpiFree {handler : SolanaM Unit} {sPre : SvmState}
    (hPre : sPre.mem = b.sPre.mem)
    (spec : ∀ s, handler sPre = .ok () s → MemStackOr sPre s (dirtyData b dirty))
    (hRun : handler sPre = .ok () sPost)
    (hw : ∀ j ∈ dirty, WritableSlot b j) (hAbsent : CoversAbsentWritable b dirty)
    (hDirtyLive : ∀ j ∈ dirty, (b.acct j).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0) :
    DataFrame b dirty sPost :=
  of_memStackOr hPre (spec sPost hRun) hw hAbsent hDirtyLive hLive


theorem dirtyData_from_serialized {sPre s : SvmState} (hPre : sPre.mem = b.sPre.mem)
    (h : MemStackOr sPre s (dirtyData b dirty)) : MemStackOr b.sPre s (dirtyData b dirty) :=
  fun x hx => (h x hx).trans (congrFun hPre x)

theorem header_not_dirtyData (hnd : b.nonDup i = true) {x : Ptr}
    (hx : inSpan (b.slotPtr i.val) 88 x) : ¬ dirtyData b dirty x := by
  rintro ⟨j, _, hj, hIn⟩
  have hJ := (b.slot_info hj).2.1
  have hPtr : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have h88 : (88 : UInt64).toNat = 88 := rfl
  unfold inSpan at hx
  unfold inSpanNat at hIn
  rw [hPtr] at hIn
  by_cases hEq : i = j
  · subst j; omega
  · rcases slotDisjoint hEq hnd hj with h | h <;> omega


/-- Reuse a CPI-free spec proved under the default handler for an execution with an
    arbitrary serialized CPI handler. -/
theorem handler_lift_cpiFree_withCpi {handler : SolanaM Unit} {hCpi : VerifyCpiHandler}
    (hFree : CpiHandlerFree handler)
    (spec : ∀ s, handler b.sPre = .ok () s → MemStackOr b.sPre s (dirtyData b dirty))
    (hRun : handler (b.sPreCpi hCpi) = .ok () sPost)
    (hw : ∀ j ∈ dirty, WritableSlot b j) (hAbsent : CoversAbsentWritable b dirty)
    (hDirtyLive : ∀ j ∈ dirty, (b.acct j).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0) :
    DataFrame b dirty sPost := by
  have hRunDefault := hFree defaultCpiHandler (b.sPreCpi hCpi) sPost () hRun
  have hDefault : { b.sPreCpi hCpi with cpiHandler := defaultCpiHandler } = b.sPre :=
    serializeTxWithCpi_default c metas signers ix progId
  rw [hDefault] at hRunDefault
  have hMem := spec _ hRunDefault
  exact of_memStackOr rfl (fun x hx => hMem x hx) hw hAbsent hDirtyLive hLive

namespace AgaveConstructiveStep

/-- Build a full serialized bundle for distinct transaction keys. Use
    `TxSlotBundle.validInput` and `slotDisjoint hNe rfl rfl` on the resulting bundle. -/
def ofBounds (hBounds : AgaveTxBounds c metas signers ix) (hKeys : (metas.map TxAccMeta.key).Nodup) :
    TxSlotBundle c metas signers ix progId metas.length where
  hB := hBounds
  hLen := Nat.le_refl _
  hNonDup j _ := ChainLiveness.txAccSpecs_all_nonDup_of_nodup c metas signers hKeys j.val j.isLt

/-- Obtain bounds and the canonical slots directly from the chain and transaction size limits. -/
def ofChainDataBounded (hData : ChainDataBounded c) (hCount : metas.length ≤ MAX_TX_ACCOUNTS)
    (hSize : ix.size ≤ PACKET_DATA_SIZE) (hKeys : (metas.map TxAccMeta.key).Nodup) :
    TxSlotBundle c metas signers ix progId metas.length :=
  ofBounds (ChainLiveness.agaveTxBounds_of_chainDataBounded c metas signers ix hData hCount hSize) hKeys

variable {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
  {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop} {matcherIxGuard : ByteArray → Prop}

/-- A successful invocation of the actual entrypoint gives a target step to its commit. -/
theorem target_of_ok (b : TxSlotBundle c metas signers ix progId n)
    (hSign : ∀ key ∈ signers, allowedSigners key ∧ ¬ isOffCurve key)
    (hRun : prog ACC_MEM_LO b.sPre = .ok () sPost) :
    ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard c (commitTx c metas signers sPost) signers := by
  have hStep := ProgramAgaveStep.targetTx (progId := progId) (prog := prog)
    (isOffCurve := isOffCurve) (isProgPda := isProgPda) (allowedSigners := allowedSigners)
    (allowedInboundPdas := allowedInboundPdas) (matcherIxGuard := matcherIxGuard)
    c metas signers ix b.hB hSign
  rw [executeChainTxnWithCpi_default,
    ChainLiveness.executeChainTxn_of_ok c progId prog metas signers ix hRun] at hStep
  exact hStep

/-- Build the target step and obtain its dirty-slot readbacks in the same application. -/
theorem target_of_ok_with_frame (b : TxSlotBundle c metas signers ix progId n)
    (hSign : ∀ key ∈ signers, allowedSigners key ∧ ¬ isOffCurve key)
    (hRun : prog ACC_MEM_LO b.sPre = .ok () sPost)
    (hFrame : MemStackOr b.sPre sPost (dirtyData b dirty))
    (hw : ∀ j ∈ dirty, WritableSlot b j) (hAbsent : CoversAbsentWritable b dirty)
    (hDirtyLive : ∀ j ∈ dirty, (b.acct j).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable metas key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0) :
    ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard c (commitTx c metas signers sPost) signers ∧ DataFrame b dirty sPost :=
  ⟨target_of_ok b hSign hRun, of_memStackOr rfl hFrame hw hAbsent hDirtyLive hLive⟩

end AgaveConstructiveStep

/-- Preserve data bounds for the next constructive step, including materialized
    writable accounts whose original default data was empty. -/
theorem Frame.chainDataBounded (h : Frame b dirty sPost) (hData : ChainDataBounded c) :
    ChainDataBounded (commitTx c metas signers sPost) := by
  intro key a ha
  have hSize := (h.metadata_unchanged key).2.2
  unfold Chain.acctOrEmpty at hSize
  rw [ha] at hSize
  change a.data.size = _ at hSize
  rw [hSize]
  cases hOld : c.accts key with
  | none => exact Nat.zero_le _
  | some old => exact hData key old hOld

end LeanSVM.Verify.TxCommitFrame
