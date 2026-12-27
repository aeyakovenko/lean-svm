import LeanSVM.Verify.PassedWalkMem
import LeanSVM.Verify.CpiCallerFrame
import LeanSVM.Verify.TransactionDsl

/-!
# Memory of a loop that writes one account (lean-svm#188)

`Stepped` is what a step of the loop does to memory. The rest says what stays: the other accounts, the instruction data,
and what the accounts on the chain are afterwards.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.StepHandler
open LeanSVM LeanSVM.Verify LeanSVM.Verify.PassedWalk LeanSVM.Verify.HandlerContract
  LeanSVM.Verify.ConstructiveChainAuto

/-- From `s` to `s'` the bytes at `base` went from `old` to `new`. Nothing else changed but the stack, and no call was
made. -/
structure Stepped (base : Ptr) (old new : ByteArray) (s s' : SvmState) : Prop where
  size : new.size = old.size
  holds : new = readByteArray s' base new.size
  rest : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → ¬ inSpanNat base old.size a → s'.mem a = s.mem a
  calls : s'.cpiCalls = s.cpiCalls

/-! ## Memory -/

section memory
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {b : TxSlotBundle c ms sg ix pid ms.length} {D : Fin ms.length → ByteArray} {s t : SvmState}

/-- Account data ends before the instruction data. -/
theorem data_before_ix {j : Fin ms.length} (full : b.nonDup j = true) :
    (b.dataPtr j).toNat + (b.acct j).data.size ≤ (TxBuilderAuto.ixSlice b).ptr.toNat := by
  have valid := b.validInput
  have inside : j.val < b.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact j.isLt
  have at_ : (b.slotPtr j).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs j.val :=
    valid.accPtr_toNat (Nat.le_of_lt inside)
  have after : (afterAccsPtr ACC_MEM_LO b.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
    valid.accPtr_toNat (Nat.le_refl _)
  have stride := accOffsetNat_add_stride_le_total inside
  have length : ((b.specs[j.val]'inside).dataLen).toNat = (b.acct j).data.size := by
    have fields := txAccSpecs_nonDup_fields c ms sg j.isLt (b.hNonDup j full)
    have limit : (c.acctOrEmpty ms[j.val].key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
      b.hB.2.1 (b.accMeta j) (List.getElem_mem j.isLt)
    change ((txAccSpecs c ms sg)[j.val]'_).dataLen.toNat = (c.acctOrEmpty ms[j.val].key).data.size
    refine (congrArg UInt64.toNat fields.2.2.2.2.2.2).trans ?_
    have round : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have room : 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat + 8 ≤
      (b.specs[j.val]'inside).stride.toNat :=
    length ▸ CpiCallerFrame.nonDup_stride_ge valid inside (b.hNonDup j full)
  have noWrap : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 := b.hB.2.2
  have data : (b.dataPtr j).toNat = (b.slotPtr j).toNat + 88 :=
    u64_add_toNat_noWrap (by
      have := (b.slot_info full).2.1
      change (b.slotPtr j.val).toNat + 88 < 2 ^ 64
      omega)
  have ptr : (TxBuilderAuto.ixSlice b).ptr.toNat = (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 := by
    change (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat = _
    exact u64_add_toNat_noWrap (by
      rw [after]
      change _ + 8 < 2 ^ 64
      omega)
  omega

/-- The instruction data stay as they were serialized. -/
theorem ix_holds (m : Mem b D s) : ix = readByteArray s (TxBuilderAuto.ixSlice b).ptr ix.size := by
  have valid : SpanValid (TxBuilderAuto.ixSlice b).ptr ((TxBuilderAuto.ixSlice b).len) := b.ixSpanValid
  have size : (TxBuilderAuto.ixSlice b).len.toNat = ix.size := b.ixSlice_len_toNat
  refine byteArray_ext_of_read_eq (readByteArray_size ..).symm fun k lt => ?_
  rw [byteArrayRead_readByteArray _ _ _ _ lt]
  have byte := TxBuilderAuto.readIxByte b k lt
  have at_ : ((TxBuilderAuto.ixSlice b).ptr + UInt64.ofNat k).toNat = (TxBuilderAuto.ixSlice b).ptr.toNat + k :=
    u64_add_ofNat_toNat_noWrap (by
      have := valid.2
      omega)
  have above : STACK_MEM_HI.toNat ≤ (TxBuilderAuto.ixSlice b).ptr.toNat := (stackHi_le_of_accLo valid.1)
  refine byte.symm.trans (m.rest _ fun h => ?_).symm
  rcases h with below | ⟨j, full, inside⟩
  · omega
  · unfold inSpanNat at inside
    have := data_before_ix full
    omega

theorem ix_room : (TxBuilderAuto.ixSlice b).ptr.toNat + ix.size ≤ 2 ^ 64 := by
  have valid : SpanValid (TxBuilderAuto.ixSlice b).ptr ((TxBuilderAuto.ixSlice b).len) := b.ixSpanValid
  have size : (TxBuilderAuto.ixSlice b).len.toNat = ix.size := b.ixSlice_len_toNat
  have := valid.2
  omega

/-- A step in one account's data. -/
theorem Mem.stepped (m : Mem b D s) {j : Fin ms.length} (full : b.nonDup j = true) {new : ByteArray}
    (step : Stepped (b.dataPtr j) (D j) new s t) : Mem b (fun i => if i = j then new else D i) t := by
  have bounds := data_bounds full
  refine ⟨fun i => ?_, fun i fi => ?_, fun x hx => ?_⟩
  · split
    · next same => rw [step.size, m.size, same]
    · exact m.size i
  · split
    · next same =>
      subst same
      have size : new.size = (b.acct i).data.size := step.size.trans (m.size i)
      rw [← size]
      exact step.holds.symm
    · next other =>
      rw [← m.data i fi]
      have at_i := data_bounds fi
      refine byteArray_ext_of_read_eq (by simp only [readByteArray_size]) fun k lt => ?_
      rw [readByteArray_size] at lt
      rw [byteArrayRead_readByteArray _ _ _ _ lt, byteArrayRead_readByteArray _ _ _ _ lt]
      have at_k : (b.dataPtr i + UInt64.ofNat k).toNat = (b.dataPtr i).toNat + k :=
        u64_add_ofNat_toNat_noWrap (by omega)
      refine step.rest _ (by omega) fun inside => ?_
      have apart := b.disj_data other fi full
      have small (l : Fin ms.length) (nd : b.nonDup l = true) :
          (UInt64.ofNat (b.acct l).data.size + ABI.maxPermittedDataIncrease).toNat =
            (b.acct l).data.size + ABI.maxPermittedDataIncrease.toNat := by
        have lim := (b.slot_info nd).2.1
        change (b.slotPtr l.val).toNat + 88 + (b.acct l).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at lim
        rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega
      unfold spansDisjoint at apart
      rw [small i fi, small j full] at apart
      unfold inSpanNat at inside
      rw [m.size] at inside
      change (b.dataPtr i).toNat + _ ≤ (b.dataPtr j).toNat ∨ (b.dataPtr j).toNat + _ ≤ (b.dataPtr i).toNat at apart
      omega
  · have above : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (.inl h)
    refine (step.rest x above fun inside => hx (.inr ⟨j, full, ?_⟩)).trans (m.rest x hx)
    rwa [m.size] at inside

theorem acct_key (c : Chain) (k : Pubkey) : (c.acctOrEmpty k).key = k := by
  unfold Chain.acctOrEmpty
  cases found : c.accts k with
  | none => rfl
  | some a => exact c.keysConsistent k a found

theorem rebuilt (a : ChainAcct) (k : Pubkey) (same : a.key = k) (data : ByteArray) :
    ({ key := k, owner := a.owner, lamports := a.lamports, data := data, executable := a.executable } : ChainAcct) =
      { a with data := data } := by
  subst same
  rfl

/-- The accounts on the chain, from the memory. -/
theorem encodes_mem (m : Mem b D s) (all : ∀ i : Fin ms.length,
      ((txAccSpecs c ms sg)[i.val]'((txAccSpecs_length c ms sg).symm ▸ i.isLt)).isDup = false → b.nonDup i = true)
    {j : Fin ms.length} (full : b.nonDup j = true) (others : ∀ i, i ≠ j → D i = (b.acct i).data) :
    Contract.Encodes c ⟨pid, ms, sg⟩
      (fun k => if k = b.key j then { c.acctOrEmpty k with data := D j } else c.acctOrEmpty k) s := by
  intro i hi key writable nd
  have nodup : b.nonDup ⟨i, hi⟩ = true := all ⟨i, hi⟩ nd
  have info := b.slot_info nodup
  have span := header_span (b := b) nodup
  have apart := header_apart (b := b) nodup
  have off : ∀ (o w : UInt64), o.toNat + w.toNat ≤ 88 → ∀ x, inSpan (b.slotPtr i + o) w x →
      ¬ DataRegion b x := by
    intro o w fits x inside
    have lim : (b.slotPtr i).toNat + 88 < 2 ^ 64 := by
      have := (b.slot_info nodup).2.1
      change (b.slotPtr i).toNat + 88 + (b.acct ⟨i, hi⟩).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at this
      omega
    have at_ : (b.slotPtr i + o).toNat = (b.slotPtr i).toNat + o.toNat :=
      u64_add_toNat_noWrap (by omega)
    unfold inSpan at inside
    have ap := apart x
    change (b.slotPtr i).toNat ≤ x.toNat → x.toNat < (b.slotPtr i).toNat + 88 → ¬ DataRegion b x at ap
    exact ap (by omega) (by omega)
  have owner : readPubkey s (AccountView.ownerPtr (b.slotPtr i)) = (b.acct ⟨i, hi⟩).owner := by
    rw [← info.2.2.2.2.1]
    exact m.rest.readPubkey_outside span (by decide) (off _ 32 (by decide))
  have lamports : s.readU64 (b.slotPtr i + ABI.accLamportsOffset) = (b.acct ⟨i, hi⟩).lamports := by
    rw [← info.2.2.2.2.2.1]
    exact m.rest.readU64_outside span (by decide) (off _ 8 (by decide))
  have length : s.readU64 (b.slotPtr i + ABI.accDataLenOffset) = UInt64.ofNat (b.acct ⟨i, hi⟩).data.size := by
    rw [← info.2.2.2.2.2.2.1]
    exact m.rest.readU64_outside span (by decide) (off _ 8 (by decide))
  have small : (UInt64.ofNat (b.acct ⟨i, hi⟩).data.size).toNat = (b.acct ⟨i, hi⟩).data.size := by
    have := info.2.1
    exact UInt64.toNat_ofNat_of_lt' (by change _ < 2 ^ 64; omega)
  have data : readByteArray s (b.dataPtr i) (b.acct ⟨i, hi⟩).data.size = D ⟨i, hi⟩ := m.data ⟨i, hi⟩ nodup
  have whole : ∀ exec, readChainAcctFromSlot s key (b.slotPtr i) exec =
      { key := key, owner := (b.acct ⟨i, hi⟩).owner, lamports := (b.acct ⟨i, hi⟩).lamports, data := D ⟨i, hi⟩,
        executable := exec } := by
    intro exec
    unfold readChainAcctFromSlot
    rw [owner, lamports, length, small]
    exact congrArg (fun d =>
      ({ key := key, owner := _, lamports := _, data := d, executable := exec } : ChainAcct)) data
  change readChainAcctFromSlot s key (b.slotPtr i) _ = _
  rw [whole]
  have acct : b.acct ⟨i, hi⟩ = c.acctOrEmpty key := rfl
  rw [acct]
  dsimp only
  by_cases same : key = b.key j
  · have index : (⟨i, hi⟩ : Fin ms.length) = j :=
      Fin.ext (txAccSpecs_nonDup_unique c ms sg hi j.isLt nd (b.hNonDup j full) same)
    rw [ite_eq_left same, index]
    exact rebuilt _ _ (acct_key c key) _
  · have other : (⟨i, hi⟩ : Fin ms.length) ≠ j := fun h => same (by rw [← h]; rfl)
    rw [ite_eq_right same, others _ other, acct]
    exact rebuilt _ _ (acct_key c key) _

end memory

end LeanSVM.Verify.StepHandler
