import LeanSVM.Verify.StepSound
import LeanSVM.Verify.TypedIx
import LeanSVM.Verify.ConstructiveChainAutoCore
import LeanSVM.Verify.CpiCallerFrame

/-! # `Rel` holds when the program starts -/
set_option autoImplicit false

namespace LeanSVM.Verify.StepSpike

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query TxForward HandlerContract ConstructiveChainAuto FrameAuto CpiCallerFrame TxCommitFrame

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {ι : Type} {l : Nat}

/-- A serialized account ends before the instruction data. -/
theorem slot_end_le (b : TxSlotBundle c ms sg ix pid ms.length) (j : Fin ms.length) (nd : b.nonDup j = true) :
    (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs := by
  have hj : j.val < b.specs.length := by rw [TxSlotBundle.specs, txAccSpecs_length]; exact j.isLt
  have total := accOffsetNat_add_stride_le_total (accs := b.specs) (k := j.val) hj
  have at_ := b.validInput.accPtr_toNat (k := j.val) (Nat.le_of_lt hj)
  have dup := b.hNonDup j nd
  have fields := txAccSpecs_nonDup_fields c ms sg j.isLt dup
  have small : (b.acct j).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta j) (List.getElem_mem j.isLt)
  have r : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have nat : (b.acct j).data.size.toUInt64.toNat = (b.acct j).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have stride : (b.specs[j.val]'hj).stride =
      UInt64.ofNat (b.acct j).data.size + ABI.accStrideRoundAdd &&& ABI.align8Mask := by
    have len : (b.specs[j.val]'hj).dataLen = UInt64.ofNat (b.acct j).data.size := fields.2.2.2.2.2.2
    rw [← len]
    unfold SerializedAccSpec.stride
    change (if ((txAccSpecs c ms sg)[j.val]'hj).isDup then _ else _) = _
    exact if_neg (by intro h; exact Bool.noConfusion (dup.symm.trans h))
  have bound := (accStride_bounds (b.acct j).data.size.toUInt64 (by rw [nat]; exact small)).1
  rw [nat] at bound
  change 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat + 8 ≤
    (UInt64.ofNat (b.acct j).data.size + ABI.accStrideRoundAdd &&& ABI.align8Mask).toNat at bound
  rw [stride] at total
  change (accPtr ACC_MEM_LO b.specs j.val).toNat + _ + _ + _ ≤ _
  rw [at_]
  omega

/-- The serializer's layout: distinct named accounts, at any stack pointer. -/
theorem Rel.entry (S : LocalTxSetup c ms sg ix pid) (index : ι → Fin ms.length)
    (distinct : ∀ i j, i ≠ j → index i ≠ index j) (sp : UInt64) (len : l ≤ ix.size) :
    Rel l ((cursor S index)) (inputs c ms sg ix pid index) { S.slots.sPre with stackSp := sp } := by
  refine ⟨decode S index sp len, ?_, len, rfl⟩
  have b := S.slots
  have nd : ∀ i : ι, S.slots.nonDup (index i) = true := fun _ => S.nonDup _
  have size : ∀ i, (S.slots.acct (index i)).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := fun i =>
    S.slots.hB.2.1 (S.slots.accMeta (index i)) (List.getElem_mem (index i).isLt)
  have round : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have room : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have fits := fun i => (S.slots.slot_info (nd i)).2.1
  have endsAt := fun i => slot_end_le S.slots (index i) (nd i)
  have data : ∀ i, (AccountView.dataPtr (S.slots.slotPtr (index i).val)).toNat =
      (S.slots.slotPtr (index i).val).toNat + 88 := fun i => by
    have := fits i
    exact dataPtr_toNat_of_lt (by omega)
  have apartSlots : ∀ i j, i ≠ j →
      Sep (S.slots.slotPtr (index i).val).toNat (88 + (S.slots.acct (index i)).data.size)
        (S.slots.slotPtr (index j).val).toNat (88 + (S.slots.acct (index j)).data.size) := by
    intro i j ne
    have h := S.slotDisjoint (distinct i j ne)
    unfold SlotDisjoint at h
    unfold Sep
    omega
  have total : ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 + ix.size + 32 < 2 ^ 64 := S.slots.hB.2.2
  have ixAt : (TxBuilderAuto.ixSlice S.slots).ptr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 := by
    have e8 : (8 : UInt64).toNat = 8 := rfl
    have after := afterAccsPtr_toNat S.slots.validInput
    change (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat = _
    rw [u64_add_toNat_noWrap (by rw [after, e8]; omega), after, e8]
  have pidAt : S.slots.progIdPtr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs + 8 + ix.size := by
    have e : (TxBuilderAuto.ixSlice S.slots).ptr + UInt64.ofNat ix.size = S.slots.progIdPtr := rfl
    rw [← e, u64_add_ofNat_toNat_noWrap (by rw [ixAt]; omega), ixAt]
  refine ⟨fun i => (S.slots.slot_spanValid (nd i)).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change (S.slots.acct (index i)).data.size < 2 ^ 64
    have := size i; omega
  · intro i j
    change Sep (AccountView.dataPtr (S.slots.slotPtr (index i).val)).toNat (S.slots.acct (index i)).data.size
      (S.slots.slotPtr (index j).val).toNat 88
    rw [data]
    by_cases h : i = j
    · subst h; unfold Sep; omega
    · have := apartSlots i j h
      unfold Sep at this ⊢; omega
  · intro j
    change (S.slots.slotPtr (index j).val).toNat + 88 < 2 ^ 64
    have := fits j; omega
  · intro i j ne
    change Sep (AccountView.dataPtr (S.slots.slotPtr (index i).val)).toNat (S.slots.acct (index i)).data.size
      (AccountView.dataPtr (S.slots.slotPtr (index j).val)).toNat (S.slots.acct (index j)).data.size
    rw [data, data]
    have := apartSlots i j ne
    unfold Sep at this ⊢; omega
  · intro i
    change Sep (AccountView.dataPtr (S.slots.slotPtr (index i).val)).toNat (S.slots.acct (index i)).data.size
      S.slots.progIdPtr.toNat 32
    rw [data, pidAt]
    have := endsAt i
    unfold Sep; omega
  · change S.slots.progIdPtr.toNat + 32 < 2 ^ 64
    rw [pidAt]; omega
  · intro i
    change Sep (AccountView.dataPtr (S.slots.slotPtr (index i).val)).toNat (S.slots.acct (index i)).data.size
      (TxBuilderAuto.ixSlice S.slots).ptr.toNat ix.size
    rw [data, ixAt]
    have := endsAt i
    unfold Sep; omega
  · change (TxBuilderAuto.ixSlice S.slots).ptr.toNat + ix.size < 2 ^ 64
    rw [ixAt]; omega

end LeanSVM.Verify.StepSpike
