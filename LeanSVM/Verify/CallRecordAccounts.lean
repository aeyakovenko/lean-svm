import LeanSVM.Verify.CallRecord

/-!
# The record of a declared call, with the addresses that the instruction gave (`lean-svm#196`)

`call_of_invoke` for any signer and stack position, `call_of_after` for `BoundCpiSpecExt.toAfter` right after the clock.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CallRecord

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslCpiBind LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.MathSpecs

variable {ι : Type} {target : TargetKey ι} {reserve ixReserve : UInt64}
  {ix : IxBytes} {entries : BoundEntries ι} {signer : Option (CallSigner ι)} {err : UInt64}

/-- The call that `invokeBoundExt` made for a handler, on the accounts of the instruction. `mid` is the state in which
    the handler makes its call: `same` says that so far it wrote only account data and stack. The program, the
    accounts and the data of the recorded call are the declared ones, with the addresses that the instruction gave. -/
theorem call_of_invoke {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ixd : ByteArray} {pid : Pubkey}
    {progSlot : ι} {b : TxSlotBundle c ms sg ixd pid ms.length} {idx : ι → Fin ms.length}
    {dirty : List (Fin ms.length)} {mid post : SvmState} (full : ∀ i, b.nonDup (idx i) = true)
    (ixAligned : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve) (ixFits : ix.byteLen ≤ ixReserve.toNat)
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fits : 40 + 72 * entries.list.length ≤ reserve.toNat)
    (room : STACK_MEM_LO.toNat + ixReserve.toNat + (CallSigner.optReserve signer).toNat + reserve.toNat ≤
      mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (same : MemStackOr b.sPre mid (TxCommitFrame.dirtyData b dirty))
    (run : invokeBoundExt target reserve ixReserve ((Query.slotCursor b idx).slot progSlot) ix entries signer
      (Query.slotCursor b idx) err mid = .ok () post) :
    ∃ made : CpiCall, post.cpiCalls = mid.cpiCalls ++ [made] ∧
      made.Is (b.key (idx progSlot)) (entries.list.map fun e => (b.key (idx e.1), e.2)) ix.toBytes := by
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have key (i : ι) : accKey mid (b.slotPtr (idx i).val) = b.key (idx i) :=
    (b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots same (full i))).1
  have at_ (i : ι) : ACC_MEM_LO.toNat ≤ (b.slotPtr (idx i).val).toNat ∧
      (b.slotPtr (idx i).val).toNat + 88 < 2 ^ 64 := by
    have info := b.slot_info (full i)
    exact ⟨info.1, by omega⟩
  have program := at_ progSlot
  have keyAt : (AccountView.keyPtr (b.slotPtr (idx progSlot).val)).toNat =
      (b.slotPtr (idx progSlot).val).toNat + 8 := keyPtr_toNat_of_lt (by omega)
  obtain ⟨made, grown, is⟩ := call_recorded (s := mid) ixAligned ixFits aligned fits room
    (fun e _ => ⟨(at_ e.1).1, Nat.le_of_lt (at_ e.1).2⟩) (by
      change mid.stackSp.toNat ≤ (AccountView.keyPtr (b.slotPtr (idx progSlot).val)).toNat ∧
        (AccountView.keyPtr (b.slotPtr (idx progSlot).val)).toNat + 32 ≤ 2 ^ 64
      omega) run
  refine ⟨made, grown, ?_⟩
  have named : (entries.list.map fun e => (accKey mid ((Query.slotCursor b idx).slot e.1), e.2)) =
      entries.list.map fun e => (b.key (idx e.1), e.2) :=
    List.map_congr_left fun e _ => congrArg (·, e.2) (key e.1)
  rw [← program_wanted run, named] at is
  exact key progSlot ▸ is

/-- The call of a DSL handler that ends in `spec.toAfter`, on the accounts of the instruction. `mid` is the state in
    which the handler makes its call: `same` says that so far it wrote only account data and stack, and `low` that it
    used 40 bytes of stack (the clock). The program, the accounts and the data of the recorded call are then the
    ones `spec` names, with the addresses that the instruction gave. -/
theorem call_of_after {α β : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ixd : ByteArray}
    {pid : Pubkey} {spec : BoundCpiSpecExt ι α β} {a : α} {slot : UInt64} {r : β}
    {b : TxSlotBundle c ms sg ixd pid ms.length} {idx : ι → Fin ms.length} {dirty : List (Fin ms.length)}
    {mid post : SvmState} (full : ∀ i, b.nonDup (idx i) = true)
    (ixAligned : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve)
    (ixFits : (spec.data a slot r).byteLen ≤ spec.ixReserve.toNat)
    (aligned : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve)
    (fits : 40 + 72 * (spec.entries a slot r).list.length ≤ spec.reserve.toNat)
    (room : STACK_MEM_LO.toNat + spec.ixReserve.toNat + (PdaSpecN.optReserve (spec.signer a slot r)).toNat +
      spec.reserve.toNat ≤ (STACK_MEM_HI - 40).toNat)
    (same : MemStackOr b.sPre mid (TxCommitFrame.dirtyData b dirty)) (low : mid.stackSp = STACK_MEM_HI - 40)
    (run : spec.toAfter a slot r (Query.slotCursor b idx) mid = .ok () post) (plain : spec.passed = none := by rfl) :
    ∃ made : CpiCall, post.cpiCalls = mid.cpiCalls ++ [made] ∧
      made.Is (b.key (idx spec.progSlot)) ((spec.entries a slot r).list.map fun e => (b.key (idx e.1), e.2))
        (spec.data a slot r).toBytes := by
  simp only [BoundCpiSpecExt.toAfter, plain] at run
  refine call_of_invoke full ixAligned ixFits aligned fits ?_ same run
  rw [low, CallSigner.optReserve_ofSeeds]
  exact ⟨room, by decide⟩

end LeanSVM.Verify.CallRecord
