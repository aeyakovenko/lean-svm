import LeanSVM.Verify.EndAcceptedCall
import LeanSVM.Verify.PassedCall
import LeanSVM.Verify.PassedWalkMem

/-!
# Instructions of a `Handler` are `EndAccepted` (lean-svm#180, #209)

A handler's own writes go to data bytes only, so the owner and length of every account stay as the transaction gave
them.
-/
set_option autoImplicit false

namespace LeanSVM.Verify

open LeanSVM LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.Query

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {b : TxSlotBundle c ms sg ix pid ms.length} {dirty : List (Fin ms.length)}

/-- While the 88 bytes before an account's data are as the transaction gave them, so are its address, owner and
length. -/
private theorem header_as_given {t : SvmState} (J : Fin ms.length) (nd : (PassedCall.every b).nonDup J = true)
    (kept : ∀ x : Ptr, (b.slotPtr J.val).toNat ≤ x.toNat → x.toNat < (b.slotPtr J.val).toNat + 88 →
      t.mem x = b.sPre.mem x) :
    readPubkey t (AccountView.keyPtr (b.slotPtr J.val)) = b.key J ∧
      readPubkey t (AccountView.ownerPtr (b.slotPtr J.val)) = (b.acct J).owner ∧
      (t.readU64 (b.slotPtr J.val + ABI.accDataLenOffset)).toNat = (b.acct J).data.size := by
  have header : AccMemUnchanged (PassedCall.every b).sPre t ((PassedCall.every b).slotPtr J.val) 88 := fun x hx => by
    have eightyEight : (88 : UInt64).toNat = 88 := rfl
    unfold inSpan at hx
    rw [eightyEight] at hx
    exact (kept x hx.1 hx.2).symm
  obtain ⟨key, owner, length, -⟩ := (PassedCall.every b).slot_hdr_info_of_unchanged (i := J) nd header
  have size : (b.acct J).data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (b.hB.2.1 (b.accMeta J) (List.getElem_mem J.isLt))
  refine ⟨key, owner, ?_⟩
  show (t.readU64 ((PassedCall.every b).slotPtr J.val + ABI.accDataLenOffset)).toNat = _
  rw [length, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt size

/-- A frame of the handlers that write to accounts leaves the record of every account alone. -/
private theorem header_of_data_writes {t : SvmState} (frame : MemStackOr b.sPre t (dirtyData b dirty))
    (J : Fin ms.length) (nd : (PassedCall.every b).nonDup J = true) (x : Ptr) (lo : (b.slotPtr J.val).toNat ≤ x.toNat)
    (hi : x.toNat < (b.slotPtr J.val).toNat + 88) : t.mem x = b.sPre.mem x := by
  have specLt : J.val < b.specs.length := by rw [TxSlotBundle.specs, txAccSpecs_length]; exact J.isLt
  have valid := b.validInput.slotsValid J.val specLt
  have big : 88 ≤ ((b.specs[J.val]'specLt).stride).toNat := by
    have whole : (b.specs[J.val]'specLt).isDup = false := (PassedCall.every b).hNonDup J nd
    unfold ValidAccSlot at valid
    simp only [whole, Bool.false_eq_true, ite_false] at valid
    have := accStride_bounds (b.specs[J.val]'specLt).dataLen valid.2.2.2.2.2.2.2.2
    unfold SerializedAccSpec.stride
    simp only [whole, Bool.false_eq_true, ite_false]
    omega
  exact PassedCall.header_kept frame J.isLt x lo hi (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left big _))

theorem SlotsHeld.of_data_writes {t : SvmState} (frame : MemStackOr b.sPre t (dirtyData b dirty)) :
    SlotsHeld b t := fun J nd =>
  have ⟨key, _, length⟩ := header_as_given J nd (header_of_data_writes frame J nd)
  ⟨key, length ▸ Nat.le_add_right _ _⟩

/-- Writes to the stack and to account data, and no call. -/
theorem Synced.of_data_writes {t : SvmState} (frame : MemStackOr b.sPre t (dirtyData b dirty))
    (none : t.cpiCalls = []) : Synced c ms sg t := by
  refine Synced.of_no_call none fun slot listed first => ?_
  obtain ⟨J, nd, meta_, at_⟩ := slot_of_first_mention b listed first
  rw [meta_, at_]
  exact (header_as_given J nd (header_of_data_writes frame J nd)).2

/-- Writes to the stack and to the data of any account, and no call. -/
theorem Synced.of_data_region {t : SvmState} (frame : MemStackOr b.sPre t (PassedWalk.DataRegion b))
    (all : ∀ J : Fin ms.length, (PassedCall.every b).nonDup J = true → b.nonDup J = true)
    (none : t.cpiCalls = []) : Synced c ms sg t := by
  refine Synced.of_no_call none fun slot listed first => ?_
  obtain ⟨J, nd, meta_, at_⟩ := slot_of_first_mention b listed first
  rw [meta_, at_]
  refine (header_as_given J nd fun x lo hi => frame x fun inside => ?_).2
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have above := ((PassedCall.every b).slot_info nd).1
  change ACC_MEM_LO.toNat ≤ (b.slotPtr J.val).toNat at above
  rcases inside with low | data
  · omega
  · exact PassedWalk.header_apart (all J nd) x lo hi data

end LeanSVM.Verify
