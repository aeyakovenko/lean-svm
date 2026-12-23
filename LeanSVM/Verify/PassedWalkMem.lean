import LeanSVM.Verify.PassedWalkTable
import LeanSVM.Verify.DslCreateRecordChain
import LeanSVM.Verify.TxForward

/-! The memory while a passed walk writes: the data of each serialized account is given by a list of bytes, and
everything else outside the stack is as the runtime serialized it. -/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract ConstructiveChainAuto
  LeanSVM.Verify.DslLifecycle

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {b : TxSlotBundle c ms sg ix pid ms.length}

/-- Account `j`'s data lies above the stack and does not wrap. -/
theorem data_bounds {j : Fin ms.length} (full : b.nonDup j = true) :
    STACK_MEM_HI.toNat ≤ (b.dataPtr j).toNat ∧ (b.dataPtr j).toNat + (b.acct j).data.size < 2 ^ 64 := by
  have lim := (b.slot_info full).2.1
  have span := (b.slot_spanValid full).1
  unfold SpanValid at span
  have eq : (b.dataPtr j) = (b.slotPtr j + 88) := rfl
  have h88 : (b.slotPtr j + 88).toNat = (b.slotPtr j).toNat + 88 :=
    u64_add_toNat_noWrap (by change (b.slotPtr j.val).toNat + 88 < 2 ^ 64; omega)
  have above : STACK_MEM_HI.toNat ≤ (b.slotPtr j).toNat :=
    Nat.le_trans (by decide) (b.slot_info full).1
  change STACK_MEM_HI.toNat ≤ (b.slotPtr j + 88).toNat ∧ (b.slotPtr j + 88).toNat + (b.acct j).data.size < 2 ^ 64
  change (b.slotPtr j).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at lim
  omega

/-- The bytes of account data, of any account that is serialized in full. -/
def DataRegion (b : TxSlotBundle c ms sg ix pid ms.length) (x : Ptr) : Prop :=
  ∃ j : Fin ms.length, b.nonDup j = true ∧ inSpanNat (b.dataPtr j) (b.acct j).data.size x

/-- The 88 bytes of an account's record before its data hold no account's data. -/
theorem header_apart {j : Fin ms.length} (full : b.nonDup j = true) :
    ∀ a : Ptr, (b.slotPtr j).toNat ≤ a.toNat → a.toNat < (b.slotPtr j).toNat + 88 → ¬ DataRegion b a := by
  rintro a lo hi ⟨i, fi, at_⟩
  unfold inSpanNat at at_
  have limI := (b.slot_info fi).2.1
  have dataI : (b.dataPtr i).toNat = (b.slotPtr i).toNat + 88 :=
    u64_add_toNat_noWrap (by change (b.slotPtr i.val).toNat + 88 < 2 ^ 64; omega)
  by_cases eq : j = i
  · subst eq
    omega
  · have hdr_ := (b.disj_hdr eq full fi).2
    have len_ : (UInt64.ofNat (b.acct i).data.size + ABI.maxPermittedDataIncrease).toNat =
        (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat := by
      change (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at limI
      rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    unfold spansDisjoint at hdr_
    rw [len_, show (88 : UInt64).toNat = 88 from rfl] at hdr_
    change (b.slotPtr j).toNat + 88 ≤ (b.dataPtr i).toNat ∨
      (b.dataPtr i).toNat + _ ≤ (b.slotPtr j).toNat at hdr_
    omega

theorem header_span {j : Fin ms.length} (full : b.nonDup j = true) : SpanValid (b.slotPtr j) 88 := by
  have lim := (b.slot_info full).2.1
  have above : STACK_MEM_HI.toNat ≤ (b.slotPtr j).toNat := Nat.le_trans (by decide) (b.slot_info full).1
  refine ⟨above, ?_⟩
  change (b.slotPtr j.val).toNat + 88 < 2 ^ 64
  omega

structure Mem (b : TxSlotBundle c ms sg ix pid ms.length) (D : Fin ms.length → ByteArray) (s : SvmState) : Prop where
  size : ∀ j, (D j).size = (b.acct j).data.size
  data : ∀ j, b.nonDup j = true → readByteArray s (b.dataPtr j) (b.acct j).data.size = D j
  rest : MemStackOr b.sPre s (DataRegion b)

namespace Mem
variable {D : Fin ms.length → ByteArray} {s : SvmState}

theorem window (m : Mem b D s) {j : Fin ms.length} (full : b.nonDup j = true) : Window s (b.dataPtr j) (D j) :=
  ⟨by rw [m.size]; exact (data_bounds full).2, by rw [m.size]; exact m.data j full⟩

theorem start (frame : MemStackOr b.sPre s (fun _ => False)) : Mem b (fun j => (b.acct j).data) s := by
  refine ⟨fun _ => rfl, fun j full => ?_, frame.weaken fun _ h => False.elim h⟩
  have bounds := data_bounds full
  refine byteArray_ext_of_read_eq (readByteArray_size ..) fun i lt => ?_
  rw [readByteArray_size] at lt
  rw [byteArrayRead_readByteArray _ _ _ _ lt]
  have above : STACK_MEM_HI.toNat ≤ (b.dataPtr j + UInt64.ofNat i).toNat := by
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  rw [frame _ (fun h => h.elim (fun below => Nat.not_le.mpr below above) id)]
  exact (b.slot_info full).2.2.2.2.2.2.2.2.2 i lt

/-- Writes on the stack keep it. -/
theorem stack (m : Mem b D s) {t : SvmState} (keep : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) :
    Mem b D t := by
  refine ⟨m.size, fun j full => ?_, fun x hx => ?_⟩
  · rw [← m.data j full]
    have bounds := data_bounds full
    refine byteArray_ext_of_read_eq (by simp only [readByteArray_size]) fun i lt => ?_
    rw [readByteArray_size] at lt
    rw [byteArrayRead_readByteArray _ _ _ _ lt, byteArrayRead_readByteArray _ _ _ _ lt]
    refine keep _ ?_
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  · have above : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (.inl h)
    exact (keep x above).trans (m.rest x hx)

/-- Words written into one account. -/
theorem write (m : Mem b D s) {j : Fin ms.length} (full : b.nonDup j = true) {fs : Contract.Words}
    (fits : Contract.Fits (D j).size fs) :
    Mem b (fun i => if i = j then applyWordsBytes (D j) fs else D i) (Contract.writeWords (b.dataPtr j) s fs) := by
  have bounds := data_bounds full
  have outside : ∀ x, ¬ inSpanNat (b.dataPtr j) (b.acct j).data.size x →
      (Contract.writeWords (b.dataPtr j) s fs).mem x = s.mem x :=
    fun x hx => DslCreateRecord.writeWords_outside bounds.2 hx fs s (m.size j ▸ fits)
  refine ⟨fun i => ?_, fun i fi => ?_, fun x hx => ?_⟩
  · split
    · next same => rw [applyWordsBytes_size, m.size, same]
    · exact m.size i
  · split
    · next same =>
      subst same
      have sz := m.size i
      have := DslCreateRecord.writeWords_read (p := b.dataPtr i) fs s (D i) (sz ▸ bounds.2) fits
        (sz ▸ m.data i full)
      rwa [sz] at this
    · next other =>
      rw [← m.data i fi]
      have at_i := data_bounds fi
      refine byteArray_ext_of_read_eq (by simp only [readByteArray_size]) fun k lt => ?_
      rw [readByteArray_size] at lt
      rw [byteArrayRead_readByteArray _ _ _ _ lt, byteArrayRead_readByteArray _ _ _ _ lt]
      refine outside _ fun inside => ?_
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
      have at_k : (b.dataPtr i + UInt64.ofNat k).toNat = (b.dataPtr i).toNat + k :=
        u64_add_ofNat_toNat_noWrap (by omega)
      change (b.dataPtr i).toNat + _ ≤ (b.dataPtr j).toNat ∨ (b.dataPtr j).toNat + _ ≤ (b.dataPtr i).toNat at apart
      omega
  · rw [outside x fun inside => hx (.inr ⟨j, full, inside⟩)]
    exact m.rest x hx

end Mem
end LeanSVM.Verify.PassedWalk
