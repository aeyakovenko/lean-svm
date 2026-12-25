import LeanSVM.Verify.TypedProgramCore
import LeanSVM.Verify.TypedCpi

namespace LeanSVM.Verify

open LeanSVM

/-! ### 4. Typed SPL-CPI + `svm_struct` & `svm_accounts` Bridge -/

namespace TxSlotBundle

/-- Lift `CPI.checkTokenProg` on a non-duplicate `TxSlotBundle` slot to `b.key i = splTokenProgId`. -/
theorem lift_checkTokenProg {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {i : Fin k} (hnd : b.nonDup i = true) {s' : SvmState}
    (h : CPI.checkTokenProg (b.slotPtr i.val) b.sPre = .ok () s') :
    b.key i = splTokenProgId ∧ s' = b.sPre := by
  obtain ⟨rfl, h0, h1, h2, h3⟩ := CPI.checkTokenProg_sound (b.slotPtr i.val) b.sPre s' h
  have hK := b.lift_read_keyPtr hnd
  have hEq : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i.val)) = splTokenProgId := by
    unfold readPubkey splTokenProgId
    rw [u64_add_0] at h0
    rw [h0, h1, h2, h3]
  exact ⟨hK.symm.trans hEq, rfl⟩

/-- Lift `checkUninit` on a non-duplicate `TxSlotBundle` slot to zero magic at offset `0`. -/
theorem lift_checkUninit {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {i : Fin k} (hnd : b.nonDup i = true) (hGe4 : 4 ≤ (b.acct i).data.size) {s' : SvmState}
    (h : checkUninit (b.slotPtr i.val) b.sPre = .ok () s') :
    s' = b.sPre ∧ byteArrayReadU32 (b.acct i).data 0 = 0 :=
  b.lift_checkMagic hnd hGe4 h

/-- Lift `pubkeyEq` between two non-duplicate `TxSlotBundle` slot keys to `b.key i = b.key j`. -/
theorem lift_pubkeyEq_keys {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {i j : Fin k} (hndi : b.nonDup i = true) (hndj : b.nonDup j = true)
    {eq : Bool} {s' : SvmState}
    (h : pubkeyEq (AccountView.keyPtr (b.slotPtr i.val))
      (AccountView.keyPtr (b.slotPtr j.val)) b.sPre = .ok eq s') :
    s' = b.sPre ∧ (eq = true ↔ b.key i = b.key j) := by
  obtain ⟨hEq, hs'⟩ := (pubkeyEq_ok_iff _ _ eq b.sPre s').mp h
  rw [b.lift_read_keyPtr hndi, b.lift_read_keyPtr hndj] at hEq
  refine ⟨hs', ⟨fun hT => of_decide_eq_true (hEq ▸ hT), fun hK => hEq.trans (decide_eq_true hK)⟩⟩

end TxSlotBundle

end LeanSVM.Verify
