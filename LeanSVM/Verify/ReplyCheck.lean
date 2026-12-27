import LeanSVM.Verify.Cpi
import LeanSVM.Verify.Specs
import LeanSVM.Verify.Hygiene

/-! What a caller learns by reading the return slot, checking its producer
and comparing its bytes. This is a statement about the runtime operations,
conditional on the contents of that slot. -/
set_option autoImplicit false
namespace LeanSVM.Verify.ReplyCheck
open LeanSVM

private theorem bytes_eq_iff (s : SvmState) (a b : Ptr) (n : Nat) :
    s.readBytes a n = s.readBytes b n ↔
      ∀ i : Nat, i < n → s.readU8 (a + UInt64.ofNat i) = s.readU8 (b + UInt64.ofNat i) := by
  induction n generalizing a b with
  | zero => simp [SvmState.readBytes]
  | succ n ih =>
    simp only [SvmState.readBytes, List.cons.injEq, ih]
    have shift (p : Ptr) (i : Nat) : p + 1 + UInt64.ofNat i = p + UInt64.ofNat (i + 1) := by
      rw [UInt64.add_assoc, show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, Nat.add_comm 1]
    constructor
    · rintro ⟨head, tail⟩ (_ | i) hi
      · simpa using head
      · rw [← shift, ← shift]
        exact tail i (Nat.lt_of_succ_lt_succ hi)
    · intro all
      refine ⟨by simpa using all 0 (by omega), fun i hi => ?_⟩
      rw [shift, shift]
      exact all (i+1) (by omega)

/-- A successful comparison checks every byte from the state before the
four-byte write. This includes the last byte, even with an aliased result. -/
theorem compared {s t : SvmState} {a b n out : Ptr}
    (step : sysMemcmp a b n out s = .ok () t) :
    t.readU32 out = 0 ↔ s.readBytes a n.toNat = s.readBytes b n.toNat := by
  unfold sysMemcmp at step
  split at step
  · cases step
  · cases step
    rw [readU32_writeU32_same, SvmState.memcmpLoop_eq_zero_iff, bytes_eq_iff]
    simp

/-- This count is the full length, including when the copy was truncated. -/
theorem count {s t : SvmState} {p n program got : Ptr}
    (step : sysGetReturnData p n program s = .ok got t)
    (bound : s.returnData.length < 2 ^ 64) : got.toNat = s.returnData.length := by
  simp only [sysGetReturnData] at step
  split at step
  · cases step
    exact Nat.mod_eq_of_lt bound
  · split at step
    · cases step
    · cases step
      exact Nat.mod_eq_of_lt bound

/-- The producer test used by the caller compares all 32 bytes. -/
theorem producer {s t : SvmState} {p expected : Ptr} {b : Bool}
    (read : pubkeyEq p expected s = .ok b t) :
    t = s ∧ (b = true ↔ s.readBytes p 32 = s.readBytes expected 32) := by
  obtain ⟨rfl, rfl⟩ := (pubkeyEq_ok_iff _ _ _ _ _).mp read
  rw [SvmState.readBytes_eq_memReadBytes, SvmState.readBytes_eq_memReadBytes,
    memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes, decide_eq_true_eq]
  exact ⟨rfl, ⟨congrArg _, pubkeyToBytes_injective⟩⟩

/-- Reading a complete reply then comparing it succeeds exactly for the
current producer and the entire expected payload. `expected` is in a
separate read-only span, independent of both destinations. -/
theorem checked {s t u : SvmState} {p n program expected out : Ptr} (pid : List UInt8)
    (read : sysGetReturnData p n program s = .ok n t)
    (cmp : sysMemcmp p expected n out t = .ok () u)
    (bound : s.returnData.length < 2 ^ 64) (pos : 0 < n.toNat)
    (data : p ≠ 0) (key : program ≠ 0)
    (sep : p.toNat + n.toNat ≤ program.toNat ∨ program.toNat + 32 ≤ p.toNat)
    (fit : p.toNat + n.toNat ≤ 2 ^ 64) (fitKey : program.toNat + 32 ≤ 2 ^ 64)
    (fitExpected : expected.toNat + n.toNat ≤ 2 ^ 64)
    (outside : ∀ x : Ptr, expected.toNat ≤ x.toNat → x.toNat < expected.toNat + n.toNat →
      (x.toNat < p.toNat ∨ p.toNat + n.toNat ≤ x.toNat) ∧
      (x.toNat < program.toNat ∨ program.toNat + 32 ≤ x.toNat)) :
    (t.readBytes program 32 = pid ∧ u.readU32 out = 0) ↔
      (pad32 s.returnDataProgramId = pid ∧ s.returnData = s.readBytes expected n.toNat) := by
  have len := count read bound
  have copied := (sysGetReturnData_spec p n program s).2.2.2
  simp only [← len, Nat.min_self, UInt64.ofNat_toNat] at copied
  obtain ⟨v, rv, bytes, producer, frame⟩ := copied pos data key sep fit fitKey
  rw [read] at rv
  cases rv
  have same := SvmState.readBytes_eq_of_mem_eq t s expected n.toNat fitExpected
    fun x left right => frame x (outside x left right).1 (outside x left right).2
  rw [producer, compared cmp, bytes, same, len, List.take_length]

end LeanSVM.Verify.ReplyCheck

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ReplyCheck."
