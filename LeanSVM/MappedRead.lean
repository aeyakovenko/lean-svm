import LeanSVM.Runtime

/-! Compatibility when an invocation gains a readable prefix. Only the bound changes
here. Loading a different payload can of course change the bytes a program reads. -/
set_option autoImplicit false
namespace LeanSVM

theorem sysSetReturnData_mono (p n : UInt64) (s t : SvmState) (m : Nat)
    (le : s.roMapped ≤ m) (ok : sysSetReturnData p n s = .ok () t) :
    sysSetReturnData p n { s with roMapped := m } = .ok () { t with roMapped := m } := by
  unfold sysSetReturnData at *
  split at ok
  · contradiction
  · rename_i good
    cases ok
    split
    · rename_i bad
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at good bad
      exact False.elim (good (bad.imp_right fun h => ⟨Nat.lt_of_le_of_lt le h.1, h.2⟩))
    · simp only [SvmState.readBytes_eq_memReadBytes]

theorem SvmState.hasNullSlice_mono (s : SvmState) (m : Nat) (le : s.roMapped ≤ m)
    (p : UInt64) (n : Nat) (ok : s.hasNullSlice p n = false) :
    ({ s with roMapped := m } : SvmState).hasNullSlice p n = false := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [hasNullSlice, Bool.or_eq_false_iff] at ok ⊢
    refine ⟨?_, ih _ ok.2⟩
    change (decide ((s.readU64 (p+8)).toNat > m) && s.readU64 p == 0) = false
    by_cases hz : s.readU64 p = 0
    · have h := ok.1
      simp [hz] at h ⊢
      exact Nat.le_trans h le
    · simp [hz]

private theorem readSame (s : SvmState) (m : Nat) (p : UInt64) (n : Nat) :
    ({ s with roMapped := m } : SvmState).readSliceVec p n = s.readSliceVec p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [SvmState.readSliceVec, SvmState.readBytes_eq_memReadBytes, ih]
    rfl

private theorem writeSame (s : SvmState) (m : Nat) (p : UInt64) (bs : List UInt8) :
    ({ s with roMapped := m } : SvmState).writeBytes p bs =
      { s.writeBytes p bs with roMapped := m } := by
  induction bs generalizing p s with
  | nil => rfl
  | cons b bs ih => exact ih (s.writeU8 p b) (p+1)

/-- The three hashes have identical guards and state transitions for any digest function. -/
private theorem hash_mono (hash : List UInt8 → List UInt8) (p n out : UInt64)
    (s t : SvmState) (m : Nat) (le : s.roMapped ≤ m) (rc : UInt64)
    (bad : Bool)
    (ok : (if bad || s.hasNullSlice p n.toNat then SvmStep.err Err.invalidArgument s
           else .ok 0 (s.writeBytes out (hash (s.readSliceVec p n.toNat)))) = .ok rc t) :
    (if bad || ({ s with roMapped := m } : SvmState).hasNullSlice p n.toNat then
      SvmStep.err Err.invalidArgument { s with roMapped := m }
     else .ok 0 (({ s with roMapped := m } : SvmState).writeBytes out
       (hash (({ s with roMapped := m } : SvmState).readSliceVec p n.toNat)))) =
       .ok rc { t with roMapped := m } := by
  split at ok
  · contradiction
  · rename_i good
    cases ok
    have h := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr good)
    rw [s.hasNullSlice_mono m le p n.toNat h.2, h.1, readSame, writeSame]
    rfl

theorem sysSha256_mono (p n out rc : UInt64) (s t : SvmState) (m : Nat)
    (le : s.roMapped ≤ m) (ok : sysSha256 p n out s = .ok rc t) :
    sysSha256 p n out { s with roMapped := m } = .ok rc { t with roMapped := m } :=
  hash_mono Sha256.hash p n out s t m le rc
    (out == 0 || (n != 0 && (p == 0 || p.toNat % 8 != 0)) || n > 20000) ok

theorem sysKeccak256_mono (p n out rc : UInt64) (s t : SvmState) (m : Nat)
    (le : s.roMapped ≤ m) (ok : sysKeccak256 p n out s = .ok rc t) :
    sysKeccak256 p n out { s with roMapped := m } = .ok rc { t with roMapped := m } :=
  hash_mono Keccak256.hash p n out s t m le rc
    (out == 0 || (n != 0 && (p == 0 || p.toNat % 8 != 0)) || n > 20000) ok

theorem sysBlake3_mono (p n out rc : UInt64) (s t : SvmState) (m : Nat)
    (le : s.roMapped ≤ m) (ok : sysBlake3 p n out s = .ok rc t) :
    sysBlake3 p n out { s with roMapped := m } = .ok rc { t with roMapped := m } :=
  hash_mono Blake3.hash p n out s t m le rc
    (out == 0 || (n != 0 && (p == 0 || p.toNat % 8 != 0)) || n > 20000) ok

end LeanSVM
