import LeanSVM.Verify.CalleeModel
import LeanSVM.Verify.TransactionHandlerAccepted

/-!
# A called program that writes one whole account (`lean-svm#191`)

For the answer of a `calleeModel`: `overwrite` puts bytes into memory. If a program that owns an account answers by
overwriting all its data, then the account holds exactly these bytes after the call (`overwritten_account`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM

/-- `mem` with `bytes` written at `at_`. -/
def overwrite (mem : UInt64 → UInt8) (at_ : UInt64) (bytes : List UInt8) : UInt64 → UInt8 := fun x =>
  if at_.toNat ≤ x.toNat ∧ x.toNat < at_.toNat + bytes.length then bytes.getD (x.toNat - at_.toNat) 0 else mem x

namespace Overwrite

theorem length_bytes (mem : UInt64 → UInt8) : ∀ (n : Nat) (p : UInt64), (memReadBytes mem p n).length = n
  | 0, _ => rfl
  | n + 1, p => congrArg (· + 1) (length_bytes mem n (p + 1))

/-- Reading back what was written. -/
theorem read_back (mem : UInt64 → UInt8) (at_ : UInt64) (bytes : List UInt8)
    (room : at_.toNat + bytes.length < 2 ^ 64) :
    memReadBytes (overwrite mem at_ bytes) at_ bytes.length = bytes := by
  have get : ∀ (n : Nat) (p : UInt64) (f : UInt64 → UInt8) (i : Nat), i < n →
      (memReadBytes f p n)[i]? = some (f (p + UInt64.ofNat i)) := by
    intro n
    induction n with
    | zero => exact fun _ _ i lt => absurd lt (Nat.not_lt_zero i)
    | succ n ih =>
      intro p f i lt
      cases i with
      | zero => simp [memReadBytes]
      | succ i =>
        have step : p + 1 + UInt64.ofNat i = p + UInt64.ofNat (i + 1) := by
          rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1]
          rfl
        exact (ih (p + 1) f i (Nat.lt_of_succ_lt_succ lt)).trans (congrArg (fun q => some (f q)) step)
  refine List.ext_getElem? fun i => ?_
  by_cases lt : i < bytes.length
  · rw [get _ _ _ _ lt]
    have small : (UInt64.ofNat i).toNat = i := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have at_i : (at_ + UInt64.ofNat i).toNat = at_.toNat + i := by
      rw [u64_add_toNat_noWrap (by omega), small]
    unfold overwrite
    rw [at_i, ite_eq_left (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem lt]
    rfl
  · rw [List.getElem?_eq_none (by
      rw [length_bytes]
      omega), List.getElem?_eq_none (by omega)]

/-- A 64-bit number read where its bytes are. -/
theorem read_u64 (data : ByteArray) (off : Nat) (v : UInt64)
    (bytes : (List.range 8).map (fun i => byteArrayRead data (off + i)) = u64ToLeBytes v) :
    byteArrayReadU64 data off = v := by
  let mem : UInt64 → UInt8 := fun x => byteArrayRead data (off + x.toNat)
  have same : memReadBytes mem 0 8 = u64ToLeBytes v := bytes
  rw [memReadBytes_8_eq_u64ToLeBytes] at same
  exact u64ToLeBytes_injective same

end Overwrite

/-- The account that the called program overwrote: new data, the same owner and lamports. -/
theorem overwritten_account {mem : UInt64 → UInt8} {inv : CpiInvocation} {program : Pubkey} {data : List UInt8}
    {accounts : List (Pubkey × Bool × Bool)} {c c₂ : Chain} {i : Nat} {a : Pubkey × Bool × Bool}
    {info : CpiAccountInfo} {bytes : List UInt8} (shown : Presents mem inv program data accounts c)
    (after : Answered (overwrite mem info.dataPtr bytes) inv program accounts c c₂)
    (listed : accounts[i]? = some a) (at_ : inv.infos[i]? = some info) (writable : a.2.1 = true)
    (owned : (c.acctOrEmpty a.1).owner = program) (whole : info.dataLen.toNat = bytes.length)
    (is : cpiSnapshot mem info = CpiAccountSnapshot.of (c.acctOrEmpty a.1)) :
    (c₂.acctOrEmpty a.1).lamports = (c.acctOrEmpty a.1).lamports ∧ (c₂.acctOrEmpty a.1).owner = program ∧
      (c₂.acctOrEmpty a.1).data = ⟨bytes.toArray⟩ := by
  have member : info ∈ inv.infos := List.mem_of_getElem? at_
  have slot := shown.slots info member
  have high := slot.high
  have low := slot.low
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have dataAt : info.dataPtr.toNat = info.lamportsPtr.toNat + 16 := by
    rw [slot.data, u64_add_toNat_noWrap (by omega), h16]
  -- the bytes in front of the data are as before
  have front (x : UInt64) (before : x.toNat < info.dataPtr.toNat) : overwrite mem info.dataPtr bytes x = mem x :=
    ite_eq_right fun inside => by omega
  have lenAt : (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by omega), h8]
  have ownerAt : info.ownerPtr.toNat = info.lamportsPtr.toNat - 32 := by
    rw [slot.owner, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h32]
  have word (p : UInt64) (before : p.toNat + 8 ≤ info.dataPtr.toNat) :
      memReadU64 (overwrite mem info.dataPtr bytes) p = memReadU64 mem p :=
    SplTokenSpecs.memReadU64_eq_of_span (by omega) fun x inside => front x (by
      have := inside.2
      omega)
  have now := after i a info listed at_ writable owned (by
    rw [word _ (by omega)]
    exact (shown.lengths info member).symm)
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg CpiAccountSnapshot.lamports now).trans
      ((word _ (by omega)).trans (congrArg CpiAccountSnapshot.lamports is))
  · refine pubkeyToBytes_injective ((congrArg CpiAccountSnapshot.owner now).trans
      (Eq.trans ?_ ((congrArg CpiAccountSnapshot.owner is).trans (congrArg pubkeyToBytes owned))))
    refine DslPdaExt.memReadBytes_congr 32 fun k lt => front _ ?_
    have small : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by omega), small]
    omega
  · have held : (c₂.acctOrEmpty a.1).data.data.toList = bytes := by
      refine (congrArg CpiAccountSnapshot.data now).trans ?_
      change memReadBytes (overwrite mem info.dataPtr bytes) info.dataPtr info.dataLen.toNat = _
      rw [whole]
      exact Overwrite.read_back mem info.dataPtr bytes (by omega)
    rw [← held]

end LeanSVM.Verify

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Overwrite."
