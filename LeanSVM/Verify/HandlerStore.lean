import LeanSVM.Verify.HandlerContract
import LeanSVM.Verify.TxCommitFrame

/-! Byte-exact validation of a field store in a serialized transaction. -/
namespace LeanSVM.Verify.HandlerContract
open TxCommitFrame

private theorem bytes_length (m : Ptr → UInt8) (p : Ptr) (n : Nat) :
    (memReadBytes m p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ _ ih => simp [memReadBytes, ih]

private theorem read_at (m : Ptr → UInt8) (p : Ptr) {i n : Nat} (hi : i < n) :
    (memReadBytes m p n)[i]? = some (m (p + UInt64.ofNat i)) := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [memReadBytes]
    | succ i =>
      rw [memReadBytes, List.getElem?_cons_succ, ih _ (by omega)]
      rw [u64_add_assoc, UInt64.ofNat_add, UInt64.add_comm 1]
      rfl

/-- A frame and a read of the field determine all bytes, including untyped padding. -/
theorem patch_eq {pre post : SvmState} {data : ByteArray} {p off width : Ptr} {bytes : List UInt8}
    (span : STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + data.size < 2 ^ 64)
    (fit : off.toNat + width.toNat ≤ data.size)
    (orig : ∀ i, i < data.size → pre.mem (p + UInt64.ofNat i) = byteArrayRead data i)
    (frame : MemStackOr pre post (inSpan (p + off) width))
    (written : memReadBytes post.mem (p + off) width.toNat = bytes) :
    readByteArray post p data.size = patch data off.toNat bytes := by
  subst bytes
  apply byteArray_ext_of_read_eq (by rw [patch_size, readByteArray_size])
  intro i hi
  rw [readByteArray_size] at hi
  rw [byteArrayRead_readByteArray _ _ _ _ hi, patch_byte hi]
  by_cases inside : off.toNat ≤ i ∧ i < off.toNat + width.toNat
  · rw [ite_eq_left inside.1, read_at _ _ (by omega), u64_add_assoc, show off + UInt64.ofNat (i - off.toNat) =
      UInt64.ofNat i from (by
        conv =>
          lhs
          lhs
          rw [← (UInt64.ofNat_toNat : UInt64.ofNat off.toNat = off)]
        rw [← UInt64.ofNat_add, Nat.add_sub_of_le inside.1])]
    rfl
  have keep : post.mem (p + UInt64.ofNat i) = pre.mem (p + UInt64.ofNat i) := by
    apply frame
    unfold stackOrRegion inSpan
    rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)]
    omega
  rw [keep, orig i hi, byteArrayRead, dite_eq_left hi]
  split
  · rw [List.getElem?_eq_none (by rw [bytes_length]
                                  omega)]
    rfl
  · rfl

variable {c : Chain} {s : Scope} {ix : ByteArray} {post : SvmState}
  {b : TxSlotBundle c s.metas s.signers ix s.program s.metas.length} {i : Fin s.metas.length}

private theorem slot_bytes (nd : b.nonDup i = true) :
    STACK_MEM_HI.toNat ≤ (b.dataPtr i).toNat ∧
    (b.dataPtr i).toNat + (b.acct i).data.size < 2 ^ 64 := by
  have lim := (b.slot_info nd).2.1
  have span := (b.slot_spanValid nd).1
  unfold SpanValid at span
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at span

private theorem raw_slot (nd : b.nonDup i = true)
    (hdr : AccMemUnchanged b.sPre post (b.slotPtr i) 88) :
    readChainAcctFromSlot post (b.key i) (b.slotPtr i) (b.acct i).executable =
      { b.acct i with data := readByteArray post (b.dataPtr i) (b.acct i).data.size } := by
  obtain ⟨_, owner, len, lo, hi⟩ := b.slot_hdr_info_of_unchanged nd hdr
  have valid : SpanValid (b.slotPtr i) 88 := by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    exact ⟨Nat.le_trans (by decide) lo, by omega⟩
  have lam := (hdr.readU64 valid (by decide : ABI.accLamportsOffset.toNat + 8 ≤ _)).symm.trans
    (b.slot_info nd).2.2.2.2.2.1
  have key : (b.acct i).key = b.key i := by
    unfold TxSlotBundle.acct Chain.acctOrEmpty
    cases h : c.accts (b.key i) with
    | none => rfl
    | some a => exact c.keysConsistent _ _ h
  have bound := (slot_bytes nd).2
  unfold readChainAcctFromSlot
  unfold accOwner at owner
  rw [owner, lam, len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [key]
  rfl

/-- Lift a field write at any canonical slot to the full transaction. The other accounts
    can be writable and unfunded. Their raw bytes are preserved and commit handles reaping. -/
theorem Contract.encode_store {off width : Ptr} {bytes : List UInt8}
    (slots : ∀ j, b.nonDup j = true)
    (fit : off.toNat + width.toNat ≤ (b.acct i).data.size)
    (frame : MemStackOr b.sPre post (inSpan (b.dataPtr i + off) width))
    (written : memReadBytes post.mem (b.dataPtr i + off) width.toNat = bytes) :
    Encodes c s ((store (b.key i) off.toNat bytes).apply c.acctOrEmpty) post := by
  have mem : MemStackOr b.sPre post (dirtyData b [i]) :=
    frame.weaken fun _ hx => in_dirtyData List.mem_cons_self (slots i) fit hx
  intro j hj _ _ _
  let q : Fin s.metas.length := ⟨j, hj⟩
  have nd := slots q
  change readChainAcctFromSlot post (b.key q) (b.slotPtr q) (b.acct q).executable = _
  rw [raw_slot nd (b.hdr_unchanged_of_inDirtyDataSlots mem nd)]
  have orig : ∀ k, k < (b.acct q).data.size →
      b.sPre.mem (b.dataPtr q + UInt64.ofNat k) = byteArrayRead (b.acct q).data k :=
    (b.slot_info nd).2.2.2.2.2.2.2.2.2
  change _ = (store (b.key i) off.toNat bytes).apply c.acctOrEmpty (b.key q)
  by_cases eq : q = i
  · subst i
    rw [patch_eq (slot_bytes nd) fit orig frame written]
    simp [apply, TxSlotBundle.acct]
  have ne : b.key q ≠ b.key i := fun e => eq (Fin.ext
    (txAccSpecs_nonDup_unique c _ s.signers q.isLt i.isLt (b.hNonDup q nd) (b.hNonDup i (slots i)) e))
  have clean := (b.slot_unchanged_of_memStackOr
    (mem.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) nd
    (by simpa using (show q.val ≠ i.val from fun e => eq (Fin.ext e)))).2
  have span := slot_bytes nd
  have same : readByteArray post (b.dataPtr q) (b.acct q).data.size = (b.acct q).data := by
    apply byteArray_ext_of_read_eq (readByteArray_size _ _ _)
    intro k hk
    rw [readByteArray_size] at hk
    rw [byteArrayRead_readByteArray _ _ _ _ hk, ← orig k hk]
    symm
    apply clean
    unfold inSpan
    rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  rw [same]
  simp [apply, ne, TxSlotBundle.acct]

end LeanSVM.Verify.HandlerContract
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerContract."
