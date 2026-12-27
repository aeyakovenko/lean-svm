import LeanSVM.Verify.CpiCallerTransport

/-!
# The runtime finds the accounts of a caller also after a data length changed

A second call of an instruction can follow one that gave an account data (`Allocate`, then `Assign`).
`CallerSlotCert.of_mem_eq` asks that all lengths are as they were at the start. `CallerSlotCert.resized` does not: the
runtime looks the accounts up in its own record of the serialization, so only the account count, the markers, the flags
and the addresses must be unchanged (`CallerKeyByte`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CpiCallerTransport
open LeanSVM LeanSVM.Verify AgaveAuto CpiCallerFrame

/-- The account count, the markers of the duplicates, and the marker, flags and address of every other account. -/
def CallerKeyByte (input : Ptr) (accs : List SerializedAccSpec) (x : Ptr) : Prop :=
  inSpan input 8 x ∨ ∃ k, ∃ hk : k < accs.length,
    if (accs[k]'hk).isDup then x = accPtr input accs k else inSpanNat (accPtr input accs k) 40 x

theorem CallerKeyByte.header {input : Ptr} {accs : List SerializedAccSpec} {x : Ptr}
    (h : CallerKeyByte input accs x) : CallerHeaderByte input accs x := by
  rcases h with count | ⟨k, hk, at_⟩
  · exact .inl count
  · refine .inr (.inr ⟨k, hk, ?_⟩)
    split at at_
    · rename_i dup
      rw [ite_eq_left dup]
      exact at_
    · rename_i full
      rw [ite_eq_right full]
      exact .inl at_

variable {s s' : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64} {k : Nat} {m : Bool}

/-- Account `k` is found in every state with the same count, markers, flags and addresses, whatever the data lengths
are now. -/
theorem CallerSlotCert.resized (c : CallerSlotCert s accs ixLen k m)
    (lens : s'.callerSlots = s.callerSlots)
    (same : ∀ x, CallerKeyByte ACC_MEM_LO accs x → s'.mem x = s.mem x) :
    CallerSlotConsistent s' (accPtr ACC_MEM_LO accs k) m := by
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have keyBytes {mem : Ptr → UInt8} (h : ∀ x, CallerKeyByte ACC_MEM_LO accs x → mem x = s.mem x) :
      memReadBytes mem (AccountView.keyPtr (accPtr ACC_MEM_LO accs k)) 32 =
        memReadBytes s.mem (AccountView.keyPtr (accPtr ACC_MEM_LO accs k)) 32 := by
    have eight := hdr_add_toNat c.valid c.lt c.nonDup (o := ABI.accKeyOffset) (by decide)
    have e8 : ABI.accKeyOffset.toNat = 8 := rfl
    have e32 : (32 : UInt64).toNat = 32 := rfl
    have noWrap := c.valid.noWrap
    have total := accOffsetNat_add_stride_le_total c.lt
    have here := c.valid.accPtr_toNat (Nat.le_of_lt c.lt)
    have wide := nonDup_stride_ge c.valid c.lt c.nonDup
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem]
    refine congrArg pubkeyToBytes (readPubkey_eq_of_memEqRange (s1 := { SvmState.empty with mem := mem }) (s2 := s)
      (by unfold AccountView.keyPtr; omega) fun x hx => ?_)
    refine h x (.inr ⟨k, c.lt, ?_⟩)
    rw [ite_eq_right (by simp [c.nonDup])]
    unfold inSpan AccountView.keyPtr at hx
    unfold inSpanNat
    omega
  refine ⟨fun yes => ?_, ?_⟩
  · obtain ⟨high, zero, none_⟩ := c.consistent.1 yes
    refine ⟨high, (same _ (.inr ⟨k, c.lt, ?_⟩)).trans zero, ?_⟩
    · rw [ite_eq_right (by simp [c.nonDup])]
      have three := hdr_add_toNat c.valid c.lt c.nonDup (o := ABI.accIsExecutableOffset) (by decide)
      have e3 : ABI.accIsExecutableOffset.toNat = 3 := rfl
      unfold inSpanNat
      omega
    · unfold cpiNoProgramRecord at none_ ⊢
      rw [lens, keyBytes same]
      exact none_
  rw [lens]
  rcases c.consistent.2 with none | ⟨cs, found, exec, key, lamports, at_, -⟩
  · exact .inl none
  · refine .inr ⟨cs, ?_, exec, key, lamports, at_, fun mem agree => ?_⟩
    · rw [keyBytes same]
      exact found
    · have high : ∀ x, CallerKeyByte ACC_MEM_LO accs x → mem x = s.mem x := fun x hx =>
        (agree x (Nat.le_trans stack (CallerHeaderByte.input_le c.valid hx.header))).trans (same x hx)
      rw [keyBytes high, keyBytes same]

end LeanSVM.Verify.CpiCallerTransport

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiCallerTransport."
