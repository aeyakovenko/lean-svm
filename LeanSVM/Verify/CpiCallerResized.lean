import LeanSVM.Verify.CpiCallerTransport

/-!
# The runtime finds the accounts of a caller also after a data length changed

A second call of an instruction can follow one that gave an account data (`Allocate`, then `Assign`).
`CallerSlotCert.of_mem_eq` asks that all lengths are as they were at the start. `CallerSlotCert.resized` does not: the
runtime walks the accounts with the lengths of the start of the instruction, so only the account count, the markers,
the flags and the addresses must be unchanged (`CallerKeyByte`).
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

/-- The same account, with the data length that `mem` has now. -/
private def lengthIn (mem : Ptr → UInt8) (cs : CpiCallerSlot) : CpiCallerSlot :=
  { cs with info := { cs.info with dataLen := memReadU64 mem (cs.info.infoPtr + 16) } }

variable {s s' : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64} {k : Nat} {m : Bool}

private theorem next_ptr (hv : ValidSerializedInput s ACC_MEM_LO accs ixLen) {i : Nat} (hi : i < accs.length) :
    accPtr ACC_MEM_LO accs i + (accs[i]'hi).stride = accPtr ACC_MEM_LO accs (i + 1) := by
  have noWrap := hv.noWrap
  have total := accOffsetNat_add_stride_le_total hi
  have here := hv.accPtr_toNat (Nat.le_of_lt hi)
  have next := hv.accPtr_toNat (Nat.succ_le_of_lt hi)
  apply UInt64.toNat_inj.mp
  rw [u64_add_toNat_noWrap (by omega), next, accOffsetNat_succ hi, here]
  omega

/-- The runtime's list of accounts in a memory that has the same `CallerKeyByte`s: the same accounts with the lengths
of that memory. Each of them is one of the accounts of `accs`. -/
private theorem walk (hv : ValidSerializedInput s ACC_MEM_LO accs ixLen) {orig : UInt64 → Option UInt64}
    (known : ∀ j (hj : j < accs.length), (accs[j]'hj).isDup = false →
      orig (accPtr ACC_MEM_LO accs j) = some (accs[j]'hj).dataLen)
    {mem : Ptr → UInt8} (same : ∀ x, CallerKeyByte ACC_MEM_LO accs x → mem x = s.mem x) :
    ∀ rem i, i + rem = accs.length →
      decodeCpiCallerSlotsLoop mem (accPtr ACC_MEM_LO accs i) rem orig =
        (decodeCpiCallerSlotsLoop s.mem (accPtr ACC_MEM_LO accs i) rem orig).map (lengthIn mem) ∧
      ∀ cs ∈ decodeCpiCallerSlotsLoop s.mem (accPtr ACC_MEM_LO accs i) rem orig,
        ∃ j, ∃ hj : j < accs.length, (accs[j]'hj).isDup = false ∧
          cs.info.keyPtr = accPtr ACC_MEM_LO accs j + ABI.accKeyOffset ∧
          cs.info.infoPtr = accPtr ACC_MEM_LO accs j + 64 ∧
          cs.info.ownerPtr = accPtr ACC_MEM_LO accs j + ABI.accOwnerOffset ∧
          cs.info.lamportsPtr = accPtr ACC_MEM_LO accs j + ABI.accLamportsOffset ∧
          cs.info.dataPtr = accPtr ACC_MEM_LO accs j + ABI.accDataOffset := by
  intro rem
  induction rem with
  | zero => exact fun _ _ => ⟨rfl, fun _ none => nomatch none⟩
  | succ rem ih =>
    intro i sum
    have hi : i < accs.length := by omega
    obtain ⟨later, members⟩ := ih (i + 1) (by omega)
    have next := next_ptr hv hi
    have slot := hv.slotsValid i hi
    unfold ValidAccSlot at slot
    cases dup : (accs[i]'hi).isDup with
    | true =>
      simp only [dup, ↓reduceIte] at slot
      have marker : mem (accPtr ACC_MEM_LO accs i) = s.mem (accPtr ACC_MEM_LO accs i) :=
        same _ (.inr ⟨i, hi, by rw [ite_eq_left dup]⟩)
      have other : (s.mem (accPtr ACC_MEM_LO accs i) == ABI.nonDupMarker) = false := by
        refine beq_false_of_ne ?_
        change s.readU8 (accPtr ACC_MEM_LO accs i) ≠ ABI.nonDupMarker
        rw [slot.1]
        exact slot.2
      have eight : (accs[i]'hi).stride = 8 := by simp [SerializedAccSpec.stride, dup]
      rw [eight] at next
      unfold decodeCpiCallerSlotsLoop
      simp only [marker, other, Bool.false_eq_true, ↓reduceIte, next]
      exact ⟨later, members⟩
    | false =>
      simp only [dup, Bool.false_eq_true, ↓reduceIte] at slot
      have noWrap := hv.noWrap
      have total := accOffsetNat_add_stride_le_total hi
      have here := hv.accPtr_toNat (Nat.le_of_lt hi)
      have wide := nonDup_stride_ge hv hi dup
      have byte (o : UInt64) (small : o.toNat < 40) :
          mem (accPtr ACC_MEM_LO accs i + o) = s.mem (accPtr ACC_MEM_LO accs i + o) := by
        refine same _ (.inr ⟨i, hi, ?_⟩)
        rw [ite_eq_right (by simp [dup])]
        have at_ : (accPtr ACC_MEM_LO accs i + o).toNat = (accPtr ACC_MEM_LO accs i).toNat + o.toNat :=
          u64_add_toNat_noWrap (by omega)
        unfold inSpanNat
        omega
      have marker : s.mem (accPtr ACC_MEM_LO accs i) = ABI.nonDupMarker := slot.1
      have marker' : mem (accPtr ACC_MEM_LO accs i) = ABI.nonDupMarker := by
        have b := byte 0 (by decide)
        rw [u64_add_0] at b
        exact b.trans marker
      have stride : (accs[i]'hi).stride =
          ((accs[i]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        simp [SerializedAccSpec.stride, dup]
      rw [stride] at next
      have length : accPtr ACC_MEM_LO accs i + 64 + 16 = accPtr ACC_MEM_LO accs i + ABI.accDataLenOffset := by
        rw [u64_add_assoc]
        rfl
      unfold decodeCpiCallerSlotsLoop
      simp only [marker, marker', beq_self_eq_true, ↓reduceIte, known i hi dup, Option.getD_some, next, List.map_cons]
      refine ⟨?_, fun cs member => ?_⟩
      · rw [later]
        refine congrArg (· :: _) ?_
        unfold lengthIn
        dsimp only
        rw [length, byte ABI.accIsSignerOffset (by decide), byte ABI.accIsWritableOffset (by decide),
          byte ABI.accIsExecutableOffset (by decide)]
      · rcases List.mem_cons.mp member with rfl | tail
        · exact ⟨i, hi, dup, rfl, rfl, rfl, rfl, rfl⟩
        · exact members cs tail

private theorem find_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, same => by
    rw [List.find?_cons, List.find?_cons, same a List.mem_cons_self,
      find_congr fun b member => same b (List.mem_cons_of_mem _ member)]

private theorem offset_zero : ∀ accs : List SerializedAccSpec, accOffsetNat accs 0 = 0
  | [] => rfl
  | _ :: _ => rfl

/-- The whole list, with the count in front. -/
private theorem walk_all (hv : ValidSerializedInput s ACC_MEM_LO accs ixLen) {orig : UInt64 → Option UInt64}
    (few : accs.length ≤ 255)
    (known : ∀ j (hj : j < accs.length), (accs[j]'hj).isDup = false →
      orig (accPtr ACC_MEM_LO accs j) = some (accs[j]'hj).dataLen)
    {mem : Ptr → UInt8} (same : ∀ x, CallerKeyByte ACC_MEM_LO accs x → mem x = s.mem x) :
    decodeCpiCallerSlots mem orig = (decodeCpiCallerSlots s.mem orig).map (lengthIn mem) ∧
      ∀ cs ∈ decodeCpiCallerSlots s.mem orig, ∃ j, ∃ hj : j < accs.length, (accs[j]'hj).isDup = false ∧
        cs.info.keyPtr = accPtr ACC_MEM_LO accs j + ABI.accKeyOffset ∧
        cs.info.infoPtr = accPtr ACC_MEM_LO accs j + 64 ∧
        cs.info.ownerPtr = accPtr ACC_MEM_LO accs j + ABI.accOwnerOffset ∧
        cs.info.lamportsPtr = accPtr ACC_MEM_LO accs j + ABI.accLamportsOffset ∧
        cs.info.dataPtr = accPtr ACC_MEM_LO accs j + ABI.accDataOffset := by
  have count : memReadU64 mem ACC_MEM_LO = memReadU64 s.mem ACC_MEM_LO := by
    rw [memReadU64_eq_readU64 { SvmState.empty with mem := mem }, memReadU64_eq_readU64 s]
    exact readU64_eq_of_memEqRange (by decide) fun x hx => same x (.inl hx)
  have total : (memReadU64 s.mem ACC_MEM_LO).toNat = accs.length := by
    rw [memReadU64_eq_readU64 s, hv.numAccsEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have first : accPtr ACC_MEM_LO accs 0 = ACC_MEM_LO + 8 := by simp [accPtr, offset_zero]
  obtain ⟨list, members⟩ := walk hv known same accs.length 0 (Nat.zero_add _)
  rw [first] at list members
  unfold decodeCpiCallerSlots
  dsimp only
  rw [count]
  split
  · exact ⟨rfl, fun _ none => nomatch none⟩
  · rw [total]
    exact ⟨list, members⟩

/-- Every account that the runtime finds in the caller's table is one of the accounts of `accs`, with the data length
that memory has now. -/
theorem caller_slots_named (hv : ValidSerializedInput s ACC_MEM_LO accs ixLen) {orig : UInt64 → Option UInt64}
    (few : accs.length ≤ 255)
    (known : ∀ j (hj : j < accs.length), (accs[j]'hj).isDup = false →
      orig (accPtr ACC_MEM_LO accs j) = some (accs[j]'hj).dataLen)
    {mem : Ptr → UInt8} (same : ∀ x, CallerKeyByte ACC_MEM_LO accs x → mem x = s.mem x) :
    ∀ cs ∈ decodeCpiCallerSlots mem orig, ∃ j, ∃ hj : j < accs.length, (accs[j]'hj).isDup = false ∧
      cs.info.ownerPtr = accPtr ACC_MEM_LO accs j + ABI.accOwnerOffset ∧
      cs.info.lamportsPtr = accPtr ACC_MEM_LO accs j + ABI.accLamportsOffset ∧
      cs.info.dataPtr = accPtr ACC_MEM_LO accs j + ABI.accDataOffset ∧
      cs.info.infoPtr = accPtr ACC_MEM_LO accs j + 64 ∧ cs.info.dataLen = memReadU64 mem (cs.info.infoPtr + 16) := by
  intro cs member
  obtain ⟨list, members⟩ := walk_all hv few known same
  rw [list] at member
  obtain ⟨was, listed, rfl⟩ := List.mem_map.mp member
  obtain ⟨j, hj, full, -, info, owner, lamports, data⟩ := members was listed
  exact ⟨j, hj, full, owner, lamports, data, info, rfl⟩

/-- Account `k` is found in every state with the same count, markers, flags and addresses, whatever the data lengths
are now. -/
theorem CallerSlotCert.resized (c : CallerSlotCert s accs ixLen k m)
    (known : ∀ j (hj : j < accs.length), (accs[j]'hj).isDup = false →
      s.callerSlotOrigDataLens (accPtr ACC_MEM_LO accs j) = some (accs[j]'hj).dataLen)
    (lens : s'.callerSlotOrigDataLens = s.callerSlotOrigDataLens)
    (same : ∀ x, CallerKeyByte ACC_MEM_LO accs x → s'.mem x = s.mem x) :
    CallerSlotConsistent s' (accPtr ACC_MEM_LO accs k) m := by
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have high {mem : Ptr → UInt8} (agree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → mem x = s'.mem x) :
      ∀ x, CallerKeyByte ACC_MEM_LO accs x → mem x = s.mem x := fun x hx =>
    (agree x (Nat.le_trans stack (CallerHeaderByte.input_le c.valid hx.header))).trans (same x hx)
  unfold CallerSlotConsistent
  rw [lens]
  rcases c.consistent with ⟨none, -⟩ | ⟨cs, found, exec, key, lamports, -⟩
  · have empty {mem : Ptr → UInt8} (h : ∀ x, CallerKeyByte ACC_MEM_LO accs x → mem x = s.mem x) :
        decodeCpiCallerSlots mem s.callerSlotOrigDataLens = [] := by
      rw [(walk_all c.valid c.len known h).1, none]
      rfl
    exact .inl ⟨empty same, fun mem agree => empty (high agree)⟩
  · have address (j : Nat) (hj : j < accs.length) (full : (accs[j]'hj).isDup = false) {mem : Ptr → UInt8}
        (h : ∀ x, CallerKeyByte ACC_MEM_LO accs x → mem x = s.mem x) :
        memReadPubkey mem (accPtr ACC_MEM_LO accs j + ABI.accKeyOffset) =
          memReadPubkey s.mem (accPtr ACC_MEM_LO accs j + ABI.accKeyOffset) := by
      have eight := hdr_add_toNat c.valid hj full (o := ABI.accKeyOffset) (by decide)
      have e8 : ABI.accKeyOffset.toNat = 8 := rfl
      have e32 : (32 : UInt64).toNat = 32 := rfl
      have noWrap := c.valid.noWrap
      have total := accOffsetNat_add_stride_le_total hj
      have here := c.valid.accPtr_toNat (Nat.le_of_lt hj)
      have wide := nonDup_stride_ge c.valid hj full
      refine readPubkey_eq_of_memEqRange (s1 := { SvmState.empty with mem := mem }) (s2 := s) (by omega) fun x hx => ?_
      refine h x (.inr ⟨j, hj, ?_⟩)
      rw [ite_eq_right (by simp [full])]
      unfold inSpan at hx
      unfold inSpanNat
      omega
    have find {mem : Ptr → UInt8} (h : ∀ x, CallerKeyByte ACC_MEM_LO accs x → mem x = s.mem x) :
        (decodeCpiCallerSlots mem s.callerSlotOrigDataLens).find?
          (fun c => memEq32 mem c.info.keyPtr (AccountView.keyPtr (accPtr ACC_MEM_LO accs k))) =
          some (lengthIn mem cs) := by
      obtain ⟨list, members⟩ := walk_all c.valid c.len known h
      rw [list, List.find?_map]
      refine (congrArg (Option.map (lengthIn mem)) ((find_congr fun a member => ?_).trans found)).trans rfl
      obtain ⟨j, hj, full, at_, -⟩ := members a member
      change memEq32 mem a.info.keyPtr _ = memEq32 s.mem a.info.keyPtr _
      rw [Bool.eq_iff_iff, memEq32_iff_readPubkey { SvmState.empty with mem := mem }, memEq32_iff_readPubkey s, at_]
      change memReadPubkey mem _ = memReadPubkey mem (accPtr ACC_MEM_LO accs k + ABI.accKeyOffset) ↔
        memReadPubkey s.mem _ = memReadPubkey s.mem (accPtr ACC_MEM_LO accs k + ABI.accKeyOffset)
      rw [address j hj full h, address k c.lt c.nonDup h]
    refine .inr ⟨lengthIn s'.mem cs, find same, exec, key, lamports, fun mem agree => ?_⟩
    rw [find (high agree)]
    obtain ⟨j, hj, full, -, at_, -⟩ := (walk_all c.valid c.len known same).2 cs (List.mem_of_find?_eq_some found)
    have length : memReadU64 mem (cs.info.infoPtr + 16) = memReadU64 s'.mem (cs.info.infoPtr + 16) := by
      have eighty := hdr_add_toNat c.valid hj full (o := ABI.accDataLenOffset) (by decide)
      have e80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have noWrap := c.valid.noWrap
      have total := accOffsetNat_add_stride_le_total hj
      have here := c.valid.accPtr_toNat (Nat.le_of_lt hj)
      have wide := nonDup_stride_ge c.valid hj full
      have at80 : accPtr ACC_MEM_LO accs j + 64 + 16 = accPtr ACC_MEM_LO accs j + ABI.accDataLenOffset := by
        rw [u64_add_assoc]
        rfl
      rw [at_, at80, memReadU64_eq_readU64 { SvmState.empty with mem := mem }, memReadU64_eq_readU64 s']
      refine readU64_eq_of_memEqRange (by omega) fun x hx => agree x ?_
      unfold inSpan at hx
      omega
    unfold lengthIn
    rw [length]

end LeanSVM.Verify.CpiCallerTransport

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiCallerTransport."
