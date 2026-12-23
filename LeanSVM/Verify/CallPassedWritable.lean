import LeanSVM.Verify.TransactionStepCpi

/-!
# A call that succeeded passed only accounts writable that it may pass (`lean-svm#191`)

The runtime refuses a call that passes an account writable, if the transaction does not have it writable, or if it is
executable. So after a call that succeeded both are known, and a handler need not check them.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CallPassedWritable

open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward TxCommitFrame
open LeanSVM.Verify.CpiInvokeAuto (SignedCpiCallSpec CpiInvokeSpec)

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The executable flag of a decoded account is the byte five before its key. -/
private theorem decoded_executable (mem : UInt64 → UInt8) (lens : UInt64 → Option UInt64) (cs : CpiCallerSlot) :
    ∀ (n : Nat) (p : UInt64), cs ∈ decodeCpiCallerSlotsLoop mem p n lens →
      cs.isExecutable = (mem (cs.info.keyPtr - ABI.accKeyOffset + ABI.accIsExecutableOffset) != 0)
  | 0, _, member => nomatch member
  | n + 1, p, member => by
    unfold decodeCpiCallerSlotsLoop at member
    split at member
    · rcases List.mem_cons.mp member with rfl | later
      · change _ = (mem (p + ABI.accKeyOffset - ABI.accKeyOffset + ABI.accIsExecutableOffset) != 0)
        rw [UInt64.add_sub_cancel]
      · exact decoded_executable mem lens cs n _ later
    · exact decoded_executable mem lens cs n _ member

/-- **An account that a successful call got writable is writable in the transaction and not executable.** -/
theorem writable_plain {b : TxSlotBundle c ms sg ix pid ms.length} {entries : List (Fin ms.length × Bool × Bool)}
    {call : CpiCallArgs} {program : AccountView} {data : ByteSlice} {w u post : SvmState} {dirty : List (Fin ms.length)}
    (wire : CpiInvokeSpec w u call program data
      (entries.map fun e => (b.slotPtr e.1.val, if e.2.1 then 1 else 0, if e.2.2 then 1 else 0))
      (entries.map fun e => b.slotPtr e.1.val))
    (signed : SignedCpiCallSpec call u post) (full : ∀ e ∈ entries, b.nonDup e.1 = true)
    (some_ : 0 < ms.length) (first : b.nonDup ⟨0, some_⟩ = true)
    (same : MemStackOr b.sPre w (dirtyData b dirty)) (low : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (rights : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (lens : w.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    {e : Fin ms.length × Bool × Bool} (member : e ∈ entries) (writable : e.2.1 = true) :
    metaIsWritable ms (b.key e.1) = true ∧ (b.acct e.1).executable = false := by
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have nd := full e member
  have info := b.slot_info nd
  have agree : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = w.mem x := fun x far => wire.above x (by omega)
  have slots : (call.inv u).callerSlots = decodeCpiCallerSlots u.mem w.callerSlotOrigDataLens := by
    rw [← wire.origDataLens]
    rfl
  have valid := serializeTx_valid_input_of_bounds c ms sg ix pid b.hB
  have specs : b.specs.length = ms.length := txAccSpecs_length c ms sg
  -- the call did not touch the first 88 bytes of an account, nor the number of accounts
  have header : ∀ i, b.nonDup i = true → ∀ k : UInt64, k.toNat < 88 →
      u.mem (b.slotPtr i.val + k) = b.sPre.mem (b.slotPtr i.val + k) := by
    intro i nd k small
    have at_ := b.slot_info nd
    have sum : (b.slotPtr i.val + k).toNat = (b.slotPtr i.val).toNat + k.toNat := u64_add_toNat_noWrap (by
      have := at_.2.1
      omega)
    refine (agree _ (by
      have := at_.1
      omega)).trans (b.hdr_unchanged_of_inDirtyDataSlots same nd _ ⟨?_, ?_⟩).symm
    · rw [sum]
      exact Nat.le_add_right _ _
    · rw [sum]
      have h88 : (88 : UInt64).toNat = 88 := rfl
      omega
  have number : memReadU64 u.mem ACC_MEM_LO = UInt64.ofNat ms.length := by
    refine Eq.trans (SplTokenSpecs.memReadU64_eq_of_span (by decide) fun x inside => ?_)
      (valid.numAccsEq.trans (congrArg UInt64.ofNat specs))
    have lo := inside.1
    have hi := inside.2
    refine (agree x (by omega)).trans (same x fun out => out.elim (fun small => by omega) ?_)
    rintro ⟨j, _, jnd, inData⟩
    have at_ := b.slot_info jnd
    have data : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
      u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := 88) (by
        have := at_.2.1
        change (b.slotPtr j.val).toNat + 88 < 2 ^ 64
        omega)
    have := inData.1
    have := at_.1
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega
  have count : (UInt64.ofNat ms.length).toNat = ms.length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    have := b.hB.1
    omega
  have start : ∀ accs : List SerializedAccSpec, accOffsetNat accs 0 = 0
    | [] => rfl
    | _ :: _ => rfl
  -- so the list of the caller's accounts is not empty
  have listed : (call.inv u).callerSlots ≠ [] := by
    rw [slots]
    unfold decodeCpiCallerSlots
    rw [number]
    obtain ⟨n, is⟩ : ∃ n, ms.length = n + 1 := ⟨ms.length - 1, by omega⟩
    have within : (UInt64.ofNat ms.length == 0 || decide (UInt64.ofNat ms.length > 255)) = false := by
      refine Bool.or_eq_false_iff.mpr ⟨beq_false_of_ne fun zero => ?_, decide_eq_false fun big => ?_⟩
      · rw [zero] at count
        exact absurd count (Nat.ne_of_lt some_)
      · have := UInt64.lt_iff_toNat_lt.mp big
        rw [count] at this
        exact absurd b.hB.1 (Nat.not_le_of_lt this)
    dsimp only
    rw [within, count, is]
    have marker : u.mem (ACC_MEM_LO + 8) = ABI.nonDupMarker := by
      have here : b.slotPtr 0 = ACC_MEM_LO + 8 := UInt64.toNat_inj.mp
        ((valid.accPtr_toNat (Nat.zero_le _)).trans (congrArg (ACC_MEM_LO.toNat + 8 + ·) (start _)))
      have same_ := header ⟨0, some_⟩ first 0 (by decide)
      rw [UInt64.add_zero] at same_
      rw [← here]
      exact same_.trans (b.slot_info first).2.2.1
    unfold decodeCpiCallerSlotsLoop
    rw [marker]
    exact List.cons_ne_nil _ _
  have consistent : AgaveAuto.CallerSlotConsistent w (b.slotPtr e.1.val) false :=
    (CpiCallerTransport.callerSlotCert_of_serialized b nd (m := false) rfl).of_memStackOr lens same
      fun _ inside => CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots b inside
  rcases consistent with none_ | ⟨cs, _, _, key, lamports, found⟩
  · exact absurd (slots.trans (none_.2 u.mem agree)) listed
  have look : cpiCallerSlotLookup u.mem (call.inv u) (AccountView.keyPtr (b.slotPtr e.1.val)) = some cs := by
    unfold cpiCallerSlotLookup
    rw [slots]
    exact found u.mem agree
  -- what the runtime checked about it
  have metaIn : expectedCpiMeta (b.slotPtr e.1.val) 1 (if e.2.2 then 1 else 0) ∈
      decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat := by
    rw [wire.metas]
    have all : ∀ es : List (Fin ms.length × Bool × Bool), e ∈ es →
        expectedCpiMeta (b.slotPtr e.1.val) 1 (if e.2.2 then 1 else 0) ∈ expectedCpiMetasList
          (es.map fun e => (b.slotPtr e.1.val, if e.2.1 then 1 else 0, if e.2.2 then 1 else 0)) := by
      intro es
      induction es with
      | nil => exact fun none => nomatch none
      | cons head tail ih =>
        intro found
        rcases List.mem_cons.mp found with rfl | later
        · refine List.mem_cons.mpr (Or.inl ?_)
          rw [writable]
          rfl
        · exact List.mem_cons_of_mem _ (ih later)
    exact all entries member
  have nz : (call.inv u).metasLen ≠ 0 := by
    intro zero
    rw [zero] at metaIn
    cases metaIn
  have checked := (((cpiMetasResolveOk_eq_true_iff u.mem (call.inv u)).mp signed.privileges).2.2.2 nz).2
  rw [ite_eq_right (by
    intro empty
    exact listed (List.isEmpty_iff.mp empty))] at checked
  have good := checked _ metaIn
  change match cpiCallerSlotLookup u.mem (call.inv u) (AccountView.keyPtr (b.slotPtr e.1.val)) with
    | none => False
    | some cs => _ at good
  rw [look] at good
  have both : ((cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem cs.info).2 && !cs.isExecutable) = true :=
    good.2.1
  obtain ⟨may, plain⟩ := Bool.and_eq_true_iff.mp both
  constructor
  · have table : (call.inv u).callerSlotPrivileges cs.info.lamportsPtr =
        some (decide (b.key e.1 ∈ sg), metaIsWritable ms (b.key e.1)) := by
      rw [lamports, ← b.bundle_callerSlotPrivileges_at nd, ← rights, ← wire.privileges]
      rfl
    unfold cpiCallerPrivileges at may
    rw [table] at may
    exact may
  · have byte : cs.isExecutable = (u.mem (b.slotPtr e.1.val + ABI.accIsExecutableOffset) != 0) := by
      have inList : cs ∈ (call.inv u).callerSlots := List.mem_of_find?_eq_some look
      rw [slots] at inList
      unfold decodeCpiCallerSlots at inList
      dsimp only at inList
      split at inList
      · cases inList
      have flag := decoded_executable _ _ cs _ _ inList
      rw [key] at flag
      change _ = (u.mem (b.slotPtr e.1.val + ABI.accKeyOffset - ABI.accKeyOffset + ABI.accIsExecutableOffset) != 0)
        at flag
      rwa [UInt64.add_sub_cancel] at flag
    have fields := txAccSpecs_nonDup_fields c ms sg e.1.isLt (b.hNonDup e.1 nd)
    have slot := valid.slotsValid e.1.val (Nat.lt_of_lt_of_eq e.1.isLt specs.symm)
    unfold ValidAccSlot at slot
    rw [ite_eq_right (by
      rw [b.hNonDup e.1 nd]
      exact Bool.false_ne_true)] at slot
    have flag : u.mem (b.slotPtr e.1.val + ABI.accIsExecutableOffset) =
        if (b.acct e.1).executable then 1 else 0 :=
      (header e.1 nd _ (by decide)).trans (slot.2.2.2.1.trans fields.2.2.2.2.2.1)
    rw [flag] at byte
    cases is : (b.acct e.1).executable with
    | false => rfl
    | true =>
      rw [is] at byte
      rw [byte] at plain
      cases plain

end LeanSVM.Verify.CallPassedWritable

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CallPassedWritable."
