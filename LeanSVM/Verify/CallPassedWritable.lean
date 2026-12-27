import LeanSVM.Verify.TransactionStepCpi

/-!
# A call that succeeded passed only accounts writable that it may pass (`lean-svm#191`)

The table writer refuses a meta that names a program account writable, and the runtime refuses a call that passes an
account writable which the transaction does not have writable. So after a call that succeeded both are known, and a
handler need not check them.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CallPassedWritable

open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward TxCommitFrame
open LeanSVM.Verify.CpiInvokeAuto (SignedCpiCallSpec CpiInvokeSpec)

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- **An account that a successful call got writable is writable in the transaction and not executable.** -/
theorem writable_plain {b : TxSlotBundle c ms sg ix pid ms.length} {entries : List (Fin ms.length × Bool × Bool)}
    {call : CpiCallArgs} {program : AccountView} {data : ByteSlice} {w u post : SvmState} {dirty : List (Fin ms.length)}
    (wire : CpiInvokeSpec w u call program data
      (entries.map fun e => (b.slotPtr e.1.val, if e.2.1 then 1 else 0, if e.2.2 then 1 else 0))
      (entries.map fun e => b.slotPtr e.1.val))
    (signed : SignedCpiCallSpec call u post) (full : ∀ e ∈ entries, b.nonDup e.1 = true)
    (some_ : 0 < ms.length) (_first : b.nonDup ⟨0, some_⟩ = true)
    (same : MemStackOr b.sPre w (dirtyData b dirty)) (low : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (rights : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (lens : w.callerSlots = b.sPre.callerSlots)
    {e : Fin ms.length × Bool × Bool} (member : e ∈ entries) (writable : e.2.1 = true) :
    metaIsWritable ms (b.key e.1) = true ∧ (b.acct e.1).executable = false := by
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have nd := full e member
  have info := b.slot_info nd
  have agree : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = w.mem x := fun x far => wire.above x (by omega)
  have slots : (call.inv u).callerSlots = w.callerSlots := wire.origDataLens
  have specs : b.specs.length = ms.length := txAccSpecs_length c ms sg
  have table : w.callerSlots = callerSlotsOfSpecs ACC_MEM_LO b.specs := lens.trans rfl
  have eK : e.1.val < b.specs.length := Nat.lt_of_lt_of_eq e.1.isLt specs.symm
  -- the record of the passed account
  have record : cpiSlotAt w.callerSlots (b.slotPtr e.1.val + ABI.accLamportsOffset) =
      some (callerSlotOfSpec (b.slotPtr e.1.val) (b.specs[e.1.val]'eK)) := by
    rw [table]
    exact b.validInput.cpiSlotAt_accPtr eK (b.hNonDup e.1 nd)
  -- so the list of the caller's accounts is not empty
  have listed : (call.inv u).callerSlots ≠ [] := by
    intro empty
    rw [← slots, empty] at record
    cases record
  have consistent : AgaveAuto.CallerSlotConsistent w (b.slotPtr e.1.val) false :=
    (CpiCallerTransport.callerSlotCert_of_serialized b nd (m := false) rfl).of_memStackOr lens same
      fun _ inside => CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots b inside
  rcases consistent.2 with none_ | ⟨cs, found, _, key, lamports, at_, same_⟩
  · exact absurd (slots.trans none_) listed
  have look : cpiCallerSlotLookup u.mem (call.inv u) (AccountView.keyPtr (b.slotPtr e.1.val)) = some cs := by
    unfold cpiCallerSlotLookup
    rw [slots, same_ u.mem agree]
    exact found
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
  have may : (cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem cs.info).2 = true := good.2.1
  constructor
  · have table : (call.inv u).callerSlotPrivileges cs.info.lamportsPtr =
        some (decide (b.key e.1 ∈ sg), metaIsWritable ms (b.key e.1)) := by
      rw [lamports, ← b.bundle_callerSlotPrivileges_at nd, ← rights, ← wire.privileges]
      rfl
    unfold cpiCallerPrivileges at may
    rw [table] at may
    exact may
  · have windows : ∀ d ∈ entries.map (fun e => (b.slotPtr e.1.val, (if e.2.1 then 1 else 0 : UInt8),
        (if e.2.2 then 1 else 0 : UInt8))), CpiInvokeAuto.AccWindow d.1 := by
      intro d among
      obtain ⟨f, listed_, rfl⟩ := List.mem_map.mp among
      have header := b.slot_info (full f listed_)
      change STACK_MEM_HI.toNat ≤ (b.slotPtr f.1.val).toNat ∧ (b.slotPtr f.1.val).toNat + 88 ≤ 2 ^ 64
      omega
    have zero : w.readU8 (b.slotPtr e.1.val + ABI.accIsExecutableOffset) = 0 := by
      rcases wire.plain windows _ (List.mem_map_of_mem member) with none_ | zero
      · simp only [writable, ↓reduceIte] at none_
        exact absurd none_ (by decide)
      · exact zero
    have at_ : (b.slotPtr e.1.val + ABI.accIsExecutableOffset).toNat = (b.slotPtr e.1.val).toNat + 3 :=
      u64_add_ofNat_toNat_noWrap (k := 3) (by omega)
    have before : b.sPre.readU8 (b.slotPtr e.1.val + ABI.accIsExecutableOffset) = 0 := by
      refine Eq.trans ?_ zero
      have inside : inSpan (b.slotPtr e.1.val) 88 (b.slotPtr e.1.val + ABI.accIsExecutableOffset) := by
        have size : (88 : UInt64).toNat = 88 := rfl
        unfold inSpan
        omega
      exact (b.hdr_unchanged_of_inDirtyDataSlots same nd) _ inside
    cases is : (b.acct e.1).executable with
    | false => rfl
    | true =>
      have slot := b.validInput.slotsValid e.1.val eK
      unfold ValidAccSlot at slot
      simp only [show (b.specs[e.1.val]'eK).isDup = false from b.hNonDup e.1 nd, Bool.false_eq_true,
        ↓reduceIte] at slot
      have byte := before.symm.trans slot.2.2.2.1
      rw [show (b.specs[e.1.val]'eK).isExecutable = if (b.acct e.1).executable then 1 else 0 from
        (txAccSpecs_nonDup_fields c ms sg e.1.isLt (b.hNonDup e.1 nd)).2.2.2.2.2.1, is] at byte
      exact absurd byte (by decide)

end LeanSVM.Verify.CallPassedWritable

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CallPassedWritable."
