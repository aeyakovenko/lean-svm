import LeanSVM.Verify.CpiCallerReread
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.HandlerAuto

/-! Transport of the CPI caller-side obligations `AgaveAuto.CallerSlotConsistent` and
`SplTokenSpecs.accCallerWritable` across writes that avoid `CallerHeaderByte`.

`CallerSlotConsistent` quantifies over every memory agreeing above the stack, so it does not
transport on its own.  `CallerSlotCert`, established once on the serialized input, yields it at
every state reached by writes to account data, lamports and owners. -/

namespace LeanSVM.Verify.CpiCallerTransport

open LeanSVM LeanSVM.Verify AgaveAuto SplTokenSpecs HandlerAuto CpiCallerFrame

variable {s s' : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64} {W : Ptr → Prop}
  {k : Nat} {m : Bool}

/-- The premises of `CallerSlotConsistent.of_validInput` for slot `k`: the transportable form of
`CallerSlotConsistent s (accPtr ACC_MEM_LO accs k) mustBeNonExec`. -/
structure CallerSlotCert (s : SvmState) (accs : List SerializedAccSpec) (ixLen : UInt64) (k : Nat)
    (mustBeNonExec : Bool) : Prop where
  valid : ValidSerializedInput s ACC_MEM_LO accs ixLen
  len : accs.length ≤ 255
  lt : k < accs.length
  nonDup : (accs[k]'lt).isDup = false
  uniq : ∀ j (hj : j < k), (accs[j]'(by omega)).isDup = false →
    (accs[j]'(by omega)).key ≠ (accs[k]'lt).key
  exec : (!mustBeNonExec || !((accs[k]'lt).isExecutable != 0)) = true
  table : s.callerSlots = callerSlotsOfSpecs ACC_MEM_LO accs

/-- The record does not depend on the owners and balances that a reread takes from memory. -/
theorem callerSlotsOfSpecs_reread (t : SvmState) (input : Ptr) (accs : List SerializedAccSpec) :
    callerSlotsOfSpecs input (rereadSpecs t input accs) = callerSlotsOfSpecs input accs := by
  unfold callerSlotsOfSpecs
  rw [rereadSpecs_length]
  congr 1
  funext i
  rw [accPtr_rereadSpecs, show (rereadSpecs t input accs)[i]? = accs[i]?.map (fun a =>
      { a with owner := readPubkey t (AccountView.ownerPtr (accPtr input accs i))
               lamports := t.readU64 (accPtr input accs i + ABI.accLamportsOffset) })
    from List.getElem?_mapIdx]
  cases accs[i]? <;> rfl

namespace CallerSlotCert

/-- The slot is CPI-consistent at every state that kept the layout bytes and the original-length
table (constant outside CPI entry).  Lamports, owners and account data may differ freely. -/
theorem of_mem_eq (c : CallerSlotCert s accs ixLen k m)
    (hLens : s'.callerSlots = s.callerSlots)
    (hEq : ∀ x, CallerHeaderByte ACC_MEM_LO accs x → s'.mem x = s.mem x) :
    CallerSlotConsistent s' (accPtr ACC_MEM_LO accs k) m := by
  have hv := validSerializedInput_reread c.valid hEq
  have hL := rereadSpecs_length (s := s') (input := ACC_MEM_LO) (accs := accs)
  have hk : k < (rereadSpecs s' ACC_MEM_LO accs).length := hL ▸ c.lt
  have hs := hv.slotsValid k hk
  rw [accPtr_rereadSpecs, rereadSpecs_getElem] at hs
  unfold ValidAccSlot at hs
  simp only [c.nonDup, Bool.false_eq_true, ↓reduceIte] at hs
  have h := CallerSlotConsistent.of_validInput (mustBeNonExec := m) hv hk
    (by simpa only [rereadSpecs_getElem] using c.nonDup)
    (fun j hj hd => by
      simp only [rereadSpecs_getElem] at hd ⊢
      exact c.uniq j hj hd)
    (by rw [accPtr_rereadSpecs]
        exact (congrArg (fun v => !m || !(v != 0)) hs.2.2.2.1).trans c.exec)
    (hLens.trans (c.table.trans (callerSlotsOfSpecs_reread s' ACC_MEM_LO accs).symm))
  rwa [accPtr_rereadSpecs] at h

theorem consistent (c : CallerSlotCert s accs ixLen k m) :
    CallerSlotConsistent s (accPtr ACC_MEM_LO accs k) m :=
  c.of_mem_eq rfl fun _ _ => rfl

theorem of_memStackOr (c : CallerSlotCert s accs ixLen k m)
    (hLens : s'.callerSlots = s.callerSlots) (hM : MemStackOr s s' W)
    (hW : ∀ x, W x → ¬ CallerHeaderByte ACC_MEM_LO accs x) :
    CallerSlotConsistent s' (accPtr ACC_MEM_LO accs k) m :=
  c.of_mem_eq hLens fun x hx => hM x fun h => h.elim
    (fun hLt => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_trans hLt (by decide))
      (CallerHeaderByte.input_le c.valid hx)))
    (fun hw => hW x hw hx)

/-- The record of the account agrees with any state that kept the table and the layout bytes. -/
theorem recorded_of_mem_eq (c : CallerSlotCert s accs ixLen k m)
    (hLens : s'.callerSlots = s.callerSlots)
    (hEq : ∀ x, CallerHeaderByte ACC_MEM_LO accs x → s'.mem x = s.mem x) :
    CallerRecorded s' (accPtr ACC_MEM_LO accs k) := by
  have recorded := callerRecorded_of_table (validSerializedInput_reread c.valid hEq)
    (hLens.trans (c.table.trans (callerSlotsOfSpecs_reread s' ACC_MEM_LO accs).symm))
    (k := k) (rereadSpecs_length.symm ▸ c.lt) (by rw [rereadSpecs_getElem]; exact c.nonDup)
  rwa [accPtr_rereadSpecs] at recorded

theorem of_stepFrame (c : CallerSlotCert s accs ixLen k m)
    (hLens : s'.callerSlots = s.callerSlots) (hF : StepFrame W s s')
    (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hW : ∀ x, W x → ¬ CallerHeaderByte ACC_MEM_LO accs x) :
    CallerSlotConsistent s' (accPtr ACC_MEM_LO accs k) m :=
  c.of_memStackOr hLens (hF.to_memStackOr hSp) hW

theorem of_writesWithin {α : Type} {op : SolanaM α} {a : α} (c : CallerSlotCert s accs ixLen k m)
    (hLens : s'.callerSlots = s.callerSlots) (hOp : WritesWithin W op)
    (hOk : op s = .ok a s') (hW : ∀ x, W x → ¬ CallerHeaderByte ACC_MEM_LO accs x) :
    CallerSlotConsistent s' (accPtr ACC_MEM_LO accs k) m :=
  c.of_memStackOr hLens (MemStackOr.of_acc_writesWithin hOp hOk) hW

/-- The slot's `is_writable` flag is a layout byte, so layout-avoiding frames keep it. -/
theorem writableByte (c : CallerSlotCert s accs ixLen k m) :
    CallerHeaderByte ACC_MEM_LO accs (accPtr ACC_MEM_LO accs k + ABI.accIsWritableOffset) := by
  have h2 := hdr_add_toNat c.valid c.lt c.nonDup (o := ABI.accIsWritableOffset) (by decide)
  have e2 : ABI.accIsWritableOffset.toNat = 2 := rfl
  refine .inr (.inr ⟨k, c.lt, ?_⟩)
  simp only [c.nonDup, Bool.false_eq_true, ↓reduceIte, inSpanNat]
  exact .inl ⟨by omega, by omega⟩

end CallerSlotCert

section Bundle

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {progId : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix progId n) {i : Fin n}

/-- Canonical serialized inputs carry the certificate for every non-duplicate bundle slot. -/
theorem callerSlotCert_of_serialized (hnd : b.nonDup i = true)
    (hExec : (!m || !(b.acct i).executable) = true) :
    CallerSlotCert b.sPre b.specs (UInt64.ofNat ix.size) i.val m := by
  have hi : i.val < metas.length := Nat.lt_of_lt_of_le i.isLt b.hLen
  have hF := txAccSpecs_nonDup_fields c metas signers hi (b.hNonDup i hnd)
  have hLt : i.val < b.specs.length := (txAccSpecs_length c metas signers).symm ▸ hi
  refine ⟨b.validInput, (txAccSpecs_length c metas signers).symm ▸ b.hB.1, hLt, b.hNonDup i hnd,
    fun j hj hd => ?_, ?_, rfl⟩
  · have hjM : j < metas.length := Nat.lt_trans hj hi
    rw [show (b.specs[j]'(by omega)).key = _ from (txAccSpecs_nonDup_fields c metas signers hjM hd).1,
      show (b.specs[i.val]'hLt).key = _ from hF.1]
    exact txAccSpecs_nonDup_key_ne c metas signers hjM hi (Nat.ne_of_lt hj) hd (b.hNonDup i hnd)
  · rw [show (b.specs[i.val]'hLt).isExecutable = _ from hF.2.2.2.2.2.1]
    change (!m || !(c.acctOrEmpty (metas[i.val]'hi).key).executable) = true at hExec
    generalize (c.acctOrEmpty (metas[i.val]'hi).key).executable = e at hExec ⊢
    cases e
    · exact hExec
    · exact hExec

/-- Every non-duplicate account of the transaction agrees with the record, at any state that kept the table and
the layout bytes. -/
theorem callerRecorded_of_serialized (hnd : b.nonDup i = true) {s : SvmState}
    (table : s.callerSlots = b.sPre.callerSlots)
    (agree : ∀ x, CallerHeaderByte ACC_MEM_LO b.specs x → s.mem x = b.sPre.mem x) :
    CallerRecorded s (b.slotPtr i.val) :=
  (callerSlotCert_of_serialized (m := false) b hnd rfl).recorded_of_mem_eq table agree

/-- `b.inDirtyDataSlots` writes (account data only) avoid every layout byte. -/
theorem not_callerHeaderByte_of_inDirtyDataSlots {dirty : List Nat}
    (hx : b.inDirtyDataSlots dirty x) : ¬ CallerHeaderByte ACC_MEM_LO b.specs x := by
  obtain ⟨j, _, hnd, hIn⟩ := hx
  have hj : j.val < metas.length := Nat.lt_of_lt_of_le j.isLt b.hLen
  have hjS : j.val < b.specs.length := (txAccSpecs_length c metas signers).symm ▸ hj
  have hSz : (b.acct j).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 _ (List.getElem_mem hj)
  have hD : (b.dataPtr j.val).toNat = (accPtr ACC_MEM_LO b.specs j.val).toNat + 88 :=
    hdr_add_toNat b.validInput hjS (b.hNonDup j hnd) (o := ABI.accDataOffset) (by decide)
  have hLen : (b.specs[j.val]'hjS).dataLen.toNat = (b.acct j).data.size := by
    rw [show (b.specs[j.val]'hjS).dataLen = UInt64.ofNat (b.acct j).data.size from
      (txAccSpecs_nonDup_fields c metas signers hj (b.hNonDup j hnd)).2.2.2.2.2.2,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold inSpanNat at hIn
  exact CallerHeaderByte.not_body b.validInput hjS (b.hNonDup j hnd) (.inr ⟨by omega, by omega⟩)

end Bundle

/-! ### `accCallerWritable` -/

variable {acc : AccountView}

theorem accCallerWritable_of_mem_eq (hPriv : s'.callerSlotPrivileges = s.callerSlotPrivileges)
    (hEq : s'.mem (acc + ABI.accIsWritableOffset) = s.mem (acc + ABI.accIsWritableOffset)) :
    accCallerWritable s' acc = accCallerWritable s acc := by
  unfold accCallerWritable
  rw [hPriv, hEq]

theorem accCallerWritable_of_memStackOr (hPriv : s'.callerSlotPrivileges = s.callerSlotPrivileges)
    (hM : MemStackOr s s' W) (hHi : STACK_MEM_HI.toNat ≤ (acc + ABI.accIsWritableOffset).toNat)
    (hW : ¬ W (acc + ABI.accIsWritableOffset)) :
    accCallerWritable s' acc = accCallerWritable s acc :=
  accCallerWritable_of_mem_eq hPriv (hM _ fun h => h.elim (Nat.not_lt.mpr hHi) hW)

theorem accCallerWritable_of_stepFrame (hPriv : s'.callerSlotPrivileges = s.callerSlotPrivileges)
    (hF : StepFrame W s s') (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHi : STACK_MEM_HI.toNat ≤ (acc + ABI.accIsWritableOffset).toNat)
    (hW : ¬ W (acc + ABI.accIsWritableOffset)) :
    accCallerWritable s' acc = accCallerWritable s acc :=
  accCallerWritable_of_memStackOr hPriv (hF.to_memStackOr hSp) hHi hW

/-- With no pinned privilege for `acc`, a passing `requireWritable` is `accCallerWritable`. -/
theorem accCallerWritable_of_requireWritable {err : UInt64}
    (hLam : s.callerSlotPrivileges (acc + ABI.accLamportsOffset) = none)
    (hKey : s.callerSlotPrivileges (AccountView.keyPtr acc) = none)
    (hOk : requireWritable acc err s = .ok () s') : accCallerWritable s' acc = true := by
  obtain ⟨hNz, rfl⟩ := (requireWritable_ok_iff acc err s s').mp hOk
  unfold accCallerWritable
  rw [hLam, hKey]
  exact bne_iff_ne.mpr hNz

/-- On a serialized transaction the privilege is pinned, and a passing `requireWritable` on a
state that kept the pin and the writable byte still yields `accCallerWritable`. -/
theorem accCallerWritable_of_bundle_requireWritable {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) {i : Fin n} (hnd : b.nonDup i = true)
    {err : UInt64} (hPriv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hEq : s.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) =
      b.sPre.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset))
    (hOk : requireWritable (b.slotPtr i.val) err s = .ok () s') :
    accCallerWritable s' (b.slotPtr i.val) = true := by
  obtain ⟨hMeta, rfl⟩ := b.unpack_requireWritable_meta_of_eq hnd hEq hOk
  exact (accCallerWritable_iff_metaIsWritable c metas signers ix progId b.hB hPriv
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hnd)).mpr hMeta

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "LeanSVM.Verify.CpiCallerTransport.")

end LeanSVM.Verify.CpiCallerTransport
