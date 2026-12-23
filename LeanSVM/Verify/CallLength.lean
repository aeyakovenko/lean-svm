import LeanSVM.Verify.CallLamports

/-!
# How long an account can be after a call (`lean-svm#188`)

`length_after`: a call makes no account more than 10240 bytes longer, whoever is called. The state must have no linked
programs, as it has none when an instruction starts.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CallLength

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.CpiInvokeAuto (MetaEntry SignedCpiCallSpec)
open LeanSVM.Verify.Handler (off_header slot_facts info_slot)

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

private theorem metas_linked : ∀ (es : List MetaEntry) (p : Ptr) (s t : SvmState),
    CpiInvokeAuto.writeMetasList p es s = .ok () t → t.linkedCalleeProgs = s.linkedCalleeProgs
  | [], _, _, _, run => by
    cases run
    rfl
  | _ :: rest, _, _, _, run => by
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp run
    refine (metas_linked rest _ _ _ tail).trans ?_
    cases head
    rfl

private theorem infos_linked : ∀ (views : List AccountView) (p : Ptr) (s t : SvmState),
    CpiInvokeAuto.writeInfosList p views s = .ok () t → t.linkedCalleeProgs = s.linkedCalleeProgs
  | [], _, _, _, run => by
    cases run
    rfl
  | _ :: rest, _, _, _, run => by
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp run
    refine (infos_linked rest _ _ _ tail).trans ?_
    cases head
    rfl

/-- Writing the tables of a call links no program. -/
theorem linked_kept {call : CpiCallArgs} {program : AccountView} {data : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} {s t : SvmState}
    (run : CpiInvokeAuto.marshal call program data entries views s = .ok () t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs := by
  obtain ⟨_, u, infos, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, v, metas, last⟩ := (bind_ok_iff ..).mp rest
  refine Eq.trans ?_ ((metas_linked _ _ _ _ metas).trans (infos_linked _ _ _ _ infos))
  cases last
  rfl

/-- After the call, account `J` is at most 10240 bytes longer. -/
theorem length_after (b : TxSlotBundle c ms sg ix pid ms.length) {before w u : SvmState}
    {dirty : List (Fin ms.length)} (memory : MemStackOr b.sPre before (dirtyData b dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a)
    (stackHigh : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {call : CpiCallArgs} {program : AccountView} {ixSlice : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeAuto.CpiInvokeSpec w u call program ixSlice entries views)
    (named : ∀ a ∈ views, ∃ J : Fin ms.length, b.nonDup J = true ∧ a = b.slotPtr J.val)
    {done : SvmState} (signed : SignedCpiCallSpec call u done) (direct : cpiModeOf u (call.inv u) = .direct)
    (J : Fin ms.length) (nd : b.nonDup J = true) :
    (done.readU64 (b.slotPtr J.val + ABI.accDataLenOffset)).toNat ≤ (b.acct J).data.size + 10240 := by
  let prop := CpiInvokeAuto.proposal call u
  let inv := call.inv u
  let cell : Ptr := b.slotPtr J.val + ABI.accDataLenOffset
  have facts := slot_facts b memory keep stackHigh wire
  obtain ⟨⟨low, fit⟩, -, -, len⟩ := facts J nd
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have room : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have at_ : cell.toNat = (b.slotPtr J.val).toNat + 80 := (u64_add_toNat_noWrap (by omega)).trans (by rw [h80])
  have lam : (b.slotPtr J.val + ABI.accLamportsOffset).toNat = (b.slotPtr J.val).toNat + 72 :=
    (u64_add_toNat_noWrap (by omega)).trans (by rw [h72])
  have next : b.slotPtr J.val + ABI.accLamportsOffset + 8 = cell := UInt64.toNat_inj.mp (by
    rw [u64_add_toNat_noWrap (by omega), lam, at_, h8])
  have before_ : (u.readU64 cell).toNat = (b.acct J).data.size := by
    have same : memEqRange u.mem w.mem cell 8 := fun z inside => by
      have := inside.1
      exact wire.above z (by omega)
    rw [readU64_eq_of_memEqRange (by omega) same]
    exact len
  by_cases some_ : ∃ info ∈ cpiActiveInfos u.mem inv, info.lamportsPtr = b.slotPtr J.val + ABI.accLamportsOffset ∧
      cpiMetaAllowsWrite u.mem inv info = true ∧ memEq32 u.mem info.ownerPtr inv.progKeyPtr = true
  · obtain ⟨info, member, ptr, allows, owned⟩ := some_
    have new : done.readU64 cell = ({ u with mem := prop } : SvmState).readU64 cell := by
      refine readU64_eq_of_memEqRange (by omega) fun x inside => ?_
      have := inside.1
      have := inside.2
      have within : decide (x - (info.lamportsPtr + 8) < 8) = true := by
        rw [ptr, next]
        refine decide_eq_true (UInt64.lt_iff_toNat_lt.mpr ?_)
        rw [UInt64.toNat_sub_of_le x _ (UInt64.le_iff_toNat_le.mpr inside.1)]
        omega
      refine (signed.writeback x).trans ?_
      have yes : cpiAddrWritable u.mem prop inv x (cpiModeOf u inv) = true := by
        refine List.any_eq_true.mpr ⟨info, member, ?_⟩
        unfold cpiAccountWritable cpiWriteWindowOf
        simp only [allows, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, owned, within,
          Bool.true_or, Bool.or_true, Bool.and_self]
      change (if cpiAddrWritable u.mem prop inv x (cpiModeOf u inv) then prop x else u.mem x) = prop x
      rw [yes]
      rfl
    have checked := List.all_eq_true.mp signed.dataLens info member
    change (if !cpiMetaAllowsWrite u.mem inv info then true
      else if !memEq32 u.mem info.ownerPtr inv.progKeyPtr then _ else _) = true at checked
    rw [allows, owned] at checked
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨oldLen, -⟩, equal⟩, grown⟩, -⟩ := checked
    rw [ptr, next] at oldLen equal
    have old : info.dataLen.toNat = (b.acct J).data.size := (congrArg UInt64.toNat oldLen).trans before_
    have now : done.readU64 cell = memReadU64 prop cell := new.trans (memReadU64_eq_readU64 _ _).symm
    change (done.readU64 cell).toNat ≤ _
    rw [now, ← equal]
    omega
  · have kept : done.readU64 cell = u.readU64 cell := by
      refine readU64_eq_of_memEqRange (by omega) fun x inside => ?_
      have := inside.1
      have := inside.2
      refine (signed.writeback x).trans ?_
      have no : cpiAddrWritable u.mem prop inv x (cpiModeOf u inv) = false := by
        refine List.any_eq_false.mpr fun info member => ?_
        obtain ⟨K, ndK, same, lowInfo⟩ := info_slot b wire named info member
        by_cases mine : K = J
        · subst mine
          have ptr : info.lamportsPtr = b.slotPtr K.val + ABI.accLamportsOffset := by
            rw [same]
            rfl
          rw [direct]
          unfold cpiAccountWritable cpiWriteWindowOf
          cases allows : cpiMetaAllowsWrite u.mem inv info with
          | false => simp
          | true =>
            have foreign : memEq32 u.mem info.ownerPtr inv.progKeyPtr = false :=
              Bool.eq_false_iff.mpr fun owned => some_ ⟨info, member, ptr, allows, owned⟩
            have off : decide (x - info.lamportsPtr < 8) = false := by
              rw [ptr]
              refine decide_eq_false fun lt => ?_
              have := UInt64.lt_iff_toNat_lt.mp lt
              rw [UInt64.toNat_sub_of_le x _ (UInt64.le_iff_toNat_le.mpr (by omega))] at this
              omega
            have mode : (CpiWritebackMode.direct == CpiWritebackMode.committed) = false := rfl
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, foreign, off, mode,
              Bool.and_false, Bool.or_false, Bool.false_and, not_false_eq_true]
        · rw [same]
          exact Bool.eq_false_iff.mp (off_header b nd ndK mine u.mem prop inv _ lowInfo (facts K ndK).2.2.2 (by omega)
            (by omega))
      change (if cpiAddrWritable u.mem prop inv x (cpiModeOf u inv) then prop x else u.mem x) = u.mem x
      rw [no]
      rfl
    change (done.readU64 cell).toNat ≤ _
    rw [kept, before_]
    omega

end LeanSVM.Verify.CallLength

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CallLength."
