import LeanSVM.Verify.CallLamports
import LeanSVM.Verify.CallRecord

/-!
# How long an account can be after a call (`lean-svm#188`)

`length_after`: a call makes no account of the called program more than 10240 bytes longer. For a writable account of
another owner the model has no such bound if the called program is linked, since it may have called others.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CallLength

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward TxCommitFrame
open LeanSVM.Verify.CpiInvokeAuto (MetaEntry SignedCpiCallSpec)
open LeanSVM.Verify.Handler (off_header slot_facts info_slot)

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- After the call, account `J`, which the called program owns, is at most 10240 bytes longer. -/
theorem length_after (b : TxSlotBundle c ms sg ix pid ms.length) {before w u : SvmState}
    {dirty : List (Fin ms.length)} (memory : MemStackOr b.sPre before (dirtyData b dirty))
    (keep : ∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = before.mem a)
    (stackHigh : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {call : CpiCallArgs} {program : AccountView} {ixSlice : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView}
    (wire : CpiInvokeAuto.CpiInvokeSpec w u call program ixSlice entries views)
    (named : ∀ a ∈ views, ∃ J : Fin ms.length, b.nonDup J = true ∧ a = b.slotPtr J.val)
    {done : SvmState} (signed : SignedCpiCallSpec call u done) (J : Fin ms.length)
    (nd : b.nonDup J = true)
    (owned : memEq32 u.mem (AccountView.ownerPtr (b.slotPtr J.val)) (call.inv u).progKeyPtr = true) :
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
    have lengthIs : info.dataLen = u.readU64 cell := by
      have listed := cpiActiveInfos_mem member
      rw [wire.infos] at listed
      obtain ⟨view, -, is, -, -⟩ := CallRecord.info_of_mem _ views wire.infosEnd listed
      have same_ : view = b.slotPtr J.val := by
        refine (UInt64.add_left_inj ABI.accLamportsOffset).mp ?_
        rw [← ptr, is]
        rfl
      have read : info.dataLen = w.readU64 cell := by
        change _ = w.readU64 (b.slotPtr J.val + ABI.accDataLenOffset)
        rw [← same_]
        exact congrArg CpiAccountInfo.dataLen is
      rw [read]
      refine (readU64_eq_of_memEqRange (by omega) fun z inside => ?_).symm
      have := inside.1
      exact wire.above z (by omega)
    obtain ⟨-, checked⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp signed.dataLens info member)
    change (if !cpiMetaAllowsWrite u.mem inv info then true
      else if !cpiGrowthOk inv info (memReadU64 prop (info.infoPtr + 16)) then false
      else if !memEq32 u.mem info.ownerPtr inv.progKeyPtr then _ else _) = true at checked
    rw [allows, owned] at checked
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at checked
    split at checked
    · cases checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨-, agree⟩, grown⟩, -⟩ := checked
    have unmoved : memReadU64 u.mem (info.lamportsPtr + 8) = info.dataLen := by
      rw [ptr, next, memReadU64_eq_readU64, lengthIs]
    have equal : memReadU64 prop (info.lamportsPtr + 8) = memReadU64 prop (info.infoPtr + 16) := by
      simp only [cpiLensAgree, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at agree
      rcases agree with equal | ⟨given, kept_⟩
      · exact equal.symm
      · rw [given, kept_, unmoved]
    have new : done.readU64 cell = ({ u with mem := prop } : SvmState).readU64 cell := by
      refine readU64_eq_of_memEqRange (by omega) fun x inside => ?_
      have := inside.1
      have := inside.2
      have within : x - (info.lamportsPtr + 8) < 8 := by
        rw [ptr, next]
        refine UInt64.lt_iff_toNat_lt.mpr ?_
        rw [UInt64.toNat_sub_of_le x _ (UInt64.le_iff_toNat_le.mpr inside.1)]
        omega
      refine (signed.writeback x).trans ?_
      exact cpiCommit_dataLen_byte u.mem prop inv info x (cpiModeOf u inv) member allows (Or.inl owned)
        (by rw [ptr, lam]; omega) unmoved equal within
    have old : info.dataLen.toNat = (b.acct J).data.size := (congrArg UInt64.toNat lengthIs).trans before_
    have now : done.readU64 cell = memReadU64 prop cell := new.trans (memReadU64_eq_readU64 _ _).symm
    change (done.readU64 cell).toNat ≤ _
    rw [ptr, next] at equal
    rw [now, equal]
    change (memReadU64 (CpiInvokeAuto.proposal call u) (info.infoPtr + 16)).toNat ≤ _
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
          unfold cpiAccountWritable cpiWriteWindowOf
          cases allows : cpiMetaAllowsWrite u.mem inv info with
          | false => simp
          | true =>
            refine absurd ⟨info, member, ptr, allows, ?_⟩ some_
            rw [same]
            exact owned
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
