import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.CallRecord

/-!
# What the accounts of a recorded call held

`CallRecord.Wired` says where the tables of a call were. `ends_of_wired` turns it into facts about the record's
`sent` and `returned`: each entry is one of the passed accounts, read before and after the call, and every account
passed writable is there.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.CallRecord

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslCpiBind

/-- What the two lists of the record of a call hold. `umem` is the memory in which the call was made, and `t` the state
    after it. -/
structure Ends (mid t : SvmState) (umem : UInt64 → UInt8) (entries : List MetaEntry) (views : List AccountView)
    (made : CpiCall) : Prop where
  /-- On the accounts, the call was made in the memory of `mid`. -/
  same : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → umem x = mid.mem x
  sent : ∀ x ∈ made.sent, ∃ a ∈ views, x = cpiSnapshot umem (expectedCpiInfo mid 0 a)
  returned : ∀ x ∈ made.returned, ∃ a ∈ views, x = cpiSnapshotLeft t.mem (expectedCpiInfo mid 0 a)
  writable : ∀ e ∈ entries, e.2.1 ≠ 0 → e.1 ∈ views → ∃ a ∈ views,
    memReadBytes umem (AccountView.keyPtr a) 32 = memReadBytes umem (AccountView.keyPtr e.1) 32 ∧
      cpiSnapshot umem (expectedCpiInfo mid 0 a) ∈ made.sent ∧
      cpiSnapshotLeft t.mem (expectedCpiInfo mid 0 a) ∈ made.returned

theorem ends_of_wired {mid t : SvmState} {program : AccountView} {entries : List MetaEntry} {views : List AccountView}
    {made : CpiCall} (wired : Wired mid t program entries views) (top : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (above : ∀ a ∈ views, ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 < 2 ^ 64)
    (one : t.cpiCalls = mid.cpiCalls ++ [made]) : ∃ umem, Ends mid t umem entries views made := by
  obtain ⟨s, u, call, ix, same, sp, wire, step⟩ := wired
  have signed := signedCall_of_run step
  have recorded : made = cpiCallOf u.mem t.mem (call.inv u) :=
    (List.singleton_inj.mp (List.append_inj' (one.symm.trans (cpiCalls_of_step step)) rfl).2)
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have here : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = mid.mem x := fun x far =>
    (wire.above x (by
      have := sp top
      omega)).trans (same x far)
  have length : ∀ a ∈ views, s.readU64 (a + ABI.accDataLenOffset) = mid.readU64 (a + ABI.accDataLenOffset) := by
    intro a member
    have := above a member
    have at80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := by
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      rw [u64_add_toNat_noWrap (by omega), h80]
    exact SplTokenSpecs.memReadU64_eq_of_span (by omega) fun x inside => same x (by
      have := inside.1
      omega)
  have shown : ∀ info ∈ (call.inv u).infos, ∃ a ∈ views, info.keyPtr = AccountView.keyPtr a ∧
      (∀ mem, cpiSnapshot mem info = cpiSnapshot mem (expectedCpiInfo mid 0 a)) ∧
      ∀ mem, cpiSnapshotLeft mem info = cpiSnapshotLeft mem (expectedCpiInfo mid 0 a) := by
    intro info member
    rw [wire.infos] at member
    obtain ⟨a, listed, fields, -, -⟩ := info_of_mem _ views wire.infosEnd member
    have key : info.keyPtr = AccountView.keyPtr a := by
      rw [fields]
      rfl
    refine ⟨a, listed, key, fun mem => ?_, fun mem => ?_⟩
    · rw [fields]
      unfold cpiSnapshot expectedCpiInfo
      dsimp only
      rw [length a listed]
    · rw [fields]
      rfl
  refine ⟨u.mem, here, fun x member => ?_, fun x member => ?_, fun e listed writes passed => ?_⟩
  · rw [recorded] at member
    obtain ⟨info, active, rfl⟩ := List.mem_map.mp member
    obtain ⟨a, among, -, read⟩ := shown info (cpiActiveInfos_mem active)
    exact ⟨a, among, read.1 _⟩
  · rw [recorded] at member
    obtain ⟨info, active, rfl⟩ := List.mem_map.mp member
    obtain ⟨a, among, -, read⟩ := shown info (cpiActiveInfos_mem active)
    exact ⟨a, among, read.2 _⟩
  · have meta_ : expectedCpiMeta e.1 e.2.1 e.2.2 ∈
        decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat := by
      rw [wire.metas]
      clear passed wire signed recorded shown
      induction entries with
      | nil => cases listed
      | cons head rest ih =>
        rcases List.mem_cons.mp listed with rfl | later
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih later)
    have written : (expectedCpiMeta e.1 e.2.1 e.2.2).isWritable = true := by
      simp only [expectedCpiMeta, bne_iff_ne]
      exact writes
    have nonempty : (call.inv u).metasLen ≠ 0 := by
      intro none
      rw [none] at meta_
      cases meta_
    have priv := signed.privileges
    have bounds : (call.inv u).metasPtr ≠ 0 ∧ (call.inv u).metasLen ≤ 255 := by
      have kept := priv
      unfold cpiPrivilegesValid at kept
      split at kept
      · cases kept
      · split at kept
        · cases kept
        · next fine =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, not_or,
            not_and] at fine
          exact ⟨fine.2 nonempty, UInt64.not_lt.mp (by simpa [GT.gt] using fine.1)⟩
    have inside : expectedCpiInfo s call.infosPtr e.1 ∈ (call.inv u).infos ∨
        ∃ info ∈ (call.inv u).infos, info.keyPtr = AccountView.keyPtr e.1 := by
      right
      rw [wire.infos]
      clear meta_ wire signed recorded shown priv bounds nonempty
      generalize call.infosPtr = q
      clear length above
      induction views generalizing q with
      | nil => cases passed
      | cons head rest ih =>
        rcases List.mem_cons.mp passed with rfl | later
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨info, member, key⟩ := ih later (q + 56)
          exact ⟨info, List.mem_cons_of_mem _ member, key⟩
    have found : ((call.inv u).infos.findIdx?
        (fun j => memEq32 u.mem j.keyPtr (expectedCpiMeta e.1 e.2.1 e.2.2).pubkeyPtr)).isSome := by
      rw [List.findIdx?_isSome, List.any_eq_true]
      rcases inside with member | ⟨info, member, key⟩
      · exact ⟨_, member, memEq32_self _ _⟩
      · exact ⟨info, member, by
          rw [key]
          exact memEq32_self _ _⟩
    obtain ⟨idx, index⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨bound, matched, -⟩ := List.findIdx?_eq_some_iff_getElem.mp index
    have active := mem_cpiActiveInfos_of_findIdx u.mem (call.inv u) ⟨nonempty, bounds.1, bounds.2⟩ meta_
      (cpiIsExecutableKey_eq_false_of_writable u.mem (call.inv u) _ nonempty priv meta_ written) index
      (List.getElem?_eq_getElem bound)
    obtain ⟨a, among, keyAt, read⟩ := shown _ (List.getElem_mem bound)
    refine ⟨a, among, ?_, ?_, ?_⟩
    · rw [keyAt] at matched
      rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem,
        (memEq32_iff_memReadPubkey ..).mp matched]
      rfl
    · rw [recorded, ← read.1]
      exact List.mem_map_of_mem active
    · rw [recorded, ← read.2]
      exact List.mem_map_of_mem active

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CallRecord.ends_of_wired"

end LeanSVM.Verify.CallRecord
