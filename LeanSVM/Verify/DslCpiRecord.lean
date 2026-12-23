import LeanSVM.Verify.DslBoundCpiSigner
import LeanSVM.Verify.DslSplForwardBridge
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslCpiRecord

INTERNAL. What the theorems on signed calls need in addition to `CallRecord` (`lean-svm#137`):
- `SentCpi.signer_of`: an account that a sent CPI marks as signer signed the transaction, or the signer group of the CPI
  is valid for it.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DslPdaQuery
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslCpiBind
open LeanSVM.Verify.TxForward TxCommitFrame

private theorem cpiSignedBySeeds_congr {mem : Ptr → UInt8} {pid : List UInt8} {k₁ k₂ groups count : Ptr}
    (hKey : memReadBytes mem k₁ 32 = memReadBytes mem k₂ 32) :
    cpiSignedBySeeds mem pid k₁ groups count = cpiSignedBySeeds mem pid k₂ groups count := by
  have hLoop : ∀ (n : Nat) (g : Ptr), cpiSignedBySeedsLoop mem pid k₁ g n = cpiSignedBySeedsLoop mem pid k₂ g n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro g
      simp only [cpiSignedBySeedsLoop, hKey, ih]
  unfold cpiSignedBySeeds
  simp only [hLoop]

section Signer

variable {ι : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

private theorem info_of_view {s : SvmState} {info : CpiAccountInfo} : ∀ {ip : Ptr} {views : List AccountView},
    info ∈ expectedCpiInfosList s ip views → ∃ a ∈ views, info.keyPtr = AccountView.keyPtr a ∧
      info.lamportsPtr = a + ABI.accLamportsOffset
  | _, [], h => (by cases h)
  | _, a :: _, h => by
    rcases List.mem_cons.mp h with rfl | hRest
    · exact ⟨a, List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨b, hb, hEq⟩ := info_of_view hRest
      exact ⟨b, List.mem_cons_of_mem _ hb, hEq⟩

/-- An account marked signer in a sent CPI signed the transaction, or the signer group of the CPI is valid for it. -/
theorem SentCpi.signer_of (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (index i) = true) {dirty : List (Fin ms.length)} {program : AccountView} {target : Pubkey}
    {data : IxBytes} {entries : BoundEntries ι} {s u t : SvmState} {call : CpiCallArgs}
    (h : SentCpi (Query.slotCursor b index) program target data entries s call u t)
    (hFrame : MemStackOr b.sPre u (dirtyData b dirty)) (hPriv : u.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hLens : u.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens) {i : ι} {w : Bool}
    (hEntry : (i, w, true) ∈ entries.list) :
    b.key (index i) ∈ sg ∨ cpiSignedBySeeds u.mem (call.inv u).callerProgramId
      (AccountView.keyPtr (b.slotPtr (index i))) (call.inv u).seedsPtr (call.inv u).seedsLen = true := by
  obtain ⟨ixBuf, groups, count, s₁, hTrace⟩ := h.bound
  have hSigner : ∀ {info : CpiAccountInfo} (j : Fin ms.length), b.nonDup j = true →
      info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset →
      (cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem info).1 = decide (b.key j ∈ sg) := by
    intro info j hj hLam
    change (cpiCallerPrivileges u.callerSlotPrivileges u.mem info).1 = _
    unfold cpiCallerPrivileges
    rw [hPriv, hLam, b.bundle_callerSlotPrivileges_at hj]
  have hMeta : expectedCpiMeta (b.slotPtr (index i)) (if w then 1 else 0) 1 ∈
      decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat := by
    rw [hTrace.metasEq]
    have hAll : ∀ es : List (ι × Bool × Bool), (i, w, true) ∈ es →
        expectedCpiMeta (b.slotPtr (index i)) (if w then 1 else 0) 1 ∈
          expectedCpiMetasList (toMetaEntries (Query.slotCursor b index) es) := by
      intro es hMem
      induction es with
      | nil => cases hMem
      | cons e rest ih =>
        rcases List.mem_cons.mp hMem with rfl | hRest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hRest)
    exact hAll _ hEntry
  obtain ⟨n, hn, hAt⟩ := List.getElem_of_mem hMeta
  have hAt' := (List.getElem?_eq_getElem hn).trans (congrArg some hAt)
  have hSlot := (CpiCallerTransport.callerSlotCert_of_serialized (m := false) b (full i) rfl).of_memStackOr hLens hFrame
    fun _ hx => CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots b hx
  rcases hSlot with ⟨hNil, _⟩ | ⟨cs, hFind, _, hCsKey, hCsLam, _⟩
  · have hEmpty : (call.inv u).callerSlots = [] := hNil
    obtain ⟨info, _, hSpec⟩ := resolveMeta hTrace.privValid hAt' (Or.inl (List.isEmpty_iff.mpr hEmpty))
      fun _ _ => Or.inl hEmpty
    have hPool : cpiInfoPool (call.inv u) = (call.inv u).infos := by
      unfold cpiInfoPool cpiExecSlotInfos
      rw [hEmpty]
      exact List.append_nil _
    have hMem := hSpec.member
    rw [hPool, hTrace.infosEq] at hMem
    obtain ⟨a, ha, hInfoKey, hInfoLam⟩ := info_of_view hMem
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
    have hKeys : ∀ j, memReadPubkey u.mem (AccountView.keyPtr (b.slotPtr (index j))) = b.key (index j) := fun j =>
      DslSplForward.slot_key_mid b (full j) hFrame
    have hSame : b.key (index e.1) = b.key (index i) := by
      have hKey := hSpec.key
      rw [hInfoKey] at hKey
      exact (hKeys e.1).symm.trans (hKey.trans (hKeys i))
    rcases hSpec.signer rfl with hTx | hSeeds
    · rw [hSigner (index e.1) (full e.1) hInfoLam, decide_eq_true_eq, hSame] at hTx
      exact Or.inl hTx
    · refine Or.inr ?_
      rw [hInfoKey] at hSeeds
      rwa [cpiSignedBySeeds_congr (k₂ := AccountView.keyPtr (b.slotPtr (index e.1))) (by
        rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem, hKeys, hKeys, hSame])]
  · have hLookup : cpiCallerSlotLookup u.mem (call.inv u) (AccountView.keyPtr (b.slotPtr (index i))) = some cs := hFind
    obtain ⟨_, _, _, hRest⟩ := (cpiMetasResolveOk_eq_true_iff u.mem (call.inv u)).mp hTrace.privValid
    have hLen : (call.inv u).metasLen ≠ 0 := fun hZero => by
      rw [decodeCpiMetas_length, hZero] at hn
      exact Nat.not_lt_zero _ hn
    obtain ⟨_, hBody⟩ := hRest hLen
    have hSome : (call.inv u).callerSlots.isEmpty = false := by
      unfold cpiCallerSlotLookup at hLookup
      cases hSlots : (call.inv u).callerSlots with
      | nil =>
        rw [hSlots] at hLookup
        cases hLookup
      | cons _ _ => rfl
    rw [hSome] at hBody
    have hOk := hBody _ hMeta
    change (match cpiCallerSlotLookup u.mem (call.inv u) (AccountView.keyPtr (b.slotPtr (index i))) with
      | none => False
      | some cs => _) at hOk
    rw [hLookup] at hOk
    have hAuth := hOk.2.2
    rw [hSigner (index i) (full i) hCsLam, hCsKey] at hAuth
    change ((false || decide (b.key (index i) ∈ sg)) || _) = true at hAuth
    rwa [Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hAuth

end Signer

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
