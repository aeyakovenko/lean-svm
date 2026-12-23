import LeanSVM.Verify.DslCpiRecord
import LeanSVM.Verify.DslPdaSeedFrame
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaSignerRun

Which address a declared call signs for (`lean-svm#137`). `signs_checked`: a call signed with the signer of a check
signs for the checked account and for no other key, if the writes before it left the seeds unchanged
(`flatBytes_writeWordsN`). It does not depend on the kind of handler.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.TxForward TxCommitFrame LeanSVM.Verify.DslStageRunKit
open LeanSVM.Verify.DslPostStage LeanSVM.Verify.CpiInvokeAuto

variable {ι : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem _root_.LeanSVM.Verify.Query.Key.fits_congr (k : Query.Key ι) {x y : Query.Inputs ι}
    (hSize : ∀ i, (y.acct i).data.size = (x.acct i).data.size) (hk : k.fits x) : k.fits y := by
  cases k with
  | program => trivial
  | account _ => trivial
  | owner _ => trivial
  | field i off =>
    simp only [Query.Key.fits, Query.Fits, hSize] at hk ⊢
    exact hk

/-- Bounds depend only on account sizes and the instruction. -/
theorem PdaSeeds.fits_congr (seeds : PdaSeeds ι) {x y : Query.Inputs ι}
    (hSize : ∀ i, (y.acct i).data.size = (x.acct i).data.size) (hIx : y.ix = x.ix) (h : seeds.fits x) :
    seeds.fits y := by
  have hKey : ∀ k : Query.Key ι, k.fits x → k.fits y := fun k hk => k.fits_congr hSize hk
  have hItem : ∀ item : PdaSeedItem ι, item.fits x → item.fits y := fun item hi => by
    cases item with
    | none => trivial
    | key k => exact hKey k hi
    | u64Ix off =>
      simp only [PdaSeedItem.fits, hIx] at hi ⊢
      exact hi
    | u64Field i off =>
      simp only [PdaSeedItem.fits, Query.Fits, hSize] at hi ⊢
      exact hi
    | u64Const _ => trivial
  exact ⟨hKey _ h.1, hItem _ h.2.1, hItem _ h.2.2.1, hItem _ h.2.2.2⟩

/-- The state decodes the same after more writes to stack memory. -/
theorem decodes_mid (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (index i) = true) {dirty : List (Fin ms.length)} {s s1 : SvmState}
    (hFrame : MemStackOr b.sPre s (dirtyData b dirty)) (hStack : MemStackOr s s1 (fun _ => False)) :
    Query.Decodes 0 (midInputs b index s) (Query.slotCursor b index) s1 := by
  rw [midInputs_eq_with b index s _ fun _ => rfl]
  refine decodeSlots_dirty_with b index full ((hFrame.trans hStack).weaken fun _ h => h.elim id False.elim) _
    (fun i => ?_) (Nat.zero_le _)
  apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
  intro k hk
  rw [readByteArray_size] at hk
  rw [byteArrayRead_readByteArray _ _ _ _ hk, byteArrayRead_readByteArray _ _ _ _ hk]
  have hInfo := b.slot_info (full i)
  have hD : (b.dataPtr (index i)).toNat = (b.slotPtr (index i)).toNat + 88 :=
    u64_add_toNat_noWrap (by
      change _ + 88 < _
      omega)
  have hK : (b.dataPtr (index i) + UInt64.ofNat k).toNat = (b.dataPtr (index i)).toNat + k :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have hHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact hStack _ fun h => h.elim (fun h => by omega) id

/-- `PdaSeeds.flatBytes_writeWords` for the writes to `k` accounts. -/
theorem PdaSeeds.flatBytes_writeWordsN [DecidableEq ι] (seeds : PdaSeeds ι) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (hInj : ∀ i j, index i = index j → i = j) (full : ∀ i, b.nonDup (index i) = true)
    (hFits : seeds.fits (Query.inputs c ms sg ix pid index)) : ∀ (k : Nat) (targets : Fin k → ι)
      (fs : Fin k → Contract.Words) (w : SvmState),
      (∀ i, Contract.Fits (b.acct (index (targets i))).data.size (fs i)) →
      (∀ i, seeds.apartFrom (targets i) ((fs i).map Prod.fst) = true) →
      seeds.flatBytes (midInputs b index (writeWordsN k (fun i => b.dataPtr (index (targets i))) fs w)) =
        seeds.flatBytes (midInputs b index w)
  | 0, _, _, _, _, _ => rfl
  | k + 1, targets, fs, w, hFit, hApart =>
    (seeds.flatBytes_writeWordsN b index hInj full hFits k (fun i => targets i.succ) (fun i => fs i.succ) _
      (fun i => hFit i.succ) fun i => hApart i.succ).trans
      (seeds.flatBytes_writeWords b index hInj full w (hFit 0) hFits (hApart 0))

/-- **The call signs for the checked account only.** An account that the call marks as signer signed the transaction or
    is the account that the check accepted. `s` is the state in which the call starts, and `x` are the inputs that the
    check accepted. The writes before the call must have left the seeds unchanged (`hSeeds`). -/
theorem signs_checked (chk : PdaGate ι) (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (index i) = true) {dirty : List (Fin ms.length)} {s t : SvmState} {x : Query.Inputs ι}
    {target : TargetKey ι} {reserve ixReserve : UInt64} {program : ι} {data : IxBytes} {entries : BoundEntries ι}
    {err : UInt64} (hFits : chk.seeds.fits (Query.inputs c ms sg ix pid index)) (hChk : chk.matchesPda x = true)
    (hProg : chk.seeds.prog = .program) (hPid : x.pid = pid) (hFrame : MemStackOr b.sPre s (dirtyData b dirty))
    (hCaller : s.callerProgramId = pubkeyToBytes pid) (hPriv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hLens : s.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (hSeeds : chk.seeds.flatBytes (midInputs b index s) = chk.seeds.flatBytes x)
    (hIxAl : ((ixReserve + 7) &&& 0xfffffffffffffff8) = ixReserve) (hIxFit : data.byteLen ≤ ixReserve.toNat)
    (hResAl : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (hResFit : 40 + 72 * entries.list.length ≤ reserve.toNat)
    (hRoom : STACK_MEM_LO.toNat + ixReserve.toNat + 160 + reserve.toNat ≤ s.stackSp.toNat ∧
      s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : invokeBoundExt target reserve ixReserve ((Query.slotCursor b index).slot program) data entries
      (some (.checked (chk.signer x))) (Query.slotCursor b index) err s = .ok () t)
    {i : ι} {w : Bool} (hEntry : (i, w, true) ∈ entries.list) :
    b.key (index i) ∈ sg ∨ b.key (index i) = chk.key.get x := by
  let y := midInputs b index s
  have hFitsY : chk.seeds.fits y :=
    chk.seeds.fits_congr (x := Query.inputs c ms sg ix pid index) (fun i => midAcct_data_size b s (index i)) rfl hFits
  have hKey := slotCursor_keyPtr_above b index full (.account program) trivial
  obtain ⟨call, u, hSent, hSign⟩ := invokeBoundExt_signs (x := y) (signer := chk.signer x)
    hIxAl hIxFit hResAl hResFit hRoom
    (fun e _ => by
      have hInfo := b.slot_info (full e.1)
      change ACC_MEM_LO.toNat ≤ (b.slotPtr (index e.1).val).toNat ∧ (b.slotPtr (index e.1).val).toNat + 88 ≤ 2 ^ 64
      exact ⟨by omega, by omega⟩)
    (Nat.le_trans hRoom.2 hKey.1) hKey.2 (fun s1 h => decodes_mid b index full hFrame h) hFitsY
    (chk.seeds.ptrsAbove_slotCursor b index full hRoom.2 hFits)
    (by
      change s.callerProgramId = pubkeyToBytes (chk.seeds.prog.get y)
      rw [hProg]
      exact hCaller) hRun
  have hFrameU : MemStackOr b.sPre u (dirtyData b dirty) := fun a hNot =>
    (hSent.above a (Nat.le_trans hRoom.2 (Nat.le_of_not_lt fun h => hNot (Or.inl h)))).trans (hFrame a hNot)
  have hWho := hSent.signer_of b index full hFrameU (hSent.rights.1.trans hPriv) (hSent.rights.2.trans hLens) hEntry
  refine hWho.imp_right fun hSigned => ?_
  rw [hSign] at hSigned
  have hRead : readPubkey u (AccountView.keyPtr (b.slotPtr (index i))) = b.key (index i) :=
    (b.slot_hdr_info_of_unchanged (full i) (b.hdr_unchanged_of_inDirtyDataSlots hFrameU (full i))).1
  rw [hRead] at hSigned
  refine (chk.signer_only hChk _).mp ?_
  rw [pdaMatchesBytes_eq_true_iff, PdaSeedSpecExt.flattenSeedBytes_seedList] at hSigned ⊢
  have hFlat : (chk.signer x).spec.flatBytes y = (chk.signer x).spec.flatBytes x := congrArg (· ++ [chk.bump x]) hSeeds
  have hId : (chk.signer x).prog.get y = chk.seeds.prog.get x := by
    change chk.seeds.prog.get y = _
    rw [hProg]
    exact hPid.symm
  rw [hFlat, hId] at hSigned
  exact hSigned

/-- The entries of a list, as the entries of a call. -/
private def listed {κ : Type} : List (κ × Bool × Bool) → BoundEntries κ
  | [] => BoundEntries.nil
  | e :: rest => BoundEntries.cons e.1 e.2.1 e.2.2 (listed rest)

private theorem listed_list {κ : Type} (es : List (κ × Bool × Bool)) : (listed es).list = es := by
  induction es with
  | nil => rfl
  | cons e rest ih => exact congrArg (e :: ·) ih

/-- `signs_checked` from the tables of the call, for code that wrote them itself: the accounts are named by their
position in the transaction. `s` is the state in which the handler makes the call, the signer is written in `s1`, and
`w` is the state in which the tables are written. -/
theorem signs_checked_tables (chk : PdaGate ι) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ i, b.nonDup (index i) = true) {dirty : List (Fin ms.length)}
    {s s1 s2 w u t : SvmState} {x : Query.Inputs ι} (hFits : chk.seeds.fits (Query.inputs c ms sg ix pid index))
    (hChk : chk.matchesPda x = true) (hProg : chk.seeds.prog = .program) (hPid : x.pid = pid)
    (hFrame : MemStackOr b.sPre s (dirtyData b dirty)) (hCaller : s.callerProgramId = pubkeyToBytes pid)
    (hPriv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hLens : s.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (hSeeds : chk.seeds.flatBytes (midInputs b index s) = chk.seeds.flatBytes x)
    {program : ι} {entries : List (Fin ms.length × Bool × Bool)} (all : ∀ e ∈ entries, b.nonDup e.1 = true)
    {data : IxBytes} (small : data.byteLen < 2 ^ 64) {call : CpiCallArgs} {dataPtr : Ptr}
    (wire : CpiInvokeSpec w u call (b.slotPtr (index program).val) ⟨dataPtr, data.len⟩
      (entries.map fun e => (b.slotPtr e.1.val, if e.2.1 then 1 else 0, if e.2.2 then 1 else 0))
      (entries.map fun e => b.slotPtr e.1.val))
    (signed : SignedCpiCallSpec call u t) (sent : memReadBytes u.mem dataPtr data.len.toNat = data.toBytes)
    (before : MemStackOr s s1 (fun _ => False)) (room : STACK_MEM_LO.toNat + 160 ≤ s1.stackSp.toNat ∧
      s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (written : (chk.signer x).write (Query.slotCursor b index) s1 = .ok call.seedsPtr s2) (one : call.seedsLen = 1)
    (below : w.stackSp = s2.stackSp) (same : ∀ a : Ptr, w.stackSp.toNat ≤ a.toNat → w.mem a = s2.mem a)
    (frame : MemStackOr b.sPre w (dirtyData b dirty)) (wCaller : w.callerProgramId = s.callerProgramId)
    (wPriv : w.callerSlotPrivileges = s.callerSlotPrivileges)
    (wLens : w.callerSlotOrigDataLens = s.callerSlotOrigDataLens)
    {k : Fin ms.length} {writable : Bool} (hEntry : (k, writable, true) ∈ entries) :
    b.key k ∈ sg ∨ b.key k = chk.key.get x := by
  have top : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  let y := midInputs b index s
  have hFitsY : chk.seeds.fits y :=
    chk.seeds.fits_congr (x := Query.inputs c ms sg ix pid index) (fun i => midAcct_data_size b s (index i)) rfl hFits
  have wTop : w.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := (chk.signer x).write_frame (Query.slotCursor b index) s1 room
    obtain ⟨v, ran, shape, -⟩ := this
    obtain ⟨_, is⟩ := SvmStep.ok.inj (written.symm.trans ran)
    rw [below, is, shape]
    change (s1.stackSp - 160).toNat ≤ _
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      change 160 ≤ s1.stackSp.toNat
      omega))]
    omega
  have hFrameU : MemStackOr b.sPre u (dirtyData b dirty) := fun a hNot =>
    (wire.above a (Nat.le_trans wTop (Nat.le_of_not_lt fun h => hNot (Or.inl h)))).trans (frame a hNot)
  have bytes : memReadBytes u.mem (call.inv u).dataPtr data.byteLen = data.toBytes := by
    have len : data.len.toNat = data.byteLen := by
      rw [data.lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by exact small)]
      rfl
    rw [wire.dataPtr, ← len]
    exact sent
  let slot : Fin entries.length → Fin ms.length := fun j => entries[j].1
  let es : BoundEntries (Fin entries.length) :=
    listed ((List.finRange entries.length).map fun j => (j, entries[j].2))
  have positions : (List.finRange entries.length).map (fun j => entries[j]) = entries := by
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp
  have metas : toMetaEntries (Query.slotCursor b slot) es.list =
      entries.map fun e => (b.slotPtr e.1.val, if e.2.1 then 1 else 0, if e.2.2 then 1 else 0) := by
    change (listed _).list.map _ = _
    rw [listed_list, List.map_map]
    conv => rhs; rw [← positions, List.map_map]
    rfl
  have infos : toAccountViews (Query.slotCursor b slot) es.list = entries.map fun e => b.slotPtr e.1.val := by
    change (listed _).list.map _ = _
    rw [listed_list, List.map_map]
    conv => rhs; rw [← positions, List.map_map]
    rfl
  have sentCpi : SentCpi (Query.slotCursor b slot) (b.slotPtr (index program).val)
      (readPubkey u (call.inv u).progKeyPtr) data es w call u t := by
    refine ⟨⟨dataPtr, call.seedsPtr, call.seedsLen, w, ?_⟩, bytes, ?_, wire.above,
      wire.privileges, wire.origDataLens⟩
    · rw [metas, infos]
      have len : data.len = UInt64.ofNat data.byteLen := data.lenEq
      rw [← len]
      exact ⟨wire, signed, rfl, wire.metas, wire.infos, ⟨rfl, rfl⟩, signed.privileges, by
        rw [signed.trace, wire.trace]⟩
    · rw [signed.trace, wire.trace]
  obtain ⟨n, hn, at_⟩ := List.getElem_of_mem hEntry
  have member : ((⟨n, hn⟩ : Fin entries.length), writable, true) ∈ es.list := by
    change _ ∈ (listed _).list
    rw [listed_list]
    exact List.mem_map.mpr ⟨⟨n, hn⟩, List.mem_finRange _, by
      change (_, entries[n].2) = _
      rw [at_]⟩
  have hWho := sentCpi.signer_of b slot (fun j => all _ (List.getElem_mem j.isLt)) hFrameU
    (wire.privileges.trans (wPriv.trans hPriv)) (wire.origDataLens.trans (wLens.trans hLens)) member
  have key : slot ⟨n, hn⟩ = k := by
    change entries[n].1 = k
    rw [at_]
  rw [key] at hWho
  refine hWho.imp_right fun hSigned => ?_
  have hPtrs := chk.seeds.ptrsAbove_slotCursor b index full (sp := s1.stackSp) room.2 hFits
  have hSign := (chk.signer x).write_signs (x := y) (decodes_mid b index full hFrame before) hFitsY room hPtrs written
    (m := u.mem) (fun a live => (wire.above a (by rw [below]; exact live)).trans
      (same a (by rw [below]; exact live))) (AccountView.keyPtr (b.slotPtr k.val))
  have nd : b.nonDup k = true := by
    rw [← key]
    exact all _ (List.getElem_mem _)
  have hRead : readPubkey u (AccountView.keyPtr (b.slotPtr k.val)) = b.key k :=
    (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots hFrameU nd)).1
  have caller : (call.inv u).callerProgramId = pubkeyToBytes ((chk.signer x).prog.get y) := by
    change u.callerProgramId = _
    rw [wire.caller, wCaller, hCaller]
    change _ = pubkeyToBytes (chk.seeds.prog.get y)
    rw [hProg]
    rfl
  have group : (call.inv u).seedsPtr = call.seedsPtr := rfl
  have count : (call.inv u).seedsLen = 1 := one
  rw [caller, group, count, hSign] at hSigned
  change pdaMatchesBytes _ _ (readPubkey u (AccountView.keyPtr (b.slotPtr k.val))) = true at hSigned
  rw [hRead] at hSigned
  refine (chk.signer_only hChk _).mp ?_
  rw [pdaMatchesBytes_eq_true_iff, PdaSeedSpecExt.flattenSeedBytes_seedList] at hSigned ⊢
  have hFlat : (chk.signer x).spec.flatBytes y = (chk.signer x).spec.flatBytes x := congrArg (· ++ [chk.bump x]) hSeeds
  have hId : (chk.signer x).prog.get y = chk.seeds.prog.get x := by
    change chk.seeds.prog.get y = _
    rw [hProg]
    exact hPid.symm
  rw [hFlat, hId] at hSigned
  exact hSigned

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
