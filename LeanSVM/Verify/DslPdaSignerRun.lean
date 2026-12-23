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

private theorem _root_.LeanSVM.Verify.Query.Key.fits_congr (k : Query.Key ι) {x y : Query.Inputs ι}
    (hSize : ∀ i, (y.acct i).data.size = (x.acct i).data.size) (hk : k.fits x) : k.fits y := by
  cases k with
  | program => trivial
  | account _ => trivial
  | owner _ => trivial
  | field i off =>
    simp only [Query.Key.fits, Query.Fits, hSize] at hk ⊢
    exact hk

/-- Bounds depend only on account sizes and the instruction. -/
private theorem PdaSeeds.fits_congr (seeds : PdaSeeds ι) {x y : Query.Inputs ι}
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
private theorem decodes_mid (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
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

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
