import LeanSVM.Verify.DslBoundCpiSigner
import LeanSVM.Verify.DslSignedCpi
import LeanSVM.Verify.DslCpiTraceErr
import LeanSVM.Verify.DslPdaSeedFrame
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslPdaSignerRun

Which address a handler signs for (`lean-svm#137`):
- `signs_checked`: a bound CPI signed with the signer of a check signs for the checked account and for no other key.
  It does not depend on the kind of handler: `s` is any state in which the seeds are still those of the check.
- `SignedCpiHandler.run_signs`, `SignedCpiHandler.entry_signs`: the same for a successful run of a whole handler, from
  the start of the transaction. The handler may write to an account that holds seeds.
- `ReadsClock`: the condition on the clock, with `noClock_reads` and `getClockSlot_reads`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslPdaQuery
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.TxForward TxCommitFrame LeanSVM.Verify.DslStageRunKit
open LeanSVM.Verify.DslPostStage LeanSVM.Verify.CpiInvokeAuto

variable {ι α β : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- Bounds depend only on account sizes and the instruction. -/
private theorem PdaSeeds.fits_congr (seeds : PdaSeeds ι) {x y : Query.Inputs ι}
    (hSize : ∀ i, (y.acct i).data.size = (x.acct i).data.size) (hIx : y.ix = x.ix) (h : seeds.fits x) :
    seeds.fits y := by
  have hKey : ∀ k : Query.Key ι, k.fits x → k.fits y := fun k hk => by
    cases k with
    | program => trivial
    | account _ => trivial
    | owner _ => trivial
    | field i off =>
      simp only [Query.Key.fits, Query.Fits, hSize] at hk ⊢
      exact hk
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

/-- **The CPI signs for exactly the checked account.** A CPI with the signer of the check signs for
    the key of the checked account and for no other key. `s` is the state in which the CPI starts. The handler may have
    written to the data of the accounts `dirty` before, if this left the seeds unchanged (`hSeeds`, see
    `PdaSeeds.flatBytes_writeWords`). `SentCpi` ties `u` to this call: it is the state that the runtime received. -/
theorem signs_checked (spec : BoundCpiSpecExt ι α β) (chk : PdaCheck ι)
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ i, b.nonDup (index i) = true) {dirty : List (Fin ms.length)} {s t : SvmState} {a : α} {slot : UInt64}
    {v : β} (hBnd : chk.bounded (Query.inputs c ms sg ix pid index))
    (hChk : chk.matchesPda (Query.inputs c ms sg ix pid index) = true) (hProg : chk.prog = .program)
    (hSigner : spec.signer a slot v = some (chk.signer (Query.inputs c ms sg ix pid index)))
    (hFrame : MemStackOr b.sPre s (dirtyData b dirty)) (hCaller : s.callerProgramId = pubkeyToBytes pid)
    (hSeeds : chk.flatBytes (midInputs b index s) = chk.flatBytes (Query.inputs c ms sg ix pid index))
    (hIxAl : ((spec.ixReserve + 7) &&& 0xfffffffffffffff8) = spec.ixReserve)
    (hIxFit : (spec.data a slot v).byteLen ≤ spec.ixReserve.toNat)
    (hResAl : ((spec.reserve + 7) &&& 0xfffffffffffffff8) = spec.reserve)
    (hResFit : 40 + 72 * (spec.entries a slot v).list.length ≤ spec.reserve.toNat)
    (hRoom : STACK_MEM_LO.toNat + spec.ixReserve.toNat + 160 + spec.reserve.toNat ≤ s.stackSp.toNat ∧
      s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : spec.toAfter a slot v (Query.slotCursor b index) s = .ok () t) :
    ∃ (call : CpiCallArgs) (u : SvmState),
      SentCpi (Query.slotCursor b index) ((Query.slotCursor b index).slot spec.progSlot)
        (spec.target.read s (Query.slotCursor b index)) (spec.data a slot v) (spec.entries a slot v) s call u t ∧
      ∀ keyPtr : Ptr, cpiSignedBySeeds u.mem (call.inv u).callerProgramId keyPtr (call.inv u).seedsPtr
          (call.inv u).seedsLen = true ↔
        readPubkey u keyPtr = (Query.inputs c ms sg ix pid index).key chk.account := by
  let x := Query.inputs c ms sg ix pid index
  let y := midInputs b index s
  have hCanon : chk.canonical y = chk.canonical x := by
    unfold PdaSeeds.canonical
    rw [hSeeds, hProg]
    rfl
  have hSame : chk.signer y = chk.signer x := by
    unfold PdaCheck.signer PdaCheck.bump
    rw [hCanon]
  have hChkY : chk.matchesPda y = true := by
    rw [← hChk]
    unfold PdaCheck.matchesPda
    rw [hCanon]
    rfl
  have hBndY : chk.toPdaSeeds.fits y :=
    chk.toPdaSeeds.fits_congr (x := x) (fun i => midAcct_data_size b s (index i)) rfl hBnd
  have hKey := slotCursor_keyPtr_above b index full (.account spec.progSlot) trivial
  have hRun' : invokeBoundExt spec.target spec.reserve spec.ixReserve ((Query.slotCursor b index).slot spec.progSlot)
      (spec.data a slot v) (spec.entries a slot v) (some (chk.signer y)) (Query.slotCursor b index)
      spec.err s = .ok () t := by
    rw [hSame, ← hSigner]
    exact hRun
  obtain ⟨call, u, hSent, hSign⟩ := invokeBoundExt_signs (x := y) (signer := chk.signer y)
    hIxAl hIxFit hResAl hResFit hRoom
    (fun e _ => by
      have hInfo := b.slot_info (full e.1)
      change ACC_MEM_LO.toNat ≤ (b.slotPtr (index e.1).val).toNat ∧ (b.slotPtr (index e.1).val).toNat + 88 ≤ 2 ^ 64
      exact ⟨by omega, by omega⟩)
    (Nat.le_trans hRoom.2 hKey.1) hKey.2 (fun s1 h => decodes_mid b index full hFrame h) hBndY
    (chk.gate.ptrsAbove_slotCursor b index full hRoom.2 hBnd).1
    (by
      change s.callerProgramId = pubkeyToBytes (chk.prog.get y)
      rw [hProg]
      exact hCaller) hRun'
  exact ⟨call, u, hSent, fun keyPtr => by
    rw [hSign keyPtr]
    exact chk.signer_only hChkY _⟩

private theorem dirtyData_mono {b : TxSlotBundle c ms sg ix pid ms.length} {d₁ d₂ : List (Fin ms.length)}
    (hSub : d₁ ⊆ d₂) {a : Ptr} (h : dirtyData b d₁ a) : dirtyData b d₂ a := by
  obtain ⟨k, hk, hRest⟩ := h
  exact ⟨k, List.map_subset _ hSub hk, hRest⟩

private theorem writeWords_same (p : Ptr) (s : SvmState) (fs : Contract.Words) :
    (Contract.writeWords p s fs).stackSp = s.stackSp ∧ SameMeta s (Contract.writeWords p s fs) := by
  induction fs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons f rest ih => exact ih (s.writeU64 (p + f.1) f.2)

/-- `clock` returns `slot` after the check, changes only free stack memory and takes at most 40 bytes of it. `s₀` is
    the state before the check, which takes 144 bytes. -/
def ReadsClock (clock : SolanaM UInt64) (s₀ : SvmState) (slot : UInt64) : Prop :=
  ∀ s1, SameMeta s₀ s1 → s1.stackSp = s₀.stackSp - 144 →
    ∃ w, clock s1 = .ok slot w ∧ MemStackOr s1 w (fun _ => False) ∧ SameMeta s1 w ∧
      s₀.stackSp.toNat ≤ w.stackSp.toNat + 184 ∧ w.stackSp.toNat ≤ s₀.stackSp.toNat

private theorem sub_144 {s₀ s1 : SvmState} (hSp : STACK_MEM_LO.toNat + 200 ≤ s₀.stackSp.toNat)
    (h : s1.stackSp = s₀.stackSp - 144) : s1.stackSp.toNat = s₀.stackSp.toNat - 144 := by
  rw [h]
  exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
    change 144 ≤ _
    omega))

/-- A handler without a clock. -/
theorem noClock_reads {s₀ : SvmState} (hSp : STACK_MEM_LO.toNat + 200 ≤ s₀.stackSp.toNat) :
    ReadsClock noClock s₀ 0 := fun s1 _ hSp1 => by
  have hNat := sub_144 hSp hSp1
  exact ⟨s1, (noClock_exec s1).run, MemStackOr.refl s1 _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩

/-- The real clock, with the slot of the start state `s₀`. -/
theorem getClockSlot_reads {s₀ : SvmState} (hSp : STACK_MEM_LO.toNat + 200 ≤ s₀.stackSp.toNat ∧
      s₀.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hAlign : s₀.stackSp.toNat % 8 = 0) :
    ReadsClock getClockSlot s₀ s₀.slot := by
  intro s1 hMeta hSp1
  have hNat := sub_144 hSp.1 hSp1
  obtain ⟨r, w, hTime, hSlot, hSpW⟩ := fwd_getClockSlot s1 (by
    constructor
    all_goals omega) (by omega)
  have hTrace := DslCpiTraceErr.PreservesCpiTraceBoth.getClockSlot.1 s1 r w hTime.run
  have hPres := SvmMetaPres.getClockSlot s1 r w hTime.run
  rw [hSlot, hMeta.1] at hTime
  have h40 : (s1.stackSp - 40).toNat = s1.stackSp.toNat - 40 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      change 40 ≤ _
      omega))
  rw [← hSpW] at h40
  exact ⟨w, hTime.run, hTime.mem, ⟨hTime.slotEq, hTime.clockUnixTs, hTime.clockEpoch, hTrace,
    hPres.2.2.2.2.2.2.1, hPres.2.2.2.2.2.2.2⟩, by omega, by omega⟩

namespace SignedCpiHandler
variable [DecidableEq ι] {len : UInt64}

/-- **A successful run signs for exactly the account `authority`.** If `h` succeeds, the check matched, the run sent one
    CPI, and the runtime accepts the signer group of that CPI for the key of `authority` and for no other key.
    - Start: `s₀` is the serialized transaction, with any CPI handler, so the theorem holds for every callee.
    - Conclusion: `a`, `v`, `fs₁` and `fs₂` are what the handler read, computed and wrote. `mid` is the state after the
      writes, and `u` the state in which the runtime received the call. -/
theorem run_signs (h : SignedCpiHandler ι len α β) (safe : ∀ signer, (h.handler signer).toCpiUpdate2.Safe)
    (bound : ∀ signer, (h.handler signer).toCpiUpdate2.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (hInj : ∀ i j, index i = index j → i = j)
    (full : ∀ i, b.nonDup (index i) = true) {s₀ : SvmState} (hMem : s₀.mem = b.sPre.mem)
    (hCaller : s₀.callerProgramId = pubkeyToBytes pid) (hSp : s₀.stackSp = STACK_MEM_HI)
    {clock : SolanaM UInt64} {slot : UInt64} (time : ReadsClock clock s₀ slot) {post : SvmState}
    (hRun : h.run clock (Query.slotCursor b index) s₀ = .ok () post) :
    let x := Query.inputs c ms sg ix pid index
    let g := h.handler (h.authority.signer x)
    let cur := Query.slotCursor b index
    h.authority.matchesPda x = true ∧
    ∃ a v fs₁ fs₂ mid call u, g.eval x slot = .ok (a, v, fs₁, fs₂) ∧
      MemStackOr s₀ mid (dirtyData b [index h.first, index h.second]) ∧
      SentCpi cur (cur.slot h.progSlot) (h.target.read mid cur) (h.data a slot v) (h.entries a slot v)
        mid call u post ∧
      post.cpiTrace = s₀.cpiTrace ++ [call.inv u] ∧
      ∀ keyPtr : Ptr, cpiSignedBySeeds u.mem (call.inv u).callerProgramId keyPtr (call.inv u).seedsPtr
          (call.inv u).seedsLen = true ↔ readPubkey u keyPtr = x.key h.authority.account := by
  intro x g cur
  let chk := h.authority
  let cpi := h.cpi (chk.signer x)
  have hStack := h.stack
  have hSpLo : STACK_MEM_LO.toNat + 344 ≤ s₀.stackSp.toNat := by
    rw [hSp]
    omega
  have hSpHi : s₀.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSp]
    exact Nat.le_refl _
  have hAlign : s₀.stackSp.toNat % 8 = 0 := by
    rw [hSp]
    decide
  have hStart : MemStackOr b.sPre s₀ (fun _ => False) := fun a _ => congrFun hMem a
  have hDec : Query.Decodes 0 x cur s₀ := Query.decodeSlots b index full hStart (Nat.zero_le _)
  have hBnd : chk.bounded x := Classical.byContradiction fun hOob => by
    have hErr := runWithSigner_oob_rejects chk (fun signer => (h.handler signer).run clock) h.owned hDec hOob
    cases hErr.symm.trans hRun
  obtain ⟨hM, s1, hBody, hFrame1, hMeta1, hSp1⟩ := runWithSigner_ok_elim chk
    (fun signer => (h.handler signer).run clock) h.owned hDec hBnd ⟨by omega, hSpHi⟩ hAlign
    (chk.gate.ptrsAbove_slotCursor b index full hSpHi hBnd) hRun
  refine ⟨hM, ?_⟩
  obtain ⟨w, hClock, hFrameW, hMetaW, hSpW⟩ := time s1 hMeta1 hSp1
  let u := g.toCpiUpdate2
  have hFrame1' : MemStackOr b.sPre s1 (fun _ => False) :=
    (hStart.trans hFrame1).weaken fun _ hF => hF.elim id id
  have hPerf := u.performs (bound _) (x := x) (p := cur) b.ixSlice_len_toNat
    (Query.decodeSlots b index full hFrame1') hClock
  have hBody' : u.run clock cur s1 = .ok () post := hBody
  rw [hBody'] at hPerf
  cases hEv : u.eval x slot with
  | error e =>
    rw [hEv] at hPerf
    obtain ⟨_, hErr⟩ := hPerf
    cases hErr
  | ok r =>
    obtain ⟨a, v, fs₁, fs₂⟩ := r
    rw [hEv] at hPerf
    obtain ⟨_, _, _, fit₁, _, _, fit₂⟩ := safe _ x slot a v fs₁ fs₂ hEv
    obtain ⟨_, _, _, hFs₁, hFs₂⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
    let dirty := [index u.first, index u.second]
    let mid₁ := Contract.writeWords (b.dataPtr (index u.first)) w fs₁
    let mid := Contract.writeWords (b.dataPtr (index u.second)) mid₁ fs₂
    have hCpi : cpi.toAfter a slot v cur mid = .ok () post :=
      (hPerf.trans ((wordStores_eq_local ..).trans (wordStores_eq_local ..))).symm
    have hClean : MemStackOr b.sPre w (fun _ => False) :=
      (hFrame1'.trans hFrameW).weaken fun _ hF => hF.elim id id
    have hW : MemStackOr b.sPre w (dirtyData b dirty) := hClean.weaken fun _ hF => hF.elim
    have h₁ : MemStackOr w mid₁ (dirtyData b dirty) :=
      (writeWords_memStackOr w (full u.first) fit₁).weaken fun _ hx => dirtyData_mono (by simp [dirty]) hx
    have h₂ : MemStackOr mid₁ mid (dirtyData b dirty) :=
      (writeWords_memStackOr mid₁ (full u.second) fit₂).weaken fun _ hx => dirtyData_mono (by simp [dirty]) hx
    have hFrame : MemStackOr b.sPre mid (dirtyData b dirty) := (hW.trans_same h₁).trans_same h₂
    have hSeeds : chk.flatBytes (midInputs b index mid) = chk.flatBytes x := by
      have hA₁ := h.apart₁ a slot v
      have hA₂ := h.apart₂ a slot v
      refine (chk.toPdaSeeds.flatBytes_writeWords b index hInj full mid₁ fit₂ hBnd (hFs₂ ▸ hA₂)).trans ?_
      refine (chk.toPdaSeeds.flatBytes_writeWords b index hInj full w fit₁ hBnd (hFs₁ ▸ hA₁)).trans ?_
      rw [midInputs_clean b index full hClean]
    have hSame₁ := writeWords_same (b.dataPtr (index u.first)) w fs₁
    have hSame₂ := writeWords_same (b.dataPtr (index u.second)) mid₁ fs₂
    have hMeta : SameMeta s₀ mid := ((hMeta1.trans hMetaW).trans hSame₁.2).trans hSame₂.2
    have hMidSp : mid.stackSp = w.stackSp := hSame₂.1.trans hSame₁.1
    obtain ⟨call, q, hSent, hSign⟩ := signs_checked cpi chk b index full hBnd hM h.owned rfl hFrame
      (hMeta.2.2.2.2.1.trans hCaller) hSeeds h.ixAligned (h.ixFits a slot v) h.aligned (h.fits a slot v) (by
        change STACK_MEM_LO.toNat + h.ixReserve.toNat + 160 + h.reserve.toNat ≤ mid.stackSp.toNat ∧ _
        rw [hMidSp]
        have hTop : s₀.stackSp.toNat = STACK_MEM_HI.toNat := congrArg UInt64.toNat hSp
        exact ⟨by omega, by omega⟩) hCpi
    refine ⟨a, v, fs₁, fs₂, mid, call, q, hEv, fun p hp => ?_, hSent, ?_, hSign⟩
    · rw [hMem]
      exact hFrame p hp
    · rw [hSent.trace, hMeta.2.2.2.1]

/-- **`run_signs` for the entry point**, on every serialized transaction whose first `n` accounts are different. If
    `h.entry` succeeds, account `authority` is at the canonical address of its seeds. The program sent one CPI,
    `call`, which the runtime received in the state `u`. In that state the signer group is valid for the key of
    `authority` and for no other key. `callee` is any CPI handler. -/
theorem entry_signs {n : Nat} (h : SignedCpiHandler (Fin n) len α β)
    (safe : ∀ signer, (h.handler signer).toCpiUpdate2.Safe)
    (bound : ∀ signer, (h.handler signer).toCpiUpdate2.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true) (callee : VerifyCpiHandler)
    {clock : SolanaM UInt64} {slot : UInt64} (time : ReadsClock clock (b.sPreCpi callee) slot) {dupErr : UInt64}
    {post : SvmState} (hRun : h.entry clock ACC_MEM_LO dupErr (b.sPreCpi callee) = .ok () post) :
    let x := Query.inputs c ms sg ix pid (prefixIndex n hLen)
    h.authority.matchesPda x = true ∧
    ∃ (call : CpiCallArgs) (u : SvmState), SignedCpiCallSpec call u post ∧ post.cpiTrace = [call.inv u] ∧
      ∀ keyPtr : Ptr, cpiSignedBySeeds u.mem (call.inv u).callerProgramId keyPtr (call.inv u).seedsPtr
          (call.inv u).seedsLen = true ↔ readPubkey u keyPtr = x.key h.authority.account := by
  have hRoute := entryWithSigner_route_mem h.authority (fun signer => (h.handler signer).run clock) dupErr h.owned b
    hLen hNd (b.sPreCpi_mem callee)
  obtain ⟨hM, _, _, _, _, _, call, u, _, _, hSent, hTrace, hSign⟩ := h.run_signs safe bound b (prefixIndex n hLen)
    (fun _ _ => prefixIndex_injective) hNd (b.sPreCpi_mem callee) rfl rfl time (hRoute.symm.trans hRun)
  exact ⟨hM, call, u, hSent.step, hTrace, hSign⟩

end SignedCpiHandler

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
