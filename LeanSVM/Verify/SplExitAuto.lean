/-
  Forward kit for compiled exits that debit a ledger record and then pay through a classic SPL Token CPI.
    1. `clock_plain`: the `getClockSlot` forward rule, also exposing that only memory and the stack pointer move.
    2. `slot_window_kept`, `readU64_after`, `key_after`: `AgaveAuto.cleanSlot_unchanged` and the `FrameAuto`
       disjoint reads, specialized to a clean slot of a `LocalTxSetup` under a frame over dirty account data.
    3. `transferInputs_after`: the SPL transfer contract of a `LocalTxSetup` holds at any later state that
       differs from the serialized one only in memory and stack pointer, by a frame over dirty slots that
       contain none of the five transfer accounts. `SplTransport.transfer_transport_core` cannot be used after
       an account-data write: its `TailMeta` asks for `CallerSlotConsistent` at every address.
-/
import LeanSVM.Verify.ConstructiveChainAutoCore
import LeanSVM.Verify.SplTransport
import LeanSVM.Verify.CpiCallerTransport

namespace LeanSVM.Verify.SplExitAuto

open LeanSVM LeanSVM.Verify MathSpecs TxForward TxCommitFrame WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructiveChainAuto

/-- `getClockSlot` returns the slot, moves the stack pointer by 40 and changes nothing but memory. -/
theorem clock_plain (s : SvmState) (room : StackRoom s 41) (align : s.stackSp.toNat % 8 = 0) :
    TxExecution (fun _ => False) getClockSlot s (fun r t =>
      r = s.slot ∧ t.stackSp = s.stackSp - 40 ∧ ∃ m, t = { s with mem := m, stackSp := s.stackSp - 40 }) := by
  obtain ⟨r, t, exec, rfl, sp⟩ := fwd_getClockSlot s room align
  refine ⟨_, t, exec, rfl, sp, ?_⟩
  obtain ⟨_, s₁, h₁, r₁⟩ := (bind_ok_iff ..).mp exec.run
  obtain ⟨_, s₂, h₂, r₂⟩ := (bind_ok_iff ..).mp r₁
  obtain ⟨_, s₃, h₃, r₃⟩ := (bind_ok_iff ..).mp r₂
  cases h₁
  obtain ⟨-, rfl⟩ := (require_ok_iff ..).mp h₃
  obtain ⟨-, rfl⟩ := (rawLoadU64_ok_iff ..).mp r₃
  unfold getClock sysGetClock at h₂
  split at h₂
  · cases h₂
    exact ⟨_, rfl⟩
  · split at h₂
    · cases h₂
    · cases h₂
      exact ⟨_, rfl⟩

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {t : SvmState}
  {dirty : List (Fin ms.length)}

/-- Header, data and realloc padding of a clean slot are untouched by writes to dirty account data. -/
theorem slot_window_kept (S : LocalTxSetup c ms sg ix pid) (frame : MemStackOr S.slots.sPre t (dirtyData S.slots dirty))
    {i : Fin ms.length} (clean : i ∉ dirty) {w : UInt64} (fit : w.toNat ≤ 10328) :
    AccMemUnchanged t S.slots.sPre (S.slots.slotPtr i) w :=
  (AgaveAuto.cleanSlot_unchanged frame (FrameAuto.slot_base_span (Nat.le_trans fit
    (Nat.add_le_add_right (Nat.le_add_right 88 _) 10240))) (S.nonDup i) clean).symm

/-- A word of a clean slot's data (or realloc padding) reads as in the serialized input. -/
theorem readU64_after (S : LocalTxSetup c ms sg ix pid) (frame : MemStackOr S.slots.sPre t (dirtyData S.slots dirty))
    {i : Fin ms.length} (clean : i ∉ dirty) {off : UInt64} (fit : off.toNat + 8 ≤ 10240) :
    t.readU64 (AccountView.dataPtr (S.slots.slotPtr i) + off) =
      S.slots.sPre.readU64 (AccountView.dataPtr (S.slots.slotPtr i) + off) :=
  have within := FrameAuto.slot_data_subspan (w := 8) (S.nonDup i) (Nat.le_trans fit (Nat.le_add_left _ _))
  FrameAuto.MemStackOr.readU64_disjoint frame (FrameAuto.slot_spanValid within (S.nonDup i))
    (Avoids.clean_slot within (S.nonDup i) clean)

/-- The key of a clean slot reads as its transaction key. -/
theorem key_after (S : LocalTxSetup c ms sg ix pid) (frame : MemStackOr S.slots.sPre t (dirtyData S.slots dirty))
    {i : Fin ms.length} (clean : i ∉ dirty) : accKey t (S.slots.slotPtr i) = S.slots.key i :=
  have within := FrameAuto.slot_subspan (off := ABI.accKeyOffset) (w := 32) (S.nonDup i)
    (Nat.le_trans (by decide : _ ≤ 88 + 10240) (Nat.add_le_add_right (Nat.le_add_right 88 _) 10240))
  (FrameAuto.MemStackOr.readPubkey_disjoint frame (FrameAuto.slot_spanValid within (S.nonDup i))
    (Avoids.clean_slot within (S.nonDup i) clean)).trans (S.facts i.val i.isLt).key
/-- **SPL transfer contract after a ledger write.** The serialized contract `I` holds at `t`. -/
theorem transferInputs_after (S : LocalTxSetup c ms sg ix pid) {tok src mint dst auth : Fin ms.length}
    {amount : UInt64} {dec : UInt8}
    (I : TransferInputsGeneral S.slots.sPre (S.slots.slotPtr tok) (S.slots.slotPtr src) (S.slots.slotPtr mint)
      (S.slots.slotPtr dst) (S.slots.slotPtr auth) amount dec)
    (srcData : (S.slots.acct src).executable = false) (dstData : (S.slots.acct dst).executable = false)
    {m : UInt64 → UInt8} {sp : UInt64} (plain : t = { S.slots.sPre with mem := m, stackSp := sp })
    (frame : MemStackOr S.slots.sPre t (dirtyData S.slots dirty))
    (clean : ∀ i ∈ [tok, src, mint, dst, auth], i ∉ dirty) :
    TransferInputsGeneral t (S.slots.slotPtr tok) (S.slots.slotPtr src) (S.slots.slotPtr mint)
      (S.slots.slotPtr dst) (S.slots.slotPtr auth) amount dec := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at clean
  obtain ⟨cT, cS, cM, cD, cA⟩ := clean
  obtain ⟨kT, kV, kM, kD, kA, oV, oM, oD, zV, zM, zD, wV, wD, mI, mD, vS, dS, vM, dM, vA, vP, vN, dN, vDel, bV, bD⟩ :=
    SplTransport.acct_reads (slot_window_kept S frame cT (w := 88) (by decide))
      (slot_window_kept S frame cS (w := 253) (by decide)) (slot_window_kept S frame cM (w := 170) (by decide))
      (slot_window_kept S frame cD (w := 253) (by decide)) (slot_window_kept S frame cA (w := 88) (by decide))
      I.tokenSpan I.sourceSpan I.mintSpan I.destSpan I.authoritySpan
  have M : t.cpiHandler = S.slots.sPre.cpiHandler ∧ t.txDataAllocated = S.slots.sPre.txDataAllocated ∧
      t.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges ∧ t.cpiBaselineMem = none ∧
      t.linkedCalleeProgs = S.slots.sPre.linkedCalleeProgs ∧
      t.callerSlots = S.slots.sPre.callerSlots := by
    subst plain
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have slot (i : Fin ms.length) (w : Bool) (exec : (!w || !(S.slots.acct i).executable) = true) :
      AgaveAuto.CallerSlotConsistent t (S.slots.slotPtr i) w :=
    (CpiCallerTransport.callerSlotCert_of_serialized S.slots (S.nonDup i) exec).of_memStackOr M.2.2.2.2.2 frame
      fun _ hx => CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots S.slots hx
  have ca (a : AccountView)
      (same : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 88 → t.mem x = S.slots.sPre.mem x)
      (h : CallerAccount S.slots.sPre a) : CallerAccount t a := by
    obtain ⟨lo, fits, priv, rec⟩ := h
    exact ⟨lo, fits, by rw [M.2.2.1]; exact priv, rec.of_header M.2.2.2.2.2 fits same⟩
  have kept : ∀ a ∈ [S.slots.slotPtr src, S.slots.slotPtr mint, S.slots.slotPtr dst, S.slots.slotPtr auth],
      a.toNat + 88 ≤ 2 ^ 64 ∧
        ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 88 → t.mem x = S.slots.sPre.mem x := by
    intro a ha
    have sub {b : AccountView} {n : UInt64} (same : AccMemUnchanged t S.slots.sPre b n) (long : 88 ≤ n.toNat) :
        ∀ x : UInt64, b.toNat ≤ x.toNat → x.toNat < b.toNat + 88 → t.mem x = S.slots.sPre.mem x :=
      fun x lo hi => same x ⟨lo, Nat.lt_of_lt_of_le hi (Nat.add_le_add_left long _)⟩
    refine ⟨(I.callerSlots a ha).2.1, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      first
        | exact sub (slot_window_kept S frame cS (w := 253) (by decide)) (by decide)
        | exact sub (slot_window_kept S frame cM (w := 170) (by decide)) (by decide)
        | exact sub (slot_window_kept S frame cD (w := 253) (by decide)) (by decide)
        | exact sub (slot_window_kept S frame cA (w := 88) (by decide)) (by decide)
  have program (a : AccountView)
      (ha : a ∈ [S.slots.slotPtr src, S.slots.slotPtr mint, S.slots.slotPtr dst, S.slots.slotPtr auth])
      (byte : S.slots.sPre.readU8 (a + ABI.accIsExecutableOffset) = 0) :
      t.readU8 (a + ABI.accIsExecutableOffset) = 0 := by
    have small : (ABI.accIsExecutableOffset : UInt64).toNat = 3 := rfl
    have at_ : (a + ABI.accIsExecutableOffset).toNat = a.toNat + 3 := by
      have := (kept a ha).1
      rw [u64_add_toNat_noWrap (by omega), small]
    exact ((kept a ha).2 _ (by omega) (by omega)).trans byte
  exact
    { records := fun a ha => (I.records a ha).of_header M.2.2.2.2.2 (kept a ha).1
        fun x from_ to_ _ => (kept a ha).2 x from_ to_
      sourcePlain := program _ (by simp) I.sourcePlain
      destPlain := program _ (by simp) I.destPlain
      handler := M.1.trans I.handler, budget := M.2.1.symm ▸ I.budget, tokenSpan := I.tokenSpan
      sourceSpan := I.sourceSpan, mintSpan := I.mintSpan, destSpan := I.destSpan, authoritySpan := I.authoritySpan
      tokenKey := kT.trans I.tokenKey, sourceOwner := oV.trans I.sourceOwner, mintOwner := oM.trans I.mintOwner
      destOwner := oD.trans I.destOwner, sourceSize := zV.trans I.sourceSize, mintSize := zM.trans I.mintSize
      destSize := zD.trans I.destSize, mintInitialized := mI.trans I.mintInitialized
      sourceWritable := (CpiCallerTransport.accCallerWritable_of_mem_eq M.2.2.1 wV).trans I.sourceWritable
      destWritable := (CpiCallerTransport.accCallerWritable_of_mem_eq M.2.2.1 wD).trans I.destWritable
      mintDecimals := mD.trans I.mintDecimals, sourceInitialized := vS.trans I.sourceInitialized
      destInitialized := dS.trans I.destInitialized, sourceMint := vM.trans (I.sourceMint.trans kM.symm)
      destMint := dM.trans (I.destMint.trans kM.symm), sourceNonNative := vN.trans I.sourceNonNative
      destNonNative := dN.trans I.destNonNative, sourceAuthority := vA.trans (I.sourceAuthority.trans kA.symm)
      noMatchingDelegate := by
        rw [vDel, vP, kA]
        exact I.noMatchingDelegate
      distinct := by
        rw [kV, kD]
        exact I.distinct
      mintDistinct := by
        rw [kM, kD]
        exact I.mintDistinct
      srcMintDistinct := by
        rw [kV, kM]
        exact I.srcMintDistinct
      authCanonical := by
        rw [kA, kV, kD, kM]
        exact I.authCanonical
      balanceDisjoint := I.balanceDisjoint, srcDstDisjoint := I.srcDstDisjoint
      srcMintDisjoint := I.srcMintDisjoint, dstMintDisjoint := I.dstMintDisjoint, debit := bV.symm ▸ I.debit
      credit := bD.symm ▸ I.credit, baseline := fun h => absurd h (by simp [M.2.2.2.1])
      directMode := by
        rw [M.2.2.2.2.1]
        exact I.directMode
      callerSlots := fun a ha => ca a (by
        have sub {b : AccountView} {n : UInt64} (kept : AccMemUnchanged t S.slots.sPre b n) (long : 88 ≤ n.toNat) :
            ∀ x : UInt64, b.toNat ≤ x.toNat → x.toNat < b.toNat + 88 → t.mem x = S.slots.sPre.mem x :=
          fun x lo hi => kept x ⟨lo, Nat.lt_of_lt_of_le hi (Nat.add_le_add_left long _)⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;>
          first
            | exact sub (slot_window_kept S frame cS (w := 253) (by decide)) (by decide)
            | exact sub (slot_window_kept S frame cM (w := 170) (by decide)) (by decide)
            | exact sub (slot_window_kept S frame cD (w := 253) (by decide)) (by decide)
            | exact sub (slot_window_kept S frame cA (w := 88) (by decide)) (by decide)) (I.callerSlots a ha),
      sourceSlotOk := slot src true (by simp [srcData])
      mintSlotOk := slot mint false rfl, destSlotOk := slot dst true (by simp [dstData])
      authSlotOk := slot auth false rfl }

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SplExitAuto.")

end LeanSVM.Verify.SplExitAuto
