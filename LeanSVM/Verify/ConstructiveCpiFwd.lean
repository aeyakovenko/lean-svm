import LeanSVM.Verify.Layout
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.Hygiene

/-! Forward (constructive) CPI and 9-account parsing combinators for downstream protocol proofs. -/

namespace LeanSVM.Verify.ConstructiveCpiFwd

open LeanSVM TxBuilderAuto MathSpecs TxForward

/-- Forward rule for `sysInvokeSignedC`: when the caller's CPI decode passes every guard and the
    callee returns `0`, the syscall succeeds with `0`.  The post-state is the exact Agave
    writeback model: only the callee-writable windows of `propMem` are committed. -/
theorem sysInvokeSignedC_succeeds (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64)
    (s : SvmState) (inv : CpiInvocation) (propMem : UInt64 → UInt8)
    (hIx : ixPtr ≠ 0) (hInfos : infosLen = 0 ∨ infosPtr ≠ 0) (hLen : infosLen ≤ 255)
    (hInv : inv = decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlots)
    (hPriv : cpiPrivilegesValid s.mem inv = true)
    (hAccs : cpiAccountInfosValid s.mem inv = true)
    (hRecorded : cpiInfoLensValid s.callerSlots
      (decodeCpiInfos s.mem infosPtr infosLen.toNat) = true)
    (hBase : s.cpiBaselineMem.isSome = true →
      cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId
        s.cpiBaselineSlots = true)
    (hCall : s.cpiHandler s.mem inv = (0, propMem))
    (hWb : cpiLamportsBalanced s.mem propMem inv = true)
    (hLens : cpiDataLensValid s.mem propMem inv (cpiActiveInfos s.mem inv) = true)
    (hNoWrap : s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease s.mem propMem inv
      (cpiActiveInfos s.mem inv))
    (hBudget : s.txDataAllocated + cpiTotalDataIncrease s.mem propMem inv
      (cpiActiveInfos s.mem inv) ≤ MAX_TX_DATA_ALLOC) :
    sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 { s with
      mem := fun a => if ((cpiActiveInfos s.mem inv).filterMap
          (cpiWriteWindowOf s.mem propMem inv · (cpiModeOf s inv))).any (·.contains a)
        then propMem a else s.mem a,
      txDataAllocated := s.txDataAllocated +
        cpiTotalDataIncrease s.mem propMem inv (cpiActiveInfos s.mem inv),
      returnData := (match s.cpiReturnDataHandler s.mem inv with
        | none => ([], [])
        | some (pid, rdata) => if rdata.isEmpty then ([], []) else (rdata, pid)).1,
      returnDataProgramId := (match s.cpiReturnDataHandler s.mem inv with
        | none => ([], [])
        | some (pid, rdata) => if rdata.isEmpty then ([], []) else (rdata, pid)).2,
      cpiBaselineMem := if s.cpiBaselineMem.isSome then
        some (fun a => if ((cpiActiveInfos s.mem inv).filterMap
          (cpiWriteWindowOf s.mem propMem inv · (cpiModeOf s inv))).any (·.contains a)
          then propMem a else s.mem a) else s.cpiBaselineMem,
      cpiTrace := s.cpiTrace ++ [inv],
      cpiCalls := s.cpiCalls ++ [cpiCallOf s.mem
        (fun a => if ((cpiActiveInfos s.mem inv).filterMap
          (cpiWriteWindowOf s.mem propMem inv · (cpiModeOf s inv))).any (·.contains a)
          then propMem a else s.mem a) inv] } := by
  have guard : (ixPtr == 0 || (infosLen != 0 && infosPtr == 0) || infosLen > 255 ||
      !cpiInfoLensValid s.callerSlots (decodeCpiInfos s.mem infosPtr infosLen.toNat)) = false := by
    rcases hInfos with h | h
    · rw [hRecorded]
      simp [hIx, h]
    · simp [hIx, h, UInt64.not_lt.mpr hLen, hRecorded]
  unfold sysInvokeSignedC
  rw [guard]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← hInv]
  have base : (s.cpiBaselineMem.isSome &&
      !cpiDirectDiffValid (s.cpiBaselineMem.getD s.mem) s.mem s.callerProgramId
        s.cpiBaselineSlots) = false := by
    cases h : s.cpiBaselineMem.isSome
    · rfl
    · simp [hBase h]
  have wb : (!cpiLamportsBalanced s.mem propMem inv) = false := by simp [hWb]
  have noWrap : ¬ (s.txDataAllocated +
      cpiTotalDataIncrease s.mem propMem inv (cpiActiveInfos s.mem inv) <
      s.txDataAllocated) := UInt64.not_lt.mpr hNoWrap
  have budget : ¬ (s.txDataAllocated +
      cpiTotalDataIncrease s.mem propMem inv (cpiActiveInfos s.mem inv) >
      MAX_TX_DATA_ALLOC) := UInt64.not_lt.mpr hBudget
  simp only [hPriv, hAccs, base, hCall, wb, hLens, noWrap, budget, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem parseHelpers {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s input accs ixLen) {k : Nat} (hk : k ≤ accs.length) :
    UInt64.ofNat accs.length ≥ UInt64.ofNat k ∧ accPtr input accs 0 = Input.firstAccount input ∧
    UInt64.ofNat accs.length - UInt64.ofNat k = UInt64.ofNat (accs.length - k) := by
  have hlt := hv.lenLt64
  have lt (m : Nat) (h : m < 2 ^ 64) : (UInt64.ofNat m).toNat = m := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  refine ⟨UInt64.le_iff_toNat_le.mpr (by
    rw [lt _ hlt, lt _ (by omega)]
    exact hk), ?_, ?_⟩
  · have : accOffsetNat accs 0 = 0 := by
      cases accs
      · rfl
      · rfl
    unfold accPtr Input.firstAccount
    rw [this]
    exact u64_add_0 _
  · apply UInt64.toNat_inj.mp
    have hle : (UInt64.ofNat k).toNat ≤ (UInt64.ofNat accs.length).toNat := by
      rw [lt _ hlt, lt _ (by omega)]
      exact hk
    rw [u64_sub_toNat_noWrap hle, lt _ hlt, lt _ (by omega), lt _ (by omega)]

/-- One-call spec for `Input.parse9` under `ValidSerializedInput`. -/
theorem parse9_valid {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (h9 : 9 ≤ accs.length) :
    Input.parse9 input s =
      .ok (accPtr input accs 0, accPtr input accs 1, accPtr input accs 2, accPtr input accs 3,
           accPtr input accs 4, accPtr input accs 5, accPtr input accs 6, accPtr input accs 7,
           accPtr input accs 8, { ptr := afterAccsPtr input accs + 8, len := ixLen },
           afterAccsPtr input accs + 8 + ixLen) s := by
  have ⟨hge, h0, hSub⟩ := parseHelpers hv h9
  unfold Input.parse9 Input.numAccounts
  simp only [bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff, pure_ok_iff]
  refine ⟨UInt64.ofNat accs.length, s, ⟨hv.numAccsEq.symm, rfl⟩,
    (), s, ⟨by simpa using hge, rfl⟩,
    accPtr input accs 1, s, by
      rw [← h0]
      exact hv.nextCursor_at (by omega),
    accPtr input accs 2, s, hv.nextCursor_at (by omega),
    accPtr input accs 3, s, hv.nextCursor_at (by omega),
    accPtr input accs 4, s, hv.nextCursor_at (by omega),
    accPtr input accs 5, s, hv.nextCursor_at (by omega),
    accPtr input accs 6, s, hv.nextCursor_at (by omega),
    accPtr input accs 7, s, hv.nextCursor_at (by omega),
    accPtr input accs 8, s, hv.nextCursor_at (by omega),
    accPtr input accs 9, s, hv.nextCursor_at (by omega),
    afterAccsPtr input accs, s, by
      rw [show (9 : UInt64) = UInt64.ofNat 9 from rfl, hSub]
      exact hv.skipAccounts_valid 9 h9,
    ixLen, s, ⟨hv.ixLenEq.symm, rfl⟩, ?_, rfl⟩
  rw [h0]

/-- Forward rule: `Input.parse9` on a transaction slot bundle yields its first nine slot pointers. -/
@[svm_fwd_rule]
theorem fwd_parse9 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix pid n) (len : 9 ≤ metas.length) :
    TxExecState (fun _ => False) (Input.parse9 ACC_MEM_LO) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_of_eq (parse9_valid b.validInput (by simpa [TxSlotBundle.specs, txAccSpecs_length] using len))

end LeanSVM.Verify.ConstructiveCpiFwd

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ConstructiveCpiFwd.")
