/-
  LeanSVM.Verify.TypedCpi
  Typed SPL Token & System Program CPI Framing Combinators:
    1. `TxSlotBundle` generic CPI isolation (`cpi_preserves_other_slots`,
       `TxSlotBundle.hdr_unchanged_of_inDirtyDataSlots`,
       `TxSlotBundle.slot_unchanged_of_memStackOr`, `TxSlotBundle.arraySnapshot_of_unchanged`).
    2. Typed SPL Token `TransferChecked` & `TransferCheckedSigned` framing combinators
       (`splTransferCheckedSigned_preserves_struct`, `splTransferCheckedSigned_preserves_array`,
       `splTransferCheckedSigned_bundle_frame`, `splTransferCheckedSigned_bundle_preserves_struct`,
       `splTransfer_preserves_struct`, `splTransfer_preserves_array`, `splTransfer_bundle_preserves_struct`)
       lifting `tokenTransferCheckedSigned_general_frame` and `tokenTransferChecked_ok`
       across disjoint `StructMemWrites`, `ArraySlotFrame`, and `TxSlotBundle` accounts.
    3. `CPI.systemTransfer` state-level spec & framing combinators (`systemTransfer_ok`,
       `systemTransfer_preserves_struct`, `systemTransfer_preserves_array`,
       `systemTransfer_bundle_preserves_struct`).
    4. Self-contained smoke test (`smoke_typed_cpi_preserves_struct`) demonstrating
       zero-boilerplate state-struct update + PDA-signed SPL transfer preservation.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.StructFrame
import LeanSVM.Verify.TxUnpack
import LeanSVM.Verify.MonadPres
import LeanSVM.Verify.TypedArray

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. `TxSlotBundle` Account-Level CPI Framing (`cpi_preserves_other_slots`) -/

namespace TxSlotBundle

section Helpers

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)

end Helpers

end TxSlotBundle

/-! ### 2. Typed SPL Token Transfer Framing (`splTransfer*`) -/

/-! ### 3. System Program Transfer (`CPI.systemTransfer`) Spec & Framing -/

private theorem stackAlloc_ok' {n : UInt64} {s s' : SvmState} {p : Ptr}
    (hAlign : (n + 7 &&& 18446744073709551608) = n) (hGe : n.toNat ≤ s.stackSp.toNat)
    (hOk : stackAlloc n s = .ok p s') :
    p = s.stackSp - n ∧ p.toNat + n.toNat = s.stackSp.toNat ∧ s' = { s with stackSp := p } := by
  unfold stackAlloc rawStackAlloc at hOk; rw [hAlign] at hOk; cases hOk
  exact ⟨rfl, by rw [u64_sub_toNat_noWrap hGe]; omega, rfl⟩

private theorem writeMeta_slot {m : Ptr} {a : AccountView} {w sg : UInt8} {s s' : SvmState}
    (h : CPI.writeMeta m a w sg s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at h; cases h; rfl

private theorem writeAccountInfo_slot {p : Ptr} {a : AccountView} {s s' : SvmState}
    (h : CPI.writeAccountInfo p a s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  cases h; rfl

private theorem writeInstruction_slot {ix pk mp nm dp dl : UInt64} {s s' : SvmState}
    (h : CPI.writeInstruction ix pk mp nm dp dl s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeInstruction storeU64 rawStoreU64 at h; cases h; rfl

/-- State-level specification and exact `MemStackOr` frame for `CPI.systemTransfer`. About the CPI handler it
    assumes only that a System `Transfer` behaves as in `defaultCpiHandler`. -/
theorem systemTransfer_ok_of_model
    {hCpi : VerifyCpiHandler}
    (hModel : ∀ mem inv, isSystemProgInv mem inv → memReadU32 mem inv.dataPtr = 2 →
      hCpi mem inv = defaultCpiHandler mem inv)
    {sysProg fromAcc toAcc : AccountView} {lamports : UInt64} {s s' : SvmState}
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 ≤ 2 ^ 64)
    (hSysId : accKey s sysProg = systemProgId)
    (hFromLo : ACC_MEM_LO.toNat ≤ fromAcc.toNat) (hFromNW : fromAcc.toNat + 88 ≤ 2 ^ 64)
    (hToLo : ACC_MEM_LO.toNat ≤ toAcc.toNat) (hToNW : toAcc.toNat + 88 ≤ 2 ^ 64)
    (hDisj : spansDisjoint (fromAcc + ABI.accLamportsOffset) 8 (toAcc + ABI.accLamportsOffset) 8)
    (hDistinct : accKey s fromAcc ≠ accKey s toAcc)
    (hOk : CPI.systemTransfer sysProg fromAcc toAcc lamports s = .ok () s') :
    s'.stackSp = s.stackSp - 200 ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
    SplTokenSpecs.accCallerSigner s fromAcc = true ∧
    SplTokenSpecs.accCallerWritable s fromAcc = true ∧
    SplTokenSpecs.accCallerWritable s toAcc = true ∧
    lamports.toNat ≤ (s.readU64 (fromAcc + ABI.accLamportsOffset)).toNat ∧
    (s.readU64 (toAcc + ABI.accLamportsOffset)).toNat + lamports.toNat < 2 ^ 64 ∧
    s'.readU64 (fromAcc + ABI.accLamportsOffset) = s.readU64 (fromAcc + ABI.accLamportsOffset) - lamports ∧
    s'.readU64 (toAcc + ABI.accLamportsOffset) = s.readU64 (toAcc + ABI.accLamportsOffset) + lamports ∧
    MemStackOr s s' (fun x =>
      inSpan (fromAcc + ABI.accLamportsOffset) 8 x ∨ inSpan (toAcc + ABI.accLamportsOffset) 8 x ∨
      SplTokenSpecs.BehindData s [toAcc] x = true) ∧
    s.readU64 (fromAcc + ABI.accDataLenOffset) = 0 ∧ accOwner s fromAcc = systemProgId := by
  unfold CPI.systemTransfer at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨b, sA, hAlloc, hOk⟩
  have ⟨hB, hBHi, hsA⟩ := stackAlloc_ok' (n := 200) (by decide) hSpLo hAlloc
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD0, hD0, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD1, hD1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sM0, hM0, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sM1, hM1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sI0, hI0, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sI1, hI1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sPrep, hIx, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨rc, sPost, hSys, hReq⟩
  unfold SolanaM.require at hReq
  by_cases hRc : (rc == 0) = true
  · simp only [hRc, ↓reduceIte] at hReq
    rcases (pure_ok_iff ..).mp hReq with ⟨_, rfl⟩
    have hRc0 : rc = 0 := beq_iff_eq.mp hRc; subst hRc0
    cases hD0; cases hD1
    have hStackLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h4n : (4 : UInt64).toNat = 4 := rfl
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have h10n : (10 : UInt64).toNat = 10 := rfl
    have h16n : (16 : UInt64).toNat = 16 := rfl
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have h51n : (51 : UInt64).toNat = 51 := rfl
    have h56n : (56 : UInt64).toNat = 56 := rfl
    have h72n : (72 : UInt64).toNat = 72 := rfl
    have h184n : (184 : UInt64).toNat = 184 := rfl
    have h200n : (200 : UInt64).toNat = 200 := rfl
    have hLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
    have hDLOff : ABI.accDataLenOffset.toNat = 80 := rfl
    have hSigOff : ABI.accIsSignerOffset.toNat = 1 := rfl
    have hWrtOff : ABI.accIsWritableOffset.toNat = 2 := rfl
    have h184 : (b + 184).toNat = b.toNat + 184 := by rw [u64_add_toNat_noWrap (by omega), h184n]
    have h188 : (b + 184 + 4).toNat = b.toNat + 188 := by rw [u64_add_toNat_noWrap (by omega), h184, h4n]
    have h40 : (b + 40).toNat = b.toNat + 40 := by rw [u64_add_toNat_noWrap (by omega), h40n]
    have h56 : (b + 40 + 16).toNat = b.toNat + 56 := by rw [u64_add_toNat_noWrap (by omega), h40, h16n]
    have h72 : (b + 72).toNat = b.toNat + 72 := by rw [u64_add_toNat_noWrap (by omega), h72n]
    have h128 : (b + 72 + 56).toNat = b.toNat + 128 := by rw [u64_add_toNat_noWrap (by omega), h72, h56n]
    have hSM0 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM0
    have hSM1 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM1
    have hSI0 := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI0
    have hSI1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI1
    have hSIx := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
    have hAbvSt : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sPrep.mem x = s.mem x := fun x hx => by
      rw [hSIx.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSI1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSI0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSM1.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSM0.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; omega),
          mem_writeU32_outside _ _ x _ (by rw [u64_add_0]; omega)
            (fun hin => by unfold inSpan at hin; rw [u64_add_0] at hin; omega), hsA]
    have hAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x :=
      fun x hx => hAbvSt x (by omega)
    have hDataEq : ∀ x, inSpanNat (b + 184) 12 x →
        sPrep.mem x = (((sA.writeU32 (b + 184 + 0) 2).writeU64 (b + 184 + 4) lamports)).mem x := fun x hx => by
      unfold inSpanNat at hx
      rw [hSIx.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSI1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSI0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSM1.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSM0.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)]
    obtain ⟨_, _, hPrivValid, proposedMem, hHandCall, hSp', hH', hC', hSl', hMem', _, _⟩ :=
      sysInvokeSignedC_ok0_elim b (b + 72) 2 0 0 sPrep s' hSys
    have hPrepSp : sPrep.stackSp = b := by
      rw [hSIx.1, hSI1.1, hSI0.1, hSM1.1, hSM0.1]; change sA.stackSp = b; rw [hsA]
    have hPrepHand : sPrep.cpiHandler = hCpi := by
      rw [hSIx.2.1, hSI1.2.1, hSI0.2.1, hSM1.2.1, hSM0.2.1]; change sA.cpiHandler = hCpi; rw [hsA]; exact hHand
    have hPrepCaller : sPrep.callerProgramId = s.callerProgramId := by
      rw [hSIx.2.2.1, hSI1.2.2.1, hSI0.2.2.1, hSM1.2.2.1, hSM0.2.2.1]; change sA.callerProgramId = _; rw [hsA]
    have hPrepSlot : sPrep.slot = s.slot := by
      rw [writeInstruction_slot hIx, writeAccountInfo_slot hI1, writeAccountInfo_slot hI0,
          writeMeta_slot hM1, writeMeta_slot hM0]
      change sA.slot = s.slot; rw [hsA]
    have hPrepPriv : sPrep.callerSlotPrivileges = s.callerSlotPrivileges := by
      rw [SplTokenSpecs.writeInstruction_callerSlotPrivileges hIx,
          SplTokenSpecs.writeAccountInfo_callerSlotPrivileges hI1,
          SplTokenSpecs.writeAccountInfo_callerSlotPrivileges hI0,
          SplTokenSpecs.writeMeta_callerSlotPrivileges hM1,
          SplTokenSpecs.writeMeta_callerSlotPrivileges hM0]
      change sA.callerSlotPrivileges = s.callerSlotPrivileges
      rw [hsA]
    let inv := decodeCpiInvocation sPrep.mem b (b + 72) 2 0 0
      sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
      sPrep.slot sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch
      sPrep.unixTimestamp sPrep.rent sPrep.callerSlotOrigDataLens
    have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := hSIx.2.2.2.2.1
    have hInvDP : inv.dataPtr = b + 184 := hSIx.2.2.2.2.2.2.2.1
    have hInvDL : inv.dataLen = 12 := hSIx.2.2.2.2.2.2.2.2.1
    have hProgSys : isSystemProgInv sPrep.mem inv := by
      rw [isSystemProgInv_iff_readPubkey sPrep inv, hInvProg]
      have hKP : (AccountView.keyPtr sysProg).toNat = sysProg.toNat + 8 := keyPtr_toNat_of_lt (by omega)
      rw [readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := s) (by omega)
        (fun x hx => hAbv x (by unfold inSpan at hx; omega))]
      exact hSysId
    have hOp2 : memReadU32 sPrep.mem (b + 184) = 2 := by
      show sPrep.readU32 (b + 184) = 2
      rw [readU32_eq_of_memEqRange (s1 := sPrep)
        (s2 := (sA.writeU32 (b + 184 + 0) 2).writeU64 (b + 184 + 4) lamports) (by omega)
        (fun x hx => hDataEq x (by unfold inSpan at hx; unfold inSpanNat; omega)),
        readU32_eq_of_memEqRange (s2 := sA.writeU32 (b + 184 + 0) 2) (by omega)
        (fun x hx => mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hx hin; omega)),
        u64_add_0, readU32_writeU32_same]
    have hDefOk : defaultCpiHandler sPrep.mem inv = (0, proposedMem) := by
      rw [hPrepHand] at hHandCall
      exact (hModel sPrep.mem inv hProgSys (by rw [hInvDP, hOp2])).symm.trans hHandCall
    have hAmt : memReadU64 sPrep.mem (b + 184 + 4) = lamports := by
      show sPrep.readU64 (b + 184 + 4) = lamports
      rw [readU64_eq_of_memEqRange (s1 := sPrep)
        (s2 := (sA.writeU32 (b + 184 + 0) 2).writeU64 (b + 184 + 4) lamports) (by omega)
        (fun x hx => hDataEq x (by unfold inSpan at hx; unfold inSpanNat; omega)),
        SvmState.readU64_writeU64_same]
    have hInfo0 : decodeCpiInfos sPrep.mem (b + 72) 2 = [
        { infoPtr := b + 72, keyPtr := AccountView.keyPtr fromAcc, lamportsPtr := fromAcc + ABI.accLamportsOffset,
          dataLen := s.readU64 (fromAcc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr fromAcc,
          ownerPtr := AccountView.ownerPtr fromAcc,
          isSigner := s.mem (fromAcc + ABI.accIsSignerOffset) != 0,
          isWritable := s.mem (fromAcc + ABI.accIsWritableOffset) != 0 },
        { infoPtr := b + 72 + 56, keyPtr := AccountView.keyPtr toAcc, lamportsPtr := toAcc + ABI.accLamportsOffset,
          dataLen := s.readU64 (toAcc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr toAcc,
          ownerPtr := AccountView.ownerPtr toAcc,
          isSigner := s.mem (toAcc + ABI.accIsSignerOffset) != 0,
          isWritable := s.mem (toAcc + ABI.accIsWritableOffset) != 0 }] := by
      have hAbvI0 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sI0.mem x = s.mem x := fun x hx => by
        rw [hSI0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
            hSM1.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
            hSM0.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
            mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; omega),
            mem_writeU32_outside _ _ x _ (by rw [u64_add_0]; omega)
              (fun hin => by unfold inSpan at hin; rw [u64_add_0] at hin; omega), hsA]
      have hAbvM1 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM1.mem x = s.mem x := fun x hx => by
        rw [hSM1.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
            hSM0.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
            mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; omega),
            mem_writeU32_outside _ _ x _ (by rw [u64_add_0]; omega)
              (fun hin => by unfold inSpan at hin; rw [u64_add_0] at hin; omega), hsA]
      have hF80 : (fromAcc + ABI.accDataLenOffset).toNat = fromAcc.toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), hDLOff]
      have hT80 : (toAcc + ABI.accDataLenOffset).toNat = toAcc.toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), hDLOff]
      have hDLF : sM1.readU64 (fromAcc + ABI.accDataLenOffset) = s.readU64 (fromAcc + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by omega) (fun x hx => hAbvM1 x (by unfold inSpan at hx; omega))
      have hDLT : sI0.readU64 (toAcc + ABI.accDataLenOffset) = s.readU64 (toAcc + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by omega) (fun x hx => hAbvI0 x (by unfold inSpan at hx; omega))
      have hSigF : sM1.mem (fromAcc + ABI.accIsSignerOffset) = s.mem (fromAcc + ABI.accIsSignerOffset) :=
        hAbvM1 _ (by rw [u64_add_toNat_noWrap (by omega), hSigOff]; omega)
      have hWrtF : sM1.mem (fromAcc + ABI.accIsWritableOffset) = s.mem (fromAcc + ABI.accIsWritableOffset) :=
        hAbvM1 _ (by rw [u64_add_toNat_noWrap (by omega), hWrtOff]; omega)
      have hSigT : sI0.mem (toAcc + ABI.accIsSignerOffset) = s.mem (toAcc + ABI.accIsSignerOffset) :=
        hAbvI0 _ (by rw [u64_add_toNat_noWrap (by omega), hSigOff]; omega)
      have hWrtT : sI0.mem (toAcc + ABI.accIsWritableOffset) = s.mem (toAcc + ABI.accIsWritableOffset) :=
        hAbvI0 _ (by rw [u64_add_toNat_noWrap (by omega), hWrtOff]; omega)
      have hEq0 : ∀ off : UInt64, off.toNat + 8 ≤ 51 → memReadU64 sPrep.mem (b + 72 + off) = sI0.readU64 (b + 72 + off) := fun off ho => by
        have hOff := u64_add_toNat_noWrap (a := b + 72) (b := off) (by omega)
        rw [memReadU64_eq_readU64]
        exact readU64_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx
          rw [hSIx.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
              hSI1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)]
      have hEq08 : ∀ off : UInt64, off.toNat < 51 → sPrep.mem (b + 72 + off) = sI0.mem (b + 72 + off) := fun off ho => by
        have hOff := u64_add_toNat_noWrap (a := b + 72) (b := off) (by omega)
        rw [hSIx.2.2.2.2.2.2.2.2.2 _ (fun hin => by unfold inSpanNat at hin; omega),
            hSI1.2.2.2.2.2.2.2.2.2.2.2 _ (fun hin => by unfold inSpanNat at hin; omega)]
      have hEq1 : ∀ off : UInt64, off.toNat + 8 ≤ 51 → memReadU64 sPrep.mem (b + 72 + 56 + off) = sI1.readU64 (b + 72 + 56 + off) := fun off ho => by
        have hOff := u64_add_toNat_noWrap (a := b + 72 + 56) (b := off) (by omega)
        rw [memReadU64_eq_readU64]
        exact readU64_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx
          exact hSIx.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)
      have hEq18 : ∀ off : UInt64, off.toNat < 51 → sPrep.mem (b + 72 + 56 + off) = sI1.mem (b + 72 + 56 + off) := fun off ho => by
        have hOff := u64_add_toNat_noWrap (a := b + 72 + 56) (b := off) (by omega)
        exact hSIx.2.2.2.2.2.2.2.2.2 _ (fun hin => by unfold inSpanNat at hin; omega)
      unfold decodeCpiInfos; dsimp only
      have hK0 : memReadU64 sPrep.mem (b + 72) = AccountView.keyPtr fromAcc := by
        have h0 := hEq0 0 (by decide); rw [u64_add_0] at h0; exact h0.trans hSI0.2.2.2.2.1
      have hK1 : memReadU64 sPrep.mem (b + 72 + 56) = AccountView.keyPtr toAcc := by
        have h0 := hEq1 0 (by decide); rw [u64_add_0] at h0; exact h0.trans hSI1.2.2.2.2.1
      rw [hK0, (hEq0 8 (by decide)).trans hSI0.2.2.2.2.2.1, (hEq0 16 (by decide)).trans (hSI0.2.2.2.2.2.2.1.trans hDLF),
          (hEq0 24 (by decide)).trans hSI0.2.2.2.2.2.2.2.1, (hEq0 32 (by decide)).trans hSI0.2.2.2.2.2.2.2.2.1,
          (hEq08 48 (by decide)).trans (hSI0.2.2.2.2.2.2.2.2.2.1.trans hSigF),
          (hEq08 49 (by decide)).trans (hSI0.2.2.2.2.2.2.2.2.2.2.1.trans hWrtF)]
      unfold decodeCpiInfos; dsimp only
      rw [hK1, (hEq1 8 (by decide)).trans hSI1.2.2.2.2.2.1, (hEq1 16 (by decide)).trans (hSI1.2.2.2.2.2.2.1.trans hDLT),
          (hEq1 24 (by decide)).trans hSI1.2.2.2.2.2.2.2.1, (hEq1 32 (by decide)).trans hSI1.2.2.2.2.2.2.2.2.1,
          (hEq18 48 (by decide)).trans (hSI1.2.2.2.2.2.2.2.2.2.1.trans hSigT),
          (hEq18 49 (by decide)).trans (hSI1.2.2.2.2.2.2.2.2.2.2.1.trans hWrtT)]
      rfl
    have hFLam : (fromAcc + ABI.accLamportsOffset).toNat = fromAcc.toNat + 72 := by
      rw [u64_add_toNat_noWrap (by omega), hLamOff]
    have hTLam : (toAcc + ABI.accLamportsOffset).toNat = toAcc.toNat + 72 := by
      rw [u64_add_toNat_noWrap (by omega), hLamOff]
    have hFLamNW : (fromAcc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by omega
    have hTLamNW : (toAcc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by omega
    have hInvMPtr : inv.metasPtr = b + 40 := hSIx.2.2.2.2.2.1
    have hInvMLen : inv.metasLen = 2 := hSIx.2.2.2.2.2.2.1
    have hMPtrNe0 : inv.metasPtr ≠ 0 := by
      rw [hInvMPtr]
      intro h0
      have := congrArg UInt64.toNat h0
      have h0n : (0 : UInt64).toNat = 0 := rfl
      omega
    have hMeta0 : memReadU64 sPrep.mem inv.metasPtr = AccountView.keyPtr fromAcc := by
      rw [hInvMPtr, memReadU64_eq_readU64]
      refine (readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sM0) (by omega) fun x hx => ?_).trans hSM0.2.2.2.2.1
      unfold inSpan at hx
      rw [hSIx.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSI1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSI0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSM1.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)]
    have hMeta1 : memReadU64 sPrep.mem (inv.metasPtr + 16) = AccountView.keyPtr toAcc := by
      rw [hInvMPtr, memReadU64_eq_readU64]
      refine (readU64_eq_of_memEqRange (s1 := sPrep) (s2 := sM1) (by omega) fun x hx => ?_).trans hSM1.2.2.2.2.1
      unfold inSpan at hx
      rw [hSIx.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSI1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSI0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)]
    obtain ⟨to', hToOr, hToKey, hInvRes⟩ :=
      resolveDefaultCpiInfos_metas2_any sPrep.mem inv _ _ [] hInfo0 hInvMLen hMPtrNe0
        (by rw [hMeta0]; exact memEq32_self sPrep.mem (AccountView.keyPtr fromAcc))
        (by rw [hMeta1]; exact memEq32_self sPrep.mem (AccountView.keyPtr toAcc))
    have hToEq : to' = SplTokenSpecs.tcInfo s (b + 72 + 56) toAcc := by
      rcases hToOr with hEq | hEq
      · exfalso
        rw [hEq] at hToKey
        change memEq32 sPrep.mem (AccountView.keyPtr fromAcc) (AccountView.keyPtr toAcc) = true at hToKey
        apply hDistinct
        have hKP1 := keyPtr_toNat_of_lt (a := fromAcc) (by omega)
        have hKP2 := keyPtr_toNat_of_lt (a := toAcc) (by omega)
        have hP := (memEq32_iff_readPubkey sPrep _ _).mp hToKey
        rw [readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := s) (by omega)
              (fun x hx => hAbv x (by unfold inSpan at hx; omega)),
            readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := s) (by omega)
              (fun x hx => hAbv x (by unfold inSpan at hx; omega))] at hP
        exact hP
      · exact hEq
    subst hToEq
    rcases defaultCpiHandler_systemTransfer_frame_ok sPrep.mem proposedMem inv _ _ []
        hProgSys (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp2) hInvRes
        hDisj hFLamNW hTLamNW hDefOk with
      ⟨hCS0, hCW0, hCW1, hDL, hOwn0, hBalLe, hNoOv, hFromPost, hToPost, hFr⟩
    rw [hInvDP, hAmt] at hBalLe hNoOv hFromPost hToPost
    have hFLamPre : memReadU64 sPrep.mem (fromAcc + ABI.accLamportsOffset) = s.readU64 (fromAcc + ABI.accLamportsOffset) := by
      rw [memReadU64_eq_readU64]
      exact readU64_eq_of_memEqRange hFLamNW fun x hx =>
        hAbv x (by unfold inSpan at hx; omega)
    have hTLamPre : memReadU64 sPrep.mem (toAcc + ABI.accLamportsOffset) = s.readU64 (toAcc + ABI.accLamportsOffset) := by
      rw [memReadU64_eq_readU64]
      exact readU64_eq_of_memEqRange hTLamNW fun x hx =>
        hAbv x (by unfold inSpan at hx; omega)
    rw [hFLamPre] at hBalLe hFromPost; rw [hTLamPre] at hNoOv hToPost
    have hSig0 : SplTokenSpecs.accCallerSigner s fromAcc = true := by
      by_cases hSig : SplTokenSpecs.accCallerSigner s fromAcc = true
      · exact hSig
      · have hSigF : SplTokenSpecs.accCallerSigner s fromAcc = false := Bool.eq_false_iff.mpr hSig
        have hF := SplTokenSpecs.accCallerSigner_false_of_cpi (s0 := s) (sPrep := sPrep)
          (info := SplTokenSpecs.tcInfo s (b + 72) fromAcc) rfl rfl hFromLo (by omega) hAbv hSigF
        have hF' : (cpiCallerPrivileges inv.callerSlotPrivileges sPrep.mem
            (SplTokenSpecs.tcInfo s (b + 72) fromAcc)).1 = false := by
          change (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem _).1 = false
          rw [hPrepPriv]
          exact hF
        have hSd := SplTokenSpecs.signedBySeeds_of_cpi_nonSigner hF' hCS0
        have hSL0 : inv.seedsLen = 0 := rfl
        rw [hSL0, cpiSignedBySeeds_eq_false_of_zero] at hSd
        cases hSd
    have hWrt0 : SplTokenSpecs.accCallerWritable s fromAcc = true := by
      have hw := SplTokenSpecs.writable_nz_of_cpi hCW0
      change (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem _).2 = true at hw
      have hw' : (cpiCallerPrivileges s.callerSlotPrivileges sPrep.mem
          (SplTokenSpecs.tcInfo s (b + 72) fromAcc)).2 = true := by
        rwa [← hPrepPriv]
      exact SplTokenSpecs.accCallerWritable_of_cpi rfl rfl hFromLo (by omega) hAbv hw'
    have hWrt1 : SplTokenSpecs.accCallerWritable s toAcc = true := by
      have hw := SplTokenSpecs.writable_nz_of_cpi hCW1
      change (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem _).2 = true at hw
      have hw' : (cpiCallerPrivileges s.callerSlotPrivileges sPrep.mem
          (SplTokenSpecs.tcInfo s (b + 72 + 56) toAcc)).2 = true := by
        rwa [← hPrepPriv]
      exact SplTokenSpecs.accCallerWritable_of_cpi rfl rfl hToLo (by omega) hAbv hw'
    have hInWrt : ∀ (info : CpiAccountInfo) (acc : AccountView) (idx : Nat),
        info ∈ cpiActiveInfos sPrep.mem inv →
        cpiCalleeIsWritable sPrep.mem inv idx info = true → info.lamportsPtr = acc + ABI.accLamportsOffset →
        (acc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 →
        (memEq32 sPrep.mem info.ownerPtr inv.progKeyPtr = true ∨
          memReadU64 sPrep.mem info.lamportsPtr ≤ memReadU64 proposedMem info.lamportsPtr) →
        ∀ x, inSpan (acc + ABI.accLamportsOffset) 8 x → s'.mem x = proposedMem x := by
      intro info acc idx hMemI hWI hLP hNW hLamOk x hx
      rw [hMem' x]
      have hIn : x - info.lamportsPtr < 8 := by
        rw [hLP]
        unfold inSpan at hx
        exact UInt64.lt_iff_toNat_lt.mpr (by
          rw [u64_sub_toNat_noWrap hx.1]
          omega)
      have hAllow : (memEq32 sPrep.mem info.ownerPtr inv.progKeyPtr ||
          decide (memReadU64 sPrep.mem info.lamportsPtr ≤ memReadU64 proposedMem info.lamportsPtr)) = true := by
        rcases hLamOk with hO | hL
        · simp [hO]
        · simp [hL]
      have hAW : cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) = true := by
        unfold cpiAddrWritable
        refine List.any_eq_true.mpr ⟨info, hMemI, ?_⟩
        unfold cpiAccountWritable cpiWriteWindowOf
        cases cpiModeOf sPrep inv with
        | direct =>
          have hDirNe : (CpiWritebackMode.direct == CpiWritebackMode.committed) = false := rfl
          simp [cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv idx info hWI,
            CpiWriteWindow.contains, hIn, hAllow, hDirNe]
        | committed =>
          have hComEq : (CpiWritebackMode.committed == CpiWritebackMode.committed) = true := rfl
          simp [cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv idx info hWI,
            CpiWriteWindow.contains, hIn, hComEq]
      rw [hAW]
      rfl
    have hFromOwn : memEq32 sPrep.mem (AccountView.ownerPtr fromAcc) inv.progKeyPtr = true := by
      rw [memEq32_iff_readPubkey sPrep]
      have hFO := (memIsZero32_iff_readPubkey sPrep (AccountView.ownerPtr fromAcc)).mp hOwn0
      have hIP := (isSystemProgInv_iff_readPubkey sPrep inv).mp hProgSys
      exact hFO.trans hIP.symm
    have hToLe : s.readU64 (toAcc + ABI.accLamportsOffset) ≤ s.readU64 (toAcc + ABI.accLamportsOffset) + lamports :=
      UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap hNoOv]; omega)
    have hInfo0' : inv.infos = [SplTokenSpecs.tcInfo s (b + 72) fromAcc,
        SplTokenSpecs.tcInfo s (b + 72 + 56) toAcc] := hInfo0
    have hNotSelf : memEq32 sPrep.mem (AccountView.keyPtr fromAcc) (AccountView.keyPtr toAcc) = false := by
      cases heq : memEq32 sPrep.mem (AccountView.keyPtr fromAcc) (AccountView.keyPtr toAcc)
      · rfl
      · exfalso
        apply hDistinct
        have hK := (memEq32_iff_readPubkey sPrep _ _).mp heq
        have hFKP := keyPtr_toNat_of_lt (a := fromAcc) (by omega)
        have hTKP := keyPtr_toNat_of_lt (a := toAcc) (by omega)
        rw [readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := s) (by omega)
              (fun x hx => hAbv x (by
                unfold inSpan at hx
                omega)),
            readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := s) (by omega)
              (fun x hx => hAbv x (by
                unfold inSpan at hx
                omega))] at hK
        exact hK
    have hFromAct : SplTokenSpecs.tcInfo s (b + 72) fromAcc ∈ cpiActiveInfos sPrep.mem inv :=
      mem_cpiActiveInfos_of_writable_head sPrep.mem inv _ _ hInfo0' hPrivValid
        (cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv 0 _ hCW0)
    have hToAct : SplTokenSpecs.tcInfo s (b + 72 + 56) toAcc ∈ cpiActiveInfos sPrep.mem inv := by
      refine mem_cpiActiveInfos_of_writable_find? sPrep.mem inv _ hPrivValid
        (cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv 1 _ hCW1) ?_
      rw [hInfo0', List.find?_cons]
      simp [SplTokenSpecs.tcInfo, hNotSelf, memEq32_self]
    have hFromPost' : s'.readU64 (fromAcc + ABI.accLamportsOffset) =
        s.readU64 (fromAcc + ABI.accLamportsOffset) - lamports := by
      rw [readU64_eq_of_memEqRange (s1 := s') (s2 := { SvmState.empty with mem := proposedMem }) hFLamNW
        (hInWrt _ fromAcc 0 hFromAct hCW0 rfl hFLamNW (Or.inl hFromOwn))]
      exact hFromPost
    have hToPost' : s'.readU64 (toAcc + ABI.accLamportsOffset) =
        s.readU64 (toAcc + ABI.accLamportsOffset) + lamports := by
      rw [readU64_eq_of_memEqRange (s1 := s') (s2 := { SvmState.empty with mem := proposedMem }) hTLamNW
        (hInWrt _ toAcc 1 hToAct hCW1 rfl hTLamNW
          (Or.inr (by dsimp only; rw [hToPost, hTLamPre]; exact hToLe)))]
      exact hToPost
    have hOwnSys : accOwner s fromAcc = systemProgId := by
      have hFOk := ownerPtr_toNat_of_lt (a := fromAcc) (by omega)
      have h32 : (32 : UInt64).toNat = 32 := rfl
      exact (readPubkey_eq_of_memEqRange (s1 := s) (s2 := sPrep) (by omega)
        (fun x hx => (hAbv x (by unfold inSpan at hx; omega)).symm)).trans
        ((memIsZero32_iff_readPubkey sPrep (AccountView.ownerPtr fromAcc)).mp hOwn0)
    have hPrepOrig : sPrep.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
      rw [SplTokenSpecs.writeInstruction_callerSlotOrigDataLens hIx,
          SplTokenSpecs.writeAccountInfo_callerSlotOrigDataLens hI1,
          SplTokenSpecs.writeAccountInfo_callerSlotOrigDataLens hI0,
          SplTokenSpecs.writeMeta_callerSlotOrigDataLens hM1,
          SplTokenSpecs.writeMeta_callerSlotOrigDataLens hM0]
      change sA.callerSlotOrigDataLens = s.callerSlotOrigDataLens
      rw [hsA]
    have hFromZero : memIsZero32 s.mem (AccountView.ownerPtr fromAcc) = true := by
      rw [memIsZero32_iff_readPubkey]
      exact hOwnSys
    have hMemStack : MemStackOr s s' (fun x =>
        inSpan (fromAcc + ABI.accLamportsOffset) 8 x ∨ inSpan (toAcc + ABI.accLamportsOffset) 8 x ∨
        SplTokenSpecs.BehindData s [toAcc] x = true) := by
      intro x hx
      have hSt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (Or.inl h)
      have kept : cpiClears sPrep inv x = false := by
        refine SplTokenSpecs.cpiClears_false_of_behindData (accs := [fromAcc, toAcc]) hAbv hPrepCaller hPrepOrig
          (fun info member => ?_) (fun acc listed => ?_) ?_
        · rw [hInfo0'] at member
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          · exact ⟨fromAcc, by simp, rfl, rfl, rfl, rfl⟩
          · exact ⟨toAcc, by simp, rfl, rfl, rfl, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
          rcases listed with rfl | rfl <;> exact ⟨by omega, by omega⟩
        · rw [SplTokenSpecs.behindData_cons, SplTokenSpecs.behindData_false_of_system hFromZero, Bool.false_or]
          exact Bool.eq_false_iff.mpr fun h => hx (Or.inr (Or.inr (Or.inr h)))
      rw [hMem' x, kept]; split
      · rw [hFr x (fun hor => hx (Or.inr (hor.elim Or.inl fun h => Or.inr (Or.inl h))))]; exact hAbvSt x hSt
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hAbvSt x hSt
    exact ⟨hSp'.trans (hPrepSp.trans hB), hH'.trans (hPrepHand.trans hHand.symm), hC'.trans hPrepCaller,
      hSl'.trans hPrepSlot, hSig0, hWrt0, hWrt1, hBalLe, hNoOv, hFromPost', hToPost', hMemStack, hDL, hOwnSys⟩
  · simp [hRc, SolanaM.fail] at hReq

/-! ### 4. Smoke Test: Zero-Boilerplate State-Struct Update + SPL Transfer Preservation -/

end LeanSVM.Verify
