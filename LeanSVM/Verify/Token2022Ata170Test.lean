/-
  LeanSVM.Verify.Token2022Ata170Test
  Kernel-checked witnesses for `percolator-lean#250` (`lean-svm` half):
    1. `requireCollateralMint` unconditionally rejects `PermanentDelegate` (`ty = 12`) for BOTH
       `allowKyc = false` and `allowKyc = true`, while still accepting `DefaultAccountState`
       (`ty = 6`) under `allowKyc = true`.
    2. `token2022CpiHandler` and `token2022_transferChecked_exact_delta` accept both 165-byte base
       Token-2022 accounts and 170-byte mainnet `ImmutableOwner` (`ty = 7`) ATAs, transferring
       tokens with exact `src -= amt` / `dst += amt` and preserving base metadata and TLV bytes
       `165..169` untouched, while keeping `TransferFeeConfig`, `CpiGuard`, and `MemoTransfer`
       explicit and honest.
-/
import LeanSVM.Verify.Token2022Cpi
import LeanSVM.Verify.TokenTransferAuto
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.Token2022Ata170Test

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType LeanSVM.Verify

/-! ### 1. `PermanentDelegate` (`ty = 12`) Unconditional Rejection Witnesses -/

private abbrev mintSlot : AccountView := ACC_MEM_LO
private abbrev tok22Slot : AccountView := ACC_MEM_LO + 4096

private def writeU16Mem (m : UInt64 → UInt8) (p : Ptr) (v : UInt16) : UInt64 → UInt8 :=
  let m := memWriteU8 m p v.toUInt8
  memWriteU8 m (p + 1) (v >>> 8).toUInt8

private def writeU32Mem (m : UInt64 → UInt8) (p : Ptr) (v : UInt32) : UInt64 → UInt8 :=
  let m := memWriteU8 m p v.toUInt8
  let m := memWriteU8 m (p + 1) (v >>> 8).toUInt8
  let m := memWriteU8 m (p + 2) (v >>> 16).toUInt8
  memWriteU8 m (p + 3) (v >>> 24).toUInt8

private def writePubkeyMem (m : UInt64 → UInt8) (p : Ptr) (k : Pubkey) : UInt64 → UInt8 :=
  let m := memWriteU64 m p k.w0
  let m := memWriteU64 m (p + 8) k.w1
  let m := memWriteU64 m (p + 16) k.w2
  memWriteU64 m (p + 24) k.w3

/-- Concrete extended Token-2022 mint state carrying a single TLV extension `(ty, payloadLen)`
    with `decimals = 6`, `is_initialized = 1`, and a nonzero `freeze_authority` option tag (`1`). -/
private def mkSingleExtMintState (ty payloadLen : UInt16) : SvmState :=
  let dataPtr := AccountView.dataPtr mintSlot
  let dataLen : UInt64 := TLV_START_OFF + 4 + payloadLen.toUInt64
  let m : UInt64 → UInt8 := fun _ => 0
  let m := memWriteU8 m mintSlot ABI.nonDupMarker
  let m := writePubkeyMem m (AccountView.ownerPtr mintSlot) splToken2022ProgId
  let m := memWriteU64 m (mintSlot + ABI.accDataLenOffset) dataLen
  let m := memWriteU8 m (dataPtr + 44) 6
  let m := memWriteU8 m (dataPtr + 45) 1
  let m := writeU32Mem m (dataPtr + 46) 1
  let m := memWriteU8 m (dataPtr + ACCOUNT_TYPE_OFF) ACCT_TYPE_MINT
  let m := writeU16Mem m (dataPtr + TLV_START_OFF) ty
  let m := writeU16Mem m (dataPtr + (TLV_START_OFF + 2)) payloadLen
  let m := memWriteU8 m tok22Slot ABI.nonDupMarker
  let m := writePubkeyMem m (AccountView.keyPtr tok22Slot) splToken2022ProgId
  { mem := m }

private def permDelMintState : SvmState := mkSingleExtMintState PermanentDelegate 32
private def defaultAcctStateMintState : SvmState := mkSingleExtMintState DefaultAccountState 1

/-- Concrete witness: `requireCollateralMint` rejects a `PermanentDelegate` (`ty = 12`) mint
    under BOTH `allowKyc = false` and `allowKyc = true` (even with `freeze_authority` permitted). -/
theorem requireCollateralMint_rejects_permanentDelegate_witness (s' : SvmState) :
    requireCollateralMint mintSlot tok22Slot 6 false 11 12 13 14 permDelMintState ≠ .ok () s' ∧
    requireCollateralMint mintSlot tok22Slot 6 true 11 12 13 14 permDelMintState ≠ .ok () s' := by
  have hLong : permDelMintState.readU64 (mintSlot + ABI.accDataLenOffset) ≠ BASE_MINT_SIZE := by
    decide +kernel
  have hExt : Token2022Specs.ExtensionAt permDelMintState (AccountView.dataPtr mintSlot)
      PermanentDelegate
      (permDelMintState.readU64 (mintSlot + ABI.accDataLenOffset) - TLV_START_OFF)
      TLV_START_OFF (TLV_START_OFF + 4) := by
    refine .here ?_ ?_ ?_ ?_
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact ⟨Token2022Specs.requireCollateralMint_rejects_permanentDelegate hLong hExt,
    Token2022Specs.requireCollateralMint_rejects_permanentDelegate hLong hExt⟩

/-- Positive contrast on the same extended mint layout: replacing `PermanentDelegate` (`ty = 12`)
    with `DefaultAccountState` (`ty = 6`) passes `requireCollateralMint` when `allowKyc = true`
    (even with nonzero `freeze_authority`), proving `PermanentDelegate` alone flips pass to fail. -/
theorem requireCollateralMint_accepts_defaultAccountState_contrast :
    requireCollateralMint mintSlot tok22Slot 6 true 11 12 13 14 defaultAcctStateMintState =
      .ok () defaultAcctStateMintState :=
  Token2022Specs.requireCollateralMint_accepts_kyc_extension
    (ty := DefaultAccountState) (size := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (List.Mem.head _) (by decide +kernel) (by decide +kernel)

/-- Universal corollary: for any `allowKyc : Bool`, `requireCollateralMint` rejects any extended
    Token-2022 mint containing `PermanentDelegate` (`ty = 12`). -/
theorem requireCollateralMint_permanentDelegate_rejected_both_modes
    {mint tokProg : AccountView} {decimals : UInt8}
    {ownerErr lenErr uninitErr paramErr : UInt64} {s s' : SvmState} {payload : UInt64}
    (hLong : s.readU64 (mint + ABI.accDataLenOffset) ≠ BASE_MINT_SIZE)
    (hExt : Token2022Specs.ExtensionAt s (AccountView.dataPtr mint) PermanentDelegate
      (s.readU64 (mint + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) :
    requireCollateralMint mint tokProg decimals false ownerErr lenErr uninitErr paramErr s ≠ .ok () s' ∧
    requireCollateralMint mint tokProg decimals true ownerErr lenErr uninitErr paramErr s ≠ .ok () s' :=
  ⟨Token2022Specs.requireCollateralMint_rejects_permanentDelegate hLong hExt,
   Token2022Specs.requireCollateralMint_rejects_permanentDelegate hLong hExt⟩

/-! ### 2. 170-Byte `ImmutableOwner` (`ty = 7`) ATA Execution & Exact-Delta Witnesses -/

private def ata170Mem : UInt64 → UInt8 :=
  Token2022Cpi.ata170Mem (Token2022Cpi.ata170Mem (Token2022Cpi.fixtureMem false) 0) 2

private def ata170Inv : CpiInvocation := Token2022Cpi.ata170Inv false

private def ata170Src : CpiAccountInfo := { Token2022Cpi.fixtureInfo 0 with dataLen := 170 }
private def ata170Mint : CpiAccountInfo := Token2022Cpi.fixtureInfo 1
private def ata170Dst : CpiAccountInfo := { Token2022Cpi.fixtureInfo 2 with dataLen := 170 }
private def ata170Auth : CpiAccountInfo := Token2022Cpi.fixtureInfo 3

private theorem ata170_handler_ok :
    token2022CpiHandler ata170Mem ata170Inv = (0, (token2022CpiHandler ata170Mem ata170Inv).2) := by
  have h0 : (token2022CpiHandler ata170Mem ata170Inv).1 = 0 := by decide +kernel
  exact Prod.ext h0 rfl

private theorem ata170_isToken2022 : isToken2022Inv ata170Mem ata170Inv :=
  (isToken2022InvB_iff ata170Mem ata170Inv).mp (by decide +kernel)

private theorem ata170_op12 : ata170Mem ata170Inv.dataPtr = 12 := by decide +kernel

private theorem ata170_distinct : memEq32 ata170Mem ata170Src.keyPtr ata170Dst.keyPtr = false := by
  decide +kernel

private theorem ata170_zeroFee :
    Token2022Cpi.transferFee ata170Mem ata170Inv ata170Mint
      (memReadU64 ata170Mem (ata170Inv.dataPtr + 1)) = 0 := by
  decide +kernel

/-- `token2022CpiHandler` + `token2022_transferChecked_exact_delta` succeed on real 170-byte
    mainnet `ImmutableOwner` (`ty = 7`) ATAs, transferring `10` tokens (`src: 100 -> 90`,
    `dst: 20 -> 30`) and preserving ALL base metadata (`0..63`, `108`, `129..164` / `72..164`)
    AND all 5 TLV suffix bytes `165..169` (`[2, 7, 0, 0, 0]`) verbatim on both `src` and `dst`. -/
theorem ata170_exact_delta_and_tlv_preserved :
    let res := token2022CpiHandler ata170Mem ata170Inv
    res.1 = 0 ∧
    (memReadU64 res.2 (ata170Src.dataPtr + 64)).toNat = 90 ∧
    (memReadU64 res.2 (ata170Dst.dataPtr + 64)).toNat = 30 ∧
    (∀ k : Nat, (k < 64 ∨ k = 108 ∨ (129 ≤ k ∧ k < 170)) →
      res.2 (ata170Src.dataPtr + UInt64.ofNat k) = ata170Mem (ata170Src.dataPtr + UInt64.ofNat k)) ∧
    (∀ k : Nat, (k < 64 ∨ (72 ≤ k ∧ k < 170)) →
      res.2 (ata170Dst.dataPtr + UInt64.ofNat k) = ata170Mem (ata170Dst.dataPtr + UInt64.ofNat k)) ∧
    res.2 (ata170Src.dataPtr + 165) = ACCT_TYPE_ACCOUNT ∧
    res.2 (ata170Src.dataPtr + 166) = 7 ∧ res.2 (ata170Src.dataPtr + 167) = 0 ∧
    res.2 (ata170Src.dataPtr + 168) = 0 ∧ res.2 (ata170Src.dataPtr + 169) = 0 ∧
    res.2 (ata170Dst.dataPtr + 165) = ACCT_TYPE_ACCOUNT ∧
    res.2 (ata170Dst.dataPtr + 166) = 7 ∧ res.2 (ata170Dst.dataPtr + 167) = 0 ∧
    res.2 (ata170Dst.dataPtr + 168) = 0 ∧ res.2 (ata170Dst.dataPtr + 169) = 0 := by
  have hDelta := token2022_transferChecked_exact_delta
    (src := ata170Src) (mint := ata170Mint) (dst := ata170Dst) (auth := ata170Auth)
    ata170_isToken2022 ata170_op12 rfl ata170_distinct ata170_zeroFee ata170_handler_ok
  obtain ⟨_, _, _, _, hSrcBal, hDstBal, hSrcBytes, hDstBytes, _⟩ := hDelta
  have hPre :
      (token2022CpiHandler ata170Mem ata170Inv).1 = 0 ∧
      (memReadU64 ata170Mem (ata170Inv.dataPtr + 1)).toNat = 10 ∧
      (memReadU64 ata170Mem (ata170Src.dataPtr + 64)).toNat = 100 ∧
      (memReadU64 ata170Mem (ata170Dst.dataPtr + 64)).toNat = 20 ∧
      ata170Mem (ata170Src.dataPtr + 165) = ACCT_TYPE_ACCOUNT ∧
      ata170Mem (ata170Src.dataPtr + 166) = 7 ∧ ata170Mem (ata170Src.dataPtr + 167) = 0 ∧
      ata170Mem (ata170Src.dataPtr + 168) = 0 ∧ ata170Mem (ata170Src.dataPtr + 169) = 0 ∧
      ata170Mem (ata170Dst.dataPtr + 165) = ACCT_TYPE_ACCOUNT ∧
      ata170Mem (ata170Dst.dataPtr + 166) = 7 ∧ ata170Mem (ata170Dst.dataPtr + 167) = 0 ∧
      ata170Mem (ata170Dst.dataPtr + 168) = 0 ∧ ata170Mem (ata170Dst.dataPtr + 169) = 0 := by
    decide +kernel
  have hSL : ata170Src.dataLen.toNat = 170 := rfl
  have hDL : ata170Dst.dataLen.toNat = 170 := rfl
  rw [hSL] at hSrcBytes
  rw [hDL] at hDstBytes
  refine ⟨hPre.1, by omega, by omega, hSrcBytes, hDstBytes,
    (hSrcBytes 165 (Or.inr (Or.inr (by omega)))).trans hPre.2.2.2.2.1,
    (hSrcBytes 166 (Or.inr (Or.inr (by omega)))).trans hPre.2.2.2.2.2.1,
    (hSrcBytes 167 (Or.inr (Or.inr (by omega)))).trans hPre.2.2.2.2.2.2.1,
    (hSrcBytes 168 (Or.inr (Or.inr (by omega)))).trans hPre.2.2.2.2.2.2.2.1,
    (hSrcBytes 169 (Or.inr (Or.inr (by omega)))).trans hPre.2.2.2.2.2.2.2.2.1,
    (hDstBytes 165 (Or.inr (by omega))).trans hPre.2.2.2.2.2.2.2.2.2.1,
    (hDstBytes 166 (Or.inr (by omega))).trans hPre.2.2.2.2.2.2.2.2.2.2.1,
    (hDstBytes 167 (Or.inr (by omega))).trans hPre.2.2.2.2.2.2.2.2.2.2.2.1,
    (hDstBytes 168 (Or.inr (by omega))).trans hPre.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (hDstBytes 169 (Or.inr (by omega))).trans hPre.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ### 3. Mixed 170B ATA ↔ 165B Base Transfer Witness -/

private def mixedAta170ToBase165Mem : UInt64 → UInt8 :=
  Token2022Cpi.ata170Mem (Token2022Cpi.fixtureMem false) 0

private def mixedAta170ToBase165Inv : CpiInvocation :=
  { Token2022Cpi.fixtureInv false with
    infos := [ata170Src, ata170Mint, Token2022Cpi.fixtureInfo 2, ata170Auth] }

private theorem mixed_handler_ok :
    token2022CpiHandler mixedAta170ToBase165Mem mixedAta170ToBase165Inv =
      (0, (token2022CpiHandler mixedAta170ToBase165Mem mixedAta170ToBase165Inv).2) := by
  have h0 : (token2022CpiHandler mixedAta170ToBase165Mem mixedAta170ToBase165Inv).1 = 0 := by
    decide +kernel
  exact Prod.ext h0 rfl

/-- Mixed transfer from a 170-byte `ImmutableOwner` ATA (`src`) into a 165-byte base Token-2022
    vault (`dst`) succeeds with exact balance deltas and preserves `src` TLV bytes `165..169`. -/
theorem mixed_ata170_to_base165_exact_delta :
    let res := token2022CpiHandler mixedAta170ToBase165Mem mixedAta170ToBase165Inv
    res.1 = 0 ∧
    (memReadU64 res.2 (ata170Src.dataPtr + 64)).toNat = 90 ∧
    (memReadU64 res.2 ((Token2022Cpi.fixtureInfo 2).dataPtr + 64)).toNat = 30 ∧
    (∀ k : Nat, 165 ≤ k → k < 170 →
      res.2 (ata170Src.dataPtr + UInt64.ofNat k) =
        mixedAta170ToBase165Mem (ata170Src.dataPtr + UInt64.ofNat k)) := by
  have h22 : isToken2022Inv mixedAta170ToBase165Mem mixedAta170ToBase165Inv :=
    (isToken2022InvB_iff _ _).mp (by decide +kernel)
  have hOp : mixedAta170ToBase165Mem mixedAta170ToBase165Inv.dataPtr = 12 := by decide +kernel
  have hDist : memEq32 mixedAta170ToBase165Mem ata170Src.keyPtr
      (Token2022Cpi.fixtureInfo 2).keyPtr = false := by decide +kernel
  have hFee : Token2022Cpi.transferFee mixedAta170ToBase165Mem mixedAta170ToBase165Inv ata170Mint
      (memReadU64 mixedAta170ToBase165Mem (mixedAta170ToBase165Inv.dataPtr + 1)) = 0 := by
    decide +kernel
  obtain ⟨_, _, _, _, hSB, hDB, hSrcB, _, _⟩ :=
    token2022_transferChecked_exact_delta h22 hOp rfl hDist hFee mixed_handler_ok
  have hPre :
      (token2022CpiHandler mixedAta170ToBase165Mem mixedAta170ToBase165Inv).1 = 0 ∧
      (memReadU64 mixedAta170ToBase165Mem (mixedAta170ToBase165Inv.dataPtr + 1)).toNat = 10 ∧
      (memReadU64 mixedAta170ToBase165Mem (ata170Src.dataPtr + 64)).toNat = 100 ∧
      (memReadU64 mixedAta170ToBase165Mem ((Token2022Cpi.fixtureInfo 2).dataPtr + 64)).toNat = 20 := by
    decide +kernel
  have hSL : ata170Src.dataLen.toNat = 170 := rfl
  rw [hSL] at hSrcB
  exact ⟨hPre.1, by omega, by omega, fun k h165 h170 => hSrcB k (Or.inr (Or.inr ⟨by omega, h170⟩))⟩

/-! ### 4. `ChainAcct` Collateral Predicates Accept Both 165B Base and 170B `ImmutableOwner` ATAs -/

private def sampleBase165Acct : ChainAcct :=
  let data := ByteArray.mk ((Array.replicate 165 0).set! 108 1)
  { key := ⟨1, 0, 0, 0⟩, lamports := 2039280, data := data, owner := splToken2022ProgId }

private def sampleAta170Acct : ChainAcct :=
  let arr := (((Array.replicate 170 0).set! 108 1).set! 165 ACCT_TYPE_ACCOUNT).set! 166 7
  { key := ⟨2, 0, 0, 0⟩, lamports := 2074080, data := ByteArray.mk arr, owner := splToken2022ProgId }

/-- Both 165-byte base Token-2022 accounts and 170-byte mainnet `ImmutableOwner` ATAs satisfy
    `ChainAcct.isInitToken2022Account`, `isTransferableCollateralToken`, and
    `isCollateralTokenFor splToken2022ProgId`. -/
theorem chainAcct_accepts_base165_and_ata170 :
    sampleBase165Acct.isInitToken2022Base165 ∧
    sampleBase165Acct.isTransferableCollateralToken ∧
    sampleBase165Acct.isCollateralTokenFor splToken2022ProgId ∧
    sampleAta170Acct.isInitToken2022Ata170 ∧
    sampleAta170Acct.isTransferableCollateralToken ∧
    sampleAta170Acct.isCollateralTokenFor splToken2022ProgId := by
  have h165 : sampleBase165Acct.isInitToken2022Base165 :=
    ⟨rfl, by decide +kernel, Or.inl (by decide +kernel)⟩
  have h170 : sampleAta170Acct.isInitToken2022Ata170 :=
    ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      Or.inl (by decide +kernel)⟩
  have hAcc165 := ChainAcct.isInitToken2022Account.of_base165 h165
  have hAcc170 := ChainAcct.isInitToken2022Account.of_ata170 h170
  exact ⟨h165, ⟨Or.inr hAcc165, by decide +kernel⟩, ⟨Or.inr hAcc165, rfl⟩,
    h170, ⟨Or.inr hAcc170, by decide +kernel⟩, ⟨Or.inr hAcc170, rfl⟩⟩

/-! ### 5. Explicit & Honest `TransferFeeConfig`, `CpiGuard`, and `MemoTransfer` Witness -/

/-- `TransferFeeConfig` (`ty = 1`), `CpiGuard` (`ty = 11`), and `MemoTransfer` (`ty = 8`) remain
    explicit and honest on extended Token-2022 accounts alongside 170-byte `ImmutableOwner` ATAs. -/
theorem extensions_remain_explicit_and_honest :
    let feeRes := token2022CpiHandler Token2022Cpi.feeDst178Mem Token2022Cpi.feeDst178Inv
    feeRes.1 = 0 ∧
    (memReadU64 feeRes.2 ((Token2022Cpi.fixtureInfo 0).dataPtr + 64)).toNat = 90 ∧
    (memReadU64 feeRes.2 ((Token2022Cpi.fixtureInfo 2).dataPtr + 64)).toNat = 29 ∧
    (memReadU64 feeRes.2 ((Token2022Cpi.fixtureInfo 2).dataPtr + 170)).toNat = 1 ∧
    (token2022CpiHandler (Token2022Cpi.ext171Mem (Token2022Cpi.fixtureMem false) 0 11 1)
      (Token2022Cpi.ext171Inv 0)).1 = 1 ∧
    (token2022CpiHandler (Token2022Cpi.ext171Mem (Token2022Cpi.fixtureMem false) 2 8 1)
      (Token2022Cpi.ext171Inv 2)).1 = 1 := by
  decide +kernel

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.Token2022Ata170Test.")

end LeanSVM.Verify.Token2022Ata170Test
