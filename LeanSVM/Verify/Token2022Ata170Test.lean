/-
  LeanSVM.Verify.Token2022Ata170Test
  Kernel-checked witnesses for `percolator-lean#250` (`lean-svm` half):
    1. `requireCollateralMint` unconditionally rejects `PermanentDelegate` (`ty = 12`) for BOTH
       `allowKyc = false` and `allowKyc = true`, contrasted cleanly (with `freeze_authority = 0`)
       against `DefaultAccountState` (`ty = 6`, valid payload `1 = Initialized`) under
       `allowKyc = true`.
    2. End-to-end admissible-mint witnesses (BOTH an 82-byte base Token-2022 mint admitted under
       both `allowKyc = false` and `allowKyc = true`, AND a 171-byte `DefaultAccountState` mint
       admitted under `allowKyc = true`, with zero `PermanentDelegate`) proving BOTH
       `requireCollateralMint = .ok` AND `token2022CpiHandler` /
       `token2022_transferChecked_exact_delta` on 170-byte `ImmutableOwner` (`ty = 7`) ATAs
       (and mixed 170B ATA -> 165B base) preserving base metadata and TLV bytes `165..169`.
    3. `ChainAcct` collateral predicates accept both 165B base and 170B `ImmutableOwner` ATAs.
-/
import LeanSVM.Verify.Token2022Cpi
import LeanSVM.Verify.TokenTransferAuto
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.Token2022Ata170Test

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType LeanSVM.Verify

/-! ### 1. `PermanentDelegate` (`ty = 12`) Unconditional Rejection & Isolated Contrast -/

private abbrev mintSlot : AccountView := ACC_MEM_LO
private abbrev tok22Slot : AccountView := ACC_MEM_LO + 4096

private def writeU16Mem (m : UInt64 → UInt8) (p : Ptr) (v : UInt16) : UInt64 → UInt8 :=
  memWriteU8 (memWriteU8 m p v.toUInt8) (p + 1) (v >>> 8).toUInt8

/-- Concrete extended Token-2022 mint state carrying a single TLV extension `(ty, payloadLen)`
    with `decimals = 6`, `is_initialized = 1`, `freeze_authority = None` (`0`), and optional
    first payload byte `firstPayloadByte` (e.g. `1 = AccountState::Initialized` for
    `DefaultAccountState`). -/
private def mkSingleExtMintState (ty payloadLen : UInt16) (firstPayloadByte : UInt8 := 0) : SvmState :=
  let dataPtr := AccountView.dataPtr mintSlot
  let dataLen : UInt64 := TLV_START_OFF + 4 + payloadLen.toUInt64
  let m : UInt64 → UInt8 := fun _ => 0
  let m := memWriteU8 m mintSlot ABI.nonDupMarker
  let m := Token2022Cpi.writeKey m (AccountView.ownerPtr mintSlot) splToken2022ProgId
  let m := memWriteU64 m (mintSlot + ABI.accDataLenOffset) dataLen
  let m := memWriteU8 m (dataPtr + 44) 6
  let m := memWriteU8 m (dataPtr + 45) 1
  let m := memWriteU32 m (dataPtr + 46) 0
  let m := memWriteU8 m (dataPtr + ACCOUNT_TYPE_OFF) ACCT_TYPE_MINT
  let m := writeU16Mem m (dataPtr + TLV_START_OFF) ty
  let m := writeU16Mem m (dataPtr + (TLV_START_OFF + 2)) payloadLen
  let m := memWriteU8 m (dataPtr + (TLV_START_OFF + 4)) firstPayloadByte
  let m := memWriteU8 m tok22Slot ABI.nonDupMarker
  let m := Token2022Cpi.writeKey m (AccountView.keyPtr tok22Slot) splToken2022ProgId
  { mem := m }

private def permDelMintState : SvmState := mkSingleExtMintState PermanentDelegate 32 1
private def defaultAcctStateMintState : SvmState := mkSingleExtMintState DefaultAccountState 1 1

/-- Concrete witness: `requireCollateralMint` rejects a `PermanentDelegate` (`ty = 12`) mint
    under BOTH `allowKyc = false` and `allowKyc = true` (even with `freeze_authority = None`). -/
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

/-- Positive contrast on the same `freeze_authority = None` extended mint layout: replacing
    `PermanentDelegate` (`ty = 12`) with `DefaultAccountState` (`ty = 6`, valid payload
    `1 = AccountState::Initialized`) passes `requireCollateralMint` when `allowKyc = true`,
    isolating `PermanentDelegate` as the sole cause of rejection. -/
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

/-! ### 2. Admissible-Mint End-to-End 170B `ImmutableOwner` ATA Witnesses -/

private abbrev cpiMintView : AccountView := ACC_MEM_LO + 4096
private abbrev cpiTok22View : AccountView := ACC_MEM_LO + 4096 * 4

private def ata170Src : CpiAccountInfo := { Token2022Cpi.fixtureInfo 0 with dataLen := 170 }
private def ata170Dst : CpiAccountInfo := { Token2022Cpi.fixtureInfo 2 with dataLen := 170 }
private def ata170Auth : CpiAccountInfo := Token2022Cpi.fixtureInfo 3

/-- Patch `Token2022Cpi.fixtureMem` with:
    - both `src` (slot 0) and `dst` (slot 2) as 170-byte `ImmutableOwner` (`ty = 7`) ATAs,
    - slot 1 mint configured to `mintLen` (`82` base or `171` `DefaultAccountState(Initialized)`),
      with `freeze_authority = None` (`0`) and NO `PermanentDelegate`,
    - slot 4 holding the canonical Token-2022 program `AccountView` so `requireCollateralMint`
      and `token2022CpiHandler` run over the exact same memory map. -/
private def mkAdmissibleAta170Mem (mintLen : UInt64) (dstAta170 : Bool := true) : UInt64 → UInt8 :=
  let m := Token2022Cpi.ata170Mem (Token2022Cpi.fixtureMem false) 0
  let m := if dstAta170 then Token2022Cpi.ata170Mem m 2 else m
  let mintData := AccountView.dataPtr cpiMintView
  let m := memWriteU8 m cpiMintView ABI.nonDupMarker
  let m := memWriteU64 m (cpiMintView + ABI.accDataLenOffset) mintLen
  let m := memWriteU32 m (mintData + 46) 0
  let m := memWriteU8 m (mintData + 170) 1
  let m := memWriteU8 m cpiTok22View ABI.nonDupMarker
  Token2022Cpi.writeKey m (AccountView.keyPtr cpiTok22View) splToken2022ProgId

private def mkAdmissibleAta170Inv (mintLen : UInt64) (dstAta170 : Bool := true) : CpiInvocation :=
  { Token2022Cpi.fixtureInv false mintLen with
    infos :=
      [ata170Src, Token2022Cpi.fixtureInfo 1 mintLen,
       if dstAta170 then ata170Dst else Token2022Cpi.fixtureInfo 2 mintLen, ata170Auth] }

private def base82Ata170Mem : UInt64 → UInt8 := mkAdmissibleAta170Mem BASE_MINT_SIZE true
private def base82Ata170Inv : CpiInvocation := mkAdmissibleAta170Inv BASE_MINT_SIZE true
private def base82MintInfo : CpiAccountInfo := Token2022Cpi.fixtureInfo 1 BASE_MINT_SIZE

private def kyc171Ata170Mem : UInt64 → UInt8 := mkAdmissibleAta170Mem 171 true
private def kyc171Ata170Inv : CpiInvocation := mkAdmissibleAta170Inv 171 true
private def kyc171MintInfo : CpiAccountInfo := Token2022Cpi.fixtureInfo 1 171

private def base82MixedMem : UInt64 → UInt8 := mkAdmissibleAta170Mem BASE_MINT_SIZE false
private def base82MixedInv : CpiInvocation := mkAdmissibleAta170Inv BASE_MINT_SIZE false

private theorem base82_ata170_handler_ok :
    token2022CpiHandler base82Ata170Mem base82Ata170Inv =
      (0, (token2022CpiHandler base82Ata170Mem base82Ata170Inv).2) :=
  Prod.ext (by decide +kernel) rfl

private theorem kyc171_ata170_handler_ok :
    token2022CpiHandler kyc171Ata170Mem kyc171Ata170Inv =
      (0, (token2022CpiHandler kyc171Ata170Mem kyc171Ata170Inv).2) :=
  Prod.ext (by decide +kernel) rfl

private theorem base82_mixed_handler_ok :
    token2022CpiHandler base82MixedMem base82MixedInv =
      (0, (token2022CpiHandler base82MixedMem base82MixedInv).2) :=
  Prod.ext (by decide +kernel) rfl

/-- End-to-end admissible 82-byte base Token-2022 mint + 170-byte `ImmutableOwner` (`ty = 7`) ATAs:
    on the EXACT SAME memory state, `requireCollateralMint` admits the mint under BOTH
    `allowKyc = false` and `allowKyc = true`, AND `token2022CpiHandler` +
    `token2022_transferChecked_exact_delta` transfer `10` tokens (`src: 100 -> 90`, `dst: 20 -> 30`)
    while preserving all base metadata and all 5 TLV bytes `165..169` (`[2, 7, 0, 0, 0]`). -/
theorem admissible_base82_ata170_exact_delta_and_tlv_preserved :
    let s : SvmState := { mem := base82Ata170Mem }
    let res := token2022CpiHandler base82Ata170Mem base82Ata170Inv
    requireCollateralMint cpiMintView cpiTok22View 6 false 11 12 13 14 s = .ok () s ∧
    requireCollateralMint cpiMintView cpiTok22View 6 true 11 12 13 14 s = .ok () s ∧
    res.1 = 0 ∧
    (memReadU64 res.2 (ata170Src.dataPtr + 64)).toNat = 90 ∧
    (memReadU64 res.2 (ata170Dst.dataPtr + 64)).toNat = 30 ∧
    (∀ k : Nat, (k < 64 ∨ k = 108 ∨ (129 ≤ k ∧ k < 170)) →
      res.2 (ata170Src.dataPtr + UInt64.ofNat k) =
        base82Ata170Mem (ata170Src.dataPtr + UInt64.ofNat k)) ∧
    (∀ k : Nat, (k < 64 ∨ (72 ≤ k ∧ k < 170)) →
      res.2 (ata170Dst.dataPtr + UInt64.ofNat k) =
        base82Ata170Mem (ata170Dst.dataPtr + UInt64.ofNat k)) ∧
    res.2 (ata170Src.dataPtr + 165) = ACCT_TYPE_ACCOUNT ∧
    res.2 (ata170Src.dataPtr + 166) = 7 ∧ res.2 (ata170Src.dataPtr + 167) = 0 ∧
    res.2 (ata170Src.dataPtr + 168) = 0 ∧ res.2 (ata170Src.dataPtr + 169) = 0 ∧
    res.2 (ata170Dst.dataPtr + 165) = ACCT_TYPE_ACCOUNT ∧
    res.2 (ata170Dst.dataPtr + 166) = 7 ∧ res.2 (ata170Dst.dataPtr + 167) = 0 ∧
    res.2 (ata170Dst.dataPtr + 168) = 0 ∧ res.2 (ata170Dst.dataPtr + 169) = 0 := by
  have hMintF : requireCollateralMint cpiMintView cpiTok22View 6 false 11 12 13 14
      { mem := base82Ata170Mem } = .ok () { mem := base82Ata170Mem } :=
    Token2022Specs.requireCollateralMint_accepts_base82
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun _ => by decide +kernel)
  have hMintT : requireCollateralMint cpiMintView cpiTok22View 6 true 11 12 13 14
      { mem := base82Ata170Mem } = .ok () { mem := base82Ata170Mem } :=
    Token2022Specs.requireCollateralMint_accepts_base82
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun h => absurd h (by decide))
  have h22 : isToken2022Inv base82Ata170Mem base82Ata170Inv :=
    (isToken2022InvB_iff _ _).mp (by decide +kernel)
  have hOp : base82Ata170Mem base82Ata170Inv.dataPtr = 12 := by decide +kernel
  have hDist : memEq32 base82Ata170Mem ata170Src.keyPtr ata170Dst.keyPtr = false := by decide +kernel
  have hFee : Token2022Cpi.transferFee base82Ata170Mem base82Ata170Inv base82MintInfo
      (memReadU64 base82Ata170Mem (base82Ata170Inv.dataPtr + 1)) = 0 := by decide +kernel
  obtain ⟨_, _, _, _, hSrcBal, hDstBal, hSrcBytes, hDstBytes, _⟩ :=
    token2022_transferChecked_exact_delta
      (src := ata170Src) (mint := base82MintInfo) (dst := ata170Dst) (auth := ata170Auth)
      h22 hOp rfl hDist hFee base82_ata170_handler_ok
  have hPre :
      (token2022CpiHandler base82Ata170Mem base82Ata170Inv).1 = 0 ∧
      (memReadU64 base82Ata170Mem (base82Ata170Inv.dataPtr + 1)).toNat = 10 ∧
      (memReadU64 base82Ata170Mem (ata170Src.dataPtr + 64)).toNat = 100 ∧
      (memReadU64 base82Ata170Mem (ata170Dst.dataPtr + 64)).toNat = 20 ∧
      base82Ata170Mem (ata170Src.dataPtr + 165) = ACCT_TYPE_ACCOUNT ∧
      base82Ata170Mem (ata170Src.dataPtr + 166) = 7 ∧ base82Ata170Mem (ata170Src.dataPtr + 167) = 0 ∧
      base82Ata170Mem (ata170Src.dataPtr + 168) = 0 ∧ base82Ata170Mem (ata170Src.dataPtr + 169) = 0 ∧
      base82Ata170Mem (ata170Dst.dataPtr + 165) = ACCT_TYPE_ACCOUNT ∧
      base82Ata170Mem (ata170Dst.dataPtr + 166) = 7 ∧ base82Ata170Mem (ata170Dst.dataPtr + 167) = 0 ∧
      base82Ata170Mem (ata170Dst.dataPtr + 168) = 0 ∧ base82Ata170Mem (ata170Dst.dataPtr + 169) = 0 := by
    decide +kernel
  have hSL : ata170Src.dataLen.toNat = 170 := rfl
  have hDL : ata170Dst.dataLen.toNat = 170 := rfl
  rw [hSL] at hSrcBytes
  rw [hDL] at hDstBytes
  refine ⟨hMintF, hMintT, hPre.1, by omega, by omega, hSrcBytes, hDstBytes,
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

/-- End-to-end admissible 171-byte `DefaultAccountState` (`ty = 6`, payload `1 = Initialized`,
    NO `PermanentDelegate`) mint + 170-byte `ImmutableOwner` ATAs: `requireCollateralMint` admits
    the mint under `allowKyc = true` AND `token2022CpiHandler` +
    `token2022_transferChecked_exact_delta` transfer `10` tokens while preserving TLV `165..169`. -/
theorem admissible_kyc171_ata170_exact_delta_and_tlv_preserved :
    let s : SvmState := { mem := kyc171Ata170Mem }
    let res := token2022CpiHandler kyc171Ata170Mem kyc171Ata170Inv
    requireCollateralMint cpiMintView cpiTok22View 6 true 11 12 13 14 s = .ok () s ∧
    res.1 = 0 ∧
    (memReadU64 res.2 (ata170Src.dataPtr + 64)).toNat = 90 ∧
    (memReadU64 res.2 (ata170Dst.dataPtr + 64)).toNat = 30 ∧
    (∀ k : Nat, 165 ≤ k → k < 170 →
      res.2 (ata170Src.dataPtr + UInt64.ofNat k) =
        kyc171Ata170Mem (ata170Src.dataPtr + UInt64.ofNat k) ∧
      res.2 (ata170Dst.dataPtr + UInt64.ofNat k) =
        kyc171Ata170Mem (ata170Dst.dataPtr + UInt64.ofNat k)) := by
  have hMintT : requireCollateralMint cpiMintView cpiTok22View 6 true 11 12 13 14
      { mem := kyc171Ata170Mem } = .ok () { mem := kyc171Ata170Mem } :=
    Token2022Specs.requireCollateralMint_accepts_kyc_extension
      (ty := DefaultAccountState) (size := 1)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (List.Mem.head _) (by decide +kernel) (by decide +kernel)
  have h22 : isToken2022Inv kyc171Ata170Mem kyc171Ata170Inv :=
    (isToken2022InvB_iff _ _).mp (by decide +kernel)
  have hOp : kyc171Ata170Mem kyc171Ata170Inv.dataPtr = 12 := by decide +kernel
  have hDist : memEq32 kyc171Ata170Mem ata170Src.keyPtr ata170Dst.keyPtr = false := by decide +kernel
  have hFee : Token2022Cpi.transferFee kyc171Ata170Mem kyc171Ata170Inv kyc171MintInfo
      (memReadU64 kyc171Ata170Mem (kyc171Ata170Inv.dataPtr + 1)) = 0 := by decide +kernel
  obtain ⟨_, _, _, _, hSrcBal, hDstBal, hSrcBytes, hDstBytes, _⟩ :=
    token2022_transferChecked_exact_delta
      (src := ata170Src) (mint := kyc171MintInfo) (dst := ata170Dst) (auth := ata170Auth)
      h22 hOp rfl hDist hFee kyc171_ata170_handler_ok
  have hPre :
      (token2022CpiHandler kyc171Ata170Mem kyc171Ata170Inv).1 = 0 ∧
      (memReadU64 kyc171Ata170Mem (kyc171Ata170Inv.dataPtr + 1)).toNat = 10 ∧
      (memReadU64 kyc171Ata170Mem (ata170Src.dataPtr + 64)).toNat = 100 ∧
      (memReadU64 kyc171Ata170Mem (ata170Dst.dataPtr + 64)).toNat = 20 := by decide +kernel
  have hSL : ata170Src.dataLen.toNat = 170 := rfl
  have hDL : ata170Dst.dataLen.toNat = 170 := rfl
  rw [hSL] at hSrcBytes
  rw [hDL] at hDstBytes
  exact ⟨hMintT, hPre.1, by omega, by omega, fun k h165 h170 =>
    ⟨hSrcBytes k (Or.inr (Or.inr ⟨by omega, h170⟩)), hDstBytes k (Or.inr ⟨by omega, h170⟩)⟩⟩

/-! ### 3. Mixed 170B ATA ↔ 165B Base Transfer Witness (Admissible 82B Mint) -/

/-- Mixed transfer on an admissible 82-byte base Token-2022 mint from a 170-byte `ImmutableOwner`
    ATA (`src`) into a 165-byte base Token-2022 vault (`dst`) succeeds with exact balance deltas
    and preserves `src` TLV bytes `165..169`. -/
theorem mixed_ata170_to_base165_exact_delta :
    let s : SvmState := { mem := base82MixedMem }
    let res := token2022CpiHandler base82MixedMem base82MixedInv
    requireCollateralMint cpiMintView cpiTok22View 6 false 11 12 13 14 s = .ok () s ∧
    res.1 = 0 ∧
    (memReadU64 res.2 (ata170Src.dataPtr + 64)).toNat = 90 ∧
    (memReadU64 res.2 ((Token2022Cpi.fixtureInfo 2 BASE_MINT_SIZE).dataPtr + 64)).toNat = 30 ∧
    (∀ k : Nat, 165 ≤ k → k < 170 →
      res.2 (ata170Src.dataPtr + UInt64.ofNat k) =
        base82MixedMem (ata170Src.dataPtr + UInt64.ofNat k)) := by
  have hMintF : requireCollateralMint cpiMintView cpiTok22View 6 false 11 12 13 14
      { mem := base82MixedMem } = .ok () { mem := base82MixedMem } :=
    Token2022Specs.requireCollateralMint_accepts_base82
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun _ => by decide +kernel)
  have h22 : isToken2022Inv base82MixedMem base82MixedInv :=
    (isToken2022InvB_iff _ _).mp (by decide +kernel)
  have hOp : base82MixedMem base82MixedInv.dataPtr = 12 := by decide +kernel
  have hDist : memEq32 base82MixedMem ata170Src.keyPtr
      (Token2022Cpi.fixtureInfo 2 BASE_MINT_SIZE).keyPtr = false := by decide +kernel
  have hFee : Token2022Cpi.transferFee base82MixedMem base82MixedInv base82MintInfo
      (memReadU64 base82MixedMem (base82MixedInv.dataPtr + 1)) = 0 := by decide +kernel
  obtain ⟨_, _, _, _, hSB, hDB, hSrcB, _, _⟩ :=
    token2022_transferChecked_exact_delta
      (src := ata170Src) (mint := base82MintInfo)
      (dst := Token2022Cpi.fixtureInfo 2 BASE_MINT_SIZE) (auth := ata170Auth)
      h22 hOp rfl hDist hFee base82_mixed_handler_ok
  have hPre :
      (token2022CpiHandler base82MixedMem base82MixedInv).1 = 0 ∧
      (memReadU64 base82MixedMem (base82MixedInv.dataPtr + 1)).toNat = 10 ∧
      (memReadU64 base82MixedMem (ata170Src.dataPtr + 64)).toNat = 100 ∧
      (memReadU64 base82MixedMem ((Token2022Cpi.fixtureInfo 2 BASE_MINT_SIZE).dataPtr + 64)).toNat = 20 := by
    decide +kernel
  have hSL : ata170Src.dataLen.toNat = 170 := rfl
  rw [hSL] at hSrcB
  exact ⟨hMintF, hPre.1, by omega, by omega, fun k h165 h170 => hSrcB k (Or.inr (Or.inr ⟨by omega, h170⟩))⟩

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

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.Token2022Ata170Test.")

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.ChainAcct.isInitToken2022")

end LeanSVM.Verify.Token2022Ata170Test
