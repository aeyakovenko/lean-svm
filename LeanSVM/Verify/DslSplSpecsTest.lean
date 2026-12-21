import LeanSVM.Verify.DslSplSpecs
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslSplSpecsTest

Concrete non-vacuous witnesses and adversarial rejection tests for `LeanSVM.Verify.DslSplSpecs`
(`lean-svm#144`):
1. Classic SPL Token v1 165B token account & 82B mint acceptance + `SplChainPreV1` assembly.
2. Token-2022 170B `ImmutableOwner` ATA acceptance and bad-type rejection.
3. Token-2022 extended mint TLV policy:
   - `DefaultAccountState` accepted under `.allowKyc`, rejected under `.noForbidden`.
   - `PermanentDelegate` rejected unconditionally under both `.noForbidden` and `.allowKyc`.
4. `isNativeMint` positive & negative checks.
5. Full `Hygiene.auditNamespace` check on `LeanSVM.Verify.DslSplSpecs`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslSplSpecsTest

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslSplSpecs

private def testMintKey : Pubkey := ⟨11, 22, 33, 44⟩
private def testOwnerKey : Pubkey := ⟨55, 66, 77, 88⟩
private def testDstOwnerKey : Pubkey := ⟨99, 100, 101, 102⟩
private def testSrcKey : Pubkey := ⟨1, 2, 3, 4⟩
private def testDstKey : Pubkey := ⟨5, 6, 7, 8⟩
private def testProgId : Pubkey := ⟨200, 201, 202, 203⟩

private def pkByte (k : Pubkey) (i : Nat) : UInt8 :=
  let w := if i < 8 then k.w0 else if i < 16 then k.w1 else if i < 24 then k.w2 else k.w3
  (w >>> UInt64.ofNat ((i % 8) * 8)).toUInt8

private def u64Byte (v : UInt64) (i : Nat) : UInt8 :=
  (v >>> UInt64.ofNat (i * 8)).toUInt8

private def u16Byte (v : UInt16) (i : Nat) : UInt8 :=
  if i = 0 then v.toUInt8 else (v >>> 8).toUInt8

private theorem baSize_ofFn {n : Nat} (f : Fin n → UInt8) :
    (ByteArray.mk (Array.ofFn f)).size = n := by
  change (Array.ofFn f).size = n
  exact Array.size_ofFn

private theorem baRead_ofFn {n : Nat} (f : Fin n → UInt8) (k : Nat) (hk : k < n) :
    byteArrayRead (ByteArray.mk (Array.ofFn f)) k = f ⟨k, hk⟩ := by
  unfold byteArrayRead
  have hLt : k < (ByteArray.mk (Array.ofFn f)).size := by
    rw [baSize_ofFn]
    exact hk
  simp only [hLt, ↓reduceDIte]
  have hkArr : k < (Array.ofFn f).size := by
    rw [Array.size_ofFn]
    exact hk
  change (Array.ofFn f)[k]'hkArr = f ⟨k, hk⟩
  exact Array.getElem_ofFn _

private theorem readU16_ofFn {n : Nat} (f : Fin n → UInt8) (off : Nat) (hFit : off + 2 ≤ n) :
    byteArrayReadU16 (ByteArray.mk (Array.ofFn f)) off =
      (f ⟨off, by omega⟩).toUInt16 ||| ((f ⟨off + 1, by omega⟩).toUInt16 <<< 8) := by
  unfold byteArrayReadU16
  rw [baRead_ofFn f off (by omega), baRead_ofFn f (off + 1) (by omega)]

private theorem readU32_ofFn_zero {n : Nat} (f : Fin n → UInt8) (off : Nat)
    (hFit : off + 4 ≤ n) (h0 : f ⟨off, by omega⟩ = 0) (h1 : f ⟨off + 1, by omega⟩ = 0)
    (h2 : f ⟨off + 2, by omega⟩ = 0) (h3 : f ⟨off + 3, by omega⟩ = 0) :
    byteArrayReadU32 (ByteArray.mk (Array.ofFn f)) off = 0 := by
  unfold byteArrayReadU32
  rw [baRead_ofFn f off (by omega), baRead_ofFn f (off + 1) (by omega),
    baRead_ofFn f (off + 2) (by omega), baRead_ofFn f (off + 3) (by omega), h0, h1, h2, h3]
  rfl

private theorem readU32_ofFn_eval {n : Nat} (f : Fin n → UInt8) (off : Nat) (hFit : off + 4 ≤ n) :
    byteArrayReadU32 (ByteArray.mk (Array.ofFn f)) off =
      (f ⟨off, by omega⟩).toUInt32 |||
      ((f ⟨off + 1, by omega⟩).toUInt32 <<< 8) |||
      ((f ⟨off + 2, by omega⟩).toUInt32 <<< 16) |||
      ((f ⟨off + 3, by omega⟩).toUInt32 <<< 24) := by
  unfold byteArrayReadU32
  rw [baRead_ofFn f off (by omega), baRead_ofFn f (off + 1) (by omega),
    baRead_ofFn f (off + 2) (by omega), baRead_ofFn f (off + 3) (by omega)]

private theorem readU64_ofFn_eval {n : Nat} (f : Fin n → UInt8) (off : Nat) (hFit : off + 8 ≤ n) :
    byteArrayReadU64 (ByteArray.mk (Array.ofFn f)) off =
      ((f ⟨off, by omega⟩).toUInt32 ||| ((f ⟨off + 1, by omega⟩).toUInt32 <<< 8) |||
       ((f ⟨off + 2, by omega⟩).toUInt32 <<< 16) ||| ((f ⟨off + 3, by omega⟩).toUInt32 <<< 24)).toUInt64 |||
      (((f ⟨off + 4, by omega⟩).toUInt32 ||| ((f ⟨off + 5, by omega⟩).toUInt32 <<< 8) |||
        ((f ⟨off + 6, by omega⟩).toUInt32 <<< 16) ||| ((f ⟨off + 7, by omega⟩).toUInt32 <<< 24)).toUInt64 <<< 32) := by
  unfold byteArrayReadU64
  rw [readU32_ofFn_eval f off (by omega), readU32_ofFn_eval f (off + 4) (by omega)]

private def tok165Fn (mint owner : Pubkey) (amt : UInt64) (idx : Fin 165) : UInt8 :=
  let i := idx.val
  if i < 32 then pkByte mint i
  else if i < 64 then pkByte owner (i - 32)
  else if i < 72 then u64Byte amt (i - 64)
  else if i = 108 then 1
  else 0

private def tok170Fn (mint owner : Pubkey) (amt : UInt64) (acctType : UInt8) (idx : Fin 170) : UInt8 :=
  let i := idx.val
  if i < 32 then pkByte mint i
  else if i < 64 then pkByte owner (i - 32)
  else if i < 72 then u64Byte amt (i - 64)
  else if i = 108 then 1
  else if i = 165 then acctType
  else if i = 166 then u16Byte ImmutableOwner 0
  else if i = 167 then u16Byte ImmutableOwner 1
  else 0

private def mint82Fn (dec : UInt8) (idx : Fin 82) : UInt8 :=
  if idx.val = 44 then dec else if idx.val = 45 then 1 else 0

private def mint174Fn (dec : UInt8) (extTy : UInt16) (idx : Fin 174) : UInt8 :=
  let i := idx.val
  if i = 44 then dec
  else if i = 45 then 1
  else if i = 165 then ACCT_TYPE_MINT
  else if i = 166 then u16Byte extTy 0
  else if i = 167 then u16Byte extTy 1
  else if i = 168 then 4
  else 0

private def mkTok165 (mint owner : Pubkey) (amt : UInt64) : ByteArray :=
  ByteArray.mk (Array.ofFn (tok165Fn mint owner amt))

private def mkTok170 (mint owner : Pubkey) (amt : UInt64) (acctType : UInt8 := ACCT_TYPE_ACCOUNT) :
    ByteArray :=
  ByteArray.mk (Array.ofFn (tok170Fn mint owner amt acctType))

private def mkMint82 (dec : UInt8) : ByteArray :=
  ByteArray.mk (Array.ofFn (mint82Fn dec))

private def mkMint174 (dec : UInt8) (extTy : UInt16) : ByteArray :=
  ByteArray.mk (Array.ofFn (mint174Fn dec extTy))

private def mkAcct (k own : Pubkey) (data : ByteArray) : ChainAcct :=
  { key := k, lamports := 1000000, data := data, owner := own, executable := false }

-- Slots: 0 = tokProg, 1 = mint, 2 = src, 3 = dst, 4 = auth, 5 = dstOwner
private def v1Inputs : Query.Inputs (Fin 6) where
  key := fun
    | ⟨0, _⟩ => splTokenProgId
    | ⟨1, _⟩ => testMintKey
    | ⟨2, _⟩ => testSrcKey
    | ⟨3, _⟩ => testDstKey
    | ⟨4, _⟩ => testOwnerKey
    | ⟨5, _⟩ => testDstOwnerKey
  acct := fun
    | ⟨0, _⟩ => mkAcct splTokenProgId systemProgId ByteArray.empty
    | ⟨1, _⟩ => mkAcct testMintKey splTokenProgId (mkMint82 6)
    | ⟨2, _⟩ => mkAcct testSrcKey splTokenProgId (mkTok165 testMintKey testOwnerKey 500)
    | ⟨3, _⟩ => mkAcct testDstKey splTokenProgId (mkTok165 testMintKey testDstOwnerKey 100)
    | ⟨4, _⟩ => mkAcct testOwnerKey systemProgId ByteArray.empty
    | ⟨5, _⟩ => mkAcct testDstOwnerKey systemProgId ByteArray.empty
  writable := fun i => i.val == 2 || i.val == 3
  signer := fun i => i.val == 4
  ix := ByteArray.empty
  pid := testProgId

private def t22Inputs (mintData srcData : ByteArray) : Query.Inputs (Fin 6) where
  key := fun
    | ⟨0, _⟩ => splToken2022ProgId
    | ⟨1, _⟩ => testMintKey
    | ⟨2, _⟩ => testSrcKey
    | ⟨3, _⟩ => testDstKey
    | ⟨4, _⟩ => testOwnerKey
    | ⟨5, _⟩ => testDstOwnerKey
  acct := fun
    | ⟨0, _⟩ => mkAcct splToken2022ProgId systemProgId ByteArray.empty
    | ⟨1, _⟩ => mkAcct testMintKey splToken2022ProgId mintData
    | ⟨2, _⟩ => mkAcct testSrcKey splToken2022ProgId srcData
    | ⟨3, _⟩ => mkAcct testDstKey splToken2022ProgId (mkTok170 testMintKey testDstOwnerKey 100)
    | ⟨4, _⟩ => mkAcct testOwnerKey systemProgId ByteArray.empty
    | ⟨5, _⟩ => mkAcct testDstOwnerKey systemProgId ByteArray.empty
  writable := fun i => i.val == 2 || i.val == 3
  signer := fun i => i.val == 4
  ix := ByteArray.empty
  pid := testProgId

private def testSplCall : SplTransferCall (Fin 6) Unit Unit where
  tokProg := ⟨0, by decide⟩
  src := ⟨2, by decide⟩
  mint := ⟨1, by decide⟩
  dst := ⟨3, by decide⟩
  auth := .signer ⟨4, by decide⟩
  amount := fun _ _ => 50
  decimals := fun _ => 6

private theorem readPk_ofFn {n : Nat} (f : Fin n → UInt8) (off : Nat) (k : Pubkey) (hFit : off + 32 ≤ n)
    (h0 : ((f ⟨off, by omega⟩).toUInt32 ||| ((f ⟨off + 1, by omega⟩).toUInt32 <<< 8) |||
      ((f ⟨off + 2, by omega⟩).toUInt32 <<< 16) ||| ((f ⟨off + 3, by omega⟩).toUInt32 <<< 24)).toUInt64 |||
      (((f ⟨off + 4, by omega⟩).toUInt32 ||| ((f ⟨off + 5, by omega⟩).toUInt32 <<< 8) |||
      ((f ⟨off + 6, by omega⟩).toUInt32 <<< 16) ||| ((f ⟨off + 7, by omega⟩).toUInt32 <<< 24)).toUInt64 <<< 32) = k.w0)
    (h1 : ((f ⟨off + 8, by omega⟩).toUInt32 ||| ((f ⟨off + 9, by omega⟩).toUInt32 <<< 8) |||
      ((f ⟨off + 10, by omega⟩).toUInt32 <<< 16) ||| ((f ⟨off + 11, by omega⟩).toUInt32 <<< 24)).toUInt64 |||
      (((f ⟨off + 12, by omega⟩).toUInt32 ||| ((f ⟨off + 13, by omega⟩).toUInt32 <<< 8) |||
        ((f ⟨off + 14, by omega⟩).toUInt32 <<< 16) |||
        ((f ⟨off + 15, by omega⟩).toUInt32 <<< 24)).toUInt64 <<< 32) = k.w1)
    (h2 : ((f ⟨off + 16, by omega⟩).toUInt32 ||| ((f ⟨off + 17, by omega⟩).toUInt32 <<< 8) |||
      ((f ⟨off + 18, by omega⟩).toUInt32 <<< 16) ||| ((f ⟨off + 19, by omega⟩).toUInt32 <<< 24)).toUInt64 |||
      (((f ⟨off + 20, by omega⟩).toUInt32 ||| ((f ⟨off + 21, by omega⟩).toUInt32 <<< 8) |||
        ((f ⟨off + 22, by omega⟩).toUInt32 <<< 16) |||
        ((f ⟨off + 23, by omega⟩).toUInt32 <<< 24)).toUInt64 <<< 32) = k.w2)
    (h3 : ((f ⟨off + 24, by omega⟩).toUInt32 ||| ((f ⟨off + 25, by omega⟩).toUInt32 <<< 8) |||
      ((f ⟨off + 26, by omega⟩).toUInt32 <<< 16) ||| ((f ⟨off + 27, by omega⟩).toUInt32 <<< 24)).toUInt64 |||
      (((f ⟨off + 28, by omega⟩).toUInt32 ||| ((f ⟨off + 29, by omega⟩).toUInt32 <<< 8) |||
        ((f ⟨off + 30, by omega⟩).toUInt32 <<< 16) |||
        ((f ⟨off + 31, by omega⟩).toUInt32 <<< 24)).toUInt64 <<< 32) = k.w3) :
    byteArrayReadPubkey (ByteArray.mk (Array.ofFn f)) off = k := by
  unfold byteArrayReadPubkey
  rw [readU64_ofFn_eval f off (by omega), readU64_ofFn_eval f (off + 8) (by omega),
    readU64_ofFn_eval f (off + 16) (by omega), readU64_ofFn_eval f (off + 24) (by omega)]
  cases k
  rw [h0, h1, h2, h3]

private theorem mint174_tlv_eval (dec : UInt8) (extTy : UInt16) (sel : UInt32)
    (hTy : (u16Byte extTy 0).toUInt16 ||| ((u16Byte extTy 1).toUInt16 <<< 8) = extTy) :
    mintTlvBytesOk (mkMint174 dec extTy) sel =
      if extTy == Uninitialized then true
      else if !(extTy <= PermissionedBurn) then false
      else ((sel != MINT_POLICY || !isRejectedMintExtension extTy) &&
            (sel != KYC_MINT_POLICY || !isRejectedKycMintExtension extTy)) := by
  have hSz : (mkMint174 dec extTy).size = 174 := baSize_ofFn _
  have hTyR : byteArrayReadU16 (mkMint174 dec extTy) 166 = extTy := by
    unfold mkMint174
    rw [readU16_ofFn _ 166 (by omega)]
    exact hTy
  have hLen : byteArrayReadU16 (mkMint174 dec extTy) 168 = 4 := by
    unfold mkMint174
    rw [readU16_ofFn _ 168 (by omega)]
    simp [mint174Fn]
  unfold mintTlvBytesOk
  rw [hSz]
  have hSub : 174 - TLV_START_OFF.toNat = 8 := rfl
  have hOff : TLV_START_OFF.toNat = 166 := rfl
  rw [hSub, hOff]
  simp only [show decide (166 ≤ 174) = true from rfl, Bool.true_and]
  unfold scanTlvBytes
  simp only [show (8 = 0) = False from by decide, show (8 = 1) = False from by decide, ↓reduceIte, hTyR]
  split
  · rfl
  · split
    · rfl
    · simp only [show (4 ≤ 8) = True from by decide, ↓reduceIte, hLen,
        show ((4 : UInt16).toNat ≤ 8 - 4) = True from by decide]
      cases ((sel != MINT_POLICY || !isRejectedMintExtension extTy) &&
          (sel != KYC_MINT_POLICY || !isRejectedKycMintExtension extTy))
      · rfl
      · simp only [↓reduceIte]
        unfold scanTlvBytes
        rfl

/-- Non-vacuous witness: classic SPL Token v1 `src`, `dst`, and `mint` pass `splToken`/`splMint`
    and assemble a full `SplChainPreV1` via `mkSplChainPreV1_of_specs`. -/
theorem witness_v1_splChainPre :
    Nonempty (SplChainPreV1 testSplCall v1Inputs () testProgId) := by
  let srcOpts : TokOpts := { writable := true, noDelegate := true }
  let dstOpts : TokOpts := { writable := true }
  have hSrcSz : (v1Inputs.acct ⟨2, by decide⟩).data.size = 165 := baSize_ofFn _
  have hDstSz : (v1Inputs.acct ⟨3, by decide⟩).data.size = 165 := baSize_ofFn _
  have hMintSz : (v1Inputs.acct ⟨1, by decide⟩).data.size = 82 := baSize_ofFn _
  have hSrcLt : (v1Inputs.acct ⟨2, by decide⟩).data.size < 2 ^ 64 := by
    rw [hSrcSz]
    decide
  have hDstLt : (v1Inputs.acct ⟨3, by decide⟩).data.size < 2 ^ 64 := by
    rw [hDstSz]
    decide
  have hMintLt : (v1Inputs.acct ⟨1, by decide⟩).data.size < 2 ^ 64 := by
    rw [hMintSz]
    decide
  have hSrc : (DslSplSpecs.splToken (l := 0) ⟨2, by decide⟩ (.account ⟨0, by decide⟩) (.account ⟨1, by decide⟩)
      (.account ⟨4, by decide⟩) srcOpts).eval v1Inputs = .ok () := by
    rw [splToken_eval_ok_iff _ _ _ _ _ _ hSrcLt]
    refine ⟨fun _ => rfl, rfl, Or.inl hSrcSz,
      readPk_ofFn _ 0 testMintKey (by omega) rfl rfl rfl rfl,
      readPk_ofFn _ 32 testOwnerKey (by omega) rfl rfl rfl rfl,
      fun _ => baRead_ofFn _ 108 (by omega),
      fun _ => readU32_ofFn_zero _ 109 (by omega) rfl rfl rfl rfl,
      fun _ => readU32_ofFn_zero _ 129 (by omega) rfl rfl rfl rfl,
      fun _ => readU32_ofFn_zero _ 72 (by omega) rfl rfl rfl rfl⟩
  have hDst : (DslSplSpecs.splToken (l := 0) ⟨3, by decide⟩ (.account ⟨0, by decide⟩) (.account ⟨1, by decide⟩)
      (.account ⟨5, by decide⟩) dstOpts).eval v1Inputs = .ok () := by
    rw [splToken_eval_ok_iff _ _ _ _ _ _ hDstLt]
    refine ⟨fun _ => rfl, rfl, Or.inl hDstSz,
      readPk_ofFn _ 0 testMintKey (by omega) rfl rfl rfl rfl,
      readPk_ofFn _ 32 testDstOwnerKey (by omega) rfl rfl rfl rfl,
      fun _ => baRead_ofFn _ 108 (by omega),
      fun _ => readU32_ofFn_zero _ 109 (by omega) rfl rfl rfl rfl,
      fun _ => readU32_ofFn_zero _ 129 (by omega) rfl rfl rfl rfl,
      fun h => Bool.noConfusion h⟩
  have hMint : (DslSplSpecs.splMint (l := 0) ⟨1, by decide⟩ (.account ⟨0, by decide⟩)
      (some (Query.pure 6)) true .classicOnly {}).eval v1Inputs = .ok () := by
    rw [splMint_eval_ok_iff _ _ _ _ _ _ _ hMintLt]
    refine ⟨fun h => Bool.noConfusion h, rfl, Or.inl hMintSz,
      fun _ => baRead_ofFn _ 45 (by omega),
      ⟨6, rfl, baRead_ofFn _ 44 (by omega)⟩,
      fun _ => readU32_ofFn_zero _ 46 (by omega) rfl rfl rfl rfl⟩
  exact ⟨mkSplChainPreV1_of_specs (l := 0) (spl := testSplCall) (x := v1Inputs) (v := ())
    (pid := testProgId) (optsSrc := srcOpts) (optsDst := dstOpts) (optsMint := {})
    (freezeNone := true) (dstOwner := .account ⟨5, by decide⟩)
    rfl hSrcLt hDstLt hMintLt
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hSrc hDst hMint rfl rfl (by decide) trivial⟩

/-- Token-2022 170B `ImmutableOwner` ATA passes with `allowToken2022Ext := true`
    and rejects a spoofed `ACCT_TYPE_MINT` byte. -/
theorem witness_tok2022_ata170_accept_and_reject :
    let opts : TokOpts := { allowToken2022Ext := true, noDelegate := true }
    (DslSplSpecs.splToken (l := 0) ⟨2, by decide⟩ (.account ⟨0, by decide⟩) (.account ⟨1, by decide⟩)
      (.account ⟨4, by decide⟩) opts).eval
      (t22Inputs (mkMint82 6) (mkTok170 testMintKey testOwnerKey 500 ACCT_TYPE_ACCOUNT)) = .ok () ∧
    (DslSplSpecs.splToken (l := 0) ⟨2, by decide⟩ (.account ⟨0, by decide⟩) (.account ⟨1, by decide⟩)
      (.account ⟨4, by decide⟩) opts).eval
      (t22Inputs (mkMint82 6) (mkTok170 testMintKey testOwnerKey 500 ACCT_TYPE_MINT)) ≠ .ok () := by
  let opts : TokOpts := { allowToken2022Ext := true, noDelegate := true }
  have hSzA : ((t22Inputs (mkMint82 6) (mkTok170 testMintKey testOwnerKey 500 ACCT_TYPE_ACCOUNT)).acct
      ⟨2, by decide⟩).data.size = 170 := baSize_ofFn _
  have hSzM : ((t22Inputs (mkMint82 6) (mkTok170 testMintKey testOwnerKey 500 ACCT_TYPE_MINT)).acct
      ⟨2, by decide⟩).data.size = 170 := baSize_ofFn _
  have hLtA : ((t22Inputs (mkMint82 6) (mkTok170 testMintKey testOwnerKey 500 ACCT_TYPE_ACCOUNT)).acct
      ⟨2, by decide⟩).data.size < 2 ^ 64 := by
    rw [hSzA]
    decide
  have hLtM : ((t22Inputs (mkMint82 6) (mkTok170 testMintKey testOwnerKey 500 ACCT_TYPE_MINT)).acct
      ⟨2, by decide⟩).data.size < 2 ^ 64 := by
    rw [hSzM]
    decide
  have hGeA : 166 ≤ ((t22Inputs (mkMint82 6) (mkTok170 testMintKey testOwnerKey 500 ACCT_TYPE_ACCOUNT)).acct
      ⟨2, by decide⟩).data.size := by omega
  have hNeA : ((t22Inputs (mkMint82 6) (mkTok170 testMintKey testOwnerKey 500 ACCT_TYPE_ACCOUNT)).acct
      ⟨2, by decide⟩).data.size ≠ 355 := by omega
  refine ⟨?_, ?_⟩
  · rw [splToken_eval_ok_iff _ _ _ _ _ _ hLtA]
    refine ⟨fun h => Bool.noConfusion h, rfl,
      Or.inr ⟨rfl, rfl, hGeA, hNeA, baRead_ofFn _ 165 (by omega)⟩,
      readPk_ofFn _ 0 testMintKey (by omega) rfl rfl rfl rfl,
      readPk_ofFn _ 32 testOwnerKey (by omega) rfl rfl rfl rfl,
      fun _ => baRead_ofFn _ 108 (by omega),
      fun _ => readU32_ofFn_zero _ 109 (by omega) rfl rfl rfl rfl,
      fun _ => readU32_ofFn_zero _ 129 (by omega) rfl rfl rfl rfl,
      fun _ => readU32_ofFn_zero _ 72 (by omega) rfl rfl rfl rfl⟩
  · intro hOk
    have hSat := (splToken_eval_ok_iff _ _ _ _ _ _ hLtM).mp hOk
    rcases hSat.2.2.1 with h165 | ⟨_, _, _, _, hTy⟩
    · omega
    · have hEq : byteArrayRead (mkTok170 testMintKey testOwnerKey 500 ACCT_TYPE_MINT) 165 = ACCT_TYPE_MINT :=
        baRead_ofFn _ 165 (by omega)
      change byteArrayRead (mkTok170 testMintKey testOwnerKey 500 ACCT_TYPE_MINT) 165 = ACCT_TYPE_ACCOUNT at hTy
      rw [hEq] at hTy
      exact absurd hTy (by decide)

/-- Token-2022 extended mint policy test:
    - `DefaultAccountState` passes `.allowKyc` and fails `.noForbidden`.
    - `PermanentDelegate` fails BOTH `.noForbidden` and `.allowKyc` unconditionally. -/
theorem witness_tok2022_mint_tlv_policy :
    (DslSplSpecs.splMint (l := 0) ⟨1, by decide⟩ (.account ⟨0, by decide⟩) (some (Query.pure 6)) false
      .allowKyc {}).eval (t22Inputs (mkMint174 6 DefaultAccountState) (mkTok170 testMintKey testOwnerKey 1)) =
      .ok () ∧
    (DslSplSpecs.splMint (l := 0) ⟨1, by decide⟩ (.account ⟨0, by decide⟩) (some (Query.pure 6)) false
      .noForbidden {}).eval (t22Inputs (mkMint174 6 DefaultAccountState) (mkTok170 testMintKey testOwnerKey 1)) ≠
      .ok () ∧
    (DslSplSpecs.splMint (l := 0) ⟨1, by decide⟩ (.account ⟨0, by decide⟩) (some (Query.pure 6)) false
      .noForbidden {}).eval (t22Inputs (mkMint174 6 PermanentDelegate) (mkTok170 testMintKey testOwnerKey 1)) ≠
      .ok () ∧
    (DslSplSpecs.splMint (l := 0) ⟨1, by decide⟩ (.account ⟨0, by decide⟩) (some (Query.pure 6)) false
      .allowKyc {}).eval (t22Inputs (mkMint174 6 PermanentDelegate) (mkTok170 testMintKey testOwnerKey 1)) ≠
      .ok () := by
  have hSzD : ((t22Inputs (mkMint174 6 DefaultAccountState) (mkTok170 testMintKey testOwnerKey 1)).acct
      ⟨1, by decide⟩).data.size = 174 := baSize_ofFn _
  have hSzP : ((t22Inputs (mkMint174 6 PermanentDelegate) (mkTok170 testMintKey testOwnerKey 1)).acct
      ⟨1, by decide⟩).data.size = 174 := baSize_ofFn _
  have hLtD : ((t22Inputs (mkMint174 6 DefaultAccountState) (mkTok170 testMintKey testOwnerKey 1)).acct
      ⟨1, by decide⟩).data.size < 2 ^ 64 := by
    rw [hSzD]
    decide
  have hLtP : ((t22Inputs (mkMint174 6 PermanentDelegate) (mkTok170 testMintKey testOwnerKey 1)).acct
      ⟨1, by decide⟩).data.size < 2 ^ 64 := by
    rw [hSzP]
    decide
  have hGeD : 166 ≤ ((t22Inputs (mkMint174 6 DefaultAccountState) (mkTok170 testMintKey testOwnerKey 1)).acct
      ⟨1, by decide⟩).data.size := by omega
  have hNeD : ((t22Inputs (mkMint174 6 DefaultAccountState) (mkTok170 testMintKey testOwnerKey 1)).acct
      ⟨1, by decide⟩).data.size ≠ 355 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [splMint_eval_ok_iff _ _ _ _ _ _ _ hLtD]
    refine ⟨fun h => Bool.noConfusion h, rfl,
      Or.inr ⟨by decide, rfl, hGeD, hNeD, baRead_ofFn _ 165 (by omega), ?_⟩,
      fun _ => baRead_ofFn _ 45 (by omega), ⟨6, rfl, baRead_ofFn _ 44 (by omega)⟩,
      fun h => Bool.noConfusion h⟩
    change mintTlvBytesOk (mkMint174 6 DefaultAccountState) KYC_MINT_POLICY = true
    rw [mint174_tlv_eval 6 DefaultAccountState KYC_MINT_POLICY rfl]
    decide
  · intro hOk
    have hSat := (splMint_eval_ok_iff _ _ _ _ _ _ _ hLtD).mp hOk
    rcases hSat.2.2.1 with h82 | ⟨_, _, _, _, _, hTlv⟩
    · omega
    · change mintTlvBytesOk (mkMint174 6 DefaultAccountState) MINT_POLICY = true at hTlv
      rw [mint174_tlv_eval 6 DefaultAccountState MINT_POLICY rfl] at hTlv
      exact absurd hTlv (by decide)
  · intro hOk
    have hSat := (splMint_eval_ok_iff _ _ _ _ _ _ _ hLtP).mp hOk
    rcases hSat.2.2.1 with h82 | ⟨_, _, _, _, _, hTlv⟩
    · omega
    · change mintTlvBytesOk (mkMint174 6 PermanentDelegate) MINT_POLICY = true at hTlv
      rw [mint174_tlv_eval 6 PermanentDelegate MINT_POLICY rfl] at hTlv
      exact absurd hTlv (by decide)
  · intro hOk
    have hSat := (splMint_eval_ok_iff _ _ _ _ _ _ _ hLtP).mp hOk
    rcases hSat.2.2.1 with h82 | ⟨_, _, _, _, _, hTlv⟩
    · omega
    · change mintTlvBytesOk (mkMint174 6 PermanentDelegate) KYC_MINT_POLICY = true at hTlv
      rw [mint174_tlv_eval 6 PermanentDelegate KYC_MINT_POLICY rfl] at hTlv
      exact absurd hTlv (by decide)

/-- `isNativeMint` accepts `nativeMintPubkey` and rejects non-native mints. -/
theorem witness_isNativeMint :
    let natIn : Query.Inputs (Fin 1) :=
      { key := fun _ => LeanSVM.Verify.nativeMintPubkey
        acct := fun _ => mkAcct LeanSVM.Verify.nativeMintPubkey splTokenProgId (mkMint82 9)
        writable := fun _ => false, signer := fun _ => false, ix := ByteArray.empty, pid := testProgId }
    (DslSplSpecs.isNativeMint (l := 0) ⟨0, by decide⟩).eval natIn = .ok true ∧
    (DslSplSpecs.isNativeMint (l := 0) ⟨1, by decide⟩).eval v1Inputs = .ok false := by
  refine ⟨?_, ?_⟩
  · rw [isNativeMint_eval]
    simp
  · rw [isNativeMint_eval]
    have hNe : testMintKey ≠ LeanSVM.Verify.nativeMintPubkey := by decide
    simp [v1Inputs, hNe]

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslSplSpecs."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslSplSpecsTest."

end LeanSVM.Verify.DslSplSpecsTest
