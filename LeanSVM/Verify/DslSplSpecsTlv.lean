import LeanSVM.Verify.Query
import LeanSVM.Verify.Token2022Specs

/-!
# LeanSVM.Verify.DslSplSpecsTlv

Pure `ByteArray` mirror of `Token2022.scanExtensions` and `Query.Decodes` soundness bridge
(`scanExtensions_decodes`, `checkMintTlvQuery`) backing `LeanSVM.Verify.DslSplSpecs` (`lean-svm#144`).
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslSplSpecs

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType LeanSVM.Verify

/-- Pure `ByteArray` mirror of `Token2022.scanExtensions` for policy selectors (`MINT_POLICY` /
    `KYC_MINT_POLICY`). Returns `true` iff `[cur, cur + rem)` is well-formed with no forbidden extension. -/
def scanTlvBytes (d : ByteArray) (rem cur : Nat) (selector : UInt32) : Bool :=
  if rem = 0 then true
  else if rem = 1 then byteArrayRead d cur == 0
  else
    let ty := byteArrayReadU16 d cur
    if ty == Uninitialized then true
    else if !(ty <= PermissionedBurn) then false
    else if 4 ≤ rem then
      let sz := (byteArrayReadU16 d (cur + 2)).toNat
      if sz ≤ rem - 4 then
        if (selector != MINT_POLICY || !isRejectedMintExtension ty) &&
           (selector != KYC_MINT_POLICY || !isRejectedKycMintExtension ty) then
          scanTlvBytes d (rem - 4 - sz) (cur + 4 + sz) selector
        else false
      else false
    else false
termination_by rem

/-- Pure `ByteArray` mirror of `Token2022.scanAccountExtensions` for mint custody policies. -/
def mintTlvBytesOk (d : ByteArray) (selector : UInt32) : Bool :=
  decide (TLV_START_OFF.toNat ≤ d.size) &&
    scanTlvBytes d (d.size - TLV_START_OFF.toNat) TLV_START_OFF.toNat selector

private theorem u64_add_nat_toNat {p : UInt64} {k : Nat} (hLt : p.toNat + k < 2 ^ 64) :
    (p + UInt64.ofNat k).toNat = p.toNat + k := by
  have hk : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by omega), hk]

private theorem decodes_mem_byte {ι : Type} {l : Nat} {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s : SvmState} (hDec : Query.Decodes l x p s) (i : ι) (off : Nat)
    (hFit : off + 1 ≤ (x.acct i).data.size) (hSzLt : (x.acct i).data.size < 2 ^ 64) :
    s.mem (AccountView.dataPtr (p.slot i) + UInt64.ofNat off) = byteArrayRead (x.acct i).data off := by
  have hOffNat : (UInt64.ofNat off).toNat = off := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hFits : Query.Fits x i (UInt64.ofNat off) 1 := by
    unfold Query.Fits AccountRegion.fits
    rw [hOffNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
    exact hFit
  have hL := hDec.byte i (UInt64.ofNat off) hFits
  unfold loadU8 rawLoadU8 SvmState.readU8 at hL
  rw [hOffNat] at hL
  exact (SvmStep.ok.inj hL).1

private theorem decodes_readU16 {ι : Type} {l : Nat} {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s : SvmState} (hDec : Query.Decodes l x p s) (i : ι) (off : Nat)
    (hFit : off + 2 ≤ (x.acct i).data.size) (hSzLt : (x.acct i).data.size < 2 ^ 64) :
    s.readU16 (AccountView.dataPtr (p.slot i) + UInt64.ofNat off) =
      byteArrayReadU16 (x.acct i).data off := by
  have h0 := decodes_mem_byte hDec i off (by omega) hSzLt
  have h1 := decodes_mem_byte hDec i (off + 1) (by omega) hSzLt
  have hAdd : AccountView.dataPtr (p.slot i) + UInt64.ofNat off + 1 =
      AccountView.dataPtr (p.slot i) + UInt64.ofNat (off + 1) := by
    rw [u64_add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    have hO : (UInt64.ofNat off).toNat = off := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hO1 : (UInt64.ofNat (off + 1)).toNat = off + 1 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hNoW : (UInt64.ofNat off).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
      rw [hO]
      change off + 1 < 2 ^ 64
      omega
    rw [u64_add_toNat_noWrap hNoW, hO, hO1, show (1 : UInt64).toNat = 1 from rfl]
  unfold SvmState.readU16 byteArrayReadU16
  rw [h0, hAdd, h1]

theorem scanExtensions_decodes {ι : Type} {l : Nat} {x : Query.Inputs ι} {p : Query.Cursor ι}
    {s : SvmState} (hDec : Query.Decodes l x p s) (i : ι) (hSzLt : (x.acct i).data.size < 2 ^ 64)
    (selector : UInt32) (hSel : selector = MINT_POLICY ∨ selector = KYC_MINT_POLICY) :
    ∀ (rem cur : Nat), cur + rem ≤ (x.acct i).data.size →
      (scanExtensions (AccountView.dataPtr (p.slot i)) (UInt64.ofNat rem) (UInt64.ofNat cur) 0 selector) s =
        if scanTlvBytes (x.acct i).data rem cur selector then .ok 0 s else .err Err.invalidAccountData s := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro cur hEnd
    have hRemNat : (UInt64.ofNat rem).toNat = rem := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hCurNat : (UInt64.ofNat cur).toNat = cur := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h2 : (2 : UInt64).toNat = 2 := rfl
    unfold scanExtensions
    unfold scanTlvBytes
    by_cases h0 : rem = 0
    · subst h0
      simp [Pure.pure, SolanaM.pure]
    · have hNe0 : (UInt64.ofNat rem == 0) = false := beq_false_of_ne fun h => h0 (by
        have := congrArg UInt64.toNat h
        rw [hRemNat] at this
        exact this)
      simp only [hNe0, Bool.false_eq_true, ↓reduceIte, h0]
      by_cases h1 : rem = 1
      · subst h1
        have hEq1 : (UInt64.ofNat 1 == (1 : UInt64)) = true := rfl
        have hB := decodes_mem_byte hDec i cur (by omega) hSzLt
        simp only [hEq1, ↓reduceIte, Bind.bind, SolanaM.bind, loadU8, rawLoadU8, SvmState.readU8, hB,
          SolanaM.require]
        cases byteArrayRead (x.acct i).data cur == 0
        · rfl
        · rfl
      · have hNe1 : (UInt64.ofNat rem == 1) = false := beq_false_of_ne fun h => h1 (by
          have := congrArg UInt64.toNat h
          rw [hRemNat] at this
          exact this)
        have hTy := decodes_readU16 hDec i cur (by omega) hSzLt
        simp only [hNe1, Bool.false_eq_true, ↓reduceIte, h1, Bind.bind, SolanaM.bind, loadU16,
          rawLoadU16, hTy]
        by_cases hUninit : byteArrayReadU16 (x.acct i).data cur = Uninitialized
        · simp [hUninit, Pure.pure, SolanaM.pure]
        · have hUnF : (byteArrayReadU16 (x.acct i).data cur == Uninitialized) = false :=
            beq_false_of_ne hUninit
          simp only [hUnF, Bool.false_eq_true, ↓reduceIte]
          by_cases hTyLe : byteArrayReadU16 (x.acct i).data cur ≤ PermissionedBurn
          · have hTyB : decide (byteArrayReadU16 (x.acct i).data cur ≤ PermissionedBurn) = true :=
              decide_eq_true hTyLe
            simp only [SolanaM.require, hTyB, ↓reduceIte, Bool.not_true, SolanaM.pure, SolanaM.bind]
            by_cases hGe4 : 4 ≤ rem
            · have hGe4U : (4 : UInt64) ≤ UInt64.ofNat rem := by
                rw [UInt64.le_iff_toNat_le, hRemNat, h4]
                exact hGe4
              have hCur2 : UInt64.ofNat cur + 2 = UInt64.ofNat (cur + 2) := by
                apply UInt64.toNat_inj.mp
                have hNW2 : (UInt64.ofNat cur).toNat + (2 : UInt64).toNat < 2 ^ 64 := by
                  rw [hCurNat, h2]
                  omega
                rw [u64_add_toNat_noWrap hNW2, hCurNat, h2,
                  UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
              have hSzRead := decodes_readU16 hDec i (cur + 2) (by omega) hSzLt
              have hSub4 : UInt64.ofNat rem - 4 = UInt64.ofNat (rem - 4) := by
                apply UInt64.toNat_inj.mp
                have hLe4 : (4 : UInt64).toNat ≤ (UInt64.ofNat rem).toNat := by
                  rw [h4, hRemNat]
                  exact hGe4
                rw [u64_sub_toNat_noWrap hLe4, hRemNat, h4,
                  UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
              have hSzNat : (byteArrayReadU16 (x.acct i).data (cur + 2)).toUInt64.toNat =
                  (byteArrayReadU16 (x.acct i).data (cur + 2)).toNat := UInt16.toNat_toUInt64 _
              simp only [hGe4U, ↓reduceDIte, hGe4, hCur2, rawLoadU16, SolanaM.bind, hSzRead]
              by_cases hSzLe : (byteArrayReadU16 (x.acct i).data (cur + 2)).toNat ≤ rem - 4
              · have hSzLeU : (byteArrayReadU16 (x.acct i).data (cur + 2)).toUInt64 ≤ UInt64.ofNat rem - 4 := by
                  rw [hSub4, UInt64.le_iff_toNat_le, hSzNat, UInt64.toNat_ofNat',
                    Nat.mod_eq_of_lt (by omega)]
                  exact hSzLe
                simp only [hSzLeU, ↓reduceDIte, hSzLe]
                cases hPol :
                  ((selector != MINT_POLICY ||
                      !isRejectedMintExtension (byteArrayReadU16 (x.acct i).data cur)) &&
                    (selector != KYC_MINT_POLICY ||
                      !isRejectedKycMintExtension (byteArrayReadU16 (x.acct i).data cur)))
                · simp [SolanaM.fail, SolanaM.bind]
                · have hSelNe : (selector == (byteArrayReadU16 (x.acct i).data cur).toUInt32) = false := by
                    refine beq_false_of_ne fun hEq => ?_
                    have hVal := congrArg UInt32.toNat hEq
                    rw [UInt16.toNat_toUInt32] at hVal
                    have hLt65536 : (byteArrayReadU16 (x.acct i).data cur).toNat < 65536 :=
                      UInt16.toNat_lt _
                    rcases hSel with rfl | rfl
                    · have : MINT_POLICY.toNat = 65536 := rfl
                      omega
                    · have : KYC_MINT_POLICY.toNat = 65537 := rfl
                      omega
                  have hSubRem : UInt64.ofNat rem - 4 - (byteArrayReadU16 (x.acct i).data (cur + 2)).toUInt64 =
                      UInt64.ofNat (rem - 4 - (byteArrayReadU16 (x.acct i).data (cur + 2)).toNat) := by
                    apply UInt64.toNat_inj.mp
                    rw [hSub4, u64_sub_toNat_noWrap (by
                      rw [hSzNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                      exact hSzLe), hSzNat, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                  have hNextCur : UInt64.ofNat cur + 4 + (byteArrayReadU16 (x.acct i).data (cur + 2)).toUInt64 =
                      UInt64.ofNat (cur + 4 + (byteArrayReadU16 (x.acct i).data (cur + 2)).toNat) := by
                    apply UInt64.toNat_inj.mp
                    have hC4 : (UInt64.ofNat cur + 4).toNat = cur + 4 := by
                      have hNW4 : (UInt64.ofNat cur).toNat + (4 : UInt64).toNat < 2 ^ 64 := by
                        rw [hCurNat, h4]
                        omega
                      rw [u64_add_toNat_noWrap hNW4, hCurNat, h4]
                    have hNWsz : (UInt64.ofNat cur + 4).toNat +
                        (byteArrayReadU16 (x.acct i).data (cur + 2)).toUInt64.toNat < 2 ^ 64 := by
                      rw [hC4, hSzNat]
                      omega
                    rw [u64_add_toNat_noWrap hNWsz, hC4, hSzNat,
                      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                  simp only [↓reduceIte, SolanaM.pure, SolanaM.bind, hSelNe,
                    Bool.and_false, Bool.false_eq_true, hSubRem, hNextCur]
                  exact ih (rem - 4 - (byteArrayReadU16 (x.acct i).data (cur + 2)).toNat) (by omega)
                    (cur + 4 + (byteArrayReadU16 (x.acct i).data (cur + 2)).toNat) (by omega)
              · have hSzGtU : ¬ ((byteArrayReadU16 (x.acct i).data (cur + 2)).toUInt64 ≤ UInt64.ofNat rem - 4) := by
                  rw [hSub4, UInt64.le_iff_toNat_le, hSzNat, UInt64.toNat_ofNat',
                    Nat.mod_eq_of_lt (by omega)]
                  exact hSzLe
                simp only [hSzGtU, ↓reduceDIte, hSzLe, ↓reduceIte]
                rfl
            · have hLt4U : ¬ ((4 : UInt64) ≤ UInt64.ofNat rem) := by
                rw [UInt64.le_iff_toNat_le, hRemNat, h4]
                exact hGe4
              simp only [hLt4U, ↓reduceDIte, hGe4, ↓reduceIte]
              rfl
          · have hTyF : decide (byteArrayReadU16 (x.acct i).data cur ≤ PermissionedBurn) = false :=
              decide_eq_false hTyLe
            simp only [SolanaM.require, hTyF, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
            rfl

/-- Read-only `Query` running `Token2022.scanAccountExtensions` on slot `i` under a custody policy. -/
@[inline] def checkMintTlvQuery {ι : Type} {l : Nat} (i : ι) (selector : UInt32)
    (hSel : selector = MINT_POLICY ∨ selector = KYC_MINT_POLICY) : Query ι l Unit :=
  ⟨fun p => do
     let len ← AccountView.dataLen (p.slot i)
     let _ ← scanAccountExtensions (AccountView.dataPtr (p.slot i)) len selector
     Pure.pure (),
   fun x =>
     if mintTlvBytesOk (x.acct i).data selector then .ok () else .error Err.invalidAccountData,
   fun x => (x.acct i).data.size < 2 ^ 64 ∧
     ∀ p : Query.Cursor ι, (AccountView.dataPtr (p.slot i)).toNat + (x.acct i).data.size < 2 ^ 64,
   by
     intro x p s hDec ⟨hSzLt, hPtrNW⟩
     have hPtrLe : AccountView.dataPtr (p.slot i) ≤
         AccountView.dataPtr (p.slot i) + UInt64.ofNat (x.acct i).data.size := by
       rw [UInt64.le_iff_toNat_le, u64_add_nat_toNat (hPtrNW p)]
       omega
     have hSize := hDec.size i
     simp only [Bind.bind, SolanaM.bind, hSize, scanAccountExtensions, SolanaM.require,
       Bool.and_eq_true, decide_eq_true_eq, hPtrLe, and_true]
     by_cases h166 : 166 ≤ (x.acct i).data.size
     · have h166U : TLV_START_OFF ≤ UInt64.ofNat (x.acct i).data.size := by
         rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
         exact h166
       have hSub : UInt64.ofNat (x.acct i).data.size - TLV_START_OFF =
           UInt64.ofNat ((x.acct i).data.size - TLV_START_OFF.toNat) := by
         apply UInt64.toNat_inj.mp
         rw [u64_sub_toNat_noWrap (by
           rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
           exact h166), UInt64.toNat_ofNat', UInt64.toNat_ofNat',
           Nat.mod_eq_of_lt hSzLt, Nat.mod_eq_of_lt (by omega)]
       have hTlvEnd : TLV_START_OFF.toNat + ((x.acct i).data.size - TLV_START_OFF.toNat) ≤
           (x.acct i).data.size := by
         change 166 + ((x.acct i).data.size - 166) ≤ _
         omega
       have hScan := scanExtensions_decodes hDec i hSzLt selector hSel
         ((x.acct i).data.size - TLV_START_OFF.toNat) TLV_START_OFF.toNat hTlvEnd
       have hTlvOff : UInt64.ofNat TLV_START_OFF.toNat = TLV_START_OFF := rfl
       rw [hTlvOff] at hScan
       simp only [h166U, ↓reduceIte, Pure.pure, SolanaM.pure]
       rw [hSub, hScan]
       unfold mintTlvBytesOk
       have hDec166 : decide (TLV_START_OFF.toNat ≤ (x.acct i).data.size) = true := decide_eq_true h166
       rw [hDec166, Bool.true_and]
       cases scanTlvBytes (x.acct i).data ((x.acct i).data.size - TLV_START_OFF.toNat)
           TLV_START_OFF.toNat selector
       · rfl
       · rfl
     · have h166F : ¬ (TLV_START_OFF ≤ UInt64.ofNat (x.acct i).data.size) := by
         rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
         exact h166
       simp only [h166F, ↓reduceIte]
       unfold mintTlvBytesOk
       have hDec166 : decide (TLV_START_OFF.toNat ≤ (x.acct i).data.size) = false := decide_eq_false h166
       rw [hDec166, Bool.false_and]
       rfl⟩

end LeanSVM.Verify.DslSplSpecs
