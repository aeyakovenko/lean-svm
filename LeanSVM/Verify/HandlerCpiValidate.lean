import LeanSVM.Verify.HandlerCpiLedger
import LeanSVM.Verify.HandlerStore

/-! Generic SPL transfer contracts (`splTransfer`) and
    CPI-contract composition (`Encodes.of_cpi_writeback`). -/
namespace LeanSVM.Verify.HandlerContract.Contract
open LeanSVM LeanSVM.Verify

private theorem byteArrayRead_patch_u64 {ba : ByteArray} {off k : Nat} {v : UInt64}
    (fit : off + 8 ≤ ba.size) (hk : k < 8) :
    byteArrayRead (patch ba off (u64ToLeBytes v)) (off + k) = (v >>> UInt64.ofNat (8 * k)).toUInt8 := by
  rw [patch_byte (by omega), ite_eq_left (Nat.le_add_right off k), Nat.add_sub_cancel_left]
  have hCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

private theorem byteArrayReadU32_patch_u64_lo {ba : ByteArray} {off : Nat} {v : UInt64}
    (fit : off + 8 ≤ ba.size) :
    byteArrayReadU32 (patch ba off (u64ToLeBytes v)) off = v.toUInt32 := by
  unfold byteArrayReadU32
  have b0 := byteArrayRead_patch_u64 (k := 0) (v := v) fit (by decide)
  have b1 := byteArrayRead_patch_u64 (k := 1) (v := v) fit (by decide)
  have b2 := byteArrayRead_patch_u64 (k := 2) (v := v) fit (by decide)
  have b3 := byteArrayRead_patch_u64 (k := 3) (v := v) fit (by decide)
  rw [Nat.add_zero] at b0
  rw [b0, b1, b2, b3]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h4 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_toUInt32,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  rcases h4 with hc | hc | hc | hc
  · simp [hi, hc, show i < 16 by omega, show i < 24 by omega]
  · simp [hi, hc, show ¬ (i < 8) by omega, show i < 24 by omega,
      show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  · simp [hi, hc, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega,
      show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega,
      show 16 + (i - 16) = i by omega]
  · simp [hi, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega,
      show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega, show i - 24 < 8 by omega,
      show 24 + (i - 24) = i by omega]

private theorem byteArrayReadU32_patch_u64_hi {ba : ByteArray} {off : Nat} {v : UInt64}
    (fit : off + 8 ≤ ba.size) :
    byteArrayReadU32 (patch ba off (u64ToLeBytes v)) (off + 4) = (v >>> 32).toUInt32 := by
  unfold byteArrayReadU32
  have b4 := byteArrayRead_patch_u64 (k := 4) (v := v) fit (by decide)
  have b5 := byteArrayRead_patch_u64 (k := 5) (v := v) fit (by decide)
  have b6 := byteArrayRead_patch_u64 (k := 6) (v := v) fit (by decide)
  have b7 := byteArrayRead_patch_u64 (k := 7) (v := v) fit (by decide)
  rw [show off + 4 + 1 = off + 5 by omega, show off + 4 + 2 = off + 6 by omega,
    show off + 4 + 3 = off + 7 by omega, b4, b5, b6, b7]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h4 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_toUInt32,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  rcases h4 with hc | hc | hc | hc
  · simp [hi, hc, show i < 16 by omega, show i < 24 by omega]
  · simp [hi, hc, show ¬ (i < 8) by omega, show i < 24 by omega,
      show i - 8 < 8 by omega, show 40 + (i - 8) = 32 + i by omega]
  · simp [hi, hc, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega,
      show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega,
      show 48 + (i - 16) = 32 + i by omega]
  · simp [hi, show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega,
      show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega, show i - 24 < 8 by omega,
      show 56 + (i - 24) = 32 + i by omega]

theorem byteArrayReadU64_patch_u64 {ba : ByteArray} {off : Nat} {v : UInt64}
    (fit : off + 8 ≤ ba.size) :
    byteArrayReadU64 (patch ba off (u64ToLeBytes v)) off = v := by
  unfold byteArrayReadU64
  rw [byteArrayReadU32_patch_u64_lo fit, byteArrayReadU32_patch_u64_hi fit]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · simp [hi, h32]
  · simp [hi, h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega, show 32 + (i - 32) = i by omega]

private theorem native_iff_patch64 (a : ChainAcct) (v : UInt64) :
    NativeAccount { a with data := patch a.data 64 (u64ToLeBytes v) } ↔ NativeAccount a := by
  have hlen : (u64ToLeBytes v).length = 8 := rfl
  have kept (j : Nat) (lo : 109 ≤ j) (hi : j < 113) :
      byteArrayRead (patch a.data 64 (u64ToLeBytes v)) j = byteArrayRead a.data j := by
    by_cases hj : j < a.data.size
    · rw [patch_byte hj, ite_eq_left (by omega), List.getElem?_eq_none (by omega)]
      simp [byteArrayRead, hj]
    · simp [byteArrayRead, hj]
  have flag : ({ a with data := patch a.data 64 (u64ToLeBytes v) } : ChainAcct).splIsNative = a.splIsNative := by
    unfold ChainAcct.splIsNative byteArrayReadU32
    rw [kept 109 (by decide) (by decide), kept 110 (by decide) (by decide),
      kept 111 (by decide) (by decide), kept 112 (by decide) (by decide)]
  unfold NativeAccount
  simp only [patch_size, flag]

/-- Functional SPL Token transfer updating the 8-byte `amount` field at offset 64 on `src` and `dst`,
    guarded by `src ≠ dst`, `amount ≤ srcBefore`, and non-overflow on `dst`. -/
def splTransfer (db : AccountDb) (src dst : Pubkey) (amount : UInt64) : Contract :=
  let srcBefore := (db src).splAmount
  let dstBefore := (db dst).splAmount
  .seq (.require (decide (src ≠ dst ∧ amount ≤ srcBefore ∧ dstBefore.toNat + amount.toNat < 2 ^ 64)))
    (.seq (.store src 64 (u64ToLeBytes (srcBefore - amount)))
          (.store dst 64 (u64ToLeBytes (dstBefore + amount))))

variable {s child : Scope} {db : AccountDb} {pda : Pubkey → Pubkey → Prop}

theorem splTransfer_enabled (src dst : Pubkey) (amount : UInt64) :
    (splTransfer db src dst amount).Enabled pda s db ↔
      src ≠ dst ∧ amount ≤ (db src).splAmount ∧ (db dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧
      metaIsWritable s.metas src = true ∧ (db src).owner = s.program ∧ 72 ≤ (db src).data.size ∧
      metaIsWritable s.metas dst = true ∧ (db dst).owner = s.program ∧ 72 ≤ (db dst).data.size := by
  unfold splTransfer
  simp only [Enabled, apply, decide_eq_true_eq, u64ToLeBytes, List.length_cons, List.length_nil]
  constructor
  · rintro ⟨⟨ne, le, nw⟩, ⟨wrS, ownS, fitS⟩, wrD, ownD, fitD⟩
    simp only [ne.symm, ↓reduceIte] at ownD fitD
    exact ⟨ne, le, nw, wrS, ownS, fitS, wrD, ownD, fitD⟩
  · rintro ⟨ne, le, nw, wrS, ownS, fitS, wrD, ownD, fitD⟩
    refine ⟨⟨ne, le, nw⟩, ⟨wrS, ownS, fitS⟩, wrD, ?_, ?_⟩
    · simpa [ne.symm] using ownD
    · simpa [ne.symm] using fitD

theorem splTransfer_foreign (src dst : Pubkey) (amount : UInt64) {owner pid : Pubkey} (ne : pid ≠ owner) :
    (splTransfer db src dst amount).Foreign owner pid :=
  ⟨ne, ne, ne⟩

theorem splTransfer_amounts {src dst : Pubkey} {amount : UInt64} (ne : src ≠ dst)
    (fitS : 72 ≤ (db src).data.size) (fitD : 72 ≤ (db dst).data.size) :
    ((splTransfer db src dst amount).apply db src).splAmount = (db src).splAmount - amount ∧
    ((splTransfer db src dst amount).apply db dst).splAmount = (db dst).splAmount + amount := by
  simp only [splTransfer, apply, ne, ne.symm, ↓reduceIte, ChainAcct.splAmount]
  exact ⟨byteArrayReadU64_patch_u64 fitS, byteArrayReadU64_patch_u64 fitD⟩

/-- Non-native SPL token transfers preserve `SplNativeSafe` because offset `[64, 72)` is disjoint
    from the `isNative` flag at `[109, 113)`. -/
theorem splTransfer_splNativeSafe {src dst : Pubkey} {amount : UInt64}
    (nonNatS : ¬ NativeAccount (db src)) (nonNatD : ¬ NativeAccount (db dst)) :
    (splTransfer db src dst amount).SplNativeSafe s db := by
  refine .seq (.require _) (.seq ?_ ?_)
  · exact SplNativeSafe.store_nonNative_disjoint nonNatS (.inl (by simp [u64ToLeBytes]))
  · refine SplNativeSafe.store_nonNative_disjoint ?_ (.inl (by simp [u64ToLeBytes]))
    by_cases eq : dst = src
    · subst eq
      simp only [apply, ↓reduceIte]
      exact fun h => nonNatS ((native_iff_patch64 _ _).mp h)
    · simpa [apply, eq] using nonNatD

/-! ### Refinement between `Contract.splTransfer` and `CPI.splTokenTransferV1` -/

/-- Convert a `Pubkey` structure to the 4-word tuple `CPI.PubkeyWords`. -/
def toPubkeyWords (k : Pubkey) : CPI.PubkeyWords :=
  (k.w0, k.w1, k.w2, k.w3)

theorem toPubkeyWords_inj {a b : Pubkey} : toPubkeyWords a = toPubkeyWords b ↔ a = b := by
  cases a
  cases b
  simp [toPubkeyWords]

theorem toPubkeyWords_splTokenProgId :
    toPubkeyWords splTokenProgId = CPI.TOKEN_PROGRAM_ID_WORDS := rfl

/-- Project a `ChainAcct` onto the 165-byte SPL Token v1 `Account` view (`CPI.SplTokenAccountV1`). -/
def toSplTokenAccountV1 (a : ChainAcct) : CPI.SplTokenAccountV1 :=
  { key := toPubkeyWords a.key
    accountOwner := toPubkeyWords a.owner
    dataSize := a.data.size
    mint := toPubkeyWords a.splMint
    owner := toPubkeyWords a.splOwner
    amount := a.splAmount
    delegateOption := a.splDelegateOpt
    delegate := toPubkeyWords a.splDelegate
    state := a.splState
    delegatedAmount := a.splDelegatedAmount }

private theorem byteArrayRead_patch_u64_outside {ba : ByteArray} {off j : Nat} {v : UInt64}
    (out : j < off ∨ off + 8 ≤ j) :
    byteArrayRead (patch ba off (u64ToLeBytes v)) j = byteArrayRead ba j := by
  have hlen : (u64ToLeBytes v).length = 8 := rfl
  by_cases hj : j < ba.size
  · rw [patch_byte hj]
    rcases out with hlt | hge
    · rw [ite_eq_right (by omega)]
      simp [byteArrayRead, hj]
    · rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega)]
      simp [byteArrayRead, hj]
  · simp [byteArrayRead, patch_size, hj]

private theorem byteArrayReadU32_patch64_outside {ba : ByteArray} {off : Nat} {v : UInt64}
    (out : off + 4 ≤ 64 ∨ 72 ≤ off) :
    byteArrayReadU32 (patch ba 64 (u64ToLeBytes v)) off = byteArrayReadU32 ba off := by
  unfold byteArrayReadU32
  rw [byteArrayRead_patch_u64_outside (by omega),
    byteArrayRead_patch_u64_outside (by omega),
    byteArrayRead_patch_u64_outside (by omega),
    byteArrayRead_patch_u64_outside (by omega)]

private theorem byteArrayReadU64_patch64_outside {ba : ByteArray} {off : Nat} {v : UInt64}
    (out : off + 8 ≤ 64 ∨ 72 ≤ off) :
    byteArrayReadU64 (patch ba 64 (u64ToLeBytes v)) off = byteArrayReadU64 ba off := by
  unfold byteArrayReadU64
  rw [byteArrayReadU32_patch64_outside (by omega),
    byteArrayReadU32_patch64_outside (by omega)]

private theorem byteArrayReadPubkey_patch64_outside {ba : ByteArray} {off : Nat} {v : UInt64}
    (out : off + 32 ≤ 64 ∨ 72 ≤ off) :
    byteArrayReadPubkey (patch ba 64 (u64ToLeBytes v)) off = byteArrayReadPubkey ba off := by
  unfold byteArrayReadPubkey
  rw [byteArrayReadU64_patch64_outside (by omega),
    byteArrayReadU64_patch64_outside (by omega),
    byteArrayReadU64_patch64_outside (by omega),
    byteArrayReadU64_patch64_outside (by omega)]

/-- Patching offset `[64, 72)` of a `ChainAcct` updates only `amount` in `toSplTokenAccountV1`. -/
theorem toSplTokenAccountV1_patch64 (a : ChainAcct) (v : UInt64) (fit : 72 ≤ a.data.size) :
    toSplTokenAccountV1 { a with data := patch a.data 64 (u64ToLeBytes v) } =
      { toSplTokenAccountV1 a with amount := v } := by
  simp only [toSplTokenAccountV1, patch_size, ChainAcct.splMint, ChainAcct.splOwner,
    ChainAcct.splAmount, ChainAcct.splDelegateOpt, ChainAcct.splDelegate, ChainAcct.splState,
    ChainAcct.splDelegatedAmount]
  rw [byteArrayReadPubkey_patch64_outside (Or.inl (by decide)),
    byteArrayReadPubkey_patch64_outside (Or.inl (by decide)),
    byteArrayReadU64_patch_u64 fit,
    byteArrayReadU32_patch64_outside (Or.inr (by decide)),
    byteArrayReadPubkey_patch64_outside (Or.inr (by decide)),
    byteArrayRead_patch_u64_outside (Or.inr (by decide)),
    byteArrayReadU64_patch64_outside (Or.inr (by decide))]

theorem splTransfer_apply_src {src dst : Pubkey} {amount : UInt64} (ne : src ≠ dst) :
    (splTransfer db src dst amount).apply db src =
      { db src with data := patch (db src).data 64 (u64ToLeBytes ((db src).splAmount - amount)) } := by
  simp [splTransfer, apply, ne]

theorem splTransfer_apply_dst {src dst : Pubkey} {amount : UInt64} (ne : src ≠ dst) :
    (splTransfer db src dst amount).apply db dst =
      { db dst with data := patch (db dst).data 64 (u64ToLeBytes ((db dst).splAmount + amount)) } := by
  simp [splTransfer, apply, ne.symm]

theorem splTransfer_apply_other {src dst k : Pubkey} {amount : UInt64}
    (neS : k ≠ src) (neD : k ≠ dst) :
    (splTransfer db src dst amount).apply db k = db k := by
  simp [splTransfer, apply, neS, neD]

private theorem splTokenTransferV1_owner_branch {src dst authority : Pubkey} {amount : UInt64}
    (hKeyS : (db src).key = src) (hKeyD : (db dst).key = dst) (hNe : src ≠ dst)
    (hInitS : (db src).isInitSplTokenV1) (hInitD : (db dst).isInitSplTokenV1)
    (hMint : (db src).splMint = (db dst).splMint) (hAuth : authority = (db src).splOwner) :
    CPI.splTokenTransferV1 (toSplTokenAccountV1 (db src)) (toSplTokenAccountV1 (db dst))
        (toPubkeyWords authority) true amount =
      if (db src).splAmount < amount then .error .insufficientFunds
      else if (db dst).splAmount.toNat + amount.toNat ≥ 2 ^ 64 then .error .overflow
      else .ok ({ toSplTokenAccountV1 (db src) with amount := (db src).splAmount - amount },
                { toSplTokenAccountV1 (db dst) with amount := (db dst).splAmount + amount }) := by
  obtain ⟨hOwnS, hSzS, hStS⟩ := hInitS
  obtain ⟨hOwnD, hSzD, hStD⟩ := hInitD
  have hNeW : toPubkeyWords (db src).key ≠ toPubkeyWords (db dst).key := by
    rw [hKeyS, hKeyD]
    exact mt toPubkeyWords_inj.mp hNe
  unfold CPI.splTokenTransferV1
  simp only [toSplTokenAccountV1, hOwnS, hOwnD, toPubkeyWords_splTokenProgId, hSzS, hSzD,
    hStS, hStD, hMint, hAuth, hNeW, ne_eq, not_true_eq_false, or_self, ↓reduceIte,
    show (1 : UInt8) ≠ 0 by decide, show (1 : UInt8) ≠ 2 by decide, Bool.not_true,
    Bool.false_eq_true, decide_true, false_and, not_false_eq_true]

/-- Exact refinement between `Contract.splTransfer` and `CPI.splTokenTransferV1`:
    under explicit SPL Token v1 owner-authority preconditions (SPL-owned, 165-byte, initialized
    and not frozen, same mint, signed owner authority, `src ≠ dst`, sufficient balance, and
    overflow-free credit), `CPI.splTokenTransferV1` succeeds and its post-state agrees identically
    with `(Contract.splTransfer db src dst amount).apply db` on `src`, `dst`, and every other
    account. -/
theorem splTransfer_refines_splTokenTransferV1 {src dst authority : Pubkey} {amount : UInt64}
    (hKeyS : (db src).key = src) (hKeyD : (db dst).key = dst) (hNe : src ≠ dst)
    (hInitS : (db src).isInitSplTokenV1) (hInitD : (db dst).isInitSplTokenV1)
    (hMint : (db src).splMint = (db dst).splMint) (hAuth : authority = (db src).splOwner)
    (hBal : amount ≤ (db src).splAmount)
    (hNoWrap : (db dst).splAmount.toNat + amount.toNat < 2 ^ 64) :
    CPI.splTokenTransferV1 (toSplTokenAccountV1 (db src)) (toSplTokenAccountV1 (db dst))
        (toPubkeyWords authority) true amount =
      .ok (toSplTokenAccountV1 ((splTransfer db src dst amount).apply db src),
           toSplTokenAccountV1 ((splTransfer db src dst amount).apply db dst)) ∧
    (splTransfer db src dst amount).apply db src =
      { db src with data := patch (db src).data 64 (u64ToLeBytes ((db src).splAmount - amount)) } ∧
    (splTransfer db src dst amount).apply db dst =
      { db dst with data := patch (db dst).data 64 (u64ToLeBytes ((db dst).splAmount + amount)) } ∧
    (∀ k, k ≠ src → k ≠ dst → (splTransfer db src dst amount).apply db k = db k) := by
  have hNotLt : ¬ (db src).splAmount < amount := UInt64.not_lt.mpr hBal
  have hNotGe : ¬ (db dst).splAmount.toNat + amount.toNat ≥ 2 ^ 64 := Nat.not_le.mpr hNoWrap
  have hFitS : 72 ≤ (db src).data.size := by
    have := hInitS.2.1
    omega
  have hFitD : 72 ≤ (db dst).data.size := by
    have := hInitD.2.1
    omega
  refine ⟨?_, splTransfer_apply_src hNe, splTransfer_apply_dst hNe,
    fun k hs hd => splTransfer_apply_other hs hd⟩
  rw [splTokenTransferV1_owner_branch hKeyS hKeyD hNe hInitS hInitD hMint hAuth,
    ite_eq_right hNotLt, ite_eq_right hNotGe, splTransfer_apply_src hNe, splTransfer_apply_dst hNe,
    toSplTokenAccountV1_patch64 _ _ hFitS, toSplTokenAccountV1_patch64 _ _ hFitD]

/-- Under the owner-authority SPL Token v1 preconditions, `CPI.splTokenTransferV1` succeeds
    if and only if `amount ≤ (db src).splAmount` and `dst` does not overflow `UInt64`. -/
theorem splTokenTransferV1_ok_iff_splTransfer {src dst authority : Pubkey} {amount : UInt64}
    (hKeyS : (db src).key = src) (hKeyD : (db dst).key = dst) (hNe : src ≠ dst)
    (hInitS : (db src).isInitSplTokenV1) (hInitD : (db dst).isInitSplTokenV1)
    (hMint : (db src).splMint = (db dst).splMint) (hAuth : authority = (db src).splOwner) :
    (∃ s' d', CPI.splTokenTransferV1 (toSplTokenAccountV1 (db src)) (toSplTokenAccountV1 (db dst))
        (toPubkeyWords authority) true amount = .ok (s', d')) ↔
      amount ≤ (db src).splAmount ∧ (db dst).splAmount.toNat + amount.toNat < 2 ^ 64 := by
  rw [splTokenTransferV1_owner_branch hKeyS hKeyD hNe hInitS hInitD hMint hAuth]
  by_cases hLt : (db src).splAmount < amount
  · simp [hLt, UInt64.not_le.mpr hLt]
  · have hBal : amount ≤ (db src).splAmount := UInt64.not_lt.mp hLt
    by_cases hGe : (db dst).splAmount.toNat + amount.toNat ≥ 2 ^ 64
    · simp [hLt, hGe, Nat.not_lt.mpr hGe]
    · have hNoWrap : (db dst).splAmount.toNat + amount.toNat < 2 ^ 64 := Nat.lt_of_not_ge hGe
      simp [hLt, hGe, hBal, hNoWrap]

/-- Converse bytes-and-view agreement: whenever `CPI.splTokenTransferV1` returns `.ok (s', d')`
    under the owner-authority preconditions, patching `[64, 72)` with `s'.amount` and `d'.amount`
    produces accounts byte-for-byte identical to `(Contract.splTransfer db src dst amount).apply db`. -/
theorem splTokenTransferV1_eq_splTransfer_of_ok {src dst authority : Pubkey} {amount : UInt64}
    {s' d' : CPI.SplTokenAccountV1}
    (hKeyS : (db src).key = src) (hKeyD : (db dst).key = dst) (hNe : src ≠ dst)
    (hInitS : (db src).isInitSplTokenV1) (hInitD : (db dst).isInitSplTokenV1)
    (hMint : (db src).splMint = (db dst).splMint) (hAuth : authority = (db src).splOwner)
    (hOk : CPI.splTokenTransferV1 (toSplTokenAccountV1 (db src)) (toSplTokenAccountV1 (db dst))
      (toPubkeyWords authority) true amount = .ok (s', d')) :
    s' = toSplTokenAccountV1 ((splTransfer db src dst amount).apply db src) ∧
    d' = toSplTokenAccountV1 ((splTransfer db src dst amount).apply db dst) ∧
    { db src with data := patch (db src).data 64 (u64ToLeBytes s'.amount) } =
      (splTransfer db src dst amount).apply db src ∧
    { db dst with data := patch (db dst).data 64 (u64ToLeBytes d'.amount) } =
      (splTransfer db src dst amount).apply db dst := by
  obtain ⟨hBal, hNoWrap⟩ :=
    (splTokenTransferV1_ok_iff_splTransfer hKeyS hKeyD hNe hInitS hInitD hMint hAuth).mp ⟨s', d', hOk⟩
  obtain ⟨hRef, hApplyS, hApplyD, _⟩ :=
    splTransfer_refines_splTokenTransferV1 hKeyS hKeyD hNe hInitS hInitD hMint hAuth hBal hNoWrap
  have hPair : (s', d') = (toSplTokenAccountV1 ((splTransfer db src dst amount).apply db src),
      toSplTokenAccountV1 ((splTransfer db src dst amount).apply db dst)) :=
    Except.ok.inj (hOk.symm.trans hRef)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  have hFitS : 72 ≤ (db src).data.size := by
    have := hInitS.2.1
    omega
  have hFitD : 72 ≤ (db dst).data.size := by
    have := hInitD.2.1
    omega
  have hAmtS : (toSplTokenAccountV1 ((splTransfer db src dst amount).apply db src)).amount =
      (db src).splAmount - amount := by
    rw [hApplyS, toSplTokenAccountV1_patch64 _ _ hFitS]
  have hAmtD : (toSplTokenAccountV1 ((splTransfer db src dst amount).apply db dst)).amount =
      (db dst).splAmount + amount := by
    rw [hApplyD, toSplTokenAccountV1_patch64 _ _ hFitD]
  exact ⟨rfl, rfl, by rw [hAmtS, hApplyS], by rw [hAmtD, hApplyD]⟩

/-- Two machine states with identical memory decode identical account databases. -/
theorem Encodes.of_mem_eq {c : Chain} {s : Scope} {db : AccountDb} {t u : SvmState}
    (enc : Encodes c s db t) (hMem : u.mem = t.mem) : Encodes c s db u := by
  intro j hj
  dsimp only
  intro wr nd
  have hEq : readChainAcctFromSlot u s.metas[j].key (accPtr ACC_MEM_LO (txAccSpecs c s.metas s.signers) j)
      (c.acctOrEmpty s.metas[j].key).executable =
      readChainAcctFromSlot t s.metas[j].key (accPtr ACC_MEM_LO (txAccSpecs c s.metas s.signers) j)
      (c.acctOrEmpty s.metas[j].key).executable := by
    simp only [readChainAcctFromSlot, readPubkey, SvmState.readU64, SvmState.readU32, readByteArray]
    rw [hMem]
  exact hEq.trans (enc j hj wr nd)

variable {a body : Contract} {c : Chain} {mid post t : SvmState}

/-- Compose a pre-CPI `Encodes` certificate with CPI writeback: every canonical writable slot
    is either read-only in `child` and preserved from `mid`, or written back to match `body.apply`. -/
theorem Encodes.of_cpi_writeback
    (midEnc : Encodes c s (a.apply c.acctOrEmpty) mid)
    (bodyEn : body.Enabled pda child (a.apply c.acctOrEmpty))
    (slots : let specs := txAccSpecs c s.metas s.signers
      ∀ j (hj : j < s.metas.length),
        let key := s.metas[j].key
        let ptr := accPtr ACC_MEM_LO specs j
        let exe := (c.acctOrEmpty key).executable
        metaIsWritable s.metas key = true →
        (specs[j]'(txAccSpecs_length c s.metas s.signers ▸ hj)).isDup = false →
        (metaIsWritable child.metas key = false ∧
          readChainAcctFromSlot post key ptr exe = readChainAcctFromSlot mid key ptr exe) ∨
        readChainAcctFromSlot post key ptr exe = body.apply (a.apply c.acctOrEmpty) key) :
    Encodes c s ((Contract.seq a (.invoke child body)).apply c.acctOrEmpty) post := by
  intro j hj _ wr nd
  rcases slots j hj wr nd with ⟨ro, kept⟩ | written
  · exact kept.trans ((midEnc j hj wr nd).trans (body.readOnly bodyEn ro).symm)
  · exact written

/-- Discharge `Encodes.of_cpi_writeback` for `Contract.splTransfer` directly from a successful
    `CPI.splTokenTransferV1` transition whose `[64, 72)` amount updates are written back into
    `post` on `src` and `dst`, leaving every other canonical writable slot equal to `mid`. -/
theorem Encodes.of_splTokenTransferV1 {src dst authority : Pubkey} {amount : UInt64}
    {s' d' : CPI.SplTokenAccountV1}
    (midEnc : Encodes c s (a.apply c.acctOrEmpty) mid)
    (bodyEn : (splTransfer (a.apply c.acctOrEmpty) src dst amount).Enabled pda child (a.apply c.acctOrEmpty))
    (hKeyS : (a.apply c.acctOrEmpty src).key = src)
    (hKeyD : (a.apply c.acctOrEmpty dst).key = dst)
    (hNe : src ≠ dst)
    (hInitS : (a.apply c.acctOrEmpty src).isInitSplTokenV1)
    (hInitD : (a.apply c.acctOrEmpty dst).isInitSplTokenV1)
    (hMint : (a.apply c.acctOrEmpty src).splMint = (a.apply c.acctOrEmpty dst).splMint)
    (hAuth : authority = (a.apply c.acctOrEmpty src).splOwner)
    (hOk : CPI.splTokenTransferV1 (toSplTokenAccountV1 (a.apply c.acctOrEmpty src))
      (toSplTokenAccountV1 (a.apply c.acctOrEmpty dst)) (toPubkeyWords authority) true amount = .ok (s', d'))
    (slots : let specs := txAccSpecs c s.metas s.signers
      let midDb := a.apply c.acctOrEmpty
      ∀ j (hj : j < s.metas.length),
        let key := s.metas[j].key
        let ptr := accPtr ACC_MEM_LO specs j
        let exe := (c.acctOrEmpty key).executable
        metaIsWritable s.metas key = true →
        (specs[j]'(txAccSpecs_length c s.metas s.signers ▸ hj)).isDup = false →
        (key = src ∧ readChainAcctFromSlot post key ptr exe =
          { midDb src with data := patch (midDb src).data 64 (u64ToLeBytes s'.amount) }) ∨
        (key = dst ∧ readChainAcctFromSlot post key ptr exe =
          { midDb dst with data := patch (midDb dst).data 64 (u64ToLeBytes d'.amount) }) ∨
        (key ≠ src ∧ key ≠ dst ∧
          readChainAcctFromSlot post key ptr exe = readChainAcctFromSlot mid key ptr exe)) :
    Encodes c s
      ((Contract.seq a (.invoke child (splTransfer (a.apply c.acctOrEmpty) src dst amount))).apply c.acctOrEmpty)
      post := by
  obtain ⟨_, _, hBytesS, hBytesD⟩ :=
    splTokenTransferV1_eq_splTransfer_of_ok hKeyS hKeyD hNe hInitS hInitD hMint hAuth hOk
  refine Encodes.of_cpi_writeback midEnc bodyEn fun j hj wr nd => ?_
  rcases slots j hj wr nd with ⟨hEqS, hPost⟩ | ⟨hEqD, hPost⟩ | ⟨hNeS, hNeD, hPost⟩
  · exact Or.inr (hPost.trans (by rw [hEqS, hBytesS]))
  · exact Or.inr (hPost.trans (by rw [hEqD, hBytesD]))
  · exact Or.inr (hPost.trans ((midEnc j hj wr nd).trans (splTransfer_apply_other hNeS hNeD).symm))

end LeanSVM.Verify.HandlerContract.Contract
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerContract.Contract."
