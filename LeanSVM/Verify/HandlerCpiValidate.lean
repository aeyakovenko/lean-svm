import LeanSVM.Verify.HandlerCpiLedger
import LeanSVM.Verify.HandlerStore

/-! Generic SPL transfer contracts (`splTransfer`, `splNativeTransfer`) and
    CPI-contract composition (`Encodes.of_cpi_writeback`, `Validates.of_seq_invoke`)
    lifting validated local + nested CPI executions directly to `LedgerFunds` and `Protects`. -/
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

/-- Native (`wSOL`) SPL Token transfer updating both the offset-64 `amount` words and lamports. -/
def splNativeTransfer (db : AccountDb) (src dst : Pubkey) (amount : UInt64) : Contract :=
  .seq (splTransfer db src dst amount) (.transfer src dst amount)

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

theorem splTransfer_conserves {src dst : Pubkey} {amount : UInt64} (ne : src ≠ dst)
    (le : amount ≤ (db src).splAmount) (nw : (db dst).splAmount.toNat + amount.toNat < 2 ^ 64)
    (fitS : 72 ≤ (db src).data.size) (fitD : 72 ≤ (db dst).data.size) :
    ((splTransfer db src dst amount).apply db src).splAmount.toNat +
      ((splTransfer db src dst amount).apply db dst).splAmount.toNat =
      (db src).splAmount.toNat + (db dst).splAmount.toNat := by
  obtain ⟨hS, hD⟩ := splTransfer_amounts (db := db) ne fitS fitD
  rw [hS, hD, UInt64.toNat_sub_of_le _ _ le, u64_add_toNat_noWrap nw]
  have hLe := UInt64.le_iff_toNat_le.mp le
  omega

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

/-- Rejection parity: under the owner-authority preconditions, insufficient funds or `UInt64`
    overflow rejects in `CPI.splTokenTransferV1` and disables `Contract.splTransfer`. -/
theorem splTokenTransferV1_rejects_disables_splTransfer {src dst authority : Pubkey} {amount : UInt64}
    (hKeyS : (db src).key = src) (hKeyD : (db dst).key = dst) (hNe : src ≠ dst)
    (hInitS : (db src).isInitSplTokenV1) (hInitD : (db dst).isInitSplTokenV1)
    (hMint : (db src).splMint = (db dst).splMint) (hAuth : authority = (db src).splOwner)
    (hFail : (db src).splAmount < amount ∨ 2 ^ 64 ≤ (db dst).splAmount.toNat + amount.toNat) :
    (∃ err, CPI.splTokenTransferV1 (toSplTokenAccountV1 (db src)) (toSplTokenAccountV1 (db dst))
        (toPubkeyWords authority) true amount = .error err) ∧
      ¬ (splTransfer db src dst amount).Enabled pda s db := by
  rw [splTokenTransferV1_owner_branch hKeyS hKeyD hNe hInitS hInitD hMint hAuth]
  constructor
  · by_cases hLt : (db src).splAmount < amount
    · exact ⟨.insufficientFunds, by simp [hLt]⟩
    · rcases hFail with hBad | hGe
      · exact absurd hBad hLt
      · exact ⟨.overflow, by simp [hLt, hGe]⟩
  · intro hEn
    obtain ⟨_, hBal, hNoWrap, _⟩ := (splTransfer_enabled src dst amount).mp hEn
    rcases hFail with hLt | hGe
    · exact (UInt64.not_lt.mpr hBal) hLt
    · omega

theorem splNativeTransfer_enabled (src dst : Pubkey) (amount : UInt64) :
    (splNativeTransfer db src dst amount).Enabled pda s db ↔
      src ≠ dst ∧ amount ≤ (db src).splAmount ∧ (db dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧
      amount ≤ (db src).lamports ∧ (db dst).lamports.toNat + amount.toNat < 2 ^ 64 ∧
      metaIsWritable s.metas src = true ∧ (db src).owner = s.program ∧ 72 ≤ (db src).data.size ∧
      metaIsWritable s.metas dst = true ∧ (db dst).owner = s.program ∧ 72 ≤ (db dst).data.size := by
  unfold splNativeTransfer
  simp only [Enabled, splTransfer_enabled]
  have metaS : ((splTransfer db src dst amount).apply db src).owner = (db src).owner :=
    ((splTransfer db src dst amount).metadata db src).2.1
  have lamEq (k : Pubkey) : ((splTransfer db src dst amount).apply db k).lamports = (db k).lamports := by
    simp only [splTransfer, apply]
    split
    · split
      all_goals rfl
    · split
      all_goals rfl
  rw [metaS, lamEq src, lamEq dst]
  constructor
  · rintro ⟨⟨ne, leA, nwA, wrS, ownS, fitS, wrD, ownD, fitD⟩, _, _, _, _, leL, nwL⟩
    exact ⟨ne, leA, nwA, leL, nwL, wrS, ownS, fitS, wrD, ownD, fitD⟩
  · rintro ⟨ne, leA, nwA, leL, nwL, wrS, ownS, fitS, wrD, ownD, fitD⟩
    exact ⟨⟨ne, leA, nwA, wrS, ownS, fitS, wrD, ownD, fitD⟩, ne, wrS, wrD, ownS, leL, nwL⟩

theorem splNativeTransfer_foreign (src dst : Pubkey) (amount : UInt64) {owner pid : Pubkey} (ne : pid ≠ owner) :
    (splNativeTransfer db src dst amount).Foreign owner pid :=
  ⟨splTransfer_foreign src dst amount ne, ne⟩

/-- Native (`wSOL`) SPL token transfers preserve `SplNativeSafe` because `splAmount` and `lamports`
    move in lockstep by `amount` on both `src` and `dst`. -/
theorem splNativeTransfer_splNativeSafe {src dst : Pubkey} {amount : UInt64} (ne : src ≠ dst)
    (leA : amount ≤ (db src).splAmount) (nwA : (db dst).splAmount.toNat + amount.toNat < 2 ^ 64)
    (leL : amount ≤ (db src).lamports) (nwL : (db dst).lamports.toNat + amount.toNat < 2 ^ 64) :
    (splNativeTransfer db src dst amount).SplNativeSafe s db := by
  refine .excess fun k postNat => ?_
  by_cases hs : k = src
  · subst hs
    simp only [splNativeTransfer, splTransfer, apply, ne, ↓reduceIte] at postNat ⊢
    have preNat : NativeAccount (db k) := (native_iff_patch64 (db k) _).mp
      ⟨postNat.1, postNat.2.1, postNat.2.2⟩
    have fitS : 72 ≤ (db k).data.size := by
      have := preNat.2.1
      omega
    refine ⟨preNat, ?_⟩
    change byteArrayReadU64 (patch (db k).data 64 (u64ToLeBytes ((db k).splAmount - amount))) 64 |>.toNat
      |> (· + (db k).lamports.toNat ≤ (db k).splAmount.toNat + ((db k).lamports - amount).toNat)
    rw [byteArrayReadU64_patch_u64 fitS, UInt64.toNat_sub_of_le _ _ leA, UInt64.toNat_sub_of_le _ _ leL]
    have hA := UInt64.le_iff_toNat_le.mp leA
    have hL := UInt64.le_iff_toNat_le.mp leL
    omega
  · by_cases hd : k = dst
    · subst hd
      simp only [splNativeTransfer, splTransfer, apply, hs, ↓reduceIte] at postNat ⊢
      have preNat : NativeAccount (db k) := (native_iff_patch64 (db k) _).mp
        ⟨postNat.1, postNat.2.1, postNat.2.2⟩
      have fitD : 72 ≤ (db k).data.size := by
        have := preNat.2.1
        omega
      refine ⟨preNat, ?_⟩
      change byteArrayReadU64 (patch (db k).data 64 (u64ToLeBytes ((db k).splAmount + amount))) 64 |>.toNat
        |> (· + (db k).lamports.toNat ≤ (db k).splAmount.toNat + ((db k).lamports + amount).toNat)
      rw [byteArrayReadU64_patch_u64 fitD, u64_add_toNat_noWrap nwA, u64_add_toNat_noWrap nwL]
      omega
    · simp only [splNativeTransfer, splTransfer, apply, hs, hd, ↓reduceIte] at postNat ⊢
      exact ⟨postNat, Nat.le_refl _⟩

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

/-- Two machine states that agree on `[ptr + 40, ptr + 88 + len)` read back the identical
    `ChainAcct` from slot `ptr`. -/
theorem readChainAcctFromSlot_eq_of_mem_eq {mid post : SvmState} {key : Pubkey} {ptr : Ptr} {exe : Bool}
    (noWrap : ptr.toNat + 88 + (mid.readU64 (ptr + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (agree : ∀ x, ptr.toNat + 40 ≤ x.toNat →
      x.toNat < ptr.toNat + 88 + (mid.readU64 (ptr + ABI.accDataLenOffset)).toNat →
      post.mem x = mid.mem x) :
    readChainAcctFromSlot post key ptr exe = readChainAcctFromSlot mid key ptr exe := by
  let len := (mid.readU64 (ptr + ABI.accDataLenOffset)).toNat
  have rangeEq (base w : UInt64) (lo : 40 ≤ base.toNat) (hi : base.toNat + w.toNat ≤ 88 + len) :
      memEqRange post.mem mid.mem (ptr + base) w := by
    intro x hx
    unfold inSpan at hx
    rw [u64_add_toNat_noWrap (by omega)] at hx
    exact agree x (by omega) (by omega)
  have bound (base : UInt64) (w : Nat) (hi : base.toNat + w ≤ 88 + len) :
      (ptr + base).toNat + w ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have own := readPubkey_eq_of_memEqRange
    (bound ABI.accOwnerOffset 32 (by change 40 + 32 ≤ _
                                     omega))
    (rangeEq ABI.accOwnerOffset 32 (by decide) (by change 40 + 32 ≤ _
                                                   omega))
  have lam := readU64_eq_of_memEqRange
    (bound ABI.accLamportsOffset 8 (by change 72 + 8 ≤ _
                                       omega))
    (rangeEq ABI.accLamportsOffset 8 (by decide) (by change 72 + 8 ≤ _
                                                     omega))
  have dlen := readU64_eq_of_memEqRange
    (bound ABI.accDataLenOffset 8 (by change 80 + 8 ≤ _
                                      omega))
    (rangeEq ABI.accDataLenOffset 8 (by decide) (by change 80 + 8 ≤ _
                                                    omega))
  have data : readByteArray post (ptr + ABI.accDataOffset)
      (post.readU64 (ptr + ABI.accDataLenOffset)).toNat =
      readByteArray mid (ptr + ABI.accDataOffset)
      (mid.readU64 (ptr + ABI.accDataLenOffset)).toNat := by
    rw [dlen]
    apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
    intro k hk
    rw [readByteArray_size] at hk
    rw [byteArrayRead_readByteArray _ _ _ _ hk, byteArrayRead_readByteArray _ _ _ _ hk]
    have hD : (ptr + ABI.accDataOffset).toNat = ptr.toNat + 88 :=
      u64_add_toNat_noWrap (by change _ + 88 < _
                               omega)
    have hK : (ptr + ABI.accDataOffset + UInt64.ofNat k).toNat = ptr.toNat + 88 + k := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), hD]
    exact agree _ (by omega) (by omega)
  unfold readChainAcctFromSlot AccountView.ownerPtr AccountView.dataPtr
  dsimp only
  rw [own, lam, data]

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

/-- Assemble `Validates` for a successful local-plus-CPI execution. -/
theorem Validates.of_seq_invoke
    (enA : a.Enabled pda s c.acctOrEmpty) (grants : s.grants child pda)
    (enBody : body.Enabled pda child (a.apply c.acctOrEmpty))
    (enc : Encodes c s (body.apply (a.apply c.acctOrEmpty)) t) :
    (Contract.seq a (.invoke child body)).Validates pda s c (.ok () t) :=
  .ok ⟨enA, grants, enBody⟩ enc

/-- Assemble two-sided `Validates` for a local-plus-CPI step from guard necessity and forward encoding. -/
theorem Validates.seq_invoke_of_runs {r : SvmStep Unit}
    (required : ∀ u, r = .ok () u →
      a.Enabled pda s c.acctOrEmpty ∧ s.grants child pda ∧ body.Enabled pda child (a.apply c.acctOrEmpty))
    (forward : a.Enabled pda s c.acctOrEmpty → s.grants child pda →
      body.Enabled pda child (a.apply c.acctOrEmpty) →
      ∃ u, r = .ok () u ∧ Encodes c s (body.apply (a.apply c.acctOrEmpty)) u) :
    (Contract.seq a (.invoke child body)).Validates pda s c r :=
  Validates.of_runs required fun ⟨enA, grants, enBody⟩ => forward enA grants enBody

/-- Lift a validated local-plus-CPI handler directly to `LedgerFunds` preservation. -/
theorem Validates.ledger_of_seq_invoke {prog : Ptr → SolanaM Unit} {ix : ByteArray}
    (v : (Contract.seq a (.invoke child body)).Validates pda s c
      (prog ACC_MEM_LO (serializeTx c s.metas s.signers ix s.program)))
    (safeA : a.SplNativeSafe s c.acctOrEmpty)
    (safeBody : body.SplNativeSafe child (a.apply c.acctOrEmpty))
    (initial : LedgerFunds c) :
    LedgerFunds (executeChainTxn c s.program prog s.metas s.signers ix) :=
  (refines v).ledger_of_splSafe (.seq safeA (.invoke safeBody)) initial

/-- Lift a validated local-plus-CPI handler directly to `Protects` for any third-party program
    absent from both `a` and `body` — with zero `CoreRely` premise. -/
theorem Validates.protects_of_seq_invoke {owner : Pubkey} {prog : Ptr → SolanaM Unit} {ix : ByteArray}
    (v : (Contract.seq a (.invoke child body)).Validates pda s c
      (prog ACC_MEM_LO (serializeTx c s.metas s.signers ix s.program)))
    (foreignA : a.Foreign owner s.program) (foreignBody : body.Foreign owner child.program)
    (initial : LedgerFunds c) :
    Protects owner c (executeChainTxn c s.program prog s.metas s.signers ix).accts :=
  (refines v).protects_tree ⟨foreignA, foreignBody⟩ initial

private theorem words_foreign_of_ne (k : Pubkey) (fs : Words) {owner pid : Pubkey} (ne : pid ≠ owner) :
    (words k fs).Foreign owner pid := by
  induction fs with
  | nil => exact ne
  | cons _ _ ih => exact ⟨ne, ih⟩

/-! Regression witness composing a 2-account local update with a 2-level nested CPI
    (`wrapper -> core -> SPL Token`) and deriving both `LedgerFunds` preservation and
    third-party `Protects` with zero `CoreRely` premise. -/
namespace TwoLevelCpiWitness

def localPair (pool receipt : Pubkey) (fs₁ fs₂ : Words) : Contract :=
  .seq (.words pool fs₁) (.words receipt fs₂)

def contract (coreScope splScope : Scope) (c : Chain) (pool receipt src dst : Pubkey)
    (fs₁ fs₂ : Words) (amount : UInt64) : Contract :=
  let midDb := (localPair pool receipt fs₁ fs₂).apply c.acctOrEmpty
  .seq (localPair pool receipt fs₁ fs₂) (.invoke coreScope (.invoke splScope (splTransfer midDb src dst amount)))

theorem ledger_and_protects {s coreScope splScope : Scope} {c : Chain}
    {pda : Pubkey → Pubkey → Prop} {prog : Ptr → SolanaM Unit} {ix : ByteArray}
    {pool receipt src dst owner : Pubkey} {fs₁ fs₂ : Words} {amount : UInt64}
    (v : (contract coreScope splScope c pool receipt src dst fs₁ fs₂ amount).Validates pda s c
      (prog ACC_MEM_LO (serializeTx c s.metas s.signers ix s.program)))
    (wrapNotSpl : s.program ≠ splTokenProgId)
    (nonNatS : ¬ NativeAccount ((localPair pool receipt fs₁ fs₂).apply c.acctOrEmpty src))
    (nonNatD : ¬ NativeAccount ((localPair pool receipt fs₁ fs₂).apply c.acctOrEmpty dst))
    (wrapNotOwner : s.program ≠ owner) (splNotOwner : splScope.program ≠ owner)
    (initial : LedgerFunds c) :
    let next := executeChainTxn c s.program prog s.metas s.signers ix
    LedgerFunds next ∧ Protects owner c next.accts := by
  have safeLocal : (localPair pool receipt fs₁ fs₂).SplNativeSafe s c.acctOrEmpty :=
    .foreign ⟨words_foreign_of_ne _ _ wrapNotSpl, words_foreign_of_ne _ _ wrapNotSpl⟩
  have safeBody : (Contract.invoke splScope
      (splTransfer ((localPair pool receipt fs₁ fs₂).apply c.acctOrEmpty) src dst amount)).SplNativeSafe
      coreScope ((localPair pool receipt fs₁ fs₂).apply c.acctOrEmpty) :=
    .invoke (splTransfer_splNativeSafe nonNatS nonNatD)
  have foreignLocal : (localPair pool receipt fs₁ fs₂).Foreign owner s.program :=
    ⟨words_foreign_of_ne _ _ wrapNotOwner, words_foreign_of_ne _ _ wrapNotOwner⟩
  have foreignBody : (Contract.invoke splScope
      (splTransfer ((localPair pool receipt fs₁ fs₂).apply c.acctOrEmpty) src dst amount)).Foreign
      owner coreScope.program :=
    splTransfer_foreign src dst amount splNotOwner
  exact ⟨Validates.ledger_of_seq_invoke v safeLocal safeBody initial,
    Validates.protects_of_seq_invoke v foreignLocal foreignBody initial⟩

private def wrapperProg : Pubkey := ⟨1, 0, 0, 0⟩
private def coreProg : Pubkey := ⟨2, 0, 0, 0⟩
private def thirdProg : Pubkey := ⟨3, 0, 0, 0⟩
private def poolKey : Pubkey := ⟨10, 0, 0, 0⟩
private def receiptKey : Pubkey := ⟨11, 0, 0, 0⟩
private def srcKey : Pubkey := ⟨12, 0, 0, 0⟩
private def dstKey : Pubkey := ⟨13, 0, 0, 0⟩
private def thirdKey : Pubkey := ⟨14, 0, 0, 0⟩

private def zeroBytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
private def poolAcct : ChainAcct := ⟨poolKey, wrapperProg, 1000, zeroBytes 16, false⟩
private def receiptAcct : ChainAcct := ⟨receiptKey, wrapperProg, 1000, zeroBytes 16, false⟩
private def srcAcct : ChainAcct := ⟨srcKey, splTokenProgId, 2000, patch (zeroBytes 165) 64 (u64ToLeBytes 500), false⟩
private def dstAcct : ChainAcct := ⟨dstKey, splTokenProgId, 2000, patch (zeroBytes 165) 64 (u64ToLeBytes 100), false⟩
private def thirdAcct : ChainAcct := ⟨thirdKey, thirdProg, 5000, ⟨Array.replicate 32 1⟩, false⟩

private def sampleAccts (k : Pubkey) : Option ChainAcct :=
  if k = poolKey then some poolAcct
  else if k = receiptKey then some receiptAcct
  else if k = srcKey then some srcAcct
  else if k = dstKey then some dstAcct
  else if k = thirdKey then some thirdAcct
  else none

private theorem zeroBytes_size (n : Nat) : (zeroBytes n).size = n := by
  simp [zeroBytes, ByteArray.size]

private theorem sampleAccts_cases {P : Pubkey → ChainAcct → Prop}
    (h1 : P poolKey poolAcct) (h2 : P receiptKey receiptAcct) (h3 : P srcKey srcAcct)
    (h4 : P dstKey dstAcct) (h5 : P thirdKey thirdAcct) :
    ∀ k a, sampleAccts k = some a → P k a := by
  intro k a h
  unfold sampleAccts at h
  split at h
  · cases h
    exact (‹k = poolKey›).symm ▸ h1
  · split at h
    · cases h
      exact (‹k = receiptKey›).symm ▸ h2
    · split at h
      · cases h
        exact (‹k = srcKey›).symm ▸ h3
      · split at h
        · cases h
          exact (‹k = dstKey›).symm ▸ h4
        · split at h
          · cases h
            exact (‹k = thirdKey›).symm ▸ h5
          · cases h

private def sampleChain : Chain where
  accts := sampleAccts
  slot := 42
  keysConsistent := sampleAccts_cases rfl rfl rfl rfl rfl

private def allMetas : List TxAccMeta :=
  [⟨poolKey, true⟩, ⟨receiptKey, true⟩, ⟨srcKey, true⟩, ⟨dstKey, true⟩, ⟨thirdKey, true⟩]

private def wrapScope : Scope := ⟨wrapperProg, allMetas, []⟩
private def coreScope : Scope := ⟨coreProg, [⟨srcKey, true⟩, ⟨dstKey, true⟩], []⟩
private def splScope : Scope := ⟨splTokenProgId, [⟨srcKey, true⟩, ⟨dstKey, true⟩], []⟩

private theorem nonNat_zero (a : ChainAcct) (hd : a.data = zeroBytes 165) : ¬ NativeAccount a := by
  intro h
  have z : a.splIsNative = 0 := by
    have rb (j : Nat) (hj : j < 165) : byteArrayRead (zeroBytes 165) j = 0 := by
      unfold byteArrayRead
      rw [dite_eq_left (by rw [zeroBytes_size]
                           exact hj)]
      exact Array.getElem_replicate ..
    unfold ChainAcct.splIsNative byteArrayReadU32
    rw [hd, rb 109 (by decide), rb 110 (by decide), rb 111 (by decide), rb 112 (by decide)]
    rfl
  exact h.2.2 z

private theorem sample_funds : LedgerFunds sampleChain :=
  ⟨sampleAccts_cases (by decide) (by decide) (by decide) (by decide) (by decide),
   sampleAccts_cases
     (fun nat => absurd nat.1 (by decide))
     (fun nat => absurd nat.1 (by decide))
     (fun nat => absurd ((native_iff_patch64 ⟨srcKey, splTokenProgId, 2000, zeroBytes 165, false⟩ 500).mp nat)
       (nonNat_zero _ rfl))
     (fun nat => absurd ((native_iff_patch64 ⟨dstKey, splTokenProgId, 2000, zeroBytes 165, false⟩ 100).mp nat)
       (nonNat_zero _ rfl))
     (fun nat => absurd nat.1 (by decide))⟩

private theorem commit_keysConsistent (act : Contract) (s : Scope) (c : Chain) :
    ∀ k a, act.commit s c k = some a → a.key = k := by
  intro k a h
  unfold commit at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · cases h
      have hk := (act.metadata c.acctOrEmpty k).1
      cases hc : c.accts k with
      | none => simpa [Chain.acctOrEmpty, hc] using hk
      | some orig => simpa [Chain.acctOrEmpty, hc, c.keysConsistent k orig hc] using hk
  · exact c.keysConsistent k a h

/-- Concrete non-vacuous instantiation: the 2-account + 2-level CPI contract is enabled on a funded
    chain with non-native SPL accounts and a live third-party account, and its directly constructed
    post-chain preserves `LedgerFunds` and `Protects thirdProg` (zero `CoreRely`) while committing
    exact post-state words (`pool = 77`, `receipt = 88`, `src = 350`, `dst = 250`, `third` unchanged). -/
theorem concrete_enabled_witness :
    let act := contract coreScope splScope sampleChain poolKey receiptKey srcKey dstKey
      [(0, 77)] [(0, 88)] 150
    let next : Chain := { sampleChain with
      accts := act.commit wrapScope sampleChain
      keysConsistent := commit_keysConsistent act wrapScope sampleChain }
    act.Enabled (fun _ _ => False) wrapScope sampleChain.acctOrEmpty ∧
    LedgerFunds next ∧ Protects thirdProg sampleChain next.accts ∧
    (next.accts poolKey).map (fun a => byteArrayReadU64 a.data 0) = some 77 ∧
    (next.accts receiptKey).map (fun a => byteArrayReadU64 a.data 0) = some 88 ∧
    (next.accts srcKey).map ChainAcct.splAmount = some 350 ∧
    (next.accts dstKey).map ChainAcct.splAmount = some 250 ∧
    next.accts thirdKey = some thirdAcct := by
  let act := contract coreScope splScope sampleChain poolKey receiptKey srcKey dstKey [(0, 77)] [(0, 88)] 150
  let next : Chain := { sampleChain with
    accts := act.commit wrapScope sampleChain
    keysConsistent := commit_keysConsistent act wrapScope sampleChain }
  have hPool : sampleChain.acctOrEmpty poolKey = poolAcct := by
    simp [Chain.acctOrEmpty, sampleChain, sampleAccts]
  have hRec : sampleChain.acctOrEmpty receiptKey = receiptAcct := by
    simp [Chain.acctOrEmpty, sampleChain, sampleAccts, show receiptKey ≠ poolKey by decide]
  have hSrc : sampleChain.acctOrEmpty srcKey = srcAcct := by
    simp [Chain.acctOrEmpty, sampleChain, sampleAccts, show srcKey ≠ poolKey by decide,
      show srcKey ≠ receiptKey by decide]
  have hDst : sampleChain.acctOrEmpty dstKey = dstAcct := by
    simp [Chain.acctOrEmpty, sampleChain, sampleAccts, show dstKey ≠ poolKey by decide,
      show dstKey ≠ receiptKey by decide, show dstKey ≠ srcKey by decide]
  have hLocal (k : Pubkey) (h1 : k ≠ poolKey) (h2 : k ≠ receiptKey) :
      (localPair poolKey receiptKey [(0, 77)] [(0, 88)]).apply sampleChain.acctOrEmpty k =
        sampleChain.acctOrEmpty k := by
    simp [localPair, words, apply, h1, h2]
  have hMidRec : (words poolKey [(0, 77)]).apply sampleChain.acctOrEmpty receiptKey = receiptAcct := by
    simp [words, apply, show receiptKey ≠ poolKey by decide, hRec]
  have hMidSrc : (localPair poolKey receiptKey [(0, 77)] [(0, 88)]).apply sampleChain.acctOrEmpty srcKey = srcAcct :=
    (hLocal srcKey (by decide) (by decide)).trans hSrc
  have hMidDst : (localPair poolKey receiptKey [(0, 77)] [(0, 88)]).apply sampleChain.acctOrEmpty dstKey = dstAcct :=
    (hLocal dstKey (by decide) (by decide)).trans hDst
  have hSrcAmt : srcAcct.splAmount = 500 := by
    simpa [srcAcct, ChainAcct.splAmount] using byteArrayReadU64_patch_u64 (ba := zeroBytes 165) (off := 64)
      (v := 500) (by rw [zeroBytes_size]
                     decide)
  have hDstAmt : dstAcct.splAmount = 100 := by
    simpa [dstAcct, ChainAcct.splAmount] using byteArrayReadU64_patch_u64 (ba := zeroBytes 165) (off := 64)
      (v := 100) (by rw [zeroBytes_size]
                     decide)
  have fitPool : Fits (sampleChain.acctOrEmpty poolKey).data.size [(0, 77)] := by
    intro f hf
    rw [List.mem_singleton.mp hf, hPool]
    simp [poolAcct, zeroBytes_size]
  have fitRec : Fits ((words poolKey [(0, 77)]).apply sampleChain.acctOrEmpty receiptKey).data.size [(0, 88)] := by
    intro f hf
    rw [List.mem_singleton.mp hf, hMidRec]
    simp [receiptAcct, zeroBytes_size]
  have en : act.Enabled (fun _ _ => False) wrapScope sampleChain.acctOrEmpty := by
    refine ⟨⟨words_enabled (by decide) (hPool ▸ rfl) fitPool,
      words_enabled (by decide) (hMidRec ▸ rfl) fitRec⟩,
      ⟨fun k hk => by
        simp only [coreScope, wrapScope, allMetas, metaIsWritable, List.any_cons, List.any_nil,
          Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk ⊢
        rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, trivial⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, trivial⟩))),
       fun _ hk => by cases hk⟩,
      ⟨fun k hk => hk, fun _ hk => by cases hk⟩,
      (splTransfer_enabled srcKey dstKey 150).mpr ?_⟩
    rw [hMidSrc, hMidDst, hSrcAmt, hDstAmt]
    exact ⟨by decide, by decide, by decide, by decide, rfl, by simp [srcAcct, zeroBytes_size],
      by decide, rfl, by simp [dstAcct, zeroBytes_size]⟩
  have out : act.Outcome (fun _ _ => False) wrapScope sampleChain true next.accts :=
    ⟨iff_of_true rfl en, rfl⟩
  have safeLocal : (localPair poolKey receiptKey [(0, 77)] [(0, 88)]).SplNativeSafe wrapScope
      sampleChain.acctOrEmpty :=
    .foreign ⟨words_foreign_of_ne _ _ (by decide), words_foreign_of_ne _ _ (by decide)⟩
  have nonNatS : ¬ NativeAccount ((localPair poolKey receiptKey [(0, 77)] [(0, 88)]).apply
      sampleChain.acctOrEmpty srcKey) := by
    rw [hMidSrc]
    exact fun nat => nonNat_zero ⟨srcKey, splTokenProgId, 2000, zeroBytes 165, false⟩ rfl
      ((native_iff_patch64 _ 500).mp nat)
  have nonNatD : ¬ NativeAccount ((localPair poolKey receiptKey [(0, 77)] [(0, 88)]).apply
      sampleChain.acctOrEmpty dstKey) := by
    rw [hMidDst]
    exact fun nat => nonNat_zero ⟨dstKey, splTokenProgId, 2000, zeroBytes 165, false⟩ rfl
      ((native_iff_patch64 _ 100).mp nat)
  have hFunds : LedgerFunds next :=
    out.ledger_of_splSafe (.seq safeLocal (.invoke (.invoke (splTransfer_splNativeSafe nonNatS nonNatD))))
      sample_funds
  have hProt : Protects thirdProg sampleChain next.accts :=
    out.protects_tree ⟨⟨words_foreign_of_ne _ _ (by decide), words_foreign_of_ne _ _ (by decide)⟩,
      splTransfer_foreign srcKey dstKey 150 (by decide)⟩ sample_funds
  have hPostPool : (next.accts poolKey).map (fun a => byteArrayReadU64 a.data 0) = some 77 := by
    have wr : metaIsWritable wrapScope.metas poolKey = true := by decide
    simp only [next, commit, wr, ↓reduceIte, act, contract, apply, splTransfer, localPair, words,
      show poolKey ≠ dstKey by decide, show poolKey ≠ srcKey by decide, show poolKey ≠ receiptKey by decide,
      hPool, poolAcct, beq_iff_eq, show (1000 : UInt64) ≠ 0 by decide, Option.map_some]
    exact congrArg some (byteArrayReadU64_patch_u64 (by rw [zeroBytes_size]
                                                        decide))
  have hPostRec : (next.accts receiptKey).map (fun a => byteArrayReadU64 a.data 0) = some 88 := by
    have wr : metaIsWritable wrapScope.metas receiptKey = true := by decide
    simp only [next, commit, wr, ↓reduceIte, act, contract, apply, splTransfer, localPair, words,
      show receiptKey ≠ dstKey by decide, show receiptKey ≠ srcKey by decide, show receiptKey ≠ poolKey by decide,
      hRec, receiptAcct, beq_iff_eq, show (1000 : UInt64) ≠ 0 by decide, Option.map_some]
    exact congrArg some (byteArrayReadU64_patch_u64 (by rw [zeroBytes_size]
                                                        decide))
  obtain ⟨hSrcAmtPost, hDstAmtPost⟩ := splTransfer_amounts
    (db := (localPair poolKey receiptKey [(0, 77)] [(0, 88)]).apply sampleChain.acctOrEmpty)
    (src := srcKey) (dst := dstKey) (amount := 150) (by decide)
    (by simp [hMidSrc, srcAcct, zeroBytes_size]) (by simp [hMidDst, dstAcct, zeroBytes_size])
  have hPostSrc : (next.accts srcKey).map ChainAcct.splAmount = some 350 := by
    have wr : metaIsWritable wrapScope.metas srcKey = true := by decide
    simp only [next, commit, wr, ↓reduceIte, act, contract, apply, beq_iff_eq]
    have hLam : ((splTransfer ((localPair poolKey receiptKey [(0, 77)] [(0, 88)]).apply sampleChain.acctOrEmpty)
        srcKey dstKey 150).apply ((localPair poolKey receiptKey [(0, 77)] [(0, 88)]).apply sampleChain.acctOrEmpty)
        srcKey).lamports = 2000 := by
      simp [splTransfer, apply, show srcKey ≠ dstKey by decide, hMidSrc, srcAcct]
    rw [hLam, ite_eq_right (by decide), Option.map_some, hSrcAmtPost, hMidSrc, hSrcAmt]
    rfl
  have hPostDst : (next.accts dstKey).map ChainAcct.splAmount = some 250 := by
    have wr : metaIsWritable wrapScope.metas dstKey = true := by decide
    simp only [next, commit, wr, ↓reduceIte, act, contract, apply, beq_iff_eq]
    have hLam : ((splTransfer ((localPair poolKey receiptKey [(0, 77)] [(0, 88)]).apply sampleChain.acctOrEmpty)
        srcKey dstKey 150).apply ((localPair poolKey receiptKey [(0, 77)] [(0, 88)]).apply sampleChain.acctOrEmpty)
        dstKey).lamports = 2000 := by
      simp [splTransfer, apply, show dstKey ≠ srcKey by decide, hMidDst, dstAcct]
    rw [hLam, ite_eq_right (by decide), Option.map_some, hDstAmtPost, hMidDst, hDstAmt]
    rfl
  have hKeep : next.accts thirdKey = some thirdAcct := by
    have hThird : sampleChain.acctOrEmpty thirdKey = thirdAcct := by
      simp [Chain.acctOrEmpty, sampleChain, sampleAccts, show thirdKey ≠ poolKey by decide,
        show thirdKey ≠ receiptKey by decide, show thirdKey ≠ srcKey by decide, show thirdKey ≠ dstKey by decide]
    simp [next, act, contract, commit, wrapScope, allMetas, metaIsWritable, apply, splTransfer,
      hLocal thirdKey (by decide) (by decide), hThird,
      show thirdKey ≠ srcKey by decide, show thirdKey ≠ dstKey by decide, thirdAcct]
  exact ⟨en, hFunds, hProt, hPostPool, hPostRec, hPostSrc, hPostDst, hKeep⟩

end TwoLevelCpiWitness

end LeanSVM.Verify.HandlerContract.Contract
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerContract.Contract."
