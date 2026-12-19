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

end LeanSVM.Verify.HandlerContract.Contract
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerContract.Contract."
