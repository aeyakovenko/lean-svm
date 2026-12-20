import LeanSVM.Token2022
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.Token2022Specs

open LeanSVM LeanSVM.Token2022 LeanSVM.Verify.SvmPeel
open LeanSVM.Token2022.ExtensionType

/-- TLV layout and search semantics, expressed solely in terms of input bytes.
    The accumulator keeps the first matching payload while the walk validates the suffix. -/
inductive TlvScan (s : SvmState) (ptr : Ptr) (selector : UInt32) :
    UInt64 → UInt64 → UInt64 → UInt64 → Prop where
  | empty : TlvScan s ptr selector 0 cursor found found
  | padding (zero : s.readU8 (ptr + cursor) = 0) : TlvScan s ptr selector 1 cursor found found
  | uninitialized (room : 2 ≤ remaining) (tag : s.readU16 (ptr + cursor) = Uninitialized) :
      TlvScan s ptr selector remaining cursor found found
  | entry (tag : ty = s.readU16 (ptr + cursor))
      (present : ty ≠ Uninitialized) (known : ty ≤ PermissionedBurn)
      (header : 4 ≤ remaining) (length : size = (s.readU16 (ptr + (cursor + 2))).toUInt64)
      (fits : size ≤ remaining - 4)
      (policy : selector = MINT_POLICY → isRejectedMintExtension ty = false)
      (kycPolicy : selector = KYC_MINT_POLICY → isRejectedKycMintExtension ty = false)
      (rest : TlvScan s ptr selector (remaining - 4 - size) (cursor + 4 + size)
        (if found = 0 ∧ selector = ty.toUInt32 then cursor + 4 else found) result) :
      TlvScan s ptr selector remaining cursor found result

/-- An initialized TLV entry at `payload`, reached by following preceding TLV lengths. -/
inductive ExtensionAt (s : SvmState) (ptr : Ptr) (target : UInt16) : UInt64 → UInt64 → UInt64 → Prop where
  | here (header : 4 ≤ remaining) (tag : s.readU16 (ptr + cursor) = target)
      (present : target ≠ Uninitialized) (fits : (s.readU16 (ptr + (cursor + 2))).toUInt64 ≤ remaining - 4) :
      ExtensionAt s ptr target remaining cursor (cursor + 4)
  | later (header : 4 ≤ remaining) (tag : s.readU16 (ptr + cursor) ≠ Uninitialized)
      (length : size = (s.readU16 (ptr + (cursor + 2))).toUInt64) (fits : size ≤ remaining - 4)
      (rest : ExtensionAt s ptr target (remaining - 4 - size) (cursor + 4 + size) payload) :
      ExtensionAt s ptr target remaining cursor payload

private theorem hasHeader {remaining : UInt64} (h : 4 ≤ remaining) :
    remaining ≠ 0 ∧ remaining ≠ 1 ∧ 2 ≤ remaining := by
  rw [UInt64.le_iff_toNat_le] at h
  refine ⟨fun he => ?_, fun he => ?_, UInt64.le_iff_toNat_le.mpr (Nat.le_trans (by decide) h)⟩
  · subst remaining
    exact (by decide : ¬ (4 : UInt64).toNat ≤ (0 : UInt64).toNat) h
  · subst remaining
    exact (by decide : ¬ (4 : UInt64).toNat ≤ (1 : UInt64).toNat) h

private theorem hasTag {remaining : UInt64} (h : 2 ≤ remaining) : remaining ≠ 0 ∧ remaining ≠ 1 := by
  constructor
  · intro hz
    subst remaining
    contradiction
  · intro hz
    subst remaining
    contradiction

private theorem hasTag_of_ne {remaining : UInt64} (h0 : remaining ≠ 0) (h1 : remaining ≠ 1) :
    2 ≤ remaining := by
  rw [UInt64.le_iff_toNat_le]
  have h0' : remaining.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
  have h1' : remaining.toNat ≠ 1 := fun h => h1 (UInt64.toNat_inj.mp h)
  change 2 ≤ remaining.toNat
  omega

private theorem scanExtensions_sound (ptr remaining cursor found : UInt64) (selector : UInt32)
    (s s' : SvmState) (result : UInt64)
    (h : scanExtensions ptr remaining cursor found selector s = .ok result s') :
    s' = s ∧ TlvScan s ptr selector remaining cursor found result := by
  rw [scanExtensions] at h
  by_cases h0 : remaining = 0
  · subst remaining
    change SolanaM.pure found s = .ok result s' at h
    cases h
    exact ⟨rfl, .empty⟩
  by_cases h1 : remaining = 1
  · simp only [beq_iff_eq, h1, ↓reduceIte] at h
    have h := bind_loadU8_ok h
    obtain ⟨zero, h⟩ := bind_require_ok h
    cases (pure_ok_iff ..).mp h with
    | intro he hs =>
      subst result
      subst s'
      subst remaining
      exact ⟨rfl, .padding (beq_iff_eq.mp zero)⟩
  simp only [beq_iff_eq, h0, h1, ↓reduceIte] at h
  have h := bind_loadU16_ok h
  by_cases tag : s.readU16 (ptr + cursor) = Uninitialized
  · simp only [tag, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨rfl, .uninitialized (hasTag_of_ne h0 h1) tag⟩
  simp only [tag, ↓reduceIte] at h
  obtain ⟨known, h⟩ := bind_require_ok h
  by_cases header : 4 ≤ remaining
  · simp only [header, ↓reduceDIte] at h
    have h := bind_loadU16_ok h
    let size := (s.readU16 (ptr + (cursor + 2))).toUInt64
    by_cases fits : size ≤ remaining - 4
    · change ((if _ : size ≤ remaining - 4 then _ else _ : SolanaM UInt64) s) = .ok result s' at h
      simp only [fits, ↓reduceDIte] at h
      obtain ⟨policy, h⟩ := bind_require_ok h
      have ⟨same, rest⟩ := scanExtensions_sound _ _ _ _ _ _ _ _ h
      refine ⟨same, .entry rfl tag (of_decide_eq_true known) header rfl fits ?_ ?_ ?_⟩
      · intro eq
        rw [eq] at policy
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true'] at policy
        exact policy.1.resolve_left (by decide)
      · intro eq
        rw [eq] at policy
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true'] at policy
        exact policy.2.resolve_left (by decide)
      · simpa only [Bool.and_eq_true, beq_iff_eq] using rest
    · change ((if _ : size ≤ remaining - 4 then _ else _ : SolanaM UInt64) s) = .ok result s' at h
      simp [fits, SolanaM.fail] at h
  · simp [header, SolanaM.fail] at h
termination_by remaining.toNat
decreasing_by
  rw [UInt64.toNat_sub_of_le _ _ fits, UInt64.toNat_sub_of_le _ _ header]
  have hRemaining := UInt64.le_iff_toNat_le.mp header
  have hFour : (4 : UInt64).toNat = 4 := rfl
  omega

private theorem scanExtensions_complete {s : SvmState} {ptr : Ptr} {selector : UInt32}
    {remaining cursor found result : UInt64}
    (h : TlvScan s ptr selector remaining cursor found result) :
    scanExtensions ptr remaining cursor found selector s = .ok result s := by
  induction h with
  | empty =>
      rw [scanExtensions]
      rfl
  | padding zero =>
      rw [scanExtensions]
      simp [bind, SolanaM.bind, loadU8, rawLoadU8, pure, SolanaM.pure, SolanaM.require, zero]
  | uninitialized room tag =>
      have ⟨h0, h1⟩ := hasTag room
      rw [scanExtensions]
      simp [h0, h1, bind, SolanaM.bind, loadU16, rawLoadU16, pure, SolanaM.pure, tag]
  | @entry ty cursor remaining size found result tag present known header length fits policy kycPolicy _ ih =>
      subst length
      subst tag
      have ⟨h0, h1, _⟩ := hasHeader header
      have hPolicy : selector ≠ MINT_POLICY ∨ isRejectedMintExtension (s.readU16 (ptr + cursor)) = false := by
        by_cases hSel : selector = MINT_POLICY
        · exact Or.inr (policy hSel)
        · exact Or.inl hSel
      have hKycPolicy :
          selector ≠ KYC_MINT_POLICY ∨ isRejectedKycMintExtension (s.readU16 (ptr + cursor)) = false := by
        by_cases hSel : selector = KYC_MINT_POLICY
        · exact Or.inr (kycPolicy hSel)
        · exact Or.inl hSel
      rw [scanExtensions]
      simpa [h0, h1, bind, SolanaM.bind, loadU16, rawLoadU16, SolanaM.require,
        SolanaM.pure, present, known, header, fits, hPolicy, hKycPolicy] using ih

/-- Exact success behavior, including the input state frame and full suffix validation. -/
theorem scanExtensions_ok_iff {s s' : SvmState} {ptr remaining cursor found result : UInt64}
    {selector : UInt32} :
    scanExtensions ptr remaining cursor found selector s = .ok result s' ↔
      s' = s ∧ TlvScan s ptr selector remaining cursor found result :=
  ⟨scanExtensions_sound _ _ _ _ _ _ _ _, fun ⟨rfl, h⟩ => scanExtensions_complete h⟩

private theorem scanAccountExtensions_ok_iff {ptr len result : UInt64} {selector : UInt32} {s s' : SvmState} :
    scanAccountExtensions ptr len selector s = .ok result s' ↔
      s' = s ∧ TLV_START_OFF ≤ len ∧ ptr ≤ ptr + len ∧
      TlvScan s ptr selector (len - TLV_START_OFF) TLV_START_OFF 0 result := by
  constructor
  · intro h
    unfold scanAccountExtensions at h
    obtain ⟨bounds, h⟩ := bind_require_ok h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
    have ⟨same, scan⟩ := scanExtensions_ok_iff.mp h
    exact ⟨same, bounds.1, bounds.2, scan⟩
  · rintro ⟨rfl, hLen, hPtr, hScan⟩
    have hTrue : (decide (TLV_START_OFF ≤ len) && decide (ptr ≤ ptr + len)) = true :=
      by simp [hLen, hPtr]
    simpa [scanAccountExtensions, bind, SolanaM.bind, SolanaM.require, SolanaM.pure, hTrue] using
      scanExtensions_complete hScan

/-- Success on a base-only account returns zero. Extended accounts determine the result
    by a bounded walk over the entire initialized TLV region. -/
theorem findExtensionOffset_ok_iff {ptr len result : UInt64} {target : UInt16} {s s' : SvmState} :
    findExtensionOffset ptr len target s = .ok result s' ↔
      s' = s ∧ ((len = BASE_MINT_SIZE ∨ len = BASE_ACCOUNT_SIZE) ∧ result = 0 ∨
        TLV_START_OFF ≤ len ∧ ptr ≤ ptr + len ∧
          TlvScan s ptr target.toUInt32 (len - TLV_START_OFF) TLV_START_OFF 0 result) := by
  unfold findExtensionOffset
  simp only [Bool.or_eq_true, beq_iff_eq]
  by_cases base : len = BASE_MINT_SIZE ∨ len = BASE_ACCOUNT_SIZE
  · have short : ¬ TLV_START_OFF ≤ len := by
      rcases base with rfl | rfl
      · decide
      · decide
    simp [base, short, and_comm]
  · simp [base, scanAccountExtensions_ok_iff]

instance (ptr len : UInt64) (target : UInt16) : PureOp (findExtensionOffset ptr len target) :=
  ⟨fun _ _ _ h => (findExtensionOffset_ok_iff.mp h).1⟩

/-- Read-only account-header facts established by both policy guards. -/
def HasAccountType (s : SvmState) (acc : AccountView) (expected : UInt8) (len : UInt64) : Prop :=
  s.readU8 acc = ABI.nonDupMarker ∧
  s.readU64 (AccountView.ownerPtr acc + 0) = CPI.TOKEN_2022_W0 ∧
  s.readU64 (AccountView.ownerPtr acc + 8) = CPI.TOKEN_2022_W1 ∧
  s.readU64 (AccountView.ownerPtr acc + 16) = CPI.TOKEN_2022_W2 ∧
  s.readU64 (AccountView.ownerPtr acc + 24) = CPI.TOKEN_2022_W3 ∧
  len = s.readU64 (acc + ABI.accDataLenOffset) ∧ TLV_START_OFF ≤ len ∧ len ≠ 355 ∧
  s.readU8 (AccountView.dataPtr acc + ACCOUNT_TYPE_OFF) = expected

private theorem keyIsToken2022_read (key : Ptr) (s : SvmState) :
    keyIsToken2022 key s = .ok
      (s.readU64 (key + 0) == CPI.TOKEN_2022_W0 && s.readU64 (key + 8) == CPI.TOKEN_2022_W1 &&
       s.readU64 (key + 16) == CPI.TOKEN_2022_W2 && s.readU64 (key + 24) == CPI.TOKEN_2022_W3) s := rfl

private instance (key : Ptr) : PureOp (keyIsToken2022 key) :=
  ⟨fun s _ _ h => by
    rw [keyIsToken2022_read] at h
    cases h
    rfl⟩

private theorem requireAccountType_sound {acc : AccountView} {expected : UInt8} {len : UInt64}
    {s s' : SvmState} (h : requireAccountType acc expected s = .ok len s') :
    s' = s ∧ HasAccountType s acc expected len := by
  unfold requireAccountType at h
  change (LeanSVM.requireNonDup acc Err.invalidAccountData >>= _) s = .ok len s' at h
  obtain ⟨_, hNonDup, h⟩ := bind_pureM_ok h
  have hNonDup := (requireNonDup_ok_iff acc Err.invalidAccountData s s).mp hNonDup
  obtain ⟨owner, hOwner, h⟩ := bind_pureM_ok h
  rw [keyIsToken2022_read] at hOwner
  cases hOwner
  obtain ⟨owner, h⟩ := bind_require_ok h
  have h := bind_dataLen_ok h
  obtain ⟨hBound, h⟩ := bind_require_ok h
  have h := bind_loadU8_ok h
  obtain ⟨hTy, h⟩ := bind_require_ok h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at owner
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hBound
  exact ⟨rfl, hNonDup.1, owner.1.1.1, owner.1.1.2, owner.1.2, owner.2, rfl, hBound.1, hBound.2,
    beq_iff_eq.mp hTy⟩

private instance (acc : AccountView) (ty : UInt8) : PureOp (requireAccountType acc ty) :=
  ⟨fun _ _ _ h => (requireAccountType_sound h).1⟩

/-- The mint guard validates the typed header and scans every initialized TLV under the policy. -/
theorem requireSafeMintTlv_spec {acc : AccountView} {s s' : SvmState}
    (h : requireSafeMintTlv acc s = .ok () s') :
    let len := s.readU64 (acc + ABI.accDataLenOffset)
    let ptr := AccountView.dataPtr acc
    s' = s ∧ HasAccountType s acc ACCT_TYPE_MINT len ∧ ptr ≤ ptr + len ∧
      ∃ result, TlvScan s ptr MINT_POLICY (len - TLV_START_OFF) TLV_START_OFF 0 result := by
  unfold requireSafeMintTlv at h
  obtain ⟨len, hType, h⟩ := bind_pureM_ok h
  have hType := (requireAccountType_sound hType).2
  obtain ⟨result, mid, hScan, hPure⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _, hBound, hScan⟩ := scanAccountExtensions_ok_iff.mp hScan
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hPure
  have hLen := hType.2.2.2.2.2.1
  subst len
  exact ⟨rfl, hType, hBound, result, hScan⟩

instance (acc : AccountView) : PureOp (requireSafeMintTlv acc) :=
  ⟨fun _ _ _ h => (requireSafeMintTlv_spec (by simpa using h)).1⟩

private theorem TlvScan.allowed_entry {s : SvmState} {ptr : Ptr} {selector : UInt32}
    {remaining cursor found result : UInt64}
    (h : TlvScan s ptr selector remaining cursor found result)
    {target : UInt16} {payload : UInt64} (atEntry : ExtensionAt s ptr target remaining cursor payload) :
    (selector = MINT_POLICY → isRejectedMintExtension target = false) ∧
    (selector = KYC_MINT_POLICY → isRejectedKycMintExtension target = false) := by
  induction atEntry generalizing found with
  | here header tag present _ =>
      have ⟨h0, h1, _⟩ := hasHeader header
      cases h with
      | empty => exact (h0 rfl).elim
      | padding => exact (h1 rfl).elim
      | uninitialized _ htag => exact (present (tag.symm.trans htag)).elim
      | entry htag _ _ _ _ _ checked checkedKyc _ =>
          refine ⟨fun hSel => ?_, fun hSel => ?_⟩
          · exact (htag.trans tag) ▸ checked hSel
          · exact (htag.trans tag) ▸ checkedKyc hSel
  | later header tag length _ _ ih =>
      have ⟨h0, h1, _⟩ := hasHeader header
      cases h with
      | empty => exact (h0 rfl).elim
      | padding => exact (h1 rfl).elim
      | uninitialized _ htag => exact (tag htag).elim
      | entry _ _ _ _ hLen _ _ _ rem =>
          cases length.trans hLen.symm
          exact ih rem

private theorem TlvScan.allowed {s : SvmState} {ptr : Ptr} {remaining cursor found result : UInt64}
    (h : TlvScan s ptr MINT_POLICY remaining cursor found result)
    {target : UInt16} {payload : UInt64} (atEntry : ExtensionAt s ptr target remaining cursor payload) :
    isRejectedMintExtension target = false :=
  (TlvScan.allowed_entry h atEntry).1 rfl

private theorem TlvScan.allowedKyc {s : SvmState} {ptr : Ptr} {remaining cursor found result : UInt64}
    (h : TlvScan s ptr KYC_MINT_POLICY remaining cursor found result)
    {target : UInt16} {payload : UInt64} (atEntry : ExtensionAt s ptr target remaining cursor payload) :
    isRejectedKycMintExtension target = false :=
  (TlvScan.allowed_entry h atEntry).2 rfl

/-- Any rejected extension at a reachable TLV entry prevents the mint guard from succeeding. -/
theorem requireSafeMintTlv_rejects {acc : AccountView} {s s' : SvmState} {target : UInt16} {payload : UInt64}
    (rejected : isRejectedMintExtension target = true)
    (entry : ExtensionAt s (AccountView.dataPtr acc) target
      (s.readU64 (acc + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) :
    requireSafeMintTlv acc s ≠ .ok () s' := by
  intro h
  obtain ⟨_, _, _, _, scan⟩ := requireSafeMintTlv_spec h
  exact Bool.noConfusion (rejected.symm.trans (scan.allowed entry))

private theorem TlvScan.found {s : SvmState} {ptr : Ptr} {target : UInt16}
    {remaining cursor found result : UInt64}
    (h : TlvScan s ptr target.toUInt32 remaining cursor found result) (nonzero : result ≠ 0) :
    found = result ∨ ExtensionAt s ptr target remaining cursor result := by
  induction h with
  | empty | padding | uninitialized => exact Or.inl rfl
  | @entry ty cursor remaining size found result tag present _ header length fits _ _ _ ih =>
      rcases ih nonzero with eq | rest
      · split at eq
        · next hMatch =>
          have ht : target = ty := UInt16.toNat_inj.mp (by
            have hn := congrArg UInt32.toNat hMatch.2
            simpa using hn)
          have hTag : s.readU16 (ptr + cursor) = target := tag.symm.trans ht.symm
          have hPresent : target ≠ Uninitialized := ht ▸ present
          exact Or.inr (eq ▸ .here header hTag hPresent (length ▸ fits))
        · exact Or.inl eq
      · exact Or.inr (.later header (tag ▸ present) length fits rest)

/-- A nonzero search result identifies a reachable, in-bounds entry of the requested type. -/
theorem findExtensionOffset_found {ptr len result : UInt64} {target : UInt16} {s s' : SvmState}
    (h : findExtensionOffset ptr len target s = .ok result s') (nonzero : result ≠ 0) :
    ExtensionAt s ptr target (len - TLV_START_OFF) TLV_START_OFF result := by
  rcases (findExtensionOffset_ok_iff.mp h).2 with ⟨_, zero⟩ | ⟨_, _, scan⟩
  · exact (nonzero zero).elim
  · exact (scan.found nonzero).resolve_left (Ne.symm nonzero)

/-- Successful hook execution requires a one-byte TransferHookAccount payload equal to one. -/
theorem requireTransferringFlag_spec {acc : AccountView} {s s' : SvmState}
    (h : requireTransferringFlag acc s = .ok () s') :
    let len := s.readU64 (acc + ABI.accDataLenOffset)
    let ptr := AccountView.dataPtr acc
    s' = s ∧ HasAccountType s acc ACCT_TYPE_ACCOUNT len ∧
      ∃ off, off ≠ 0 ∧ ExtensionAt s ptr TransferHookAccount (len - TLV_START_OFF) TLV_START_OFF off ∧
        s.readU16 (ptr + (off - 2)) = 1 ∧ s.readU8 (ptr + off) = 1 := by
  unfold requireTransferringFlag at h
  obtain ⟨len, hType, h⟩ := bind_pureM_ok h
  have hType := (requireAccountType_sound hType).2
  have hLen := hType.2.2.2.2.2.1
  subst len
  obtain ⟨off, hFind, h⟩ := bind_pureM_ok h
  have ⟨nonzero, h⟩ := bind_require_ok h
  have hOff : off ≠ 0 := by simpa using nonzero
  have hEntry := findExtensionOffset_found hFind hOff
  have h := bind_loadU16_ok h
  have ⟨hSize, h⟩ := bind_require_ok h
  have h := bind_loadU8_ok h
  obtain ⟨hFlag, rfl⟩ := (require_ok_iff ..).mp h
  exact ⟨rfl, hType, off, hOff, hEntry, beq_iff_eq.mp hSize, beq_iff_eq.mp hFlag⟩

instance (acc : AccountView) : PureOp (requireTransferringFlag acc) :=
  ⟨fun _ _ _ h => (requireTransferringFlag_spec (by simpa using h)).1⟩

/-! ### Program-ID pinning, KYC TLV policy, and cross-program collateral mint validation -/

private theorem keyIsSplToken_read (key : Ptr) (s : SvmState) :
    keyIsSplToken key s = .ok
      (s.readU64 (key + 0) == CPI.TOKEN_PROG_W0 && s.readU64 (key + 8) == CPI.TOKEN_PROG_W1 &&
       s.readU64 (key + 16) == CPI.TOKEN_PROG_W2 && s.readU64 (key + 24) == CPI.TOKEN_PROG_W3) s := rfl

private theorem pubkey_eq_words_iff (s : SvmState) (key : Ptr) (w0 w1 w2 w3 : UInt64) :
    (s.readU64 (key + 0) == w0 && s.readU64 (key + 8) == w1 &&
     s.readU64 (key + 16) == w2 && s.readU64 (key + 24) == w3) =
      decide (readPubkey s key = ⟨w0, w1, w2, w3⟩) := by
  apply Bool.eq_iff_iff.mpr
  unfold readPubkey
  rw [u64_add_0]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Pubkey.mk.injEq, and_assoc]

/-- Exact semantics of `keyIsSplToken`: pure read returning whether `key` equals `splTokenProgId`. -/
theorem keyIsSplToken_spec (key : Ptr) (b : Bool) (s s' : SvmState) :
    keyIsSplToken key s = .ok b s' ↔
      s' = s ∧ b = decide (readPubkey s key = splTokenProgId) := by
  rw [keyIsSplToken_read, pubkey_eq_words_iff]
  simp only [SvmStep.ok.injEq]
  exact ⟨fun ⟨hb, hs⟩ => ⟨hs.symm, hb.symm⟩, fun ⟨hs, hb⟩ => ⟨hb.symm, hs.symm⟩⟩

/-- Exact semantics of `keyIsToken2022`: pure read returning whether `key` equals `splToken2022ProgId`. -/
theorem keyIsToken2022_spec (key : Ptr) (b : Bool) (s s' : SvmState) :
    keyIsToken2022 key s = .ok b s' ↔
      s' = s ∧ b = decide (readPubkey s key = splToken2022ProgId) := by
  rw [keyIsToken2022_read, pubkey_eq_words_iff]
  simp only [SvmStep.ok.injEq]
  exact ⟨fun ⟨hb, hs⟩ => ⟨hs.symm, hb.symm⟩, fun ⟨hs, hb⟩ => ⟨hb.symm, hs.symm⟩⟩

instance (key : Ptr) : PureOp (keyIsSplToken key) :=
  ⟨fun s _ _ h => (keyIsSplToken_spec key _ s _).mp h |>.1⟩

/-- Exact semantics of `checkTokenOr2022ProgWithErr`: succeeds iff state is unchanged and `tokProg`'s key
    is canonical SPL Token (`splTokenProgId`) or canonical Token-2022 (`splToken2022ProgId`). -/
theorem checkTokenOr2022ProgWithErr_ok_iff (tokProg : AccountView) (err : UInt64) (s s' : SvmState) :
    checkTokenOr2022ProgWithErr tokProg err s = .ok () s' ↔
      s' = s ∧ (accKey s tokProg = splTokenProgId ∨ accKey s tokProg = splToken2022ProgId) := by
  unfold checkTokenOr2022ProgWithErr
  simp only [Bind.bind, SolanaM.bind, keyIsSplToken_read, keyIsToken2022_read, pubkey_eq_words_iff]
  rw [require_ok_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨h, hs⟩ => ⟨hs, h⟩, fun ⟨hs, h⟩ => ⟨h, hs⟩⟩

instance (tokProg : AccountView) (err : UInt64) : PureOp (checkTokenOr2022ProgWithErr tokProg err) :=
  ⟨fun _ _ _ h => (checkTokenOr2022ProgWithErr_ok_iff tokProg err _ _).mp h |>.1⟩

private theorem requireAccountType_complete {acc : AccountView} {expected : UInt8} {len : UInt64}
    {s : SvmState} (h : HasAccountType s acc expected len) :
    requireAccountType acc expected s = .ok len s := by
  rcases h with ⟨hND, hw0, hw1, hw2, hw3, rfl, h166, h355, hTy⟩
  unfold requireAccountType AccountView.requireNonDup
  simp only [Bind.bind, SolanaM.bind, rawLoadU8, SolanaM.require, hND, beq_self_eq_true, ↓reduceIte,
    keyIsToken2022_read, hw0, hw1, hw2, hw3, Bool.and_self, AccountView.dataLen, rawLoadU64,
    h166, decide_true, Bool.true_and, bne_iff_ne, ne_eq, h355, not_false_eq_true,
    loadU8, hTy, pure, SolanaM.pure]

private theorem requireAccountType_ok_iff {acc : AccountView} {expected : UInt8} {len : UInt64}
    {s s' : SvmState} :
    requireAccountType acc expected s = .ok len s' ↔
      s' = s ∧ HasAccountType s acc expected len :=
  ⟨requireAccountType_sound, fun ⟨rfl, h⟩ => requireAccountType_complete h⟩

/-- Exact success characterization of `requireKycMintTlv`. -/
theorem requireKycMintTlv_ok_iff {acc : AccountView} {s s' : SvmState} :
    requireKycMintTlv acc s = .ok () s' ↔
      let len := s.readU64 (acc + ABI.accDataLenOffset)
      let ptr := AccountView.dataPtr acc
      s' = s ∧ HasAccountType s acc ACCT_TYPE_MINT len ∧ ptr ≤ ptr + len ∧
        ∃ result, TlvScan s ptr KYC_MINT_POLICY (len - TLV_START_OFF) TLV_START_OFF 0 result := by
  constructor
  · intro h
    unfold requireKycMintTlv at h
    obtain ⟨len, hType, h⟩ := bind_pureM_ok h
    have hType := (requireAccountType_sound hType).2
    obtain ⟨result, mid, hScan, hPure⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, _, hBound, hScan⟩ := scanAccountExtensions_ok_iff.mp hScan
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hPure
    have hLen := hType.2.2.2.2.2.1
    subst len
    exact ⟨rfl, hType, hBound, result, hScan⟩
  · rintro ⟨rfl, hType, hBound, result, hScan⟩
    unfold requireKycMintTlv
    have h166 := hType.2.2.2.2.2.2.1
    have hTypeRun := requireAccountType_ok_iff.mpr ⟨rfl, hType⟩
    have hScanRun := scanAccountExtensions_ok_iff.mpr ⟨rfl, h166, hBound, hScan⟩
    simp only [Bind.bind, SolanaM.bind]
    rw [hTypeRun]
    dsimp only
    rw [hScanRun]
    rfl

/-- The KYC mint guard validates the typed header and scans every initialized TLV under
    `KYC_MINT_POLICY`, proving every reachable TLV entry has `isRejectedKycMintExtension ty = false`. -/
theorem requireKycMintTlv_spec {acc : AccountView} {s s' : SvmState}
    (h : requireKycMintTlv acc s = .ok () s') :
    let len := s.readU64 (acc + ABI.accDataLenOffset)
    let ptr := AccountView.dataPtr acc
    s' = s ∧ HasAccountType s acc ACCT_TYPE_MINT len ∧ ptr ≤ ptr + len ∧
      (∀ ty payload, ExtensionAt s ptr ty (len - TLV_START_OFF) TLV_START_OFF payload →
        isRejectedKycMintExtension ty = false) ∧
      ∃ result, TlvScan s ptr KYC_MINT_POLICY (len - TLV_START_OFF) TLV_START_OFF 0 result := by
  obtain ⟨rfl, hType, hBound, result, hScan⟩ := requireKycMintTlv_ok_iff.mp h
  exact ⟨rfl, hType, hBound, fun _ _ atEntry => hScan.allowedKyc atEntry, result, hScan⟩

instance (acc : AccountView) : PureOp (requireKycMintTlv acc) :=
  ⟨fun _ _ _ h => (requireKycMintTlv_spec (by simpa using h)).1⟩

/-- Any KYC-rejected extension at a reachable TLV entry prevents `requireKycMintTlv` from succeeding. -/
theorem requireKycMintTlv_rejects {acc : AccountView} {s s' : SvmState} {target : UInt16} {payload : UInt64}
    (rejected : isRejectedKycMintExtension target = true)
    (entry : ExtensionAt s (AccountView.dataPtr acc) target
      (s.readU64 (acc + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) :
    requireKycMintTlv acc s ≠ .ok () s' := by
  intro h
  obtain ⟨_, _, _, allowed, _⟩ := requireKycMintTlv_spec h
  exact Bool.noConfusion (rejected.symm.trans (allowed target payload entry))

/-- Every extension forbidden under the strict `MINT_POLICY` evaluates `isRejectedMintExtension` to `true`. -/
theorem isRejectedMintExtension_forbidden (ty : UInt16)
    (h : ty ∈ [TransferFeeConfig, PermanentDelegate, TransferHook, NonTransferable,
      InterestBearingConfig, Pausable, PermissionedBurn, ConfidentialTransferMint,
      ConfidentialTransferFeeConfig, DefaultAccountState, MintCloseAuthority,
      ConfidentialMintBurn, ScaledUiAmount]) :
    isRejectedMintExtension ty = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- `PermanentDelegate` (`ty = 12`) is unconditionally rejected under `KYC_MINT_POLICY`. -/
theorem isRejectedKycMintExtension_permanentDelegate :
    isRejectedKycMintExtension PermanentDelegate = true := rfl

/-- Every custody-, accounting-, and ABI-breaking extension forbidden under `KYC_MINT_POLICY`
    evaluates `isRejectedKycMintExtension` to `true`. -/
theorem isRejectedKycMintExtension_forbidden (ty : UInt16)
    (h : ty ∈ [TransferFeeConfig, PermanentDelegate, MintCloseAuthority, ConfidentialTransferMint,
      NonTransferable, InterestBearingConfig, TransferHook, ConfidentialTransferFeeConfig,
      ConfidentialMintBurn, ScaledUiAmount, Pausable, PermissionedBurn]) :
    isRejectedKycMintExtension ty = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- `KYC_MINT_POLICY` permits `DefaultAccountState` and metadata/group pointers
    (never `PermanentDelegate`). -/
theorem isRejectedKycMintExtension_allows_kyc_and_metadata (ty : UInt16)
    (h : ty ∈ [DefaultAccountState, MetadataPointer, TokenMetadata,
      GroupPointer, TokenGroup, GroupMemberPointer, TokenGroupMember]) :
    isRejectedKycMintExtension ty = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Any extension rejected by `KYC_MINT_POLICY` is also rejected by the strict `MINT_POLICY`. -/
theorem isRejectedMintExtension_of_kyc {ty : UInt16}
    (h : isRejectedKycMintExtension ty = true) : isRejectedMintExtension ty = true := by
  unfold isRejectedKycMintExtension at h
  unfold isRejectedMintExtension
  simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
  rcases h with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h4)))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h5))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h6)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h7))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h8)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h9))))
  · exact Or.inl (Or.inl (Or.inr h10))
  · exact Or.inl (Or.inr h11)
  · exact Or.inr h12

private theorem collateralMint_header_ok_iff (ptr : Ptr) (decimals : UInt8) (allowKyc : Bool)
    (uninitErr paramErr : UInt64) (s s' : SvmState) :
    (do
      SolanaM.require ((← loadU8 ptr 45) == 1) uninitErr
      SolanaM.require ((← loadU8 ptr 44) == decimals) paramErr
      if !allowKyc then
        SolanaM.require ((← loadU32 ptr 46) == 0) paramErr) s = .ok () s' ↔
      s' = s ∧ s.readU8 (ptr + 45) = 1 ∧ s.readU8 (ptr + 44) = decimals ∧
        (allowKyc = false → s.readU32 (ptr + 46) = 0) := by
  constructor
  · intro h
    have h := bind_loadU8_ok h
    obtain ⟨hInit, h⟩ := bind_require_ok h
    have h := bind_loadU8_ok h
    obtain ⟨hDec, h⟩ := bind_require_ok h
    by_cases hKyc : allowKyc = true
    · simp only [hKyc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
      exact ⟨rfl, beq_iff_eq.mp hInit, beq_iff_eq.mp hDec,
        fun hf => absurd (hf.symm.trans hKyc) (by decide)⟩
    · have hKycF : allowKyc = false := Bool.eq_false_iff.mpr hKyc
      simp only [hKycF, Bool.not_false, ↓reduceIte] at h
      have h := bind_loadU32_ok h
      obtain ⟨hFrz, rfl⟩ := (require_ok_iff ..).mp h
      exact ⟨rfl, beq_iff_eq.mp hInit, beq_iff_eq.mp hDec, fun _ => beq_iff_eq.mp hFrz⟩
  · rintro ⟨hs, hInit, hDec, hFrz⟩
    subst s'
    simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8, loadU32,
      SolanaM.require, pure, SolanaM.pure, beq_iff_eq, hInit, hDec, ↓reduceIte]
    by_cases hKyc : allowKyc = true
    · simp only [hKyc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    · have hKycF : allowKyc = false := Bool.eq_false_iff.mpr hKyc
      simp only [hKycF, Bool.not_false, ↓reduceIte, SolanaM.bind, rawLoadU32,
        hFrz hKycF, SolanaM.pure]

private instance (ptr len : UInt64) (sel : UInt32) :
    PureOp (scanAccountExtensions ptr len sel) :=
  ⟨fun _ _ _ h => (scanAccountExtensions_ok_iff.mp h).1⟩

/-- Exact success characterization (soundness and completeness) of `requireCollateralMint`. -/
theorem requireCollateralMint_ok_iff {mint tokProg : AccountView} {decimals : UInt8}
    {allowKyc : Bool} {ownerErr lenErr uninitErr paramErr : UInt64} {s s' : SvmState} :
    requireCollateralMint mint tokProg decimals allowKyc ownerErr lenErr uninitErr paramErr s = .ok () s' ↔
      let ptr := AccountView.dataPtr mint
      let len := s.readU64 (mint + ABI.accDataLenOffset)
      s' = s ∧
      accOwner s mint = accKey s tokProg ∧
      s.readU8 (ptr + 45) = 1 ∧
      s.readU8 (ptr + 44) = decimals ∧
      (allowKyc = false → s.readU32 (ptr + 46) = 0) ∧
      (len = BASE_MINT_SIZE ∨
        (accKey s tokProg = splToken2022ProgId ∧
         TLV_START_OFF ≤ len ∧ len ≠ 355 ∧ ptr ≤ ptr + len ∧
         s.readU8 (ptr + ACCOUNT_TYPE_OFF) = ACCT_TYPE_MINT ∧
         ∃ result, TlvScan s ptr (if allowKyc then KYC_MINT_POLICY else MINT_POLICY)
           (len - TLV_START_OFF) TLV_START_OFF 0 result)) := by
  constructor
  · intro h
    unfold requireCollateralMint at h
    have h := bind_pubkeyEq_ok h
    obtain ⟨hOwn, h⟩ := bind_require_ok h
    have h := bind_dataLen_ok h
    simp only [decide_eq_true_eq] at hOwn
    by_cases hBase : s.readU64 (mint + ABI.accDataLenOffset) = BASE_MINT_SIZE
    · simp only [beq_iff_eq, hBase, ↓reduceIte] at h
      obtain ⟨rfl, hInit, hDec, hFrz⟩ := (collateralMint_header_ok_iff ..).mp h
      exact ⟨rfl, hOwn, hInit, hDec, hFrz, Or.inl hBase⟩
    · simp only [beq_iff_eq, hBase, ↓reduceIte] at h
      obtain ⟨is22, h22, h⟩ := bind_pureM_ok h
      rw [keyIsToken2022_spec] at h22
      obtain ⟨_, rfl⟩ := h22
      obtain ⟨h22, h⟩ := bind_require_ok h
      obtain ⟨hBound, h⟩ := bind_require_ok h
      have h := bind_loadU8_ok h
      obtain ⟨hTy, h⟩ := bind_require_ok h
      obtain ⟨result, hScan, h⟩ := bind_pureM_ok h
      obtain ⟨_, h166, hPtr, hScan⟩ := scanAccountExtensions_ok_iff.mp hScan
      obtain ⟨rfl, hInit, hDec, hFrz⟩ := (collateralMint_header_ok_iff ..).mp h
      simp only [decide_eq_true_eq] at h22
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hBound
      exact ⟨rfl, hOwn, hInit, hDec, hFrz,
        Or.inr ⟨h22, h166, hBound.2, hPtr, beq_iff_eq.mp hTy, result, hScan⟩⟩
  · rintro ⟨hs, hOwn, hInit, hDec, hFrz, hBody⟩
    subst s'
    unfold requireCollateralMint
    have hOwnRun : pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokProg) s = .ok true s := by
      apply (pubkeyEq_ok_iff ..).mpr
      exact ⟨by simpa [accOwner, accKey] using hOwn, rfl⟩
    have hHdr := (collateralMint_header_ok_iff (AccountView.dataPtr mint) decimals allowKyc
      uninitErr paramErr s s).mpr ⟨rfl, hInit, hDec, hFrz⟩
    simp only [Bind.bind, SolanaM.bind]
    rw [hOwnRun]
    dsimp only
    simp only [SolanaM.require, ↓reduceIte, SolanaM.pure, AccountView.dataLen, rawLoadU64]
    rcases hBody with hBase | ⟨h22, h166, h355, hPtr, hTy, result, hScan⟩
    · have hBaseB : (s.readU64 (mint + ABI.accDataLenOffset) == BASE_MINT_SIZE) = true :=
        beq_iff_eq.mpr hBase
      simp only [hBaseB, ↓reduceIte]
      exact hHdr
    · have hNe : s.readU64 (mint + ABI.accDataLenOffset) ≠ BASE_MINT_SIZE := by
        intro he
        rw [he] at h166
        exact absurd h166 (by decide)
      have hNeB : (s.readU64 (mint + ABI.accDataLenOffset) == BASE_MINT_SIZE) = false :=
        beq_false_of_ne hNe
      have h22Run : keyIsToken2022 (AccountView.keyPtr tokProg) s = .ok true s := by
        apply (keyIsToken2022_spec ..).mpr
        exact ⟨rfl, by simpa [accKey] using h22⟩
      have hBound : (decide (TLV_START_OFF ≤ s.readU64 (mint + ABI.accDataLenOffset)) &&
          s.readU64 (mint + ABI.accDataLenOffset) != 355) = true := by
        simp [h166, h355]
      have hTyB : (s.readU8 (AccountView.dataPtr mint + ACCOUNT_TYPE_OFF) == ACCT_TYPE_MINT) = true :=
        beq_iff_eq.mpr hTy
      have hScanRun := scanAccountExtensions_ok_iff.mpr ⟨rfl, h166, hPtr, hScan⟩
      simp only [hNeB, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, h22Run, hBound,
        loadU8, rawLoadU8, hTyB, SolanaM.pure, hScanRun]
      exact hHdr

/-- Soundness of `requireCollateralMint`: success preserves state, pins `mint.owner = tokProg.key`,
    validates the base 82-byte mint header (`is_initialized`, `decimals`, and `freeze_authority = None`
    when `allowKyc = false`), and validates either an 82-byte base mint or an extended Token-2022 mint
    whose every reachable TLV extension satisfies the strict (`MINT_POLICY`) or KYC (`KYC_MINT_POLICY`)
    policy. -/
theorem requireCollateralMint_sound {mint tokProg : AccountView} {decimals : UInt8}
    {allowKyc : Bool} {ownerErr lenErr uninitErr paramErr : UInt64} {s s' : SvmState}
    (h : requireCollateralMint mint tokProg decimals allowKyc ownerErr lenErr uninitErr paramErr s = .ok () s') :
    let ptr := AccountView.dataPtr mint
    let len := s.readU64 (mint + ABI.accDataLenOffset)
    s' = s ∧
    accOwner s mint = accKey s tokProg ∧
    s.readU8 (ptr + 45) = 1 ∧
    s.readU8 (ptr + 44) = decimals ∧
    (allowKyc = false → s.readU32 (ptr + 46) = 0) ∧
    (len = BASE_MINT_SIZE ∨
      (accKey s tokProg = splToken2022ProgId ∧
       TLV_START_OFF ≤ len ∧ len ≠ 355 ∧ ptr ≤ ptr + len ∧
       s.readU8 (ptr + ACCOUNT_TYPE_OFF) = ACCT_TYPE_MINT ∧
       (∀ ty payload, ExtensionAt s ptr ty (len - TLV_START_OFF) TLV_START_OFF payload →
         if allowKyc then isRejectedKycMintExtension ty = false
         else isRejectedMintExtension ty = false) ∧
       ∃ result, TlvScan s ptr (if allowKyc then KYC_MINT_POLICY else MINT_POLICY)
         (len - TLV_START_OFF) TLV_START_OFF 0 result)) := by
  obtain ⟨rfl, hOwn, hInit, hDec, hFrz, hBody⟩ := requireCollateralMint_ok_iff.mp h
  refine ⟨rfl, hOwn, hInit, hDec, hFrz, ?_⟩
  rcases hBody with hBase | ⟨h22, h166, h355, hPtr, hTy, result, hScan⟩
  · exact Or.inl hBase
  · refine Or.inr ⟨h22, h166, h355, hPtr, hTy, fun ty payload atEntry => ?_, result, hScan⟩
    cases allowKyc
    · exact hScan.allowed atEntry
    · exact hScan.allowedKyc atEntry

instance (mint tokProg : AccountView) (decimals : UInt8) (allowKyc : Bool)
    (ownerErr lenErr uninitErr paramErr : UInt64) :
    PureOp (requireCollateralMint mint tokProg decimals allowKyc ownerErr lenErr uninitErr paramErr) :=
  ⟨fun _ _ _ h => (requireCollateralMint_sound (by simpa using h)).1⟩

/-- Any extended mint (`dataLen ≠ 82`) containing one of the 11 accounting- or ABI-breaking
    extensions is rejected by `requireCollateralMint` even when `allowKyc = true`. -/
theorem requireCollateralMint_rejects_accounting_extensions
    {mint tokProg : AccountView} {decimals : UInt8} {allowKyc : Bool}
    {ownerErr lenErr uninitErr paramErr : UInt64} {s s' : SvmState}
    {ty : UInt16} {payload : UInt64}
    (hLong : s.readU64 (mint + ABI.accDataLenOffset) ≠ BASE_MINT_SIZE)
    (hTy : ty ∈ [TransferFeeConfig, TransferHook, Pausable, ScaledUiAmount,
      InterestBearingConfig, NonTransferable, ConfidentialTransferMint,
      ConfidentialTransferFeeConfig, ConfidentialMintBurn, MintCloseAuthority,
      PermissionedBurn])
    (hExt : ExtensionAt s (AccountView.dataPtr mint) ty
      (s.readU64 (mint + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) :
    requireCollateralMint mint tokProg decimals allowKyc
      ownerErr lenErr uninitErr paramErr s ≠ .ok () s' := by
  intro h
  obtain ⟨_, _, _, _, _, hBody⟩ := requireCollateralMint_sound h
  rcases hBody with hBase | ⟨_, _, _, _, _, hAllowed, _⟩
  · exact hLong hBase
  · have hKycRej : isRejectedKycMintExtension ty = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hTy
      rcases hTy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
    have hRes := hAllowed ty payload hExt
    cases allowKyc
    · exact Bool.noConfusion ((isRejectedMintExtension_of_kyc hKycRej).symm.trans hRes)
    · exact Bool.noConfusion (hKycRej.symm.trans hRes)

/-- Any extended mint (`dataLen ≠ 82`) containing `PermanentDelegate` (`ty = 12`) is rejected by
    `requireCollateralMint` unconditionally (for BOTH `allowKyc = false` and `allowKyc = true`). -/
theorem requireCollateralMint_rejects_permanentDelegate
    {mint tokProg : AccountView} {decimals : UInt8} {allowKyc : Bool}
    {ownerErr lenErr uninitErr paramErr : UInt64} {s s' : SvmState}
    {payload : UInt64}
    (hLong : s.readU64 (mint + ABI.accDataLenOffset) ≠ BASE_MINT_SIZE)
    (hExt : ExtensionAt s (AccountView.dataPtr mint) PermanentDelegate
      (s.readU64 (mint + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) :
    requireCollateralMint mint tokProg decimals allowKyc
      ownerErr lenErr uninitErr paramErr s ≠ .ok () s' := by
  intro h
  obtain ⟨_, _, _, _, _, hBody⟩ := requireCollateralMint_sound h
  rcases hBody with hBase | ⟨_, _, _, _, _, hAllowed, _⟩
  · exact hLong hBase
  · have hRes := hAllowed PermanentDelegate payload hExt
    have hKycRej : isRejectedKycMintExtension PermanentDelegate = true := rfl
    cases allowKyc
    · exact Bool.noConfusion ((isRejectedMintExtension_of_kyc hKycRej).symm.trans hRes)
    · exact Bool.noConfusion (hKycRej.symm.trans hRes)

/-- `PermanentDelegate` (`ty = 12`) unconditionally prevents `requireKycMintTlv` from succeeding. -/
theorem requireKycMintTlv_rejects_permanentDelegate
    {acc : AccountView} {s s' : SvmState} {payload : UInt64}
    (hExt : ExtensionAt s (AccountView.dataPtr acc) PermanentDelegate
      (s.readU64 (acc + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) :
    requireKycMintTlv acc s ≠ .ok () s' :=
  requireKycMintTlv_rejects isRejectedKycMintExtension_permanentDelegate hExt

/-- All 13 forbidden extensions prevent `requireSafeMintTlv` from succeeding. -/
theorem requireSafeMintTlv_rejects_all_forbidden
    {acc : AccountView} {s s' : SvmState} {ty : UInt16} {payload : UInt64}
    (hTy : ty ∈ [TransferFeeConfig, PermanentDelegate, TransferHook, NonTransferable,
      InterestBearingConfig, Pausable, PermissionedBurn, ConfidentialTransferMint,
      ConfidentialTransferFeeConfig, DefaultAccountState, MintCloseAuthority,
      ConfidentialMintBurn, ScaledUiAmount])
    (hExt : ExtensionAt s (AccountView.dataPtr acc) ty
      (s.readU64 (acc + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) :
    requireSafeMintTlv acc s ≠ .ok () s' :=
  requireSafeMintTlv_rejects (isRejectedMintExtension_forbidden ty hTy) hExt

/-- All 11 accounting- and ABI-breaking extensions prevent `requireKycMintTlv` from succeeding. -/
theorem requireKycMintTlv_rejects_accounting_extensions
    {acc : AccountView} {s s' : SvmState} {ty : UInt16} {payload : UInt64}
    (hTy : ty ∈ [TransferFeeConfig, MintCloseAuthority, ConfidentialTransferMint,
      NonTransferable, InterestBearingConfig, TransferHook, ConfidentialTransferFeeConfig,
      ConfidentialMintBurn, ScaledUiAmount, Pausable, PermissionedBurn])
    (hExt : ExtensionAt s (AccountView.dataPtr acc) ty
      (s.readU64 (acc + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) :
    requireKycMintTlv acc s ≠ .ok () s' := by
  have hRej : isRejectedKycMintExtension ty = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hTy
    rcases hTy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  exact requireKycMintTlv_rejects hRej hExt

/-- Any valid 82-byte base mint (legacy SPL Token or base Token-2022) passes `requireCollateralMint`. -/
theorem requireCollateralMint_accepts_base82
    {mint tokProg : AccountView} {decimals : UInt8} {allowKyc : Bool}
    {ownerErr lenErr uninitErr paramErr : UInt64} {s : SvmState}
    (hOwner : accOwner s mint = accKey s tokProg)
    (hLen : s.readU64 (mint + ABI.accDataLenOffset) = BASE_MINT_SIZE)
    (hInit : s.readU8 (AccountView.dataPtr mint + 45) = 1)
    (hDec : s.readU8 (AccountView.dataPtr mint + 44) = decimals)
    (hFreeze : allowKyc = false → s.readU32 (AccountView.dataPtr mint + 46) = 0) :
    requireCollateralMint mint tokProg decimals allowKyc
      ownerErr lenErr uninitErr paramErr s = .ok () s :=
  requireCollateralMint_ok_iff.mpr ⟨rfl, hOwner, hInit, hDec, hFreeze, Or.inl hLen⟩

private theorem tlvScan_single_kyc_entry {s : SvmState} {ptr : Ptr} {ty size : UInt16}
    (hTy : ty ∈ [DefaultAccountState, MetadataPointer, TokenMetadata])
    (hTag : s.readU16 (ptr + TLV_START_OFF) = ty)
    (hLen : s.readU16 (ptr + (TLV_START_OFF + 2)) = size) :
    TlvScan s ptr KYC_MINT_POLICY (4 + size.toUInt64) TLV_START_OFF 0 0 := by
  have hNe : ty ≠ Uninitialized := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hTy
    rcases hTy with rfl | rfl | rfl
    · decide
    · decide
    · decide
  have hKnown : ty ≤ PermissionedBurn := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hTy
    rcases hTy with rfl | rfl | rfl
    · decide
    · decide
    · decide
  have hKyc : isRejectedKycMintExtension ty = false := by
    apply isRejectedKycMintExtension_allows_kyc_and_metadata ty
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hTy ⊢
    rcases hTy with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hHeader : (4 : UInt64) ≤ 4 + size.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]
    have hSize := size.toNat_lt
    have hUInt : (size.toUInt64).toNat = size.toNat := by simp
    have h4 : (4 : UInt64).toNat = 4 := rfl
    rw [hUInt, h4, Nat.mod_eq_of_lt (by omega)]
    omega
  have hFits : size.toUInt64 ≤ (4 + size.toUInt64) - 4 := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ hHeader, UInt64.toNat_add]
    have hSize := size.toNat_lt
    have hUInt : (size.toUInt64).toNat = size.toNat := by simp
    have h4 : (4 : UInt64).toNat = 4 := rfl
    rw [hUInt, h4, Nat.mod_eq_of_lt (by omega)]
    omega
  have hRem0 : (4 + size.toUInt64) - 4 - size.toUInt64 = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ hFits, UInt64.toNat_sub_of_le _ _ hHeader, UInt64.toNat_add]
    have hSize := size.toNat_lt
    have hUInt : (size.toUInt64).toNat = size.toNat := by simp
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [hUInt, h4, h0, Nat.mod_eq_of_lt (by omega)]
    omega
  have hFound0 : (if (0 : UInt64) = 0 ∧ KYC_MINT_POLICY = ty.toUInt32 then TLV_START_OFF + 4 else 0) = 0 := by
    have hNeSel : KYC_MINT_POLICY ≠ ty.toUInt32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hTy
      rcases hTy with rfl | rfl | rfl
      · decide
      · decide
      · decide
    simp [hNeSel]
  refine .entry hTag.symm hNe hKnown hHeader (by rw [hLen]) hFits
    (fun hSel => absurd hSel (by decide)) (fun _ => hKyc) ?_
  rw [hRem0, hFound0]
  exact .empty

private theorem tlv_len_sub_eq (size : UInt16) :
    (TLV_START_OFF + 4 + size.toUInt64) - TLV_START_OFF = 4 + size.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have hSize := size.toNat_lt
  have hUInt : (size.toUInt64).toNat = size.toNat := by simp
  have h166 : TLV_START_OFF.toNat = 166 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hLe : TLV_START_OFF ≤ TLV_START_OFF + 4 + size.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_add]
    rw [hUInt, h166, h4]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [UInt64.toNat_sub_of_le _ _ hLe, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add]
  rw [hUInt, h166, h4, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem tlv_len_ge (size : UInt16) : TLV_START_OFF ≤ TLV_START_OFF + 4 + size.toUInt64 := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_add]
  have hSize := size.toNat_lt
  have hUInt : (size.toUInt64).toNat = size.toNat := by simp
  have h166 : TLV_START_OFF.toNat = 166 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  rw [hUInt, h166, h4, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Single-entry completeness for KYC/metadata Token-2022 mints: an extended Token-2022 mint
    carrying one TLV entry of `DefaultAccountState`, `MetadataPointer`, or `TokenMetadata` passes
    `requireKycMintTlv` cleanly (multi-extension completeness follows from
    `requireKycMintTlv_ok_iff` via `TlvScan`). -/
theorem requireKycMintTlv_accepts_kyc_extension
    {acc : AccountView} {s : SvmState} {ty size : UInt16}
    (hNonDup : s.readU8 acc = ABI.nonDupMarker)
    (hOwner : accOwner s acc = splToken2022ProgId)
    (hLen : s.readU64 (acc + ABI.accDataLenOffset) = TLV_START_OFF + 4 + size.toUInt64)
    (hNe355 : size ≠ 185)
    (hPtr : AccountView.dataPtr acc ≤ AccountView.dataPtr acc + s.readU64 (acc + ABI.accDataLenOffset))
    (hAcctTy : s.readU8 (AccountView.dataPtr acc + ACCOUNT_TYPE_OFF) = ACCT_TYPE_MINT)
    (hTy : ty ∈ [DefaultAccountState, MetadataPointer, TokenMetadata])
    (hTag : s.readU16 (AccountView.dataPtr acc + TLV_START_OFF) = ty)
    (hTlvLen : s.readU16 (AccountView.dataPtr acc + (TLV_START_OFF + 2)) = size) :
    requireKycMintTlv acc s = .ok () s := by
  have h355 : s.readU64 (acc + ABI.accDataLenOffset) ≠ 355 := by
    rw [hLen]
    intro he
    apply hNe355
    apply UInt16.toNat_inj.mp
    have hNat := congrArg UInt64.toNat he
    have hSize := size.toNat_lt
    have hUInt : (size.toUInt64).toNat = size.toNat := by simp
    have h166 : TLV_START_OFF.toNat = 166 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h355n : (355 : UInt64).toNat = 355 := rfl
    have h185 : (185 : UInt16).toNat = 185 := rfl
    have hNe185 : size.toNat ≠ 185 := fun h => hNe355 (UInt16.toNat_inj.mp (h.trans h185.symm))
    rw [UInt64.toNat_add, UInt64.toNat_add, hUInt, h166, h4, h355n,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hNat
    omega
  have hWords :
      s.readU64 (AccountView.ownerPtr acc + 0) = CPI.TOKEN_2022_W0 ∧
      s.readU64 (AccountView.ownerPtr acc + 8) = CPI.TOKEN_2022_W1 ∧
      s.readU64 (AccountView.ownerPtr acc + 16) = CPI.TOKEN_2022_W2 ∧
      s.readU64 (AccountView.ownerPtr acc + 24) = CPI.TOKEN_2022_W3 := by
    unfold accOwner readPubkey splToken2022ProgId at hOwner
    rw [u64_add_0]
    simp only [Pubkey.mk.injEq] at hOwner
    exact hOwner
  have hScan : TlvScan s (AccountView.dataPtr acc) KYC_MINT_POLICY
      (s.readU64 (acc + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF 0 0 := by
    rw [hLen, tlv_len_sub_eq]
    exact tlvScan_single_kyc_entry hTy hTag hTlvLen
  exact requireKycMintTlv_ok_iff.mpr
    ⟨rfl, ⟨hNonDup, hWords.1, hWords.2.1, hWords.2.2.1, hWords.2.2.2, rfl, hLen ▸ tlv_len_ge size, h355, hAcctTy⟩,
      hPtr, 0, hScan⟩

/-- Single-entry completeness for KYC/metadata collateral mints: an extended Token-2022 mint
    carrying one TLV entry of `DefaultAccountState`, `MetadataPointer`, or `TokenMetadata` passes
    `requireCollateralMint` when `allowKyc = true` (even with nonzero `freeze_authority`, while
    `PermanentDelegate` is always rejected). Multi-extension completeness follows from
    `requireCollateralMint_ok_iff`. -/
theorem requireCollateralMint_accepts_kyc_extension
    {mint tokProg : AccountView} {decimals : UInt8}
    {ownerErr lenErr uninitErr paramErr : UInt64} {s : SvmState} {ty size : UInt16}
    (hOwner : accOwner s mint = accKey s tokProg)
    (hTok22 : accKey s tokProg = splToken2022ProgId)
    (hLen : s.readU64 (mint + ABI.accDataLenOffset) = TLV_START_OFF + 4 + size.toUInt64)
    (hNe355 : size ≠ 185)
    (hPtr : AccountView.dataPtr mint ≤ AccountView.dataPtr mint + s.readU64 (mint + ABI.accDataLenOffset))
    (hAcctTy : s.readU8 (AccountView.dataPtr mint + ACCOUNT_TYPE_OFF) = ACCT_TYPE_MINT)
    (hInit : s.readU8 (AccountView.dataPtr mint + 45) = 1)
    (hDec : s.readU8 (AccountView.dataPtr mint + 44) = decimals)
    (hTy : ty ∈ [DefaultAccountState, MetadataPointer, TokenMetadata])
    (hTag : s.readU16 (AccountView.dataPtr mint + TLV_START_OFF) = ty)
    (hTlvLen : s.readU16 (AccountView.dataPtr mint + (TLV_START_OFF + 2)) = size) :
    requireCollateralMint mint tokProg decimals true
      ownerErr lenErr uninitErr paramErr s = .ok () s := by
  have h355 : s.readU64 (mint + ABI.accDataLenOffset) ≠ 355 := by
    rw [hLen]
    intro he
    apply hNe355
    apply UInt16.toNat_inj.mp
    have hNat := congrArg UInt64.toNat he
    have hSize := size.toNat_lt
    have hUInt : (size.toUInt64).toNat = size.toNat := by simp
    have h166 : TLV_START_OFF.toNat = 166 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h355n : (355 : UInt64).toNat = 355 := rfl
    have h185 : (185 : UInt16).toNat = 185 := rfl
    have hNe185 : size.toNat ≠ 185 := fun h => hNe355 (UInt16.toNat_inj.mp (h.trans h185.symm))
    rw [UInt64.toNat_add, UInt64.toNat_add, hUInt, h166, h4, h355n,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hNat
    omega
  have hScan : TlvScan s (AccountView.dataPtr mint) KYC_MINT_POLICY
      (s.readU64 (mint + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF 0 0 := by
    rw [hLen, tlv_len_sub_eq]
    exact tlvScan_single_kyc_entry hTy hTag hTlvLen
  exact requireCollateralMint_ok_iff.mpr
    ⟨rfl, hOwner, hInit, hDec, fun hf => absurd hf (by decide),
      Or.inr ⟨hTok22, hLen ▸ tlv_len_ge size, h355, hPtr, hAcctTy, 0, hScan⟩⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.Token2022Specs.")

end LeanSVM.Verify.Token2022Specs
