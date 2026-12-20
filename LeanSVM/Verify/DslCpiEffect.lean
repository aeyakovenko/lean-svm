import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.Token2022Specs
import LeanSVM.Verify.CpiChainStepAuto

/-! First-class declarative `CpiEffect` combinator and Token-2022 170B+ ATA + mint TLV guards over
`VerifiedCpiHandler2` / `Query.CpiUpdate2`. Unconditionally rejects `PermanentDelegate` (type 12) even
with `allowKyc = true`, pins `calleeProg` in runtime + model, and reflects `allowKyc` in the model. -/
set_option autoImplicit false
namespace LeanSVM.Verify.DslCpiEffect
open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType LeanSVM.Verify LeanSVM.Verify.Query
  LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
  LeanSVM.Verify.Token2022Specs LeanSVM.Verify.SvmPeel LeanSVM.Verify.ConstructiveChainAuto
  LeanSVM.Verify.TxForward TxCommitFrame LeanSVM.Verify.CpiInvokeAuto CpiCommitAuto CpiSlotEffect CpiCallerTransport
open LeanSVM.AccountView (dataPtr)

/-! ### 1. Token-2022 165B / 170B+ ATA Guard, Mint Policy (No PermanentDelegate), & Key Pinning -/
abbrev TOKEN2022_ATA_SIZE : UInt64 := 170
@[inline] def requirePubkeyEq (acc : AccountView) (expected : Pubkey)
    (err : UInt64 := Err.incorrectProgramId) : SolanaM Unit := do
  let key := AccountView.keyPtr acc
  let w0 ← loadU64 key 0
  let w1 ← loadU64 key 8
  let w2 ← loadU64 key 16
  let w3 ← loadU64 key 24
  SolanaM.require (w0 == expected.w0 && w1 == expected.w1 && w2 == expected.w2 && w3 == expected.w3) err
theorem requirePubkeyEq_ok_iff {acc : AccountView} {expected : Pubkey} {err : UInt64} {s s' : SvmState} :
    requirePubkeyEq acc expected err s = .ok () s' ↔ s' = s ∧ accKey s acc = expected := by
  unfold requirePubkeyEq accKey readPubkey
  cases expected with
  | mk _ _ _ _ =>
    simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, u64_add_0, SolanaM.require,
      Bool.and_eq_true, beq_iff_eq, Pubkey.mk.injEq]
    constructor
    · intro h
      split at h
      · next hEq =>
        cases h
        exact ⟨rfl, hEq.1.1.1, hEq.1.1.2, hEq.1.2, hEq.2⟩
      · cases h
    · rintro ⟨rfl, h0, h1, h2, h3⟩
      simp [h0, h1, h2, h3, SolanaM.pure]
instance (acc : AccountView) (expected : Pubkey) (err : UInt64) : PureOp (requirePubkeyEq acc expected err) :=
  ⟨fun _ _ _ h => (requirePubkeyEq_ok_iff.mp (by simpa using h)).1⟩
@[inline] def requireTokenAccount2022 (acc tokProg : AccountView)
    (ownerErr : UInt64 := Err.illegalOwner) (lenErr : UInt64 := Err.invalidAccountData) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr acc) (AccountView.keyPtr tokProg)) ownerErr
  let len ← AccountView.dataLen acc
  if len == BASE_ACCOUNT_SIZE then pure ()
  else
    SolanaM.require (← keyIsToken2022 (AccountView.keyPtr tokProg)) lenErr
    SolanaM.require (TLV_START_OFF <= len && len != 355) lenErr
    SolanaM.require ((← loadU8 (AccountView.dataPtr acc) ACCOUNT_TYPE_OFF) == ACCT_TYPE_ACCOUNT) lenErr
def TokenAccount2022Valid (s : SvmState) (acc tokProg : AccountView) : Prop :=
  let len := s.readU64 (acc + ABI.accDataLenOffset)
  accOwner s acc = accKey s tokProg ∧ (len = BASE_ACCOUNT_SIZE ∨
    (accKey s tokProg = splToken2022ProgId ∧ TLV_START_OFF ≤ len ∧ len ≠ 355 ∧
     s.readU8 (AccountView.dataPtr acc + ACCOUNT_TYPE_OFF) = ACCT_TYPE_ACCOUNT))
theorem requireTokenAccount2022_ok_iff {acc tokProg : AccountView} {ownerErr lenErr : UInt64} {s s' : SvmState} :
    requireTokenAccount2022 acc tokProg ownerErr lenErr s = .ok () s' ↔
      s' = s ∧ TokenAccount2022Valid s acc tokProg := by
  constructor
  · intro h
    unfold requireTokenAccount2022 at h
    obtain ⟨hOwn, h⟩ := bind_require_ok (bind_pubkeyEq_ok h)
    have h := bind_dataLen_ok h
    simp only [decide_eq_true_eq] at hOwn
    by_cases hBase : s.readU64 (acc + ABI.accDataLenOffset) = BASE_ACCOUNT_SIZE
    · simp only [beq_iff_eq, hBase, ↓reduceIte] at h
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
      exact ⟨rfl, hOwn, Or.inl hBase⟩
    · simp only [beq_iff_eq, hBase, ↓reduceIte] at h
      obtain ⟨is22, h22, h⟩ := SvmPeel.bind_pureM_ok h
      obtain ⟨_, rfl⟩ := (keyIsToken2022_spec ..).mp h22
      obtain ⟨h22, h⟩ := bind_require_ok h
      obtain ⟨hBound, h⟩ := bind_require_ok h
      obtain ⟨hTy, hs'⟩ := (require_ok_iff ..).mp (bind_loadU8_ok h)
      subst s'
      simp only [decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne] at h22 hBound
      exact ⟨rfl, hOwn, Or.inr ⟨h22, hBound.1, hBound.2, beq_iff_eq.mp hTy⟩⟩
  · rintro ⟨hs, hOwn, hBody⟩
    subst s'
    unfold requireTokenAccount2022
    have hOwnRun : pubkeyEq (AccountView.ownerPtr acc) (AccountView.keyPtr tokProg) s = .ok true s :=
      (pubkeyEq_ok_iff ..).mpr ⟨by simpa [accOwner, accKey] using hOwn, rfl⟩
    simp only [Bind.bind, SolanaM.bind, hOwnRun, SolanaM.require, ↓reduceIte, SolanaM.pure,
      AccountView.dataLen, rawLoadU64]
    rcases hBody with hBase | ⟨h22, h166, h355, hTy⟩
    · simp only [beq_iff_eq.mpr hBase, ↓reduceIte]
      rfl
    · have hNeB : (s.readU64 (acc + ABI.accDataLenOffset) == BASE_ACCOUNT_SIZE) = false :=
        beq_false_of_ne fun he => absurd (he ▸ h166) (by decide)
      have h22Run : keyIsToken2022 (AccountView.keyPtr tokProg) s = .ok true s :=
        (keyIsToken2022_spec ..).mpr ⟨rfl, by simpa [accKey] using h22⟩
      have h355b : (s.readU64 (acc + ABI.accDataLenOffset) != 355) = true := bne_iff_ne.mpr h355
      simp only [hNeB, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, h22Run, decide_eq_true h166, h355b,
        Bool.and_self, loadU8, rawLoadU8, beq_iff_eq.mpr hTy, SolanaM.pure]
instance (acc tokProg : AccountView) (ownerErr lenErr : UInt64) :
    PureOp (requireTokenAccount2022 acc tokProg ownerErr lenErr) :=
  ⟨fun _ _ _ h => (requireTokenAccount2022_ok_iff.mp (by simpa using h)).1⟩
theorem requireTokenAccount2022_accepts_165 {acc tokProg : AccountView} {ownerErr lenErr : UInt64}
    {s : SvmState} (hOwn : accOwner s acc = accKey s tokProg)
    (hLen : s.readU64 (acc + ABI.accDataLenOffset) = BASE_ACCOUNT_SIZE) :
    requireTokenAccount2022 acc tokProg ownerErr lenErr s = .ok () s :=
  requireTokenAccount2022_ok_iff.mpr ⟨rfl, hOwn, Or.inl hLen⟩
theorem requireTokenAccount2022_accepts_170 {acc tokProg : AccountView} {ownerErr lenErr : UInt64}
    {s : SvmState} (hOwn : accOwner s acc = accKey s tokProg) (h22 : accKey s tokProg = splToken2022ProgId)
    (hLen : s.readU64 (acc + ABI.accDataLenOffset) = TOKEN2022_ATA_SIZE)
    (hTy : s.readU8 (AccountView.dataPtr acc + ACCOUNT_TYPE_OFF) = ACCT_TYPE_ACCOUNT) :
    requireTokenAccount2022 acc tokProg ownerErr lenErr s = .ok () s :=
  requireTokenAccount2022_ok_iff.mpr ⟨rfl, hOwn, Or.inr ⟨h22, hLen ▸ (by decide), hLen ▸ (by decide), hTy⟩⟩
theorem requireTokenAccount2022_rejects_short {acc tokProg : AccountView} {ownerErr lenErr : UInt64}
    {s s' : SvmState} (hShort : s.readU64 (acc + ABI.accDataLenOffset) < BASE_ACCOUNT_SIZE) :
    requireTokenAccount2022 acc tokProg ownerErr lenErr s ≠ .ok () s' := by
  intro h
  obtain ⟨_, _, hBody⟩ := requireTokenAccount2022_ok_iff.mp h
  rw [UInt64.lt_iff_toNat_lt] at hShort
  rcases hBody with hBase | ⟨_, h166, _, _⟩
  · exact Nat.lt_irrefl _ (hBase ▸ hShort)
  · have h166n := UInt64.le_iff_toNat_le.mp h166
    have h165 : BASE_ACCOUNT_SIZE.toNat = 165 := rfl
    have h166v : TLV_START_OFF.toNat = 166 := rfl
    omega
private theorem tlvScan_nonzero_preserved {s : SvmState} {ptr : Ptr} {sel : UInt32}
    {rem cur found res : UInt64} (h : TlvScan s ptr sel rem cur found res) (hNz : found ≠ 0) : res ≠ 0 := by
  induction h with
  | empty | padding | uninitialized => exact hNz
  | entry _ _ _ _ _ _ _ _ _ ih =>
    apply ih
    split
    · next hM => exact absurd hM.1 hNz
    · exact hNz
private theorem tlvScan_zero_absent {s : SvmState} {ptr : Ptr} {target : UInt16}
    {rem cur found res : UInt64} (h : TlvScan s ptr target.toUInt32 rem cur found res)
    (hRes : res = 0) (hNoWrap : cur.toNat + rem.toNat < 2 ^ 64)
    {payload : UInt64} (hAt : ExtensionAt s ptr target rem cur payload) : False := by
  have h0v : (0 : UInt64).toNat = 0 := rfl
  have h4v : (4 : UInt64).toNat = 4 := rfl
  induction hAt generalizing found with
  | @here rem cur h4 hTag hPres _ =>
    cases h with
    | empty | padding => exact absurd h4 (by decide)
    | uninitialized _ hUn => exact hPres (hTag.symm.trans hUn)
    | entry hTy _ _ _ _ _ _ _ hRest =>
      have h4n := UInt64.le_iff_toNat_le.mp h4
      by_cases hF : found = 0
      · have hNz : cur + 4 ≠ 0 := fun hz => by
          have hn := congrArg UInt64.toNat hz
          rw [UInt64.toNat_add, h4v, h0v, Nat.mod_eq_of_lt (by omega)] at hn
          omega
        exact tlvScan_nonzero_preserved hRest (by simpa [hTy, hF, hTag] using hNz) hRes
      · exact tlvScan_nonzero_preserved hRest (by simp [hF]) hRes
  | @later rem cur sz payload h4 hTag hSz hFits _ ih =>
    cases h with
    | empty | padding => exact absurd h4 (by decide)
    | uninitialized _ hUn => exact hTag hUn
    | entry _ _ _ _ hLen hFits' _ _ hRest =>
      cases hSz.trans hLen.symm
      have h4n := UInt64.le_iff_toNat_le.mp h4
      have hFn := UInt64.le_iff_toNat_le.mp hFits'
      rw [UInt64.toNat_sub_of_le _ _ h4, h4v] at hFn
      have hSub : (rem - 4 - sz).toNat = rem.toNat - 4 - sz.toNat := by
        rw [UInt64.toNat_sub_of_le (rem - 4) sz hFits', UInt64.toNat_sub_of_le rem 4 h4, h4v]
      have hCur : (cur + 4 + sz).toNat = cur.toNat + 4 + sz.toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_add, h4v, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact ih hRest (by omega)
@[inline] def requireSafeCollateralMint (mint tokProg : AccountView) (decimals : UInt8) (allowKyc : Bool)
    (ownerErr lenErr uninitErr paramErr : UInt64) : SolanaM Unit := do
  requireCollateralMint mint tokProg decimals allowKyc ownerErr lenErr uninitErr paramErr
  let len ← AccountView.dataLen mint
  let permOff ← findExtensionOffset (AccountView.dataPtr mint) len PermanentDelegate
  SolanaM.require (permOff == 0) lenErr
def CollateralMintSafe (s : SvmState) (mint tokProg : AccountView) (decimals : UInt8) (allowKyc : Bool) : Prop :=
  let ptr := AccountView.dataPtr mint
  let len := s.readU64 (mint + ABI.accDataLenOffset)
  accOwner s mint = accKey s tokProg ∧ s.readU8 (ptr + 45) = 1 ∧ s.readU8 (ptr + 44) = decimals ∧
  (allowKyc = false → s.readU32 (ptr + 46) = 0) ∧ (len = BASE_MINT_SIZE ∨
    (accKey s tokProg = splToken2022ProgId ∧ TLV_START_OFF ≤ len ∧ len ≠ 355 ∧ ptr ≤ ptr + len ∧
     s.readU8 (ptr + ACCOUNT_TYPE_OFF) = ACCT_TYPE_MINT ∧
     (∀ payload, ¬ ExtensionAt s ptr PermanentDelegate (len - TLV_START_OFF) TLV_START_OFF payload) ∧
     (∀ ty payload, ExtensionAt s ptr ty (len - TLV_START_OFF) TLV_START_OFF payload →
       if allowKyc then isRejectedKycMintExtension ty = false else isRejectedMintExtension ty = false)))
theorem collateralMintSafe_of_requireSafeCollateralMint {mint tokProg : AccountView} {decimals : UInt8}
    {allowKyc : Bool} {ownerErr lenErr uninitErr paramErr : UInt64} {s s' : SvmState}
    (h : requireSafeCollateralMint mint tokProg decimals allowKyc ownerErr lenErr uninitErr paramErr s = .ok () s') :
    s' = s ∧ CollateralMintSafe s mint tokProg decimals allowKyc := by
  unfold requireSafeCollateralMint at h
  obtain ⟨_, hMint, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨permOff, hFind, h⟩ := SvmPeel.bind_pureM_ok (bind_dataLen_ok h)
  obtain ⟨hZero, hs'⟩ := (require_ok_iff ..).mp h
  subst s'
  obtain ⟨_, hOwn, hInit, hDec, hFrz, hBody⟩ := requireCollateralMint_sound hMint
  refine ⟨rfl, hOwn, hInit, hDec, hFrz, ?_⟩
  rcases hBody with hBase | ⟨h22, h166, h355, hPtr, hTy, hAllowed, _⟩
  · exact Or.inl hBase
  · refine Or.inr ⟨h22, h166, h355, hPtr, hTy, fun payload hAt => ?_, hAllowed⟩
    rcases (findExtensionOffset_ok_iff.mp hFind).2 with ⟨hBaseOr165, _⟩ | ⟨_, _, hScan⟩
    · have h166n := UInt64.le_iff_toNat_le.mp h166
      rcases hBaseOr165 with h82 | h165
      · exact absurd (h82 ▸ h166n) (by decide)
      · exact absurd (h165 ▸ h166n) (by decide)
    · have hNoWrap : TLV_START_OFF.toNat +
          (s.readU64 (mint + ABI.accDataLenOffset) - TLV_START_OFF).toNat < 2 ^ 64 := by
        rw [UInt64.toNat_sub_of_le _ _ h166]
        have := UInt64.le_iff_toNat_le.mp h166
        have := (s.readU64 (mint + ABI.accDataLenOffset)).toNat_lt
        omega
      exact tlvScan_zero_absent hScan (beq_iff_eq.mp hZero) hNoWrap hAt
instance (mint tokProg : AccountView) (decimals : UInt8) (allowKyc : Bool)
    (ownerErr lenErr uninitErr paramErr : UInt64) :
    PureOp (requireSafeCollateralMint mint tokProg decimals allowKyc ownerErr lenErr uninitErr paramErr) :=
  ⟨fun _ _ _ h => (collateralMintSafe_of_requireSafeCollateralMint (by simpa using h)).1⟩

/-! ### 2. Pure Chain-Level Token-2022 Policy Check (Connecting `allowKyc` to `Contract` Model) -/
private def readByteU16 (data : ByteArray) (off : Nat) : UInt16 :=
  (byteArrayRead data off).toUInt16 ||| ((byteArrayRead data (off + 1)).toUInt16 <<< 8)
private def readByteU32 (data : ByteArray) (off : Nat) : UInt32 :=
  (byteArrayRead data off).toUInt32 ||| ((byteArrayRead data (off + 1)).toUInt32 <<< 8) |||
  ((byteArrayRead data (off + 2)).toUInt32 <<< 16) ||| ((byteArrayRead data (off + 3)).toUInt32 <<< 24)
def checkMintTlvBytes (data : ByteArray) (allowKyc : Bool) (cursor rem : Nat) : Bool :=
  if rem == 0 then true else if rem == 1 then byteArrayRead data cursor == 0
  else
    let ty := readByteU16 data cursor
    if ty == Uninitialized then true else if _h4 : rem < 4 then false
    else if !(ty <= PermissionedBurn) then false
    else
      let sz := (readByteU16 data (cursor + 2)).toNat
      if _hSz : sz > rem - 4 then false
      else if ty == PermanentDelegate ||
          (if allowKyc then isRejectedKycMintExtension ty else isRejectedMintExtension ty) then false
      else checkMintTlvBytes data allowKyc (cursor + 4 + sz) (rem - 4 - sz)
termination_by rem
decreasing_by omega
def tokAcct2022BytesOk (acct : ChainAcct) (tokProgKey : Pubkey) : Bool :=
  acct.owner == tokProgKey && (acct.data.size == BASE_ACCOUNT_SIZE.toNat ||
    (tokProgKey == splToken2022ProgId && TLV_START_OFF.toNat ≤ acct.data.size &&
      acct.data.size != 355 && byteArrayRead acct.data ACCOUNT_TYPE_OFF.toNat == ACCT_TYPE_ACCOUNT))
def mint2022BytesOk (acct : ChainAcct) (tokProgKey : Pubkey) (decimals : UInt8) (allowKyc : Bool) : Bool :=
  acct.owner == tokProgKey && byteArrayRead acct.data 45 == 1 && byteArrayRead acct.data 44 == decimals &&
  (allowKyc || readByteU32 acct.data 46 == 0) && (acct.data.size == BASE_MINT_SIZE.toNat ||
    (tokProgKey == splToken2022ProgId && TLV_START_OFF.toNat ≤ acct.data.size && acct.data.size != 355 &&
      byteArrayRead acct.data ACCOUNT_TYPE_OFF.toNat == ACCT_TYPE_MINT &&
      checkMintTlvBytes acct.data allowKyc TLV_START_OFF.toNat (acct.data.size - TLV_START_OFF.toNat)))

/-! ### 3. Named Callee Contract Premise (`CalleePostSpec`) & Declarative `CpiEffect` -/
structure CalleePostSpec (ι α β : Type) where
  programId  : Pubkey
  invoke     : α → UInt64 → β → Query.Cursor ι → SolanaM Unit
  childScope : Query.Inputs ι → Scope
  body       : AccountDb → Query.Inputs ι → α → UInt64 → β → Contract
  Post       : Query.Inputs ι → α → UInt64 → β → SvmState → SvmState → Prop
inductive CpiEffect (ι α β : Type) where
  | none | splTransfer (call : SplTransferCall ι α β)
  | splTransfer2022 (call : SplTransferCall ι α β) (allowKyc : Bool := false)
  | calleeCall (calleeProg : ι) (writableSlots : List ι) (contract : CalleePostSpec ι α β)
namespace CpiEffect
variable {ι α β : Type}
def writableSlots : CpiEffect ι α β → List ι
  | .none => [] | .splTransfer c => [c.src, c.dst]
  | .splTransfer2022 c _ => [c.src, c.dst] | .calleeCall _ ws _ => ws
def footprint (first second : ι) (eff : CpiEffect ι α β) : List ι := first :: second :: eff.writableSlots
@[inline] def runSplTransfer2022 (call : SplTransferCall ι α β) (allowKyc : Bool)
    (a : α) (b : β) (cur : Query.Cursor ι) : SolanaM Unit := do
  requireTokenAccount2022 (cur.slot call.src) (cur.slot call.tokProg)
  requireTokenAccount2022 (cur.slot call.dst) (cur.slot call.tokProg)
  requireSafeCollateralMint (cur.slot call.mint) (cur.slot call.tokProg) (call.decimals a) allowKyc
    Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount Err.invalidArgument
  call.run a b cur
@[inline] def toAfter : CpiEffect ι α β → α → UInt64 → β → Query.Cursor ι → SolanaM Unit
  | .none => fun _ _ _ _ => pure ()
  | .splTransfer call => call.after
  | .splTransfer2022 call allowKyc => fun a _ b cur => runSplTransfer2022 call allowKyc a b cur
  | .calleeCall prog _ spec => fun a slot b cur => do
      requirePubkeyEq (cur.slot prog) spec.programId Err.incorrectProgramId
      spec.invoke a slot b cur
theorem runSplTransfer2022_ok {call : SplTransferCall ι α β} {allowKyc : Bool}
    {a : α} {b : β} {cur : Query.Cursor ι} {mid post : SvmState}
    (hOk : runSplTransfer2022 call allowKyc a b cur mid = .ok () post) :
    TokenAccount2022Valid mid (cur.slot call.src) (cur.slot call.tokProg) ∧
    TokenAccount2022Valid mid (cur.slot call.dst) (cur.slot call.tokProg) ∧
    CollateralMintSafe mid (cur.slot call.mint) (cur.slot call.tokProg) (call.decimals a) allowKyc ∧
    call.run a b cur mid = .ok () post := by
  unfold runSplTransfer2022 at hOk
  obtain ⟨_, hSrc, hOk⟩ := SvmPeel.bind_pureM_ok hOk
  obtain ⟨_, hDst, hOk⟩ := SvmPeel.bind_pureM_ok hOk
  obtain ⟨_, hMint, hRun⟩ := SvmPeel.bind_pureM_ok hOk
  exact ⟨(requireTokenAccount2022_ok_iff.mp hSrc).2, (requireTokenAccount2022_ok_iff.mp hDst).2,
    (collateralMintSafe_of_requireSafeCollateralMint hMint).2, hRun⟩
theorem runSplTransfer2022_rejects_permanentDelegate {call : SplTransferCall ι α β} (allowKyc : Bool)
    {a : α} {b : β} {cur : Query.Cursor ι} {mid post : SvmState} {payload : UInt64}
    (hLong : mid.readU64 (cur.slot call.mint + ABI.accDataLenOffset) ≠ BASE_MINT_SIZE)
    (hExt : ExtensionAt mid (AccountView.dataPtr (cur.slot call.mint)) PermanentDelegate
      (mid.readU64 (cur.slot call.mint + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) :
    runSplTransfer2022 call allowKyc a b cur mid ≠ .ok () post := by
  intro hOk
  obtain ⟨_, _, hMintSafe, _⟩ := runSplTransfer2022_ok hOk
  rcases hMintSafe.2.2.2.2 with hBase | ⟨_, _, _, _, _, hNoPerm, _⟩
  · exact hLong hBase
  · exact hNoPerm payload hExt
theorem runSplTransfer2022_rejects_accounting_ext {call : SplTransferCall ι α β} {allowKyc : Bool}
    {a : α} {b : β} {cur : Query.Cursor ι} {mid post : SvmState} {ty : UInt16} {payload : UInt64}
    (hLong : mid.readU64 (cur.slot call.mint + ABI.accDataLenOffset) ≠ BASE_MINT_SIZE)
    (hTy : ty ∈ [TransferFeeConfig, TransferHook, Pausable, ScaledUiAmount, InterestBearingConfig,
      NonTransferable, ConfidentialTransferMint, ConfidentialTransferFeeConfig, ConfidentialMintBurn,
      MintCloseAuthority, PermissionedBurn])
    (hExt : ExtensionAt mid (AccountView.dataPtr (cur.slot call.mint)) ty
      (mid.readU64 (cur.slot call.mint + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) :
    runSplTransfer2022 call allowKyc a b cur mid ≠ .ok () post := by
  intro hOk
  obtain ⟨_, _, hOk⟩ := SvmPeel.bind_pureM_ok (by simpa [runSplTransfer2022] using hOk)
  obtain ⟨_, _, hOk⟩ := SvmPeel.bind_pureM_ok hOk
  obtain ⟨_, hSafe, _⟩ := SvmPeel.bind_pureM_ok hOk
  obtain ⟨_, hMint, _⟩ := SvmPeel.bind_pureM_ok (by simpa [requireSafeCollateralMint] using hSafe)
  exact requireCollateralMint_rejects_accounting_extensions hLong hTy hExt hMint
def AfterPost (eff : CpiEffect ι α β) (a : α) (slot : UInt64) (b : β)
    (cur : Query.Cursor ι) (mid post : SvmState) : Prop :=
  match eff with
  | .none => post = mid
  | .splTransfer call => call.run a b cur mid = .ok () post
  | .splTransfer2022 call allowKyc =>
    TokenAccount2022Valid mid (cur.slot call.src) (cur.slot call.tokProg) ∧
    TokenAccount2022Valid mid (cur.slot call.dst) (cur.slot call.tokProg) ∧
    CollateralMintSafe mid (cur.slot call.mint) (cur.slot call.tokProg) (call.decimals a) allowKyc ∧
    call.run a b cur mid = .ok () post
  | .calleeCall prog _ spec =>
    accKey mid (cur.slot prog) = spec.programId ∧ spec.invoke a slot b cur mid = .ok () post
theorem afterPost_of_toAfter (eff : CpiEffect ι α β)
    {a : α} {slot : UInt64} {b : β} {cur : Query.Cursor ι} {mid post : SvmState}
    (hOk : eff.toAfter a slot b cur mid = .ok () post) : eff.AfterPost a slot b cur mid post := by
  cases eff with
  | none => exact ((pure_ok_iff ..).mp hOk).2
  | splTransfer _ => exact hOk
  | splTransfer2022 _ _ => exact runSplTransfer2022_ok hOk
  | calleeCall _ _ _ =>
    obtain ⟨_, hPin, hInv⟩ := SvmPeel.bind_pureM_ok hOk
    exact ⟨(requirePubkeyEq_ok_iff.mp hPin).2, hInv⟩
def CalleeFootprintSafe (ws : List ι) (spec : CalleePostSpec ι α β) (x : Query.Inputs ι)
    (a : α) (slot : UInt64) (b : β) (midDb : AccountDb) : Prop :=
  ∀ k, (∀ i ∈ ws, k ≠ x.key i) → (spec.body midDb x a slot b).apply midDb k = midDb k
end CpiEffect

/-! ### 4. `VerifiedCpiEffectHandler`: `runP_cpi_split`, `backward_ok`, and Footprint Framing -/
structure VerifiedCpiEffectHandler (ι : Type) (len : UInt64) (α β : Type) where
  first    : ι
  second   : ι
  specs    : List (ι × AccountSpec ι)
  distinct : List (ι × ι) := []
  errAlias : UInt64 := Err.invalidAccountData
  read     : Query ι len.toNat α
  compute  : α → UInt64 → Scalar β
  fields₁  : α → UInt64 → β → LeanSVM.Writes
  fields₂  : α → UInt64 → β → LeanSVM.Writes
  effect   : CpiEffect ι α β
namespace VerifiedCpiEffectHandler
variable {ι α β : Type} {len : UInt64} (h : VerifiedCpiEffectHandler ι len α β)
@[inline] def toCpiHandler : VerifiedCpiHandler2 ι len α β :=
  ⟨h.first, h.second, h.specs, h.distinct, h.errAlias, h.read, h.compute, h.fields₁, h.fields₂, h.effect.toAfter⟩
@[inline] def toCpiUpdate2 : Query.CpiUpdate2 ι len α β := h.toCpiHandler.toCpiUpdate2
@[inline] def run (clock : SolanaM UInt64) (p : Query.Cursor ι) : SolanaM Unit := h.toCpiHandler.run clock p
@[inline] def entry {n : Nat} (h : VerifiedCpiEffectHandler (Fin n) len α β)
    (clock : SolanaM UInt64) (dupErr : UInt64 := Err.invalidAccountData) (input : Ptr) : SolanaM Unit :=
  h.toCpiHandler.entry clock dupErr input
def eval (x : Query.Inputs ι) (slot : UInt64) :
    Except UInt64 (α × β × Contract.Words × Contract.Words) := h.toCpiHandler.eval x slot
def localModel (x : Query.Inputs ι) (slot : UInt64) : Contract := h.toCpiHandler.localModel x slot
def footprint : List ι := h.effect.footprint h.first h.second
def model (x : Query.Inputs ι) (slot : UInt64) (db : AccountDb) : Contract :=
  match h.effect with
  | .none => h.localModel x slot
  | .splTransfer call => h.toCpiHandler.splModel call x slot db
  | .splTransfer2022 call allowKyc =>
    let midDb := (h.localModel x slot).apply db
    h.toCpiHandler.cpiModel x slot (call.childScope x)
      (VerifiedCpiHandler.ofExcept (h.eval x slot) fun r =>
        let ok22 := tokAcct2022BytesOk (midDb (x.key call.src)) (x.key call.tokProg) &&
          tokAcct2022BytesOk (midDb (x.key call.dst)) (x.key call.tokProg) &&
          mint2022BytesOk (midDb (x.key call.mint)) (x.key call.tokProg) (call.decimals r.1) allowKyc
        guardContract ok22 (call.contract midDb x r.1 r.2.1))
  | .calleeCall prog _ spec =>
    let midDb := (h.localModel x slot).apply db
    h.toCpiHandler.cpiModel x slot { spec.childScope x with program := x.key prog }
      (VerifiedCpiHandler.ofExcept (h.eval x slot) fun r =>
        guardContract (x.key prog == spec.programId) (spec.body midDb x r.1 slot r.2.1))
def midState (cur : Query.Cursor ι) (w : SvmState) (a : α) (slot : UInt64) (b : β) : SvmState :=
  Contract.writeWords (dataPtr (cur.slot h.second))
    (Contract.writeWords (dataPtr (cur.slot h.first)) w (h.fields₁ a slot b).words) (h.fields₂ a slot b).words
theorem bounded (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hRead : ∀ x, len.toNat ≤ x.ix.size →
      (∀ p ∈ h.specs, p.2.Sat x p.1) → (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.bounded x) :
    h.toCpiUpdate2.Bounded := h.toCpiHandler.bounded hWf hRead
theorem safe {spec₁ spec₂ : AccountSpec ι}
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (hMem₁ : (h.first, spec₁) ∈ h.specs) (hWr₁ : spec₁.writable = true) (hOwn₁ : spec₁.owner = .program)
    (hMem₂ : (h.second, spec₂) ∈ h.specs) (hWr₂ : spec₂.writable = true) (hOwn₂ : spec₂.owner = .program)
    (hFields : ∀ x a slot b, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → h.read.eval x = .ok a → (h.compute a slot).eval = .ok b →
      Contract.Fits spec₁.minSize.toNat (h.fields₁ a slot b).words ∧
      Contract.Fits spec₂.minSize.toNat (h.fields₂ a slot b).words) : h.toCpiUpdate2.Safe :=
  h.toCpiHandler.safe hDist hMem₁ hWr₁ hOwn₁ hMem₂ hWr₂ hOwn₂ hFields
def EffectPostSpec (x : Query.Inputs ι) (slot : UInt64) (cur : Query.Cursor ι) (w post : SvmState) : Prop :=
  len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a => match (h.compute a slot).eval with
    | .error _ => False
    | .ok b => h.effect.AfterPost a slot b cur (h.midState cur w a slot b) post
private theorem effectPostSpec_of_postSpec {x : Query.Inputs ι} {slot : UInt64}
    {cur : Query.Cursor ι} {w post : SvmState} (hPost : h.toCpiHandler.PostSpec x slot cur w post) :
    h.EffectPostSpec x slot cur w post := by
  obtain ⟨hIx, hSat, hDist, hRest⟩ := hPost
  dsimp only [toCpiHandler] at hSat hDist hRest
  refine ⟨hIx, hSat, hDist, ?_⟩
  cases hR : h.read.eval x with
  | error _ => simp [hR] at hRest
  | ok a =>
    rw [hR] at hRest
    dsimp only at hRest ⊢
    cases hC : (h.compute a slot).eval with
    | error _ => simp [hC] at hRest
    | ok b =>
      rw [hC] at hRest
      exact h.effect.afterPost_of_toAfter hRest
theorem runP_cpi_split (bound : h.toCpiUpdate2.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w) (hOk : h.run clock cur s = .ok () post) : h.EffectPostSpec x slot cur w post :=
  h.effectPostSpec_of_postSpec (h.toCpiHandler.backward_ok bound packet reads time hOk)
abbrev backward_ok := @runP_cpi_split
theorem backward_callee_ok {prog : ι} {ws : List ι} {spec : CalleePostSpec ι α β}
    (hEff : h.effect = .calleeCall prog ws spec) (bound : h.toCpiUpdate2.Bounded)
    {x : Query.Inputs ι} {cur : Query.Cursor ι} {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w)
    (hPremise : ∀ a b mid, spec.invoke a slot b cur mid = .ok () post → spec.Post x a slot b mid post)
    (hOk : h.run clock cur s = .ok () post) :
    len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
    match h.read.eval x with
    | .error _ => False
    | .ok a => match (h.compute a slot).eval with
      | .error _ => False
      | .ok b => accKey (h.midState cur w a slot b) (cur.slot prog) = spec.programId ∧
          spec.Post x a slot b (h.midState cur w a slot b) post := by
  obtain ⟨hIx, hSat, hDist, hRest⟩ := h.runP_cpi_split bound packet reads time hOk
  refine ⟨hIx, hSat, hDist, ?_⟩
  cases hR : h.read.eval x with
  | error _ => simp [hR] at hRest
  | ok a =>
    rw [hR] at hRest
    dsimp only at hRest ⊢
    cases hC : (h.compute a slot).eval with
    | error _ => simp [hC] at hRest
    | ok b =>
      rw [hC] at hRest
      dsimp only at hRest
      rw [CpiEffect.AfterPost.eq_def, hEff] at hRest
      exact ⟨hRest.1, hPremise a b (h.midState cur w a slot b) hRest.2⟩
theorem backward_ok_prefix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (h : VerifiedCpiEffectHandler (Fin n) len α β)
    (bound : h.toCpiUpdate2.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length)
    {st : SvmState} (hMem : st.mem = b.sPre.mem) (dupErr : UInt64)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState} (time : clock st = .ok slot w)
    (hOk : h.entry clock dupErr ACC_MEM_LO st = .ok () post) :
    h.EffectPostSpec (Query.inputs c ms sg ix pid (prefixIndex n hLen)) slot
      (Query.slotCursor b (prefixIndex n hLen)) w post :=
  h.effectPostSpec_of_postSpec (h.toCpiHandler.backward_ok_prefix bound b hMem dupErr hLen hNd time hOk)

/-! ### 5. Chain-Level Footprint Framing (`nonFootprint_unchanged`) & Protection (`protects_effect`) -/
section FootprintFrame
variable {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
  {ok : Bool} {result : Pubkey → Option ChainAcct} {owner k : Pubkey}
private theorem apply_ofExcept_other {γ : Type} (e : Except UInt64 γ) (f : γ → Contract)
    (db : AccountDb) (key : Pubkey) (hKeep : ∀ r, e = .ok r → (f r).apply db key = db key) :
    (VerifiedCpiHandler.ofExcept e f).apply db key = db key := by
  cases e with | error _ => rfl | ok r => exact hKeep r rfl
theorem nonFootprint_unchanged (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot c.acctOrEmpty).Outcome pda s c ok result) (hOut : ∀ i ∈ h.footprint, k ≠ x.key i)
    (hCallee : match h.effect with
      | .calleeCall _ ws spec => ∀ a b fs₁ fs₂, h.eval x slot = .ok (a, b, fs₁, fs₂) →
          CpiEffect.CalleeFootprintSafe ws spec x a slot b ((h.localModel x slot).apply c.acctOrEmpty)
      | _ => True) (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k := by
  have ne₁ : k ≠ x.key h.first := hOut h.first (by simp [footprint, CpiEffect.footprint])
  have ne₂ : k ≠ x.key h.second := hOut h.second (by simp [footprint, CpiEffect.footprint])
  have hOutWs : ∀ i ∈ h.effect.writableSlots, k ≠ x.key i := fun i hi =>
    hOut i (by simp [footprint, CpiEffect.footprint, hi])
  have hLocalEq : (h.localModel x slot).apply c.acctOrEmpty k = c.acctOrEmpty k := by
    unfold localModel VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel
    cases h.toCpiHandler.toCpiUpdate2.eval x slot with
    | error => rfl
    | ok r =>
      simp only [Query.CpiUpdate2.localContract, Contract.apply, toCpiHandler, VerifiedCpiHandler2.toCpiUpdate2]
      rw [Query.Update2.words_other (x.key h.second) k r.2.2.2 _ ne₂,
        Query.Update2.words_other (x.key h.first) k r.2.2.1 _ ne₁]
  refine outcome_unchanged_of_apply_eq step ?_ live
  cases hEff : h.effect with
  | none => simpa [model, hEff] using hLocalEq
  | splTransfer call =>
    have hSrc := hOutWs call.src (by simp [hEff, CpiEffect.writableSlots])
    have hDst := hOutWs call.dst (by simp [hEff, CpiEffect.writableSlots])
    simp only [model, hEff, VerifiedCpiHandler2.splModel, VerifiedCpiHandler2.cpiModel,
      VerifiedCpiHandler2.splBody, SplTransferCall.contract, Contract.apply]
    exact (apply_ofExcept_other (h.toCpiHandler.eval x slot) _ _ k (fun _ _ =>
      Contract.splTransfer_apply_other hSrc hDst)).trans hLocalEq
  | splTransfer2022 call _ =>
    have hSrc := hOutWs call.src (by simp [hEff, CpiEffect.writableSlots])
    have hDst := hOutWs call.dst (by simp [hEff, CpiEffect.writableSlots])
    simp only [model, hEff, VerifiedCpiHandler2.cpiModel, Contract.apply]
    exact (apply_ofExcept_other (h.eval x slot) _ ((h.localModel x slot).apply c.acctOrEmpty) k (fun _ _ => by
      simpa only [guardContract, Contract.apply, SplTransferCall.contract] using
        Contract.splTransfer_apply_other hSrc hDst)).trans hLocalEq
  | calleeCall prog ws spec =>
    rw [hEff] at hCallee
    simp only [model, hEff, VerifiedCpiHandler2.cpiModel, Contract.apply]
    exact (apply_ofExcept_other (h.eval x slot) _ ((h.localModel x slot).apply c.acctOrEmpty) k (fun r hEv => by
      simpa only [guardContract, Contract.apply] using
        hCallee r.1 r.2.1 r.2.2.1 r.2.2.2 hEv k (by simpa [hEff, CpiEffect.writableSlots] using hOutWs))).trans hLocalEq
theorem protects_effect (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot c.acctOrEmpty).Outcome pda s c ok result) (otherLocal : s.program ≠ owner)
    (otherCallee : match h.effect with
      | .none => True | .splTransfer call => x.key call.tokProg ≠ owner
      | .splTransfer2022 call _ => x.key call.tokProg ≠ owner
      | .calleeCall prog _ spec => x.key prog ≠ owner ∧
        ∀ a b fs₁ fs₂, h.eval x slot = .ok (a, b, fs₁, fs₂) →
          (spec.body ((h.localModel x slot).apply c.acctOrEmpty) x a slot b).Foreign owner (x.key prog))
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result := by
  cases hEff : h.effect with
  | none =>
    rw [model, hEff] at step
    exact h.toCpiHandler.protects_local x slot step otherLocal live
  | splTransfer call =>
    rw [model, hEff] at step
    rw [hEff] at otherCallee
    exact h.toCpiHandler.protects_spl call x slot step otherLocal otherCallee live
  | splTransfer2022 call _ =>
    rw [model, hEff] at step
    rw [hEff] at otherCallee
    exact h.toCpiHandler.protects_cpi x slot step otherLocal
      (ofExcept_foreign (h.eval x slot) _ otherCallee fun r _ =>
        ⟨otherCallee, call.contract_foreign _ x r.1 r.2.1 otherCallee⟩) live
  | calleeCall prog _ spec =>
    rw [model, hEff] at step
    rw [hEff] at otherCallee
    exact h.toCpiHandler.protects_cpi x slot step otherLocal
      (ofExcept_foreign (h.eval x slot) _ otherCallee.1 fun r hEv =>
        ⟨otherCallee.1, otherCallee.2 r.1 r.2.1 r.2.2.1 r.2.2.2 hEv⟩) live
end FootprintFrame
section PrefixBridges
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
theorem backward_spl_ok_prefix (h : VerifiedCpiEffectHandler (Fin n) len α β)
    (spl : SplTransferCall (Fin n) α β) (hEff : h.effect = .splTransfer spl) (safe : h.toCpiUpdate2.Safe)
    (bound : h.toCpiUpdate2.Bounded) (b : TxSlotBundle c ms sg ix pid ms.length) {st : SvmState}
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) (hMem : st.mem = b.sPre.mem) (dupErr : UInt64)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true) (hNeSD : spl.src ≠ spl.dst)
    (hTokKey : b.key (prefixIndex n hLen spl.tokProg) = splTokenProgId) (hCleanSrc₁ : spl.src ≠ h.first)
    (hCleanSrc₂ : spl.src ≠ h.second) (hCleanDst₁ : spl.dst ≠ h.first) (hCleanDst₂ : spl.dst ≠ h.second)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) clock st slot w) (hHand : w.cpiHandler = hCpi)
    (hCaller : w.callerProgramId = pubkeyToBytes pid) (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbsent : CoversAbsentWritable b [prefixIndex n hLen spl.src, prefixIndex n hLen spl.dst,
      prefixIndex n hLen h.first, prefixIndex n hLen h.second])
    (hLive₁ : (b.acct (prefixIndex n hLen h.first)).lamports ≠ 0)
    (hLive₂ : (b.acct (prefixIndex n hLen h.second)).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (prefixIndex n hLen spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (prefixIndex n hLen spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hOk : h.entry clock dupErr ACC_MEM_LO st = .ok () post) :
    h.toCpiHandler.SplPostSpec spl b hLen hNd hNeSD hTokKey slot w post :=
  h.toCpiHandler.backward_spl_ok_prefix spl (by simp [toCpiHandler, hEff, CpiEffect.toAfter, splAfter])
    safe bound b hPol hMem dupErr hLen hNd hNeSD hTokKey hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂
    time hHand hCaller hPriv hSpLo hSpHi hAbsent hLive₁ hLive₂ hLive hSrcLam hDstLam hOk
theorem calleeCall_mem_frame (b : TxSlotBundle c ms sg ix pid ms.length)
    {st mid post : SvmState} {localDirty calleeDirty : List (Fin ms.length)}
    (hLocal : MemStackOr st mid (dirtyData b localDirty)) (hCallee : MemStackOr mid post (dirtyData b calleeDirty)) :
    MemStackOr st post (dirtyData b (localDirty ++ calleeDirty)) :=
  MemStackOr.chain_dirty_mem hLocal hCallee
    (fun _ hi => List.mem_append_left calleeDirty hi) (fun _ hi => List.mem_append_right localDirty hi)
theorem verify_effect_callee (h : VerifiedCpiEffectHandler ι len α β)
    {prog : ι} {ws : List ι} {spec : CalleePostSpec ι α β} (hEff : h.effect = .calleeCall prog ws spec)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded) (bs : TxSlotBundle c ms sg ix pid ms.length)
    (index : ι → Fin ms.length) (full : ∀ q, bs.nonDup (index q) = true) {st w : SvmState}
    {clock : SolanaM UInt64} {entryProg : Ptr → SolanaM Unit} {pda : Pubkey → Pubkey → Prop}
    (hMem : st.mem = bs.sPre.mem) (slot : UInt64) (time : TxExecState (fun _ => False) clock st slot w)
    (route : entryProg ACC_MEM_LO st = h.run clock (Query.slotCursor bs index) st)
    (after_req : ∀ v res fs₁ fs₂ t, let x := Query.inputs c ms sg ix pid index
      let cs := { spec.childScope x with program := x.key prog }
      let mid := h.toCpiUpdate2.midState bs index w fs₁ fs₂
      let midDb := (h.localModel x slot).apply c.acctOrEmpty
      h.eval x slot = .ok (v, res, fs₁, fs₂) → accKey mid (bs.slotPtr (index prog).val) = spec.programId →
      spec.invoke v slot res (Query.slotCursor bs index) mid = .ok () t →
      x.key prog = spec.programId ∧ (⟨pid, ms, sg⟩ : Scope).grants cs pda ∧
        (spec.body midDb x v slot res).Enabled pda cs midDb)
    (after_ok : ∀ v res fs₁ fs₂, let x := Query.inputs c ms sg ix pid index
      let cs := { spec.childScope x with program := x.key prog }
      let mid := h.toCpiUpdate2.midState bs index w fs₁ fs₂
      let midDb := (h.localModel x slot).apply c.acctOrEmpty
      h.eval x slot = .ok (v, res, fs₁, fs₂) → x.key prog = spec.programId →
      (⟨pid, ms, sg⟩ : Scope).grants cs pda → (spec.body midDb x v slot res).Enabled pda cs midDb →
      ∃ t, requirePubkeyEq (bs.slotPtr (index prog).val) spec.programId Err.incorrectProgramId mid = .ok () mid ∧
        spec.invoke v slot res (Query.slotCursor bs index) mid = .ok () t ∧
        Query.CpiUpdate2.CpiWriteback c ⟨pid, ms, sg⟩ cs (h.localModel x slot) (spec.body midDb x v slot res) mid t) :
    (h.model (Query.inputs c ms sg ix pid index) slot c.acctOrEmpty).Validates pda ⟨pid, ms, sg⟩ c
      (entryProg ACC_MEM_LO st) := by
  let x := Query.inputs c ms sg ix pid index
  let cs := { spec.childScope x with program := x.key prog }
  let cBody := VerifiedCpiHandler.ofExcept (h.eval x slot) fun r =>
    guardContract (x.key prog == spec.programId)
      (spec.body ((h.localModel x slot).apply c.acctOrEmpty) x r.1 slot r.2.1)
  have hVal : (Contract.seq (h.toCpiUpdate2.localModel x slot) (.invoke cs cBody)).Validates
      pda ⟨pid, ms, sg⟩ c (entryProg ACC_MEM_LO st) := by
    apply h.toCpiUpdate2.verify_cpi_state safe bound bs index full hMem slot time route
    · intro v res fs₁ fs₂ t hEv hAfter
      obtain ⟨_, hPin, hInv⟩ := SvmPeel.bind_pureM_ok (by
        simpa [toCpiUpdate2, toCpiHandler, VerifiedCpiHandler2.toCpiUpdate2, hEff,
          CpiEffect.toAfter, Query.slotCursor] using hAfter :
        (requirePubkeyEq (bs.slotPtr (index prog).val) spec.programId Err.incorrectProgramId >>=
          fun _ => spec.invoke v slot res (Query.slotCursor bs index))
          (h.toCpiUpdate2.midState bs index w fs₁ fs₂) = .ok () t)
      obtain ⟨hKeyEq, hGr, hEn⟩ := after_req v res fs₁ fs₂ t hEv (requirePubkeyEq_ok_iff.mp hPin).2 hInv
      refine ⟨hGr, ?_⟩
      change cBody.Enabled pda cs ((h.localModel x slot).apply c.acctOrEmpty)
      simp only [cBody, show h.eval x slot = .ok (v, res, fs₁, fs₂) from hEv,
        VerifiedCpiHandler.ofExcept, guardContract, Contract.Enabled, beq_iff_eq]
      exact ⟨hKeyEq, hEn⟩
    · intro v res fs₁ fs₂ hEv hGr hEn
      have hEnPair : x.key prog = spec.programId ∧
          (spec.body ((h.localModel x slot).apply c.acctOrEmpty) x v slot res).Enabled pda
            cs ((h.localModel x slot).apply c.acctOrEmpty) := by
        change cBody.Enabled pda cs ((h.localModel x slot).apply c.acctOrEmpty) at hEn
        simpa only [cBody, show h.eval x slot = .ok (v, res, fs₁, fs₂) from hEv,
          VerifiedCpiHandler.ofExcept, guardContract, Contract.Enabled, Contract.apply, beq_iff_eq] using hEn
      obtain ⟨t, hPinRun, hInv, hWb⟩ := after_ok v res fs₁ fs₂ hEv hEnPair.1 hGr hEnPair.2
      refine ⟨t, ?_, ?_⟩
      · have hRun : ((requirePubkeyEq (bs.slotPtr (index prog).val) spec.programId Err.incorrectProgramId >>=
            fun _ => spec.invoke v slot res (Query.slotCursor bs index))
            (h.toCpiUpdate2.midState bs index w fs₁ fs₂)) = .ok () t := by
          simp only [Bind.bind, SolanaM.bind, hPinRun]
          exact hInv
        simpa [toCpiUpdate2, toCpiHandler, VerifiedCpiHandler2.toCpiUpdate2, hEff,
          CpiEffect.toAfter, Query.slotCursor] using hRun
      · change Query.CpiUpdate2.CpiWriteback c ⟨pid, ms, sg⟩ cs (h.localModel x slot) cBody _ t
        simpa only [cBody, show h.eval x slot = .ok (v, res, fs₁, fs₂) from hEv,
          VerifiedCpiHandler.ofExcept, guardContract, Query.CpiUpdate2.CpiWriteback, Contract.apply] using hWb
  exact show (h.model x slot c.acctOrEmpty).Validates pda ⟨pid, ms, sg⟩ c (entryProg ACC_MEM_LO st) from by
    simpa [model, hEff, cs, cBody, VerifiedCpiHandler2.cpiModel,
      VerifiedCpiHandler2.localModel, localModel, toCpiUpdate2] using hVal
end PrefixBridges
end VerifiedCpiEffectHandler
end LeanSVM.Verify.DslCpiEffect
