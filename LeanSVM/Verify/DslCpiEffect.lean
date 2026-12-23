import LeanSVM.Verify.DslUnrollAttr
import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.Token2022Specs
import LeanSVM.Verify.Token2022Cpi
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
@[inline, dsl_unroll] def requirePubkeyEq (acc : AccountView) (expected : Pubkey)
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
/-- The check compares all 32 bytes and changes nothing. -/
theorem requirePubkeyEq_eq (acc : AccountView) (expected : Pubkey) (err : UInt64) (s : SvmState) :
    requirePubkeyEq acc expected err s = if accKey s acc = expected then .ok () s else .err err s := by
  by_cases key : accKey s acc = expected
  · rw [ite_eq_left key]
    exact requirePubkeyEq_ok_iff.mpr ⟨rfl, key⟩
  · rw [ite_eq_right key]
    cases h : requirePubkeyEq acc expected err s with
    | ok u t => exact absurd (requirePubkeyEq_ok_iff.mp h).2 key
    | err e t =>
      simp only [requirePubkeyEq, Bind.bind, SolanaM.bind, loadU64, rawLoadU64, SolanaM.require] at h
      split at h
      · cases h
      · exact h.symm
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
def checkMintTlvBytes (data : ByteArray) (allowKyc : Bool) (cursor rem : Nat) : Bool :=
  if rem == 0 then true else if rem == 1 then byteArrayRead data cursor == 0
  else
    let ty := byteArrayReadU16 data cursor
    if ty == Uninitialized then true else if _h4 : rem < 4 then false
    else if !(ty <= PermissionedBurn) then false
    else
      let sz := (byteArrayReadU16 data (cursor + 2)).toNat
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
  (allowKyc || byteArrayReadU32 acct.data 46 == 0) && (acct.data.size == BASE_MINT_SIZE.toNat ||
    (tokProgKey == splToken2022ProgId && TLV_START_OFF.toNat ≤ acct.data.size && acct.data.size != 355 &&
      byteArrayRead acct.data ACCOUNT_TYPE_OFF.toNat == ACCT_TYPE_MINT &&
      checkMintTlvBytes acct.data allowKyc TLV_START_OFF.toNat (acct.data.size - TLV_START_OFF.toNat)))

/-! ### 3. Named Callee Contract Premise (`CalleePostSpec`) & Declarative `CpiEffect` -/
structure CalleePostSpec (ι α β : Type) where
  programId  : Pubkey
  invoke     : AccountView → α → UInt64 → β → Query.Cursor ι → SolanaM Unit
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
      let progAcc := cur.slot prog
      requirePubkeyEq progAcc spec.programId Err.incorrectProgramId
      spec.invoke progAcc a slot b cur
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
    accKey mid (cur.slot prog) = spec.programId ∧ spec.invoke (cur.slot prog) a slot b cur mid = .ok () post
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
    (hPremise : ∀ a b mid, spec.invoke (cur.slot prog) a slot b cur mid = .ok () post → spec.Post x a slot b mid post)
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
    exact (apply_ofExcept_other (h.toCpiHandler.eval x slot) _ _ k (fun _ _ => by
      simpa only [guardContract, Contract.apply] using Contract.splTransfer_apply_other hSrc hDst)).trans hLocalEq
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
      spec.invoke (bs.slotPtr (index prog).val) v slot res (Query.slotCursor bs index) mid = .ok () t →
      x.key prog = spec.programId ∧ (⟨pid, ms, sg⟩ : Scope).grants cs pda ∧
        (spec.body midDb x v slot res).Enabled pda cs midDb)
    (after_ok : ∀ v res fs₁ fs₂, let x := Query.inputs c ms sg ix pid index
      let cs := { spec.childScope x with program := x.key prog }
      let mid := h.toCpiUpdate2.midState bs index w fs₁ fs₂
      let midDb := (h.localModel x slot).apply c.acctOrEmpty
      h.eval x slot = .ok (v, res, fs₁, fs₂) → x.key prog = spec.programId →
      (⟨pid, ms, sg⟩ : Scope).grants cs pda → (spec.body midDb x v slot res).Enabled pda cs midDb →
      ∃ t, requirePubkeyEq (bs.slotPtr (index prog).val) spec.programId Err.incorrectProgramId mid = .ok () mid ∧
        spec.invoke (bs.slotPtr (index prog).val) v slot res (Query.slotCursor bs index) mid = .ok () t ∧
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
          fun _ => spec.invoke (bs.slotPtr (index prog).val) v slot res (Query.slotCursor bs index))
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
            fun _ => spec.invoke (bs.slotPtr (index prog).val) v slot res (Query.slotCursor bs index))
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

/-! ### 6. Generic-`ι` (`idx : ι → Fin ms.length`) Classic SPL & Token-2022 Transfer Commit Theorems -/
section GenericSlotTransfers

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- Unified committed-chain postcondition for a distinct-account SPL Token v1 OR Token-2022
    `TransferChecked` CPI surrounded by local `dirty` account writes (parameterized over any
    slot index type `ι` via `idx : ι → Fin ms.length`). -/
structure TokenTransferCommit (b : TxSlotBundle c ms sg ix pid ms.length) (dirty : List (Fin ms.length))
    (sPost : SvmState) (src dst : Fin ms.length) (amount : UInt64) : Prop extends
    TxCommitFrame.Frame b (src :: dst :: dirty) sPost where
  debit_le : amount.toNat ≤ (b.acct src).splAmount.toNat
  credit_fits : (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64
  source_amount : ((commitTx c ms sg sPost).acctOrEmpty (b.key src)).splAmount =
    (b.acct src).splAmount - amount
  destination_amount : ((commitTx c ms sg sPost).acctOrEmpty (b.key dst)).splAmount =
    (b.acct dst).splAmount + amount
  lamports_unchanged : ∀ key, key ≠ b.key src → key ≠ b.key dst →
    ((commitTx c ms sg sPost).acctOrEmpty key).lamports = (c.acctOrEmpty key).lamports

theorem TokenTransferCommit.ofTransferFrame {b : TxSlotBundle c ms sg ix pid ms.length}
    {dirty : List (Fin ms.length)} {sPost : SvmState} {slots : TransferSlots b} {amount : UInt64}
    (tf : TransferFrame b dirty sPost slots amount) :
    TokenTransferCommit b dirty sPost slots.source slots.destination amount :=
  ⟨tf.toFrame, tf.debit_le, tf.credit_fits, tf.source_amount, tf.destination_amount, tf.lamports_unchanged⟩

/-- Build canonical `TxCommitFrame.TransferSlots` from any `SplTransferCall ι α β` and arbitrary
    slot mapping `idx : ι → Fin ms.length`. -/
def transferSlotsOf {ι α β : Type} (spl : SplTransferCall ι α β)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hTokKey : b.key (idx spl.tokProg) = splTokenProgId) : TransferSlots b where
  token := idx spl.tokProg
  source := idx spl.src
  mint := idx spl.mint
  destination := idx spl.dst
  authority := idx spl.authAcct
  token_nonDup := hNd spl.tokProg
  source_nonDup := hNd spl.src
  mint_nonDup := hNd spl.mint
  destination_nonDup := hNd spl.dst
  authority_nonDup := hNd spl.authAcct
  source_ne_destination := hNeSD
  token_key := hTokKey

private theorem seedKeyPtr_props_gen {b : TxSlotBundle c ms sg ix pid ms.length}
    {dirty : List (Fin ms.length)} {i : Fin ms.length} (hnd : b.nonDup i = true) {sMid : SvmState}
    (hPre : MemStackOr b.sPre sMid (dirtyData b dirty)) :
    ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr i.val)).toNat ∧
    (AccountView.keyPtr (b.slotPtr i.val)).toNat + 32 < 2 ^ 64 ∧
    readPubkey sMid (AccountView.keyPtr (b.slotPtr i.val)) = b.key i := by
  have hInfo := b.slot_info hnd
  have hKeyPtr : (AccountView.keyPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 8 :=
    keyPtr_toNat_of_lt (by omega)
  have hHdr := b.hdr_unchanged_of_inDirtyDataSlots hPre hnd
  exact ⟨by omega, by omega, (b.slot_hdr_info_of_unchanged hnd hHdr).1⟩

private theorem memStackOr_writeWords_dirty_gen {b : TxSlotBundle c ms sg ix pid ms.length}
    {dirty : List (Fin ms.length)} {i : Fin ms.length} (hi : i ∈ dirty) (hnd : b.nonDup i = true)
    {s : SvmState} {fs : Contract.Words} (hFit : Contract.Fits (b.acct i).data.size fs) :
    MemStackOr s (Contract.writeWords (b.dataPtr i.val) s fs) (dirtyData b dirty) := by
  induction fs generalizing s with
  | nil => exact MemStackOr.refl s (dirtyData b dirty)
  | cons f rest ih =>
    have hF := hFit f List.mem_cons_self
    have hInfo := (b.slot_info hnd).2.1
    have hData : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
      dataPtr_toNat_of_lt (by omega)
    have hStep : MemStackOr s (s.writeU64 (b.dataPtr i.val + f.1) f.2) (dirtyData b dirty) := by
      intro x hx
      refine mem_writeU64_outside_span s (b.dataPtr i.val + f.1) x f.2 (by
        rw [u64_add_toNat_noWrap (by omega)]
        omega) fun hIn => hx (Or.inr (TxCommitFrame.in_dirtyData hi hnd (off := f.1) (size := 8) (by
          change f.1.toNat + 8 ≤ (b.acct i).data.size
          exact hF) hIn))
    exact hStep.trans_same (ih (fun g hg => hFit g (List.mem_cons_of_mem f hg)))

private theorem writeWords_meta_gen (p : Ptr) (s : SvmState) (fs : Contract.Words) :
    (Contract.writeWords p s fs).cpiHandler = s.cpiHandler ∧
    (Contract.writeWords p s fs).callerProgramId = s.callerProgramId ∧
    (Contract.writeWords p s fs).callerSlotPrivileges = s.callerSlotPrivileges ∧
    (Contract.writeWords p s fs).stackSp = s.stackSp := by
  induction fs generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons f rest ih => exact ih (s.writeU64 (p + f.1) f.2)

private theorem midState_memStackOr_gen {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiEffectHandler ι len α β) (b : TxSlotBundle c ms sg ix pid ms.length)
    (idx : ι → Fin ms.length) (hNd : ∀ j : ι, b.nonDup (idx j) = true) {st w : SvmState}
    (hW : MemStackOr st w (fun _ => False)) {a : α} {slot : UInt64} {bVal : β}
    (hFit₁ : Contract.Fits (b.acct (idx h.first)).data.size (h.fields₁ a slot bVal).words)
    (hFit₂ : Contract.Fits (b.acct (idx h.second)).data.size (h.fields₂ a slot bVal).words) :
    let mid := h.midState (Query.slotCursor b idx) w a slot bVal
    MemStackOr st mid (dirtyData b [idx h.first, idx h.second]) ∧
    mid.cpiHandler = w.cpiHandler ∧ mid.callerProgramId = w.callerProgramId ∧
    mid.callerSlotPrivileges = w.callerSlotPrivileges ∧ mid.stackSp = w.stackSp := by
  let dirty : List (Fin ms.length) := [idx h.first, idx h.second]
  let fs₁ := (h.fields₁ a slot bVal).words
  let fs₂ := (h.fields₂ a slot bVal).words
  let mid1 := Contract.writeWords (b.dataPtr (idx h.first).val) w fs₁
  have hPre1 : MemStackOr st w (dirtyData b dirty) := hW.weaken fun _ hF => False.elim hF
  have hPre2 : MemStackOr w mid1 (dirtyData b dirty) :=
    memStackOr_writeWords_dirty_gen (i := idx h.first) List.mem_cons_self (hNd h.first) hFit₁
  have hPre3 : MemStackOr mid1 (Contract.writeWords (b.dataPtr (idx h.second).val) mid1 fs₂) (dirtyData b dirty) :=
    memStackOr_writeWords_dirty_gen (i := idx h.second) (List.mem_cons_of_mem _ List.mem_cons_self)
      (hNd h.second) hFit₂
  obtain ⟨hH1, hC1, hP1, hS1⟩ := writeWords_meta_gen (b.dataPtr (idx h.first).val) w fs₁
  obtain ⟨hH2, hC2, hP2, hS2⟩ := writeWords_meta_gen (b.dataPtr (idx h.second).val) mid1 fs₂
  exact ⟨hPre1.trans_same (hPre2.trans_same hPre3),
    hH2.trans hH1, hC2.trans hC1, hP2.trans hP1, hS2.trans hS1⟩

/-- Classic SPL Token v1 post-CPI extractor over arbitrary slot index type `ι` (`idx : ι → Fin ms.length`)
    under any `CpiPolicyAgave pid hCpi` (including both `defaultCpiHandler` and `token2022CpiHandler`). -/
theorem spl_after_post_slots {ι α β : Type} (spl : SplTransferCall ι α β)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length) {dirty : List (Fin ms.length)}
    {st mid post : SvmState} {hCpi : VerifyCpiHandler} {a : α} {bVal : β}
    (hPol : CpiPolicyAgave pid hCpi) (hMem : st.mem = b.sPre.mem)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hTokKey : b.key (idx spl.tokProg) = splTokenProgId)
    (hPrefix : MemStackOr st mid (dirtyData b dirty))
    (hHand : mid.cpiHandler = hCpi) (hCaller : mid.callerProgramId = pubkeyToBytes pid)
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ mid.stackSp.toNat) (hSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hwDirty : ∀ j ∈ dirty, WritableSlot b j)
    (hAbsent : CoversAbsentWritable b (idx spl.src :: idx spl.dst :: dirty))
    (hDirtyLive : ∀ j ∈ dirty, (b.acct j).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ acct, c.accts key = some acct → acct.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (idx spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (idx spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hCleanSrc : idx spl.src ∉ dirty) (hCleanDst : idx spl.dst ∉ dirty)
    (hRun : spl.run a bVal (Query.slotCursor b idx) mid = .ok () post) :
    TransferFrame b dirty post (transferSlotsOf spl b idx hNd hNeSD hTokKey) (spl.amount a bVal) ∧
    spl.auth.AuthOk (Query.inputs c ms sg ix pid idx) sg a := by
  let x := Query.inputs c ms sg ix pid idx
  let slots := transferSlotsOf spl b idx hNd hNeSD hTokKey
  have hPreB : MemStackOr b.sPre mid (dirtyData b dirty) := fun z hz => (hPrefix z hz).trans (congrFun hMem z)
  cases hAuth : spl.auth with
  | signer auth =>
    rw [hAuth] at hSpLo
    have hRes := TxCommitFrame.splTransfer_of_memStackOr slots hPol hHand hPriv hMem hPrefix
      (MemStackOr.refl post _) hwDirty hAbsent hDirtyLive hLive hSrcLam hDstLam hCleanSrc hCleanDst
      hSpLo hSpHi
      (by simpa [SplTransferCall.send, hAuth, slots, transferSlotsOf, SplTransferCall.authAcct,
        SplAuthKind.acct, Query.slotCursor] using (spl.run_ok_iff.mp hRun).2)
    exact ⟨hRes.1, by simpa [SplAuthKind.AuthOk, hAuth, x, Query.inputs, slots, transferSlotsOf,
      SplTransferCall.authAcct, SplAuthKind.acct, TxSlotBundle.key, TxSlotBundle.accMeta] using hRes.2⟩
  | pda auth tag seedAcct bump =>
    rw [hAuth] at hSpLo
    obtain ⟨hSeedLo, hSeedNW, hSeedKey⟩ := seedKeyPtr_props_gen (i := idx seedAcct) (hNd seedAcct) hPreB
    have hRes := TxCommitFrame.splTransferSigned_of_memStackOr slots hPol hHand hPriv hMem hPrefix
      (MemStackOr.refl post _) hwDirty hAbsent hDirtyLive hLive hSrcLam hDstLam hCleanSrc hCleanDst
      hSpLo hSpHi hSeedLo hSeedNW
      (by simpa [SplTransferCall.send, hAuth, slots, transferSlotsOf, SplTransferCall.authAcct,
        SplAuthKind.acct, Query.slotCursor] using (spl.run_ok_iff.mp hRun).2)
    refine ⟨hRes.1, fun hNotMem => ?_⟩
    have hDer := hRes.2 (by
      simpa [slots, transferSlotsOf, SplTransferCall.authAcct, SplAuthKind.acct,
        hAuth, TxSlotBundle.key, TxSlotBundle.accMeta, x, Query.inputs] using hNotMem)
    rw [hSeedKey, hCaller] at hDer
    simpa [slots, transferSlotsOf, SplTransferCall.authAcct, SplAuthKind.acct,
      hAuth, TxSlotBundle.key, TxSlotBundle.accMeta, x, Query.inputs] using hDer

private theorem extensionAt_of_mem_agree {s₁ s₂ : SvmState} {ptr : Ptr} {ty : UInt16}
    {rem cur payload : UInt64} (hLo : ACC_MEM_LO.toNat ≤ ptr.toNat)
    (hNW : ptr.toNat + cur.toNat + rem.toNat < 2 ^ 64)
    (hAgree : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s₁.mem x = s₂.mem x)
    (hAt : ExtensionAt s₁ ptr ty rem cur payload) : ExtensionAt s₂ ptr ty rem cur payload := by
  have hRead : ∀ p, ptr.toNat ≤ p.toNat → p.toNat + 2 ≤ 2 ^ 64 → s₁.readU16 p = s₂.readU16 p := fun p h1 h2 =>
    readU16_eq_of_memEqRange h2 fun x hx => hAgree x (Nat.le_trans hLo (Nat.le_trans h1 hx.1))
  have h4v : (4 : UInt64).toNat = 4 := rfl
  have h2v : (2 : UInt64).toNat = 2 := rfl
  induction hAt with
  | @here rem cur h4 hTag hPres hEq =>
    have h4n := UInt64.le_iff_toNat_le.mp h4
    have hCur := u64_add_toNat_noWrap (a := ptr) (b := cur) (by omega)
    have hC2 : (cur + 2).toNat = cur.toNat + 2 := u64_add_toNat_noWrap (by omega)
    have hPC2 : (ptr + (cur + 2)).toNat = ptr.toNat + cur.toNat + 2 := by
      rw [u64_add_toNat_noWrap (by omega), hC2]
      omega
    exact .here h4 ((hRead (ptr + cur) (by omega) (by omega)).symm.trans hTag) hPres
      (by rwa [← hRead (ptr + (cur + 2)) (by omega) (by omega)])
  | @later rem cur sz payload h4 hTag hSz hFits _ ih =>
    have h4n := UInt64.le_iff_toNat_le.mp h4
    have hFn := UInt64.le_iff_toNat_le.mp hFits
    rw [UInt64.toNat_sub_of_le _ _ h4, h4v] at hFn
    have hCur := u64_add_toNat_noWrap (a := ptr) (b := cur) (by omega)
    have hC2 : (cur + 2).toNat = cur.toNat + 2 := u64_add_toNat_noWrap (by omega)
    have hPC2 : (ptr + (cur + 2)).toNat = ptr.toNat + cur.toNat + 2 := by
      rw [u64_add_toNat_noWrap (by omega), hC2]
      omega
    have hSub : (rem - 4 - sz).toNat = rem.toNat - 4 - sz.toNat := by
      rw [UInt64.toNat_sub_of_le (rem - 4) sz hFits, UInt64.toNat_sub_of_le rem 4 h4, h4v]
    have hC4 : (cur + 4).toNat = cur.toNat + 4 := u64_add_toNat_noWrap (by omega)
    have hAdd : (cur + 4 + sz).toNat = cur.toNat + 4 + sz.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hC4]
    exact .later h4
      (fun h => hTag ((hRead (ptr + cur) (by omega) (by omega)).trans h))
      (hSz.trans (congrArg UInt16.toUInt64 (hRead (ptr + (cur + 2)) (by omega) (by omega))))
      hFits (ih (by omega))

private theorem findExtensionOffset_zero_of_absent {mid : SvmState} {mem : UInt64 → UInt8}
    {ptr len : UInt64} {ty : UInt16} {off : UInt64} {s' : SvmState}
    (hLo : ACC_MEM_LO.toNat ≤ ptr.toNat) (hNW : ptr.toNat + len.toNat < 2 ^ 64)
    (hAgree : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → mem x = mid.mem x)
    (hFind : findExtensionOffset ptr len ty { mem := mem } = .ok off s')
    (hBaseOrNoExt : len = BASE_MINT_SIZE ∨
      (TLV_START_OFF ≤ len ∧
       ∀ payload, ¬ ExtensionAt mid ptr ty (len - TLV_START_OFF) TLV_START_OFF payload)) :
    off = 0 := by
  by_cases hZ : off = 0
  · exact hZ
  · exfalso
    have hAt1 := findExtensionOffset_found hFind hZ
    rcases (findExtensionOffset_ok_iff.mp hFind).2 with ⟨_, hZero⟩ | ⟨h166, _, _⟩
    · exact hZ hZero
    · rcases hBaseOrNoExt with hBase | ⟨_, hNoExt⟩
      · exact absurd (hBase ▸ UInt64.le_iff_toNat_le.mp h166) (by decide)
      · have h166n := UInt64.le_iff_toNat_le.mp h166
        have hSub : TLV_START_OFF.toNat + (len - TLV_START_OFF).toNat = len.toNat := by
          rw [UInt64.toNat_sub_of_le _ _ h166]
          omega
        exact hNoExt off (extensionAt_of_mem_agree (s₁ := { mem := mem }) (s₂ := mid)
          hLo (by omega) hAgree hAt1)

/-- `CollateralMintSafe` guarantees `Token2022Cpi.permanentDelegate = false` for any authority. -/
theorem collateralMintSafe_no_permDel {mid : SvmState} {mint tokProg : AccountView} {decimals : UInt8}
    {allowKyc : Bool} {mem : UInt64 → UInt8} {mInfo aInfo : CpiAccountInfo}
    (hSafe : CollateralMintSafe mid mint tokProg decimals allowKyc)
    (hLo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr mint).toNat)
    (hNW : (AccountView.dataPtr mint).toNat + (mid.readU64 (mint + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hAgree : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → mem x = mid.mem x)
    (hPtr : mInfo.dataPtr = AccountView.dataPtr mint)
    (hLen : mInfo.dataLen = mid.readU64 (mint + ABI.accDataLenOffset)) :
    Token2022Cpi.permanentDelegate mem mInfo aInfo = false := by
  unfold Token2022Cpi.permanentDelegate
  rw [hPtr, hLen]
  cases hF : findExtensionOffset (AccountView.dataPtr mint) (mid.readU64 (mint + ABI.accDataLenOffset))
      PermanentDelegate { mem := mem } with
  | err _ _ => rfl
  | ok off s' =>
    have hZ : off = 0 := findExtensionOffset_zero_of_absent hLo hNW hAgree hF (by
      rcases hSafe.2.2.2.2 with hBase | ⟨_, h166, _, _, _, hNoPerm, _⟩
      · exact Or.inl hBase
      · exact Or.inr ⟨h166, hNoPerm⟩)
    subst hZ
    rfl

/-- `CollateralMintSafe` guarantees `Token2022Cpi.transferFee = 0` for any transfer amount. -/
theorem collateralMintSafe_zero_fee {mid : SvmState} {mint tokProg : AccountView} {decimals : UInt8}
    {allowKyc : Bool} {mem : UInt64 → UInt8} {inv : CpiInvocation} {mInfo : CpiAccountInfo} {amt : UInt64}
    (hSafe : CollateralMintSafe mid mint tokProg decimals allowKyc)
    (hLo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr mint).toNat)
    (hNW : (AccountView.dataPtr mint).toNat + (mid.readU64 (mint + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hAgree : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → mem x = mid.mem x)
    (hPtr : mInfo.dataPtr = AccountView.dataPtr mint)
    (hLen : mInfo.dataLen = mid.readU64 (mint + ABI.accDataLenOffset)) :
    Token2022Cpi.transferFee mem inv mInfo amt = 0 := by
  unfold Token2022Cpi.transferFee Token2022Cpi.transferFeeOpt
  rw [hPtr, hLen]
  cases hF : findExtensionOffset (AccountView.dataPtr mint) (mid.readU64 (mint + ABI.accDataLenOffset))
      TransferFeeConfig { mem := mem } with
  | err _ _ => rfl
  | ok off s' =>
    have hZ : off = 0 := findExtensionOffset_zero_of_absent hLo hNW hAgree hF (by
      rcases hSafe.2.2.2.2 with hBase | ⟨_, h166, _, _, _, _, hAllowed⟩
      · exact Or.inl hBase
      · refine Or.inr ⟨h166, fun payload hAt => ?_⟩
        have hRej := hAllowed TransferFeeConfig payload hAt
        cases allowKyc with
        | false => simp [isRejectedMintExtension] at hRej
        | true => simp [isRejectedKycMintExtension] at hRej)
    subst hZ
    rfl

private theorem writeMetasList_bind4_gen (p : Ptr) (a0 a1 a2 a3 : AccountView)
    (w0 sg0 w1 sg1 w2 sg2 w3 sg3 : UInt8) (k : SolanaM Unit) :
    (CPI.writeMeta p a0 w0 sg0 >>= fun _ => CPI.writeMeta (p + 16) a1 w1 sg1 >>= fun _ =>
      CPI.writeMeta (p + 32) a2 w2 sg2 >>= fun _ => CPI.writeMeta (p + 48) a3 w3 sg3 >>= fun _ => k) =
      (writeMetasList p [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2), (a3, w3, sg3)] >>=
        fun _ => k) := by
  simp only [writeMetasList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]

private theorem writeInfosList_bind4_gen (p : Ptr) (a0 a1 a2 a3 : AccountView) (k : SolanaM Unit) :
    (CPI.writeAccountInfo p a0 >>= fun _ => CPI.writeAccountInfo (p + 56) a1 >>= fun _ =>
      CPI.writeAccountInfo (p + 112) a2 >>= fun _ => CPI.writeAccountInfo (p + 168) a3 >>= fun _ => k) =
      (writeInfosList p [a0, a1, a2, a3] >>= fun _ => k) := by
  simp only [writeInfosList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]

private theorem mirrorExecTransferChecked_tok22_core
    {hCpi : VerifyCpiHandler} (hPol22 : CpiPolicyAgaveToken2022 pid hCpi)
    {tokProg src mint dst auth : AccountView} {a signersPtr : Ptr} {amount : UInt64} {decimals : UInt8}
    {s0 sA sPost : SvmState}
    (hHand0 : s0.cpiHandler = hCpi) (hAH : sA.cpiHandler = s0.cpiHandler)
    (hAC : sA.callerProgramId = s0.callerProgramId)
    (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hASp : sA.stackSp = a) (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = src) (hA1 : sA.readU64 (a + 8) = mint)
    (hA2 : sA.readU64 (a + 16) = dst) (hA3 : sA.readU64 (a + 24) = auth)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTok22 : accKey s0 tokProg = splToken2022ProgId)
    (hSrcW : CpiInvokeAuto.AccWindow src) (hMintW : CpiInvokeAuto.AccWindow mint)
    (hDstW : CpiInvokeAuto.AccWindow dst) (hAuthW : CpiInvokeAuto.AccWindow auth)
    (hExec : SplTokenSpecs.mirrorExecTransferChecked tokProg a amount decimals signersPtr sA = .ok () sPost) :
    let buf := a - 344
    ∃ sPrep : SvmState, ∃ proposedMem : UInt64 → UInt8, ∃ inv : CpiInvocation,
      (∀ x : UInt64, ¬ inSpanNat buf 344 x → sPrep.mem x = sA.mem x) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x) ∧
      sPrep.callerProgramId = s0.callerProgramId ∧
      sPrep.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      inv.progKeyPtr = AccountView.keyPtr tokProg ∧
      inv.metasPtr = buf + 40 ∧ inv.metasLen = 4 ∧
      inv.seedsPtr = signersPtr ∧ inv.seedsLen = (if signersPtr == 0 then 0 else 1) ∧
      inv.callerProgramId = s0.callerProgramId ∧
      inv.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      inv.infos = [SplTokenSpecs.tcInfo sA (buf + 104) src, SplTokenSpecs.tcInfo sA (buf + 160) mint,
        SplTokenSpecs.tcInfo sA (buf + 216) dst, SplTokenSpecs.tcInfo sA (buf + 272) auth] ∧
      isToken2022Inv sPrep.mem inv ∧ sPrep.mem inv.dataPtr = 12 ∧
      memReadU64 sPrep.mem (inv.dataPtr + 1) = amount ∧
      cpiPrivilegesValid sPrep.mem inv = true ∧
      token2022CpiHandler sPrep.mem inv = (0, proposedMem) ∧
      (∀ info ∈ inv.infos, memReadU64 sPrep.mem (info.infoPtr + 16) = info.dataLen) ∧
      (∀ x : UInt64, sPost.mem x =
        if cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) then proposedMem x else sPrep.mem x) := by
  iterate 4 replace hExec := LeanSVM.Verify.bind_loadU64_ok hExec
  rw [u64_add_0, hA0, hA1, hA2, hA3] at hExec
  simp only [writeMetasList_bind4_gen, writeInfosList_bind4_gen, bind_ok_iff] at hExec
  obtain ⟨buf, s1, hAlloc, _, sD0, hD0, _, sD1, hD1, _, sD2, hD2, _, sM, hM, _, sI, hI, _, sPrep, hIx, _, _,
    hSys, hReq0⟩ := hExec
  obtain ⟨hRc, rfl⟩ := (require_ok_iff ..).mp hReq0
  cases beq_iff_eq.mp hRc
  have ⟨hBufEq, _, hs1Eq⟩ := SplTokenSpecs.stackAlloc_ok (n := 344) (by decide) (hASp ▸ hALo) hAlloc
  obtain ⟨hNz, -⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hSys
  have h344Lt : (344 : UInt64) < sA.stackSp := UInt64.lt_iff_toNat_lt.mpr
    (Nat.lt_of_le_of_ne (show (344 : UInt64).toNat ≤ sA.stackSp.toNat from hASp ▸ hALo) fun h =>
      hNz (UInt64.toNat_inj.mp (UInt64.toNat_zero.symm ▸ by
        have : (344 : UInt64).toNat = 344 := rfl
        omega)))
  have ⟨_, bg, sc0⟩ := CpiInvokeAuto.CpiScratchBudget.alloc_frame_eq (by decide) ⟨hASp ▸ hALo, hASp ▸ hAHi⟩
    h344Lt (hBufEq.trans (by rw [hASp])).symm
  obtain ⟨sc1, br1, -⟩ := bg.step_op_u64 (hs1Eq ▸ sc0) (k := 328) (by decide) hD0 hD1
  have hD2' : storeU8 (buf + 337) 0 decimals sD1 = .ok () sD2 := by
    simpa only [storeU8, u64_add_0, u64_add_assoc, UInt64.reduceAdd] using hD2
  obtain ⟨_, wD2⟩ := bg.storeU8_step (k := 337) (by decide) hD2'
  have scD2 := sc1.step_storeU8 ((u64_add_0 (buf + 337)).symm ▸ bg.fit (k := 337) (w := 1) (by decide)) hD2'
  let entries : List CpiInvokeAuto.MetaEntry := [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]
  let views := [src, mint, dst, auth]
  let L := CpiInvokeAuto.metasFirstLayout buf entries views signersPtr (if signersPtr == 0 then 0 else 1)
  have windows : ∀ acc ∈ views, CpiInvokeAuto.AccWindow acc := fun acc ha => by
    simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hSrcW
    · exact hMintW
    · exact hDstW
    · exact hAuthW
  have ⟨hEL, hVL⟩ : entries.length = 4 ∧ views.length = 4 := ⟨rfl, rfl⟩
  have fitL : L.Fits buf sA.stackSp := by
    apply bg.fits_metasFirst
    all_goals first | rfl | exact hEL ▸ hVL ▸ by decide | exact hEL ▸ by decide | exact hVL ▸ by decide | decide
  obtain ⟨wire, mPtrEq, scU, wAllMem⟩ := bg.marshal_metasFirst_within (L := L) (wAll := 328) (kM := 40)
    (kI := 104) (wM := 64) (wI := 224) tokProg ⟨buf + 328, 10⟩ fitL scD2 windows rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) hM hI hIx
  have signed := CpiInvokeAuto.signedCall_of_run (call := L.call) hSys
  have hBufA : buf = a - 344 := hBufEq.trans (by rw [hASp])
  have hPrepOut : ∀ x, ¬ inSpanNat (a - 344) 344 x → sPrep.mem x = sA.mem x := fun x hx =>
    scU.outside x (by
      rw [← hBufA] at hx
      unfold inSpanNat at hx
      have : (344 : UInt64).toNat = 344 := rfl
      omega)
  have hPrepAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x := fun x hx =>
    (scU.agreeAccMem (hASp ▸ hAHi) x (Nat.le_trans (by decide) hx)).trans (hAbvA x hx)
  have brPrep := (br1.preserveSpan bg (k1 := 328) (k2 := 337) (w1 := 9) (w2 := 1) (by decide) (by decide)
    rfl (Or.inl (by decide)) wD2).preserveSpan bg (k1 := 328) (k2 := 0) (w1 := 9) (w2 := 328) (by decide)
    (by decide) rfl (Or.inr (by decide)) (by simpa only [u64_add_0] using wAllMem)
  have ⟨hOp12, hBytesAmt⟩ := List.cons.inj (brPrep.2 : memReadBytes sPrep.mem (buf + 328) (1 + 8) = _)
  have hKeyPtr : (AccountView.keyPtr tokProg).toNat = tokProg.toNat + 8 := keyPtr_toNat_of_lt (by omega)
  have hProgKey22 : readPubkey sPrep (L.call.inv sPrep).progKeyPtr = splToken2022ProgId :=
    wire.programPtr ▸ (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      hPrepAbv x (Nat.le_trans (by omega) hx.1)).trans hTok22
  have h22 : isToken2022Inv sPrep.mem (L.call.inv sPrep) :=
    (isProgInv_iff_readPubkey splToken2022ProgId sPrep _).mpr hProgKey22
  have hCpiCall : hCpi sPrep.mem (L.call.inv sPrep) = (0, CpiInvokeAuto.proposal L.call sPrep) :=
    hHand0 ▸ hAH ▸ scU.handler ▸ signed.success
  have hTok22Ok : token2022CpiHandler sPrep.mem (L.call.inv sPrep) =
      (0, CpiInvokeAuto.proposal L.call sPrep) :=
    (hPol22.2 sPrep.mem (L.call.inv sPrep) h22).symm.trans hCpiCall
  have hCallerEq : sPrep.callerProgramId = s0.callerProgramId := scU.caller.trans hAC
  have hPrivEq : sPrep.callerSlotPrivileges = s0.callerSlotPrivileges := scU.privileges.trans hAPriv
  have hInfoDataLen : ∀ info ∈ (L.call.inv sPrep).infos,
      memReadU64 sPrep.mem (info.infoPtr + 16) = info.dataLen := by
    intro info hMemI
    have hDec : ∀ n p, ∀ info ∈ decodeCpiInfos sPrep.mem p n,
        memReadU64 sPrep.mem (info.infoPtr + 16) = info.dataLen := by
      intro n
      induction n with
      | zero =>
        intro _ _ h
        cases h
      | succ k ih =>
        intro p info h
        simp only [decodeCpiInfos, List.mem_cons] at h
        rcases h with rfl | hTail
        · rfl
        · exact ih (p + 56) info hTail
    exact hDec _ _ info hMemI
  refine ⟨sPrep, CpiInvokeAuto.proposal L.call sPrep, L.call.inv sPrep, hPrepOut, hPrepAbv,
    hCallerEq, hPrivEq, wire.programPtr, hBufA ▸ mPtrEq,
    (CpiInvokeAuto.IxHdrReady.of_write (bg.hi0 (w := 40) (by decide)) hIx).2.2.2.1,
    rfl, rfl, hCallerEq, hPrivEq, ?_, h22, wire.dataPtr ▸ hOp12,
    wire.dataPtr ▸ ((memReadU64_eq_readU64 sPrep _).trans
      (CpiInvokeAuto.BytesReady.to_readU64 ⟨u64_add_assoc buf 328 1 ▸
        Nat.le_of_lt (bg.lim (k := 329) (w := 8) (by decide)), hBytesAmt⟩)),
    signed.privileges, hTok22Ok, hInfoDataLen, signed.writeback⟩
  simpa only [show L.call.infosPtr = buf + 104 from rfl, show L.views = views from rfl, views,
    expectedCpiInfosList, expectedCpiInfo, u64_add_assoc, UInt64.reduceAdd, hBufA] using wire.infos

private theorem cpiMetaAllowsWrite_of_calleeWritable {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {k : Nat} {info : CpiAccountInfo} (h : cpiCalleeIsWritable mem inv k info = true) :
    cpiMetaAllowsWrite mem inv info = true ∧ (cpiCallerPrivileges inv.callerSlotPrivileges mem info).2 = true := by
  unfold cpiCalleeIsWritable at h
  split at h
  · cases h
  · next hNot =>
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hNot
    rcases hNot with ⟨⟨hCallerW, hMLen⟩, hMPtr⟩
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true] at h
      refine ⟨?_, hCallerW⟩
      unfold cpiMetaAllowsWrite
      simp only [hCallerW, Bool.not_true, hMLen, hMPtr, Bool.or_self, Bool.false_eq_true, ↓reduceIte, h.2]
    · cases h

private theorem cpiCallerPriv_tcInfo_eq {mid sPrep sA : SvmState} {ip : Ptr} {acc : AccountView}
    (hLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hNW : acc.toNat + 88 < 2 ^ 64)
    (hPrivEq : sPrep.callerSlotPrivileges = mid.callerSlotPrivileges)
    (hAbv : ∀ z : UInt64, ACC_MEM_LO.toNat ≤ z.toNat → sPrep.mem z = mid.mem z) :
    (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem (SplTokenSpecs.tcInfo sA ip acc)).1 =
      SplTokenSpecs.accCallerSigner mid acc ∧
    (cpiCallerPrivileges sPrep.callerSlotPrivileges sPrep.mem (SplTokenSpecs.tcInfo sA ip acc)).2 =
      SplTokenSpecs.accCallerWritable mid acc := by
  unfold cpiCallerPrivileges SplTokenSpecs.accCallerSigner SplTokenSpecs.accCallerWritable SplTokenSpecs.tcInfo
  dsimp only
  rw [hPrivEq]
  have h1 : acc + ABI.accLamportsOffset - 71 = acc + ABI.accIsSignerOffset := by
    have h72 : ABI.accLamportsOffset = (72 : UInt64) := rfl
    have h1v : ABI.accIsSignerOffset = (1 : UInt64) := rfl
    rw [h72, h1v]
    apply UInt64.toNat_inj.mp
    have h72n : (72 : UInt64).toNat = 72 := rfl
    have h71n : (71 : UInt64).toNat = 71 := rfl
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have hA72 : (acc + 72).toNat = acc.toNat + 72 := u64_add_toNat_noWrap (by omega)
    rw [u64_sub_toNat_noWrap (by omega), hA72, u64_add_toNat_noWrap (by omega)]
    omega
  have h2 : acc + ABI.accLamportsOffset - 70 = acc + ABI.accIsWritableOffset := by
    have h72 : ABI.accLamportsOffset = (72 : UInt64) := rfl
    have h2v : ABI.accIsWritableOffset = (2 : UInt64) := rfl
    rw [h72, h2v]
    apply UInt64.toNat_inj.mp
    have h72n : (72 : UInt64).toNat = 72 := rfl
    have h70n : (70 : UInt64).toNat = 70 := rfl
    have h2n : (2 : UInt64).toNat = 2 := rfl
    have hA72 : (acc + 72).toNat = acc.toNat + 72 := u64_add_toNat_noWrap (by omega)
    rw [u64_sub_toNat_noWrap (by omega), hA72, u64_add_toNat_noWrap (by omega)]
    omega
  have hm1 : sPrep.mem (acc + ABI.accIsSignerOffset) = mid.mem (acc + ABI.accIsSignerOffset) :=
    hAbv _ (by
      have h1n : ABI.accIsSignerOffset.toNat = 1 := rfl
      rw [u64_add_toNat_noWrap (by omega)]
      omega)
  have hm2 : sPrep.mem (acc + ABI.accIsWritableOffset) = mid.mem (acc + ABI.accIsWritableOffset) :=
    hAbv _ (by
      have h2n : ABI.accIsWritableOffset.toNat = 2 := rfl
      rw [u64_add_toNat_noWrap (by omega)]
      omega)
  cases mid.callerSlotPrivileges (acc + ABI.accLamportsOffset) with
  | some p => exact ⟨rfl, rfl⟩
  | none =>
    cases mid.callerSlotPrivileges (AccountView.keyPtr acc) with
    | some p => exact ⟨rfl, rfl⟩
    | none => simp only [h1, h2, hm1, hm2, and_self]

private theorem tok22_mint_ne_acct {mid : SvmState} {mint acct tokProg : AccountView} {dec : UInt8}
    {allowKyc : Bool}
    (hAcct : TokenAccount2022Valid mid acct tokProg)
    (hMint : CollateralMintSafe mid mint tokProg dec allowKyc) :
    acct ≠ mint := by
  intro hEq
  subst hEq
  rcases hAcct.2 with h165 | ⟨_, h166A, _, hTyA⟩
  · rcases hMint.2.2.2.2 with h82 | ⟨_, h166M, _, _, _, _, _⟩
    · exact absurd (h165.symm.trans h82) (by decide)
    · exact absurd (h165 ▸ UInt64.le_iff_toNat_le.mp h166M) (by decide)
  · rcases hMint.2.2.2.2 with h82 | ⟨_, _, _, _, hTyM, _, _⟩
    · exact absurd (h82 ▸ UInt64.le_iff_toNat_le.mp h166A) (by decide)
    · exact absurd (hTyA.symm.trans hTyM) (by decide)

private theorem tok22_writeback_data_u64 {sPrep sPost : SvmState} {proposedMem : UInt64 → UInt8}
    {inv : CpiInvocation} {info : CpiAccountInfo} {off : UInt64}
    (hMemPost : ∀ x, sPost.mem x =
      if cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) then proposedMem x else sPrep.mem x)
    (hActive : info ∈ cpiActiveInfos sPrep.mem inv)
    (hWrt : cpiMetaAllowsWrite sPrep.mem inv info = true)
    (hOwn : memEq32 sPrep.mem info.ownerPtr inv.progKeyPtr = true)
    (hNW : info.dataPtr.toNat + off.toNat + 8 < 2 ^ 64)
    (hPadNW : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (hLenPres : memReadU64 proposedMem (info.infoPtr + 16) = info.dataLen)
    (hFits : off.toNat + 8 ≤ info.dataLen.toNat)
    (hFitsMax : off.toNat + 8 ≤ MAX_ACCOUNT_DATA_LEN.toNat) :
    sPost.readU64 (info.dataPtr + off) = memReadU64 proposedMem (info.dataPtr + off) := by
  rw [memReadU64_eq_readU64 { mem := proposedMem }]
  have hBase : (info.dataPtr + off).toNat = info.dataPtr.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
  unfold inSpan at hx
  have hHit : cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) = true := by
    refine List.any_eq_true.mpr ⟨info, hActive, ?_⟩
    have hDiffNat : (x - info.dataPtr).toNat < off.toNat + 8 := by
      rw [u64_sub_toNat_noWrap (by omega)]
      omega
    have hDiff : x - info.dataPtr < info.dataLen :=
      UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hDiffNat hFits)
    have hDiffMax : x - info.dataPtr < MAX_ACCOUNT_DATA_LEN :=
      UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hDiffNat hFitsMax)
    have hPad : info.dataLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [u64_add_toNat_noWrap hPadNW]
      omega
    have hCapEq : cpiCappedDataLen info.dataLen info.dataLen = info.dataLen := by
      unfold cpiCappedDataLen
      simp only [hPad, ↓reduceIte, ite_self]
    have hLtWb : x - info.dataPtr < cpiWritebackDataLen info.dataLen (memReadU64 proposedMem (info.infoPtr + 16)) := by
      rw [hLenPres]
      unfold cpiWritebackDataLen
      rw [hCapEq]
      split
      · exact hDiff
      · exact hDiffMax
    simp only [cpiAccountWritable, cpiWriteWindowOf, hWrt, hOwn, CpiWriteWindow.contains]
    cases cpiModeOf sPrep inv with
    | direct => simp [hLtWb]
    | committed => simp [hLtWb]
  rw [hMemPost x, hHit]
  rfl

private theorem tok22_patch_in_span {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} {z : UInt64} {p : Token2022Cpi.Patch}
    (hSNW : src.dataPtr.toNat + 165 < 2 ^ 64) (hDNW : dst.dataPtr.toNat + 165 < 2 ^ 64)
    (hSelfF : Token2022Cpi.selfTransfer mem src dst = false)
    (hZeroFee : Token2022Cpi.transferFee mem inv mint (memReadU64 mem (inv.dataPtr + 1)) = 0)
    (hp : p ∈ Token2022Cpi.transferPatches mem inv src mint dst auth)
    (hin : inSpanNat p.base p.size z) :
    inSpan (src.dataPtr + 64) 65 z ∨ inSpan (dst.dataPtr + 64) 8 z := by
  unfold Token2022Cpi.transferPatches at hp
  dsimp only at hp
  rw [hSelfF, hZeroFee] at hp
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, List.append_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have hS64 : (src.dataPtr + 64).toNat = src.dataPtr.toNat + 64 :=
    u64_add_toNat_noWrap (by omega)
  have hD64 : (dst.dataPtr + 64).toNat = dst.dataPtr.toNat + 64 :=
    u64_add_toNat_noWrap (by omega)
  have h65 : (65 : UInt64).toNat = 65 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rcases hp with (rfl | rfl) | hEx
  · left
    simp only [Token2022Cpi.wordPatch, inSpanNat, inSpan] at hin ⊢
    omega
  · right
    simp only [Token2022Cpi.wordPatch, inSpanNat, inSpan] at hin ⊢
    omega
  · split at hEx
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hEx
      rcases hEx with rfl | hClr
      · left
        have h121v : (121 : UInt64).toNat = 121 := rfl
        have h121 : (src.dataPtr + 121).toNat = src.dataPtr.toNat + 121 :=
          u64_add_toNat_noWrap (by omega)
        simp only [Token2022Cpi.wordPatch, inSpanNat, inSpan] at hin ⊢
        omega
      · split at hClr
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hClr
          subst hClr
          left
          have h72v : (72 : UInt64).toNat = 72 := rfl
          have h72 : (src.dataPtr + 72).toNat = src.dataPtr.toNat + 72 :=
            u64_add_toNat_noWrap (by omega)
          simp only [inSpanNat, inSpan] at hin ⊢
          omega
        · cases hClr
    · cases hEx

private theorem tok22_commit_of_frame {b : TxSlotBundle c ms sg ix pid ms.length}
    {dirty : List (Fin ms.length)} {st mid post : SvmState} {srcI dstI : Fin ms.length} {amount : UInt64}
    (hMem : st.mem = b.sPre.mem) (hSrcNd : b.nonDup srcI = true) (hDstNd : b.nonDup dstI = true)
    (hPrefix : MemStackOr st mid (dirtyData b dirty))
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hwDirty : ∀ j ∈ dirty, WritableSlot b j)
    (hAbsent : CoversAbsentWritable b (srcI :: dstI :: dirty))
    (hDirtyLive : ∀ j ∈ dirty, (b.acct j).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ acct, c.accts key = some acct → acct.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr srcI.val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr dstI.val + ABI.accLamportsOffset) ≠ 0)
    (hCleanSrc : srcI ∉ dirty) (hCleanDst : dstI ∉ dirty)
    (hSrcSizeGe : 165 ≤ (b.acct srcI).data.size) (hDstSizeGe : 165 ≤ (b.acct dstI).data.size)
    (hSrcWrtMid : SplTokenSpecs.accCallerWritable mid (b.slotPtr srcI.val) = true)
    (hDstWrtMid : SplTokenSpecs.accCallerWritable mid (b.slotPtr dstI.val) = true)
    (hAmtLe : amount.toNat ≤ (splBalance mid (b.slotPtr srcI.val)).toNat)
    (hNoOv : (splBalance mid (b.slotPtr dstI.val)).toNat + amount.toNat < 2 ^ 64)
    (hSrcPostBal : splBalance post (b.slotPtr srcI.val) = splBalance mid (b.slotPtr srcI.val) - amount)
    (hDstPostBal : splBalance post (b.slotPtr dstI.val) = splBalance mid (b.slotPtr dstI.val) + amount)
    (hCpiFrame : ∀ z : UInt64, ACC_MEM_LO.toNat ≤ z.toNat →
      ¬ inSpan (b.dataPtr srcI.val + 64) 65 z →
      ¬ inSpan (b.dataPtr dstI.val + 64) 8 z → post.mem z = mid.mem z) :
    TokenTransferCommit b dirty post srcI dstI amount := by
  have hPreB : MemStackOr b.sPre mid (dirtyData b dirty) := fun z hz => (hPrefix z hz).trans (congrFun hMem z)
  have hStLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h64v : (64 : UInt64).toNat = 64 := rfl
  have h65v : (65 : UInt64).toNat = 65 := rfl
  have h8v : (8 : UInt64).toNat = 8 := rfl
  have hSrcInfo := b.slot_info hSrcNd
  have hDstInfo := b.slot_info hDstNd
  have hSrcNW := hSrcInfo.2.1
  have hDstNW := hDstInfo.2.1
  have hSrcData : (b.dataPtr srcI.val).toNat = (b.slotPtr srcI.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hDstData : (b.dataPtr dstI.val).toNat = (b.slotPtr dstI.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hCpiSlots : ∀ z, ACC_MEM_LO.toNat ≤ z.toNat →
      ¬ b.inDirtySlots ([srcI, dstI].map Fin.val) z → post.mem z = mid.mem z :=
    TxCommitFrame.transfer_slotFrame hSrcNd hDstNd fun z hz hNotF =>
      hCpiFrame z hz (fun h => hNotF (Or.inl h)) (fun h => hNotF (Or.inr (Or.inl h)))
  have hHdrPost : ∀ (j : Fin ms.length), b.nonDup j = true →
      AccMemUnchanged mid post (b.slotPtr j.val) 88 := fun j hj z hz => by
    have hi := b.slot_info hj
    have hiNW := hi.2.1
    have hSrcNW := hSrcInfo.2.1
    have hDstNW := hDstInfo.2.1
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hzLo : ACC_MEM_LO.toNat ≤ z.toNat := by
      unfold inSpan at hz
      have := hi.1
      omega
    have hS64 : (b.dataPtr srcI.val + 64).toNat = (b.slotPtr srcI.val).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by omega), hSrcData]
      omega
    have hD64 : (b.dataPtr dstI.val + 64).toNat = (b.slotPtr dstI.val).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by omega), hDstData]
      omega
    refine (hCpiFrame z hzLo ?_ ?_).symm
    · intro hIn
      unfold inSpan at hz hIn
      by_cases hEq : j = srcI
      · subst hEq
        omega
      · rcases TxCommitFrame.slotDisjoint hEq hj hSrcNd with sep | sep
        · omega
        · omega
    · intro hIn
      unfold inSpan at hz hIn
      by_cases hEq : j = dstI
      · subst hEq
        omega
      · rcases TxCommitFrame.slotDisjoint hEq hj hDstNd with sep | sep
        · omega
        · omega
  have hReadbackTok : ∀ (k : Fin ms.length) (hnd : b.nonDup k = true) (hClean : k ∉ dirty)
      (hSizeGe : 165 ≤ (b.acct k).data.size) (hLam : post.readU64 (b.slotPtr k.val + ABI.accLamportsOffset) ≠ 0)
      (hWrtMid : SplTokenSpecs.accCallerWritable mid (b.slotPtr k.val) = true),
      SlotReadback b post k ∧ splBalance mid (b.slotPtr k.val) = (b.acct k).splAmount ∧
      ((commitTx c ms sg post).acctOrEmpty (b.key k)).splAmount = splBalance post (b.slotPtr k.val) := by
    intro k hnd hClean hSizeGe hLam hWrtMid
    have hInfoK := b.slot_info hnd
    have hInfoKNW := hInfoK.2.1
    have hWMeta : metaIsWritable ms (b.key k) = true :=
      (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid b.hB hPriv
        (Nat.lt_of_lt_of_le k.isLt b.hLen) (b.hNonDup k hnd)).mp hWrtMid
    have hHeadAll : AccMemUnchanged b.sPre post (b.slotPtr k.val) 88 :=
      (b.hdr_unchanged_of_inDirtyDataSlots hPreB hnd).trans (hHdrPost k hnd)
    have hRB := (TxCommitFrame.readback_of_header ⟨hnd, hWMeta⟩
      (by
        have hPreL := (b.slot_info hnd).2.2.2.2.2.1
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have hInfoKLo := hInfoK.1
        have hEqL := hHeadAll.readU64 (off := ABI.accLamportsOffset)
          ⟨by omega, by omega⟩ (by decide)
        intro hz
        exact hLam (hEqL.symm.trans (hPreL.trans hz))) hHeadAll).1
    have hCleanPre := (b.slot_unchanged_of_memStackOr
      (hPreB.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) hnd (fun hM => hClean (by
        obtain ⟨j, hj, he⟩ := List.mem_map.mp hM
        exact (Fin.ext he) ▸ hj))).2
    have hPreBal : splBalance mid (b.slotPtr k.val) = (b.acct k).splAmount := by
      unfold splBalance ChainAcct.splAmount
      change mid.readU64 (b.dataPtr k.val + 64) = _
      have hvData := (b.slot_spanValid hnd).1
      have hFits : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (UInt64.ofNat (b.acct k).data.size).toNat := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
        omega
      rw [← hCleanPre.readU64 hvData hFits]
      exact serializeTx_slot_readU64 c ms sg ix pid b.hB
        (Nat.lt_of_lt_of_le k.isLt b.hLen) (b.hNonDup k hnd) 64 (by
          change 72 ≤ (b.acct k).data.size
          omega)
    have hPostBal : ((commitTx c ms sg post).acctOrEmpty (b.key k)).splAmount =
        splBalance post (b.slotPtr k.val) := by
      unfold splBalance ChainAcct.splAmount
      rw [hRB.data_eq, byteArrayReadU64_readByteArray _ _ _ _ (by omega) (by
        have := hRB.span_valid.2
        omega)]
      rfl
    exact ⟨hRB, hPreBal, hPostBal⟩
  have hSrcRB := hReadbackTok srcI hSrcNd hCleanSrc hSrcSizeGe hSrcLam hSrcWrtMid
  have hDstRB := hReadbackTok dstI hDstNd hCleanDst hDstSizeGe hDstLam hDstWrtMid
  have hCoreRB : ∀ j ∈ dirty, SlotReadback b post j ∧
      ((commitTx c ms sg post).acctOrEmpty (b.key j)).lamports = (b.acct j).lamports := fun j hj =>
    TxCommitFrame.readback_of_header (hwDirty j hj) (hDirtyLive j hj)
      ((b.hdr_unchanged_of_inDirtyDataSlots hPreB (hwDirty j hj).1).trans (hHdrPost j (hwDirty j hj).1))
  have hFrame : TxCommitFrame.Frame b (srcI :: dstI :: dirty) post := by
    constructor
    · intro key hClean
      refine TxCommitFrame.accts_unchanged_of_slotFrame ?_ hAbsent hClean (hLive key)
      intro z hLo hz
      have hAcc : ¬ z.toNat < STACK_MEM_HI.toNat := Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_lt hStLt) hLo)
      have hData : ¬ dirtyData b dirty z := fun h => by
        obtain ⟨j, hj, hnd, hIn⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
        exact hz ⟨j, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj), hnd, hIn⟩
      have hCpiOut : ¬ b.inDirtySlots ([srcI, dstI].map Fin.val) z := fun ⟨j, hj, hnd, hIn⟩ =>
        hz ⟨j, by simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
          List.mem_append_left (dirty.map Fin.val) hj, hnd, hIn⟩
      exact (hCpiSlots z hLo hCpiOut).trans (hPreB z (fun h => h.elim hAcc hData))
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hSrcRB.1
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hDstRB.1
      · exact (hCoreRB j hj).1
  refine ⟨hFrame, hSrcRB.2.1 ▸ hAmtLe, hDstRB.2.1 ▸ hNoOv, ?_, ?_, ?_⟩
  · rw [hSrcRB.2.2, hSrcPostBal, hSrcRB.2.1]
  · rw [hDstRB.2.2, hDstPostBal, hDstRB.2.1]
  · intro key hNS hND
    by_cases hMemD : key ∈ dirtyKeys b dirty
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hMemD
      exact (hCoreRB j hj).2
    · apply congrArg ChainAcct.lamports (hFrame.acct_unchanged _)
      simpa only [dirtyKeys, List.map_cons, List.mem_cons, not_or] using ⟨hNS, hND, hMemD⟩

private theorem tok22_mirror_commit {ι α β : Type} (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length) {dirty : List (Fin ms.length)}
    {st mid sA post : SvmState} {hCpi : VerifyCpiHandler} {a : α} {bVal : β} {aPtr signersPtr : Ptr}
    (hPol22 : CpiPolicyAgaveToken2022 pid hCpi) (hMem : st.mem = b.sPre.mem)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hTok22 : b.key (idx spl.tokProg) = splToken2022ProgId)
    (hPrefix : MemStackOr st mid (dirtyData b dirty))
    (hHand : mid.cpiHandler = hCpi) (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hwDirty : ∀ j ∈ dirty, WritableSlot b j)
    (hAbsent : CoversAbsentWritable b (idx spl.src :: idx spl.dst :: dirty))
    (hDirtyLive : ∀ j ∈ dirty, (b.acct j).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ acct, c.accts key = some acct → acct.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (idx spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (idx spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hCleanSrc : idx spl.src ∉ dirty) (hCleanDst : idx spl.dst ∉ dirty)
    (hSrc22 : TokenAccount2022Valid mid (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.tokProg).val))
    (hDst22 : TokenAccount2022Valid mid (b.slotPtr (idx spl.dst).val) (b.slotPtr (idx spl.tokProg).val))
    (hMintSafe : CollateralMintSafe mid (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.tokProg).val)
      (spl.decimals a) allowKyc)
    (hAH : sA.cpiHandler = mid.cpiHandler) (hAC : sA.callerProgramId = mid.callerProgramId)
    (hAPriv : sA.callerSlotPrivileges = mid.callerSlotPrivileges) (hASp : sA.stackSp = aPtr)
    (hALo : 344 ≤ aPtr.toNat) (hAHi : aPtr.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ z : UInt64, ACC_MEM_LO.toNat ≤ z.toNat → sA.mem z = mid.mem z)
    (hA0 : sA.readU64 aPtr = b.slotPtr (idx spl.src).val)
    (hA1 : sA.readU64 (aPtr + 8) = b.slotPtr (idx spl.mint).val)
    (hA2 : sA.readU64 (aPtr + 16) = b.slotPtr (idx spl.dst).val)
    (hA3 : sA.readU64 (aPtr + 24) = b.slotPtr (idx spl.authAcct).val)
    (hExec : SplTokenSpecs.mirrorExecTransferChecked (b.slotPtr (idx spl.tokProg).val) aPtr
      (spl.amount a bVal) (spl.decimals a) signersPtr sA = .ok () post) :
    TokenTransferCommit b dirty post (idx spl.src) (idx spl.dst) (spl.amount a bVal) ∧
    (b.key (idx spl.authAcct) ∈ sg ∨
      ∃ sPrep : SvmState, (∀ z : UInt64, ¬ inSpanNat (aPtr - 344) 344 z → sPrep.mem z = sA.mem z) ∧
        (∀ z : UInt64, ACC_MEM_LO.toNat ≤ z.toNat → sPrep.mem z = mid.mem z) ∧
        cpiSignedBySeeds sPrep.mem mid.callerProgramId (AccountView.keyPtr (b.slotPtr (idx spl.authAcct).val))
          signersPtr (if signersPtr == 0 then 0 else 1) = true) := by
  have hPreB : MemStackOr b.sPre mid (dirtyData b dirty) := fun z hz => (hPrefix z hz).trans (congrFun hMem z)
  have hHdrOf := fun (j : ι) => b.slot_hdr_info_of_unchanged (hNd j)
    (b.hdr_unchanged_of_inDirtyDataSlots hPreB (hNd j))
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPadM : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hStLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h8v : (8 : UInt64).toNat = 8 := rfl
  have h32v : (32 : UInt64).toNat = 32 := rfl
  have h64v : (64 : UInt64).toNat = 64 := rfl
  have h65v : (65 : UInt64).toNat = 65 := rfl
  have h80v : ABI.accDataLenOffset.toNat = 80 := rfl
  have hWinOf := fun (j : ι) => CpiInvokeAuto.AccWindow.of_inAccMem88
    (by
      have hj := b.slot_info (hNd j)
      have hjNW := hj.2.1
      exact ⟨Nat.le_trans (Nat.le_of_lt hStLt) hj.1, by omega⟩)
  have hTokInfo := b.slot_info (hNd spl.tokProg)
  have hSrcInfo := b.slot_info (hNd spl.src)
  have hDstInfo := b.slot_info (hNd spl.dst)
  have hMintInfo := b.slot_info (hNd spl.mint)
  have hAuthInfo := b.slot_info (hNd spl.authAcct)
  have hTokNW := hTokInfo.2.1
  have hSrcNW0 := hSrcInfo.2.1
  have hDstNW0 := hDstInfo.2.1
  have hMintNW0 := hMintInfo.2.1
  have hAuthNW0 := hAuthInfo.2.1
  obtain ⟨sPrep, proposedMem, inv, hPrepOut, hPrepAbv, hPrepCaller, hPrepPriv,
    hInvProg, hInvMetasPtr, hInvMetasLen, hInvSeedsPtr, hInvSeedsLen, hInvCaller, hInvPriv,
    hInvInfos, h22, hOp12, hAmt, hPrivOk, hTok22Ok, hInfoDataLen, hMemPost⟩ :=
    mirrorExecTransferChecked_tok22_core hPol22 hHand hAH hAC hAPriv hASp hALo hAHi hAbvA
      hA0 hA1 hA2 hA3 hTokInfo.1 (by omega) ((hHdrOf spl.tokProg).1.trans hTok22)
      (hWinOf spl.src) (hWinOf spl.mint) (hWinOf spl.dst) (hWinOf spl.authAcct) hExec
  obtain ⟨sI, mI, dI, aI, hInf', hChk, _, hAmtLe, hBal, hPFrame, -, -⟩ :=
    token2022_transferChecked_effect h22 hOp12 hTok22Ok
  have hEqInf := hInvInfos.symm.trans hInf'
  simp only [List.cons.injEq, and_true] at hEqInf
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hEqInf
  have hSrcData : (b.dataPtr (idx spl.src).val).toNat = (b.slotPtr (idx spl.src).val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hDstData : (b.dataPtr (idx spl.dst).val).toNat = (b.slotPtr (idx spl.dst).val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hMintData : (b.dataPtr (idx spl.mint).val).toNat = (b.slotPtr (idx spl.mint).val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hSizeGeOf : ∀ j : ι, TokenAccount2022Valid mid (b.slotPtr (idx j).val) (b.slotPtr (idx spl.tokProg).val) →
      165 ≤ (b.acct (idx j)).data.size := fun j hV => by
    have hj := b.slot_info (hNd j)
    have hjNW := hj.2.1
    have hSzLt : (b.acct (idx j)).data.size < 2 ^ 64 := by omega
    have hSzNat : (mid.readU64 (b.slotPtr (idx j).val + ABI.accDataLenOffset)).toNat = (b.acct (idx j)).data.size := by
      rw [(hHdrOf j).2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
    rcases hV.2 with h165 | ⟨_, h166, _, _⟩
    · rw [← hSzNat, h165]
      decide
    · have h166n := UInt64.le_iff_toNat_le.mp h166
      have hTlv : TLV_START_OFF.toNat = 166 := rfl
      rw [hSzNat] at h166n
      omega
  have hSrcSizeGe := hSizeGeOf spl.src hSrc22
  have hDstSizeGe := hSizeGeOf spl.dst hDst22
  have hReadLenSA : ∀ j : ι, sA.readU64 (b.slotPtr (idx j).val + ABI.accDataLenOffset) =
      mid.readU64 (b.slotPtr (idx j).val + ABI.accDataLenOffset) := fun j => by
    have hj := b.slot_info (hNd j)
    have hjNW := hj.2.1
    have h80 : (b.slotPtr (idx j).val + ABI.accDataLenOffset).toNat = (b.slotPtr (idx j).val).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun z hz => hAbvA z (by
      unfold inSpan at hz
      have := hj.1
      omega)
  have hMintLenNat : (mid.readU64 (b.slotPtr (idx spl.mint).val + ABI.accDataLenOffset)).toNat =
      (b.acct (idx spl.mint)).data.size := by
    have hMintNW := hMintInfo.2.1
    rw [(hHdrOf spl.mint).2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hMintLo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (b.slotPtr (idx spl.mint).val)).toNat := by
    change ACC_MEM_LO.toNat ≤ (b.dataPtr (idx spl.mint).val).toNat
    have := hMintInfo.1
    omega
  have hMintDataNW : (AccountView.dataPtr (b.slotPtr (idx spl.mint).val)).toNat +
      (mid.readU64 (b.slotPtr (idx spl.mint).val + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
    change (b.dataPtr (idx spl.mint).val).toNat + _ < 2 ^ 64
    have := hMintInfo.2.1
    omega
  have hZeroFee : Token2022Cpi.transferFee sPrep.mem inv
      (SplTokenSpecs.tcInfo sA (aPtr - 344 + 160) (b.slotPtr (idx spl.mint).val)) (spl.amount a bVal) = 0 :=
    collateralMintSafe_zero_fee hMintSafe hMintLo hMintDataNW hPrepAbv rfl (hReadLenSA spl.mint)
  have hKeyPrep : ∀ j : ι, readPubkey sPrep (AccountView.keyPtr (b.slotPtr (idx j).val)) = b.key (idx j) := fun j => by
    have hj := b.slot_info (hNd j)
    have hjNW := hj.2.1
    have hkp : (AccountView.keyPtr (b.slotPtr (idx j).val)).toNat = (b.slotPtr (idx j).val).toNat + 8 :=
      keyPtr_toNat_of_lt (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun z hz => hPrepAbv z (by
      unfold inSpan at hz
      have := hj.1
      omega)).trans (hHdrOf j).1
  have hSelfF : Token2022Cpi.selfTransfer sPrep.mem
      (SplTokenSpecs.tcInfo sA (aPtr - 344 + 104) (b.slotPtr (idx spl.src).val))
      (SplTokenSpecs.tcInfo sA (aPtr - 344 + 216) (b.slotPtr (idx spl.dst).val)) = false := by
    rw [Token2022Cpi.selfTransfer, Bool.eq_false_iff, Ne, memEq32_iff_readPubkey sPrep]
    dsimp only [SplTokenSpecs.tcInfo]
    rw [hKeyPrep spl.src, hKeyPrep spl.dst]
    exact b.key_ne hNeSD (hNd spl.src) (hNd spl.dst)
  have hMintNeDst : memEq32 sPrep.mem (AccountView.keyPtr (b.slotPtr (idx spl.mint).val))
      (AccountView.keyPtr (b.slotPtr (idx spl.dst).val)) = false := by
    rw [Bool.eq_false_iff, Ne, memEq32_iff_readPubkey sPrep, hKeyPrep spl.mint, hKeyPrep spl.dst]
    intro hEqK
    have hEqIdx : idx spl.mint = idx spl.dst := Classical.byContradiction fun hNe =>
      b.key_ne hNe (hNd spl.mint) (hNd spl.dst) hEqK
    exact tok22_mint_ne_acct hDst22 hMintSafe (congrArg (fun k : Fin ms.length => b.slotPtr k.val) hEqIdx.symm)
  have hChk' := hChk
  unfold Token2022Cpi.transferChecks at hChk'
  dsimp only at hChk'
  simp only [Bool.and_eq_true, and_assoc] at hChk'
  obtain ⟨_, _, _, _, _, _, _, hSrcWrtC, hDstWrtC, hAuthSigC, hSrcOwnC, hDstOwnC, _⟩ := hChk'
  obtain ⟨hSrcMetaW, hSrcCallerW⟩ := cpiMetaAllowsWrite_of_calleeWritable hSrcWrtC
  obtain ⟨hDstMetaW, hDstCallerW⟩ := cpiMetaAllowsWrite_of_calleeWritable hDstWrtC
  have hSrcActive : SplTokenSpecs.tcInfo sA (aPtr - 344 + 104) (b.slotPtr (idx spl.src).val) ∈
      cpiActiveInfos sPrep.mem inv := by
    refine mem_cpiActiveInfos_of_writable_find? sPrep.mem inv _ hPrivOk hSrcMetaW ?_
    rw [hInvInfos, List.find?_cons, memEq32_self]
  have hDstActive : SplTokenSpecs.tcInfo sA (aPtr - 344 + 216) (b.slotPtr (idx spl.dst).val) ∈
      cpiActiveInfos sPrep.mem inv := by
    refine mem_cpiActiveInfos_of_writable_find? sPrep.mem inv _ hPrivOk hDstMetaW ?_
    rw [hInvInfos, List.find?_cons, show memEq32 sPrep.mem _ _ = false from hSelfF,
      List.find?_cons, show memEq32 sPrep.mem _ _ = false from hMintNeDst,
      List.find?_cons, memEq32_self]
  -- Patch containment via `tok22_patch_in_span`
  have hPropKeepOf : ∀ z : UInt64,
      ¬ inSpan (b.dataPtr (idx spl.src).val + 64) 65 z →
      ¬ inSpan (b.dataPtr (idx spl.dst).val + 64) 8 z →
      proposedMem z = sPrep.mem z := fun z hNS hND => by
    apply hPFrame z
    intro p hp hin
    have hSrcNW := hSrcInfo.2.1
    have hDstNW := hDstInfo.2.1
    have hSrcD165 : (b.dataPtr (idx spl.src).val).toNat + 165 < 2 ^ 64 := by omega
    have hDstD165 : (b.dataPtr (idx spl.dst).val).toNat + 165 < 2 ^ 64 := by omega
    rcases tok22_patch_in_span hSrcD165 hDstD165 hSelfF (by rwa [hAmt]) hp hin with hS | hD
    · exact hNS hS
    · exact hND hD
  have hCpiFrame : ∀ z : UInt64, ACC_MEM_LO.toNat ≤ z.toNat →
      ¬ inSpan (b.dataPtr (idx spl.src).val + 64) 65 z →
      ¬ inSpan (b.dataPtr (idx spl.dst).val + 64) 8 z →
      post.mem z = mid.mem z := fun z hz hNS hND => by
    rw [hMemPost z, hPropKeepOf z hNS hND, ite_self]
    exact hPrepAbv z hz
  have hInfoLenPres : ∀ (off : UInt64) (acc : AccountView), off.toNat + 24 ≤ 344 →
      SplTokenSpecs.tcInfo sA (aPtr - 344 + off) acc ∈ inv.infos →
      memReadU64 proposedMem ((SplTokenSpecs.tcInfo sA (aPtr - 344 + off) acc).infoPtr + 16) =
        (SplTokenSpecs.tcInfo sA (aPtr - 344 + off) acc).dataLen := by
    intro off acc hOff hMemI
    have h344 : (344 : UInt64).toNat = 344 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hSub : (aPtr - 344).toNat = aPtr.toNat - 344 := u64_sub_toNat_noWrap (by omega)
    have hBufOff : (aPtr - 344 + off).toNat = aPtr.toNat - 344 + off.toNat := by
      rw [u64_add_toNat_noWrap (by omega), hSub]
    have hIp16 : (aPtr - 344 + off + 16).toNat = aPtr.toNat - 344 + off.toNat + 16 := by
      rw [u64_add_toNat_noWrap (by omega), hBufOff, h16]
    have hSrcLo := hSrcInfo.1
    have hDstLo := hDstInfo.1
    have hSrcNW := hSrcInfo.2.1
    have hDstNW := hDstInfo.2.1
    have hS64 : (b.dataPtr (idx spl.src).val + 64).toNat = (b.slotPtr (idx spl.src).val).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by omega), hSrcData]
      omega
    have hD64 : (b.dataPtr (idx spl.dst).val + 64).toNat = (b.slotPtr (idx spl.dst).val).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by omega), hDstData]
      omega
    have hEqProp : memReadU64 proposedMem (aPtr - 344 + off + 16) =
        memReadU64 sPrep.mem (aPtr - 344 + off + 16) := by
      rw [memReadU64_eq_readU64 { mem := proposedMem }, memReadU64_eq_readU64 sPrep]
      refine readU64_eq_of_memEqRange (by omega) fun z hz => hPropKeepOf z ?_ ?_
      · intro hIn
        unfold inSpan at hz hIn
        omega
      · intro hIn
        unfold inSpan at hz hIn
        omega
    have hDL := hInfoDataLen _ hMemI
    dsimp only [SplTokenSpecs.tcInfo] at hDL ⊢
    exact hEqProp.trans hDL
  -- Balance readback for src & dst
  rw [hAmt] at hAmtLe hBal
  simp only [hSelfF, Bool.false_eq_true, ↓reduceIte, hZeroFee, UInt64.sub_zero] at hBal
  obtain ⟨hNoOv, hSBNat, hDBNat⟩ := hBal
  have hSrcBalPrep : memReadU64 sPrep.mem (b.dataPtr (idx spl.src).val + 64) =
      splBalance mid (b.slotPtr (idx spl.src).val) := by
    rw [memReadU64_eq_readU64 sPrep]
    have hSrcLo := hSrcInfo.1
    have hSrcNW := hSrcInfo.2.1
    have h64 : (b.dataPtr (idx spl.src).val + 64).toNat = (b.slotPtr (idx spl.src).val).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by omega), hSrcData]
      omega
    exact readU64_eq_of_memEqRange (by omega) fun z hz => hPrepAbv z (by
      unfold inSpan at hz
      omega)
  have hDstBalPrep : memReadU64 sPrep.mem (b.dataPtr (idx spl.dst).val + 64) =
      splBalance mid (b.slotPtr (idx spl.dst).val) := by
    rw [memReadU64_eq_readU64 sPrep]
    have hDstLo := hDstInfo.1
    have hDstNW := hDstInfo.2.1
    have h64 : (b.dataPtr (idx spl.dst).val + 64).toNat = (b.slotPtr (idx spl.dst).val).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by omega), hDstData]
      omega
    exact readU64_eq_of_memEqRange (by omega) fun z hz => hPrepAbv z (by
      unfold inSpan at hz
      omega)
  have hSrcPostBal : splBalance post (b.slotPtr (idx spl.src).val) =
      splBalance mid (b.slotPtr (idx spl.src).val) - spl.amount a bVal := by
    have hSrcNW := hSrcInfo.2.1
    have hLenNat : (SplTokenSpecs.tcInfo sA (aPtr - 344 + 104) (b.slotPtr (idx spl.src).val)).dataLen.toNat =
        (b.acct (idx spl.src)).data.size := by
      dsimp only [SplTokenSpecs.tcInfo]
      rw [hReadLenSA spl.src, (hHdrOf spl.src).2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hDataPtrEq : (SplTokenSpecs.tcInfo sA (aPtr - 344 + 104) (b.slotPtr (idx spl.src).val)).dataPtr =
        b.dataPtr (idx spl.src).val := rfl
    have hSrcMemI : SplTokenSpecs.tcInfo sA (aPtr - 344 + 104) (b.slotPtr (idx spl.src).val) ∈ inv.infos := by
      rw [hInvInfos]
      exact List.mem_cons_self
    have hLenPres := hInfoLenPres 104 (b.slotPtr (idx spl.src).val) (by decide) hSrcMemI
    have hSrcDPNW : (SplTokenSpecs.tcInfo sA (aPtr - 344 + 104) (b.slotPtr (idx spl.src).val)).dataPtr.toNat +
        (64 : UInt64).toNat + 8 < 2 ^ 64 := by
      rw [hDataPtrEq]
      omega
    have hW := tok22_writeback_data_u64 (off := 64) hMemPost hSrcActive hSrcMetaW hSrcOwnC
      hSrcDPNW (by omega) hLenPres (by omega) (by decide)
    change post.readU64 (b.dataPtr (idx spl.src).val + 64) = _
    rw [hDataPtrEq] at hW
    rw [hW]
    apply UInt64.toNat_inj.mp
    change (memReadU64 proposedMem (AccountView.dataPtr (b.slotPtr (idx spl.src).val) + 64)).toNat = _
    rw [hSBNat]
    change (memReadU64 sPrep.mem (b.dataPtr (idx spl.src).val + 64)).toNat - _ = _
    rw [hSrcBalPrep, u64_sub_toNat_noWrap (hSrcBalPrep ▸ hAmtLe)]
  have hDstPostBal : splBalance post (b.slotPtr (idx spl.dst).val) =
      splBalance mid (b.slotPtr (idx spl.dst).val) + spl.amount a bVal := by
    have hDstNW := hDstInfo.2.1
    have hLenNat : (SplTokenSpecs.tcInfo sA (aPtr - 344 + 216) (b.slotPtr (idx spl.dst).val)).dataLen.toNat =
        (b.acct (idx spl.dst)).data.size := by
      dsimp only [SplTokenSpecs.tcInfo]
      rw [hReadLenSA spl.dst, (hHdrOf spl.dst).2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hDataPtrEq : (SplTokenSpecs.tcInfo sA (aPtr - 344 + 216) (b.slotPtr (idx spl.dst).val)).dataPtr =
        b.dataPtr (idx spl.dst).val := rfl
    have hDstMemI : SplTokenSpecs.tcInfo sA (aPtr - 344 + 216) (b.slotPtr (idx spl.dst).val) ∈ inv.infos := by
      rw [hInvInfos]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hLenPres := hInfoLenPres 216 (b.slotPtr (idx spl.dst).val) (by decide) hDstMemI
    have hDstDPNW : (SplTokenSpecs.tcInfo sA (aPtr - 344 + 216) (b.slotPtr (idx spl.dst).val)).dataPtr.toNat +
        (64 : UInt64).toNat + 8 < 2 ^ 64 := by
      rw [hDataPtrEq]
      omega
    have hW := tok22_writeback_data_u64 (off := 64) hMemPost hDstActive hDstMetaW hDstOwnC
      hDstDPNW (by omega) hLenPres (by omega) (by decide)
    change post.readU64 (b.dataPtr (idx spl.dst).val + 64) = _
    rw [hDataPtrEq] at hW
    rw [hW]
    apply UInt64.toNat_inj.mp
    change (memReadU64 proposedMem (AccountView.dataPtr (b.slotPtr (idx spl.dst).val) + 64)).toNat = _
    rw [hDBNat]
    change (memReadU64 sPrep.mem (b.dataPtr (idx spl.dst).val + 64)).toNat + _ = _
    rw [hDstBalPrep, u64_add_toNat_noWrap (hDstBalPrep ▸ hNoOv)]
  have hSrcWrtMid : SplTokenSpecs.accCallerWritable mid (b.slotPtr (idx spl.src).val) = true := by
    rw [hInvPriv, ← hPrepPriv] at hSrcCallerW
    rw [← (cpiCallerPriv_tcInfo_eq hSrcInfo.1 (by omega) hPrepPriv hPrepAbv).2]
    exact hSrcCallerW
  have hDstWrtMid : SplTokenSpecs.accCallerWritable mid (b.slotPtr (idx spl.dst).val) = true := by
    rw [hInvPriv, ← hPrepPriv] at hDstCallerW
    rw [← (cpiCallerPriv_tcInfo_eq hDstInfo.1 (by omega) hPrepPriv hPrepAbv).2]
    exact hDstCallerW
  have hCommit : TokenTransferCommit b dirty post (idx spl.src) (idx spl.dst) (spl.amount a bVal) :=
    tok22_commit_of_frame hMem (hNd spl.src) (hNd spl.dst) hPrefix hPriv hwDirty hAbsent hDirtyLive
      hLive hSrcLam hDstLam hCleanSrc hCleanDst hSrcSizeGe hDstSizeGe hSrcWrtMid hDstWrtMid
      (hSrcBalPrep ▸ hAmtLe) (hDstBalPrep ▸ hNoOv) hSrcPostBal hDstPostBal hCpiFrame
  refine ⟨hCommit, ?_⟩
  unfold cpiCalleeIsSigner at hAuthSigC
  split at hAuthSigC
  · cases hAuthSigC
  · dsimp only at hAuthSigC
    split at hAuthSigC
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at hAuthSigC
      rcases hAuthSigC.1.2 with hCSig | hSeeds
      · left
        have hSigMid : SplTokenSpecs.accCallerSigner mid (b.slotPtr (idx spl.authAcct).val) = true := by
          rw [hInvPriv, ← hPrepPriv] at hCSig
          rw [← (cpiCallerPriv_tcInfo_eq hAuthInfo.1 (by omega) hPrepPriv hPrepAbv).1]
          exact hCSig
        exact (SplTokenSpecs.accCallerSigner_iff_mem_signers c ms sg ix pid b.hB hPriv
          (Nat.lt_of_lt_of_le (idx spl.authAcct).isLt b.hLen) (b.hNonDup _ (hNd spl.authAcct))).mp hSigMid
      · right
        refine ⟨sPrep, hPrepOut, hPrepAbv, ?_⟩
        simpa only [SplTokenSpecs.tcInfo, hInvCaller, hInvSeedsPtr, hInvSeedsLen] using hSeeds
    · cases hAuthSigC

/-- Token-2022 (`splToken2022ProgId`) post-CPI execution & commit theorem over arbitrary slot index
    type `ι` (`idx : ι → Fin ms.length`) under any `CpiPolicyAgaveToken2022 pid hCpi` (including
    `token2022CpiHandler`): extracts `TokenAccount2022Valid`, `CollateralMintSafe`, exact
    `TokenTransferCommit` (debit/credit/no-overflow/frame/lamports), and `spl.auth.AuthOk`. -/
theorem token2022_transfer_exec_slots {ι α β : Type} (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length) {dirty : List (Fin ms.length)}
    {st mid post : SvmState} {hCpi : VerifyCpiHandler} {a : α} {bVal : β}
    (hPol22 : CpiPolicyAgaveToken2022 pid hCpi) (hMem : st.mem = b.sPre.mem)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hTok22 : b.key (idx spl.tokProg) = splToken2022ProgId)
    (hPrefix : MemStackOr st mid (dirtyData b dirty))
    (hHand : mid.cpiHandler = hCpi) (hCaller : mid.callerProgramId = pubkeyToBytes pid)
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ mid.stackSp.toNat) (hSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hwDirty : ∀ j ∈ dirty, WritableSlot b j)
    (hAbsent : CoversAbsentWritable b (idx spl.src :: idx spl.dst :: dirty))
    (hDirtyLive : ∀ j ∈ dirty, (b.acct j).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ acct, c.accts key = some acct → acct.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (idx spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (idx spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hCleanSrc : idx spl.src ∉ dirty) (hCleanDst : idx spl.dst ∉ dirty)
    (hRun22 : CpiEffect.runSplTransfer2022 spl allowKyc a bVal (Query.slotCursor b idx) mid = .ok () post) :
    TokenAccount2022Valid mid (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.tokProg).val) ∧
    TokenAccount2022Valid mid (b.slotPtr (idx spl.dst).val) (b.slotPtr (idx spl.tokProg).val) ∧
    CollateralMintSafe mid (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.tokProg).val)
      (spl.decimals a) allowKyc ∧
    TokenTransferCommit b dirty post (idx spl.src) (idx spl.dst) (spl.amount a bVal) ∧
    spl.auth.AuthOk (Query.inputs c ms sg ix pid idx) sg a := by
  obtain ⟨hSrc22, hDst22, hMintSafe, hRun⟩ := CpiEffect.runSplTransfer2022_ok hRun22
  dsimp only [Query.slotCursor] at hSrc22 hDst22 hMintSafe
  refine ⟨hSrc22, hDst22, hMintSafe, ?_⟩
  let x := Query.inputs c ms sg ix pid idx
  have hPreB : MemStackOr b.sPre mid (dirtyData b dirty) := fun z hz => (hPrefix z hz).trans (congrFun hMem z)
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  cases hAuth : spl.auth with
  | signer auth =>
    rw [hAuth] at hSpLo
    dsimp only [SplAuthKind.minStack] at hSpLo
    have hRun' : CPI.tokenTransferChecked (b.slotPtr (idx spl.tokProg).val) (b.slotPtr (idx spl.src).val)
        (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.dst).val) (b.slotPtr (idx auth).val)
        (spl.amount a bVal) (spl.decimals a) mid = .ok () post := by
      simpa [SplTransferCall.send, hAuth, Query.slotCursor] using (spl.run_ok_iff.mp hRun).2
    have hDef : CPI.tokenTransferChecked (b.slotPtr (idx spl.tokProg).val) (b.slotPtr (idx spl.src).val)
        (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.dst).val) (b.slotPtr (idx auth).val)
        (spl.amount a bVal) (spl.decimals a) mid =
        (do
          let accs4 ← stackAlloc 32
          storeU64 accs4 0 (b.slotPtr (idx spl.src).val)
          storeU64 accs4 8 (b.slotPtr (idx spl.mint).val)
          storeU64 accs4 16 (b.slotPtr (idx spl.dst).val)
          storeU64 accs4 24 (b.slotPtr (idx auth).val)
          SplTokenSpecs.mirrorExecTransferChecked (b.slotPtr (idx spl.tokProg).val) accs4
            (spl.amount a bVal) (spl.decimals a) 0) mid := rfl
    rw [hDef] at hRun'
    simp only [bind_ok_iff] at hRun'
    obtain ⟨aPtr, s1, hAlloc, _, s2, hW0, _, s3, hW1, _, s4, hW2, _, sA, hW3, hExec⟩ := hRun'
    have h32 : (32 : UInt64).toNat = 32 := rfl
    obtain ⟨_, hAHi, hs1⟩ := SplTokenSpecs.stackAlloc_ok (n := 32) (by decide) (by omega) hAlloc
    have hsAEq : sA = writePubkey s1 aPtr ⟨b.slotPtr (idx spl.src).val, b.slotPtr (idx spl.mint).val,
        b.slotPtr (idx spl.dst).val, b.slotPtr (idx auth).val⟩ := by
      rw [SplTokenSpecs.storeU64_ok_elim hW3, SplTokenSpecs.storeU64_ok_elim hW2,
        SplTokenSpecs.storeU64_ok_elim hW1, SplTokenSpecs.storeU64_ok_elim hW0, u64_add_0]
      rfl
    have hS4 := SplTokenSpecs.store4_u64_spec (a := aPtr) (v0 := b.slotPtr (idx spl.src).val)
      (v1 := b.slotPtr (idx spl.mint).val) (v2 := b.slotPtr (idx spl.dst).val)
      (v3 := b.slotPtr (idx auth).val) (s := s1) (by omega)
    have hAuthEq : idx spl.authAcct = idx auth := by
      simp [SplTransferCall.authAcct, hAuth, SplAuthKind.acct]
    have hSA_H : sA.cpiHandler = mid.cpiHandler := by
      rw [hsAEq, hs1]
      rfl
    have hSA_C : sA.callerProgramId = mid.callerProgramId := by
      rw [hsAEq, hs1]
      rfl
    have hSA_P : sA.callerSlotPrivileges = mid.callerSlotPrivileges := by
      rw [hsAEq, hs1]
      rfl
    have hSA_Sp : sA.stackSp = aPtr := by
      rw [hsAEq, hs1]
      rfl
    obtain ⟨hCom, hAuthDisj⟩ := tok22_mirror_commit spl allowKyc b idx hPol22 hMem hNd hNeSD hTok22
      hPrefix hHand hPriv hwDirty hAbsent hDirtyLive hLive hSrcLam hDstLam hCleanSrc hCleanDst
      hSrc22 hDst22 hMintSafe hSA_H hSA_C hSA_P hSA_Sp (by omega) (by omega)
      (fun z hz => by rw [hsAEq, SplTokenSpecs.stack_preserves_above_accLo (by omega) hS4.2.2.2.2 z hz, hs1])
      (hsAEq ▸ hS4.1) (hsAEq ▸ hS4.2.1) (hsAEq ▸ hS4.2.2.1) (hAuthEq ▸ hsAEq ▸ hS4.2.2.2.1) hExec
    refine ⟨hCom, ?_⟩
    rcases hAuthDisj with hMemS | ⟨_, _, _, hSeeds⟩
    · simpa [SplAuthKind.AuthOk, hAuth, x, Query.inputs, TxSlotBundle.key, TxSlotBundle.accMeta, hAuthEq] using hMemS
    · simp only [beq_self_eq_true, ↓reduceIte, cpiSignedBySeeds_eq_false_of_zero] at hSeeds
      cases hSeeds
  | pda auth tag seedAcct bump =>
    rw [hAuth] at hSpLo
    dsimp only [SplAuthKind.minStack] at hSpLo
    have hRun' : CPI.tokenTransferCheckedSigned (b.slotPtr (idx spl.tokProg).val) (b.slotPtr (idx spl.src).val)
        (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.dst).val) (b.slotPtr (idx auth).val)
        (spl.amount a bVal) (spl.decimals a) tag (AccountView.keyPtr (b.slotPtr (idx seedAcct).val))
        (bump a) mid = .ok () post := by
      simpa [SplTransferCall.send, hAuth, Query.slotCursor] using (spl.run_ok_iff.mp hRun).2
    have hDef : CPI.tokenTransferCheckedSigned (b.slotPtr (idx spl.tokProg).val) (b.slotPtr (idx spl.src).val)
        (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.dst).val) (b.slotPtr (idx auth).val)
        (spl.amount a bVal) (spl.decimals a) tag (AccountView.keyPtr (b.slotPtr (idx seedAcct).val))
        (bump a) mid =
        (do
          let sbuf ← stackAlloc 104
          storeU64 sbuf 0 (b.slotPtr (idx spl.src).val)
          storeU64 sbuf 8 (b.slotPtr (idx spl.mint).val)
          storeU64 sbuf 16 (b.slotPtr (idx spl.dst).val)
          storeU64 sbuf 24 (b.slotPtr (idx auth).val)
          storeU32 (sbuf + 32) 0 tag
          storeU8 (sbuf + 32) 4 (bump a)
          storeU64 (sbuf + 40) 0 (sbuf + 32)
          storeU64 (sbuf + 40) 8 4
          storeU64 (sbuf + 40) 16 (AccountView.keyPtr (b.slotPtr (idx seedAcct).val))
          storeU64 (sbuf + 40) 24 32
          storeU64 (sbuf + 40) 32 (sbuf + 32 + 4)
          storeU64 (sbuf + 40) 40 1
          storeU64 (sbuf + 88) 0 (sbuf + 40)
          storeU64 (sbuf + 88) 8 3
          SplTokenSpecs.mirrorExecTransferChecked (b.slotPtr (idx spl.tokProg).val) sbuf
            (spl.amount a bVal) (spl.decimals a) (sbuf + 88)) mid := rfl
    rw [hDef] at hRun'
    rcases (bind_ok_iff ..).mp hRun' with ⟨aPtr, s1, hAlloc, hRun'⟩
    rcases (bind_ok_iff ..).mp hRun' with ⟨_, s2, hW0, hRun'⟩
    rcases (bind_ok_iff ..).mp hRun' with ⟨_, s3, hW1, hRun'⟩
    rcases (bind_ok_iff ..).mp hRun' with ⟨_, s4, hW2, hRun'⟩
    rcases (bind_ok_iff ..).mp hRun' with ⟨_, sA0, hW3, hRest⟩
    have h104 : (104 : UInt64).toNat = 104 := rfl
    have h32v : (32 : UInt64).toNat = 32 := rfl
    have h24v : (24 : UInt64).toNat = 24 := rfl
    have h16v : (16 : UInt64).toNat = 16 := rfl
    have h8v : (8 : UInt64).toNat = 8 := rfl
    obtain ⟨_, hAHi, hs1⟩ := SplTokenSpecs.stackAlloc_ok (n := 104) (by decide) (by omega) hAlloc
    have ha32 : (aPtr + 32).toNat = aPtr.toNat + 32 := u64_add_toNat_noWrap (by omega)
    rw [show aPtr + 40 = aPtr + 32 + 8 from (u64_add_assoc aPtr 32 8).symm,
      show aPtr + 88 = aPtr + 32 + 56 from (u64_add_assoc aPtr 32 56).symm] at hRest
    obtain ⟨sA, hASp, hAH, hAC, _, _, hAPriv, hPdaBuf, hPdaOut, hExec⟩ :=
      SplTokenSpecs.pda3_stores_bind_ok (by omega) hRest
    have hsA0Eq : sA0 = writePubkey s1 aPtr ⟨b.slotPtr (idx spl.src).val, b.slotPtr (idx spl.mint).val,
        b.slotPtr (idx spl.dst).val, b.slotPtr (idx auth).val⟩ := by
      rw [SplTokenSpecs.storeU64_ok_elim hW3, SplTokenSpecs.storeU64_ok_elim hW2,
        SplTokenSpecs.storeU64_ok_elim hW1, SplTokenSpecs.storeU64_ok_elim hW0, u64_add_0]
      rfl
    have hS4 := SplTokenSpecs.store4_u64_spec (a := aPtr) (v0 := b.slotPtr (idx spl.src).val)
      (v1 := b.slotPtr (idx spl.mint).val) (v2 := b.slotPtr (idx spl.dst).val)
      (v3 := b.slotPtr (idx auth).val) (s := s1) (by omega)
    have hAOut : ∀ z, ¬ inSpanNat aPtr 104 z → sA.mem z = mid.mem z := fun z hz => by
      have hNotPda : ¬ inSpanNat (aPtr + 32) 72 z := fun hin => by
        unfold inSpanNat at hin
        exact hz ⟨by omega, by omega⟩
      have hNot32 : ¬ inSpanNat aPtr 32 z := fun hin => by
        unfold inSpanNat at hin
        exact hz ⟨hin.1, by omega⟩
      rw [hPdaOut z hNotPda, hsA0Eq, hS4.2.2.2.2 z hNot32, hs1]
    have hAbvA := SplTokenSpecs.stack_preserves_above_accLo (by omega) hAOut
    have hEq0 : ∀ p, p.toNat + 8 ≤ aPtr.toNat + 32 → sA.readU64 p = sA0.readU64 p := fun p hp =>
      readU64_eq_of_memEqRange (by omega) fun z hz => hPdaOut z fun hin => by
        unfold inSpan at hz
        unfold inSpanNat at hin
        omega
    have hAuthEq : idx spl.authAcct = idx auth := by
      simp [SplTransferCall.authAcct, hAuth, SplAuthKind.acct]
    have hSA_H : sA.cpiHandler = mid.cpiHandler := by
      rw [hAH, hsA0Eq, hs1]
      rfl
    have hSA_C : sA.callerProgramId = mid.callerProgramId := by
      rw [hAC, hsA0Eq, hs1]
      rfl
    have hSA_P : sA.callerSlotPrivileges = mid.callerSlotPrivileges := by
      rw [hAPriv, hsA0Eq, hs1]
      rfl
    have hSA_Sp : sA.stackSp = aPtr := by
      rw [hASp, hsA0Eq, hs1]
      rfl
    have hA0P : sA.readU64 aPtr = b.slotPtr (idx spl.src).val :=
      (hEq0 aPtr (by omega)).trans (hsA0Eq ▸ hS4.1)
    have hA8n : (aPtr + 8).toNat = aPtr.toNat + 8 := u64_add_toNat_noWrap (by omega)
    have hA16n : (aPtr + 16).toNat = aPtr.toNat + 16 := u64_add_toNat_noWrap (by omega)
    have hA24n : (aPtr + 24).toNat = aPtr.toNat + 24 := u64_add_toNat_noWrap (by omega)
    have hA1P : sA.readU64 (aPtr + 8) = b.slotPtr (idx spl.mint).val :=
      (hEq0 (aPtr + 8) (by omega)).trans (hsA0Eq ▸ hS4.2.1)
    have hA2P : sA.readU64 (aPtr + 16) = b.slotPtr (idx spl.dst).val :=
      (hEq0 (aPtr + 16) (by omega)).trans (hsA0Eq ▸ hS4.2.2.1)
    have hA3P : sA.readU64 (aPtr + 24) = b.slotPtr (idx spl.authAcct).val :=
      (hEq0 (aPtr + 24) (by omega)).trans (hAuthEq ▸ hsA0Eq ▸ hS4.2.2.2.1)
    obtain ⟨hCom, hAuthDisj⟩ := tok22_mirror_commit spl allowKyc b idx hPol22 hMem hNd hNeSD hTok22
      hPrefix hHand hPriv hwDirty hAbsent hDirtyLive hLive hSrcLam hDstLam hCleanSrc hCleanDst
      hSrc22 hDst22 hMintSafe hSA_H hSA_C hSA_P hSA_Sp (by omega) (by omega) hAbvA
      hA0P hA1P hA2P hA3P hExec
    refine ⟨hCom, fun hNotMem => ?_⟩
    rcases hAuthDisj with hMemS | ⟨sPrep, hPrepOut, hPrepAbv, hSeeds⟩
    · exact False.elim (hNotMem (by
        simpa [x, Query.inputs, TxSlotBundle.key, TxSlotBundle.accMeta, hAuthEq] using hMemS))
    · have hBufHi : (aPtr - 344).toNat + 344 = aPtr.toNat := by
        have : (344 : UInt64).toNat = 344 := rfl
        rw [u64_sub_toNat_noWrap (by omega)]
        omega
      have h56v : (56 : UInt64).toNat = 56 := rfl
      have h88 : (aPtr + 32 + 56).toNat = aPtr.toNat + 88 := by
        rw [u64_add_toNat_noWrap (by omega), ha32]
        omega
      have h56Ne : aPtr + 32 + 56 ≠ 0 := fun h => by
        have := congrArg UInt64.toNat h
        change (aPtr + 32 + 56).toNat = 0 at this
        omega
      simp only [beq_false_of_ne h56Ne, Bool.false_eq_true, ↓reduceIte] at hSeeds
      have hGeA : ∀ z, aPtr.toNat ≤ z.toNat → sPrep.mem z = sA.mem z := fun z hz =>
        hPrepOut z fun hin => by
          unfold inSpanNat at hin
          omega
      obtain ⟨hSeedLo, hSeedNW, hSeedKey⟩ := seedKeyPtr_props_gen (i := idx seedAcct) (hNd seedAcct) hPreB
      have hAuthInfo := b.slot_info (hNd spl.authAcct)
      have hAuthLo := hAuthInfo.1
      have hAuthNW := hAuthInfo.2.1
      have hAuthKP : (AccountView.keyPtr (b.slotPtr (idx spl.authAcct).val)).toNat =
          (b.slotPtr (idx spl.authAcct).val).toNat + 8 :=
        keyPtr_toNat_of_lt (by omega)
      have hDer := SplTokenSpecs.pda3_derive_from_buf (s := sPrep) (s0 := mid)
        (by omega) (by omega) hSeedLo hSeedNW (by omega) (by omega) hPrepAbv
        (SplTokenSpecs.pda3Buf_transfer (by omega) (fun z hz => hGeA z (by
          unfold inSpanNat at hz
          omega)) hPdaBuf)
        hSeeds
      have hAuthHdr := (b.slot_hdr_info_of_unchanged (hNd spl.authAcct)
        (b.hdr_unchanged_of_inDirtyDataSlots hPreB (hNd spl.authAcct))).1
      have hDer1 := hDer.1
      change pdaDerive _ _ = pubkeyToBytes (accKey mid _) at hDer1
      rw [hSeedKey, hCaller, hAuthHdr] at hDer1
      simpa [x, Query.inputs, TxSlotBundle.key, TxSlotBundle.accMeta, hAuthEq] using hDer1

/-- Unified post-CPI execution & commit theorem for `runSplTransfer2022` accepting BOTH classic SPL v1
    (`splTokenProgId`) AND Token-2022 (`splToken2022ProgId`) over arbitrary slot index type `ι`
    (`idx : ι → Fin ms.length`) under `CpiPolicyAgaveToken2022 pid hCpi` (incl. `token2022CpiHandler`). -/
theorem spl2022_after_post_slots {ι α β : Type} (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length) {dirty : List (Fin ms.length)}
    {st mid post : SvmState} {hCpi : VerifyCpiHandler} {a : α} {bVal : β}
    (hPol22 : CpiPolicyAgaveToken2022 pid hCpi) (hMem : st.mem = b.sPre.mem)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hTok : b.key (idx spl.tokProg) = splTokenProgId ∨ b.key (idx spl.tokProg) = splToken2022ProgId)
    (hPrefix : MemStackOr st mid (dirtyData b dirty))
    (hHand : mid.cpiHandler = hCpi) (hCaller : mid.callerProgramId = pubkeyToBytes pid)
    (hPriv : mid.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ mid.stackSp.toNat) (hSpHi : mid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hwDirty : ∀ j ∈ dirty, WritableSlot b j)
    (hAbsent : CoversAbsentWritable b (idx spl.src :: idx spl.dst :: dirty))
    (hDirtyLive : ∀ j ∈ dirty, (b.acct j).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ acct, c.accts key = some acct → acct.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (idx spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (idx spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hCleanSrc : idx spl.src ∉ dirty) (hCleanDst : idx spl.dst ∉ dirty)
    (hRun22 : CpiEffect.runSplTransfer2022 spl allowKyc a bVal (Query.slotCursor b idx) mid = .ok () post) :
    TokenAccount2022Valid mid (b.slotPtr (idx spl.src).val) (b.slotPtr (idx spl.tokProg).val) ∧
    TokenAccount2022Valid mid (b.slotPtr (idx spl.dst).val) (b.slotPtr (idx spl.tokProg).val) ∧
    CollateralMintSafe mid (b.slotPtr (idx spl.mint).val) (b.slotPtr (idx spl.tokProg).val)
      (spl.decimals a) allowKyc ∧
    TokenTransferCommit b dirty post (idx spl.src) (idx spl.dst) (spl.amount a bVal) ∧
    spl.auth.AuthOk (Query.inputs c ms sg ix pid idx) sg a := by
  rcases hTok with hClassic | h22
  · obtain ⟨hSrc22, hDst22, hMintSafe, hRun⟩ := CpiEffect.runSplTransfer2022_ok hRun22
    obtain ⟨hTf, hAuth⟩ := spl_after_post_slots spl b idx hPol22.1 hMem hNd hNeSD hClassic hPrefix
      hHand hCaller hPriv hSpLo hSpHi hwDirty hAbsent hDirtyLive hLive hSrcLam hDstLam
      hCleanSrc hCleanDst hRun
    exact ⟨hSrc22, hDst22, hMintSafe, TokenTransferCommit.ofTransferFrame hTf, hAuth⟩
  · exact token2022_transfer_exec_slots spl allowKyc b idx hPol22 hMem hNd hNeSD h22 hPrefix
      hHand hCaller hPriv hSpLo hSpHi hwDirty hAbsent hDirtyLive hLive hSrcLam hDstLam
      hCleanSrc hCleanDst hRun22

/-- Existential-free post-CPI specification over arbitrary slot index type `ι` (`idx : ι → Fin ms.length`)
    for a `VerifiedCpiEffectHandler` performing a classic SPL or Token-2022 transfer: pins
    `h.EffectPostSpec`, `TokenTransferCommit`, and `spl.auth.AuthOk`. -/
def SplPostSpecSlots {ι α β : Type} {len : UInt64} (h : VerifiedCpiEffectHandler ι len α β)
    (spl : SplTransferCall ι α β) (b : TxSlotBundle c ms sg ix pid ms.length)
    (idx : ι → Fin ms.length) (slot : UInt64) (w post : SvmState) : Prop :=
  let x := Query.inputs c ms sg ix pid idx
  h.EffectPostSpec x slot (Query.slotCursor b idx) w post ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a =>
    match (h.compute a slot).eval with
    | .error _ => False
    | .ok bVal =>
      TokenTransferCommit b [idx h.first, idx h.second] post (idx spl.src) (idx spl.dst) (spl.amount a bVal) ∧
      spl.auth.AuthOk x sg a

private theorem not_mem_pair_of_ne {α : Type} {a b k : α} (h1 : k ≠ a) (h2 : k ≠ b) : k ∉ [a, b] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl)
  · exact h1 rfl
  · exact h2 rfl

/-- If the handler succeeded, the token program is one that the declaration accepts. -/
theorem spl_program_of_ok_slots {ι α β : Type} {len : UInt64} (h : VerifiedCpiEffectHandler ι len α β)
    (spl : SplTransferCall ι α β) (hEff : h.effect = .splTransfer spl)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {st : SvmState} (hMem : st.mem = b.sPre.mem) (hNd : ∀ j : ι, b.nonDup (idx j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hOk : h.run clock (Query.slotCursor b idx) st = .ok () post) :
    spl.programs.allows (b.key (idx spl.tokProg)) = true := by
  let x := Query.inputs c ms sg ix pid idx
  obtain ⟨hIx, hSat, hDist, hRest⟩ := h.runP_cpi_split bound b.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots b idx hNd (fun z _ => congrFun hMem z) hIx) time.run hOk
  cases hR : h.read.eval x with
  | error _ =>
    rw [hR] at hRest
    exact False.elim hRest
  | ok a =>
    rw [hR] at hRest
    dsimp only at hRest
    cases hC : (h.compute a slot).eval with
    | error _ =>
      rw [hC] at hRest
      exact False.elim hRest
    | ok bVal =>
      rw [hC] at hRest
      have hEv : h.toCpiUpdate2.eval x slot =
          .ok (a, bVal, (h.fields₁ a slot bVal).words, (h.fields₂ a slot bVal).words) :=
        (h.toCpiUpdate2.eval_ok x slot a bVal _ _).mpr
          ⟨hIx, (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mpr ⟨hSat, hDist, hR⟩,
            hC, rfl, rfl⟩
      obtain ⟨_, _, _, hFit₁, _, _, hFit₂⟩ := safe x slot _ _ _ _ hEv
      have hPref := (midState_memStackOr_gen h b idx hNd time.mem hFit₁ hFit₂).1
      have hRunSpl : spl.run a bVal (Query.slotCursor b idx)
          (h.midState (Query.slotCursor b idx) w a slot bVal) = .ok () post := by
        simpa [CpiEffect.AfterPost, hEff] using hRest
      have key := VerifiedCpiHandler2.slotKey_mid (hNd spl.tokProg)
        (show MemStackOr b.sPre _ _ from fun z hz => (hPref z hz).trans (congrFun hMem z))
      exact key ▸ (spl.run_ok_iff.mp hRunSpl).1

/-- If the declaration accepts only SPL Token and the handler succeeded, SPL Token was called. This gives
    the `hTokKey` argument of `backward_spl_ok_slots`. -/
theorem spl_token_of_ok_slots {ι α β : Type} {len : UInt64} (h : VerifiedCpiEffectHandler ι len α β)
    (spl : SplTransferCall ι α β) (hEff : h.effect = .splTransfer spl) (classic : spl.programs = .classic)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {st : SvmState} (hMem : st.mem = b.sPre.mem) (hNd : ∀ j : ι, b.nonDup (idx j) = true)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hOk : h.run clock (Query.slotCursor b idx) st = .ok () post) :
    b.key (idx spl.tokProg) = splTokenProgId :=
  TokenPrograms.allows_classic.mp
    (classic ▸ h.spl_program_of_ok_slots spl hEff safe bound b idx hMem hNd time hOk)

/-- Generic-`ι` (`idx : ι → Fin ms.length`) backward SPL transfer & commit theorem for
    `VerifiedCpiEffectHandler ι len α β` with `h.effect = .splTransfer spl` under any
    `CpiPolicyAgave pid hCpi` (including `defaultCpiHandler` and `token2022CpiHandler`). -/
theorem backward_spl_ok_slots {ι α β : Type} {len : UInt64} (h : VerifiedCpiEffectHandler ι len α β)
    (spl : SplTransferCall ι α β) (hEff : h.effect = .splTransfer spl)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {st : SvmState} {hCpi : VerifyCpiHandler}
    (hPol : CpiPolicyAgave pid hCpi) (hMem : st.mem = b.sPre.mem)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hTokKey : b.key (idx spl.tokProg) = splTokenProgId)
    (hCleanSrc₁ : idx spl.src ≠ idx h.first) (hCleanSrc₂ : idx spl.src ≠ idx h.second)
    (hCleanDst₁ : idx spl.dst ≠ idx h.first) (hCleanDst₂ : idx spl.dst ≠ idx h.second)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = hCpi) (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbsent : CoversAbsentWritable b [idx spl.src, idx spl.dst, idx h.first, idx h.second])
    (hLive₁ : (b.acct (idx h.first)).lamports ≠ 0) (hLive₂ : (b.acct (idx h.second)).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (idx spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (idx spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hOk : h.run clock (Query.slotCursor b idx) st = .ok () post) :
    h.SplPostSpecSlots spl b idx slot w post := by
  let x := Query.inputs c ms sg ix pid idx
  have hPost := h.runP_cpi_split bound b.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots b idx hNd (fun z _ => congrFun hMem z) hIx) time.run hOk
  refine ⟨hPost, ?_⟩
  obtain ⟨hIx, hSat, hDist, hRest⟩ := hPost
  cases hR : h.read.eval x with
  | error _ =>
    rw [hR] at hRest
    exact False.elim hRest
  | ok a =>
    rw [hR] at hRest
    dsimp only at hRest ⊢
    cases hC : (h.compute a slot).eval with
    | error _ =>
      rw [hC] at hRest
      exact False.elim hRest
    | ok bVal =>
      rw [hC] at hRest
      have hEv : h.toCpiUpdate2.eval x slot =
          .ok (a, bVal, (h.fields₁ a slot bVal).words, (h.fields₂ a slot bVal).words) := by
        have hFull : (guardedRead h.specs h.errAlias h.distinct h.read).eval x = .ok a :=
          (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mpr ⟨hSat, hDist, hR⟩
        have hIx' : ¬ x.ix.size < len.toNat := Nat.not_lt.mpr hIx
        simp only [Query.CpiUpdate2.eval, toCpiUpdate2, toCpiHandler, VerifiedCpiHandler2.toCpiUpdate2,
          hIx', ↓reduceIte, Bind.bind, Except.bind, hFull, hC, Pure.pure, Except.pure]
      obtain ⟨_, hWr₁, _, hFit₁, hWr₂, _, hFit₂⟩ := safe x slot _ _ _ _ hEv
      obtain ⟨hPref, hH, hCal, hPr, hSp⟩ := midState_memStackOr_gen h b idx hNd time.mem hFit₁ hFit₂
      have hwDirty : ∀ j ∈ [idx h.first, idx h.second], WritableSlot b j := by
        intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact ⟨hNd h.first, hWr₁⟩
        · exact ⟨hNd h.second, hWr₂⟩
      have hDLive : ∀ j ∈ [idx h.first, idx h.second], (b.acct j).lamports ≠ 0 := by
        intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact hLive₁
        · exact hLive₂
      have hRunSpl : spl.run a bVal (Query.slotCursor b idx)
          (h.midState (Query.slotCursor b idx) w a slot bVal) = .ok () post := by
        simpa [CpiEffect.AfterPost, hEff] using hRest
      obtain ⟨hTf, hAuth⟩ := spl_after_post_slots spl b idx hPol hMem hNd hNeSD hTokKey hPref
        (hH.trans hHand) (hCal.trans hCaller) (hPr.trans hPriv) (hSp ▸ hSpLo) (hSp ▸ hSpHi)
        hwDirty hAbsent hDLive hLive hSrcLam hDstLam
        (not_mem_pair_of_ne hCleanSrc₁ hCleanSrc₂) (not_mem_pair_of_ne hCleanDst₁ hCleanDst₂) hRunSpl
      exact ⟨TokenTransferCommit.ofTransferFrame hTf, hAuth⟩

/-- Convenience specialization of `backward_spl_ok_slots` for `defaultCpiHandler`. -/
theorem backward_spl_ok_defaultCpiHandler {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiEffectHandler ι len α β) (spl : SplTransferCall ι α β) (hEff : h.effect = .splTransfer spl)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {st : SvmState} (hMem : st.mem = b.sPre.mem)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hTokKey : b.key (idx spl.tokProg) = splTokenProgId)
    (hCleanSrc₁ : idx spl.src ≠ idx h.first) (hCleanSrc₂ : idx spl.src ≠ idx h.second)
    (hCleanDst₁ : idx spl.dst ≠ idx h.first) (hCleanDst₂ : idx spl.dst ≠ idx h.second)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = defaultCpiHandler) (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbsent : CoversAbsentWritable b [idx spl.src, idx spl.dst, idx h.first, idx h.second])
    (hLive₁ : (b.acct (idx h.first)).lamports ≠ 0) (hLive₂ : (b.acct (idx h.second)).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (idx spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (idx spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hOk : h.run clock (Query.slotCursor b idx) st = .ok () post) :
    h.SplPostSpecSlots spl b idx slot w post :=
  h.backward_spl_ok_slots spl hEff safe bound b idx (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
    hMem hNd hNeSD hTokKey hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ time hHand hCaller hPriv
    hSpLo hSpHi hAbsent hLive₁ hLive₂ hLive hSrcLam hDstLam hOk

/-- Generic-`ι` (`idx : ι → Fin ms.length`) backward Token-2022 + classic SPL transfer & commit theorem
    for `VerifiedCpiEffectHandler ι len α β` with `h.effect = .splTransfer2022 spl allowKyc` under any
    `CpiPolicyAgaveToken2022 pid hCpi` (including `token2022CpiHandler`): accepts BOTH classic SPL v1
    (`splTokenProgId`) and Token-2022 (`splToken2022ProgId`) and pins `TokenAccount2022Valid`,
    `CollateralMintSafe`, `TokenTransferCommit`, and `spl.auth.AuthOk`. -/
theorem backward_spl2022_ok_slots {ι α β : Type} {len : UInt64} (h : VerifiedCpiEffectHandler ι len α β)
    (spl : SplTransferCall ι α β) (allowKyc : Bool) (hEff : h.effect = .splTransfer2022 spl allowKyc)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {st : SvmState} {hCpi : VerifyCpiHandler}
    (hPol22 : CpiPolicyAgaveToken2022 pid hCpi) (hMem : st.mem = b.sPre.mem)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hTok : b.key (idx spl.tokProg) = splTokenProgId ∨ b.key (idx spl.tokProg) = splToken2022ProgId)
    (hCleanSrc₁ : idx spl.src ≠ idx h.first) (hCleanSrc₂ : idx spl.src ≠ idx h.second)
    (hCleanDst₁ : idx spl.dst ≠ idx h.first) (hCleanDst₂ : idx spl.dst ≠ idx h.second)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = hCpi) (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbsent : CoversAbsentWritable b [idx spl.src, idx spl.dst, idx h.first, idx h.second])
    (hLive₁ : (b.acct (idx h.first)).lamports ≠ 0) (hLive₂ : (b.acct (idx h.second)).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (idx spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (idx spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hOk : h.run clock (Query.slotCursor b idx) st = .ok () post) :
    h.SplPostSpecSlots spl b idx slot w post := by
  let x := Query.inputs c ms sg ix pid idx
  have hPost := h.runP_cpi_split bound b.ixSlice_len_toNat
    (fun hIx => Query.decodeSlots b idx hNd (fun z _ => congrFun hMem z) hIx) time.run hOk
  refine ⟨hPost, ?_⟩
  obtain ⟨hIx, hSat, hDist, hRest⟩ := hPost
  cases hR : h.read.eval x with
  | error _ =>
    rw [hR] at hRest
    exact False.elim hRest
  | ok a =>
    rw [hR] at hRest
    dsimp only at hRest ⊢
    cases hC : (h.compute a slot).eval with
    | error _ =>
      rw [hC] at hRest
      exact False.elim hRest
    | ok bVal =>
      rw [hC] at hRest
      have hEv : h.toCpiUpdate2.eval x slot =
          .ok (a, bVal, (h.fields₁ a slot bVal).words, (h.fields₂ a slot bVal).words) := by
        have hFull : (guardedRead h.specs h.errAlias h.distinct h.read).eval x = .ok a :=
          (guardedRead_eval_ok_iff h.specs h.errAlias h.distinct h.read x a).mpr ⟨hSat, hDist, hR⟩
        have hIx' : ¬ x.ix.size < len.toNat := Nat.not_lt.mpr hIx
        simp only [Query.CpiUpdate2.eval, toCpiUpdate2, toCpiHandler, VerifiedCpiHandler2.toCpiUpdate2,
          hIx', ↓reduceIte, Bind.bind, Except.bind, hFull, hC, Pure.pure, Except.pure]
      obtain ⟨_, hWr₁, _, hFit₁, hWr₂, _, hFit₂⟩ := safe x slot _ _ _ _ hEv
      obtain ⟨hPref, hH, hCal, hPr, hSp⟩ := midState_memStackOr_gen h b idx hNd time.mem hFit₁ hFit₂
      have hwDirty : ∀ j ∈ [idx h.first, idx h.second], WritableSlot b j := by
        intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact ⟨hNd h.first, hWr₁⟩
        · exact ⟨hNd h.second, hWr₂⟩
      have hDLive : ∀ j ∈ [idx h.first, idx h.second], (b.acct j).lamports ≠ 0 := by
        intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact hLive₁
        · exact hLive₂
      have hRun22 : CpiEffect.runSplTransfer2022 spl allowKyc a bVal (Query.slotCursor b idx)
          (h.midState (Query.slotCursor b idx) w a slot bVal) = .ok () post := by
        have hAfter : h.toCpiHandler.PostSpec x slot (Query.slotCursor b idx) w post :=
          h.toCpiHandler.backward_ok bound b.ixSlice_len_toNat
            (fun hIx => Query.decodeSlots b idx hNd (fun z _ => congrFun hMem z) hIx) time.run hOk
        obtain ⟨_, _, _, hAfterRest⟩ := hAfter
        dsimp only [toCpiHandler] at hAfterRest
        rw [hR] at hAfterRest
        dsimp only at hAfterRest
        rw [hC] at hAfterRest
        simpa [hEff, CpiEffect.toAfter, midState] using hAfterRest
      obtain ⟨_, _, _, hCom, hAuth⟩ := spl2022_after_post_slots spl allowKyc b idx hPol22 hMem hNd hNeSD
        hTok hPref (hH.trans hHand) (hCal.trans hCaller) (hPr.trans hPriv) (hSp ▸ hSpLo) (hSp ▸ hSpHi)
        hwDirty hAbsent hDLive hLive hSrcLam hDstLam
        (not_mem_pair_of_ne hCleanSrc₁ hCleanSrc₂) (not_mem_pair_of_ne hCleanDst₁ hCleanDst₂) hRun22
      exact ⟨hCom, hAuth⟩

/-- Convenience specialization of `backward_spl2022_ok_slots` for `token2022CpiHandler`. -/
theorem backward_spl2022_ok_token2022CpiHandler {ι α β : Type} {len : UInt64}
    (h : VerifiedCpiEffectHandler ι len α β) (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (hEff : h.effect = .splTransfer2022 spl allowKyc)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) (idx : ι → Fin ms.length)
    {st : SvmState} (hMem : st.mem = b.sPre.mem)
    (hNd : ∀ j : ι, b.nonDup (idx j) = true) (hNeSD : idx spl.src ≠ idx spl.dst)
    (hTok : b.key (idx spl.tokProg) = splTokenProgId ∨ b.key (idx spl.tokProg) = splToken2022ProgId)
    (hCleanSrc₁ : idx spl.src ≠ idx h.first) (hCleanSrc₂ : idx spl.src ≠ idx h.second)
    (hCleanDst₁ : idx spl.dst ≠ idx h.first) (hCleanDst₂ : idx spl.dst ≠ idx h.second)
    {clock : SolanaM UInt64} {slot : UInt64} {w post : SvmState}
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = token2022CpiHandler) (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : spl.auth.minStack ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbsent : CoversAbsentWritable b [idx spl.src, idx spl.dst, idx h.first, idx h.second])
    (hLive₁ : (b.acct (idx h.first)).lamports ≠ 0) (hLive₂ : (b.acct (idx h.second)).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (idx spl.src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (idx spl.dst).val + ABI.accLamportsOffset) ≠ 0)
    (hOk : h.run clock (Query.slotCursor b idx) st = .ok () post) :
    h.SplPostSpecSlots spl b idx slot w post :=
  h.backward_spl2022_ok_slots spl allowKyc hEff safe bound b idx
    (token2022CpiHandler_satisfies_cpiPolicyAgaveToken2022 pid) hMem hNd hNeSD hTok
    hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ time hHand hCaller hPriv hSpLo hSpHi
    hAbsent hLive₁ hLive₂ hLive hSrcLam hDstLam hOk

/-! ### 7. Declared Pre-Compute / Read-Stage Loop Guard Hook (`withPreRead`, Item #15) -/

/-- Compose a declared read-stage `Query` guard (such as `DslLoop.SlotTable.allSlotsPred` for an
    8-leg freshness walk) directly inside `h.read` before `compute`, keeping the full walk inside
    `eval`, `Bounded`, `Safe`, `localModel`, and `EffectPostSpec` (never smuggled through `clock`). -/
@[inline] def withPreRead {ι α β : Type} {len : UInt64}
    (guard : Query ι len.toNat Unit) (h : VerifiedCpiEffectHandler ι len α β) :
    VerifiedCpiEffectHandler ι len α β :=
  { h with read := guard *> h.read }

theorem withPreRead_eval_ok_iff {ι α β : Type} {len : UInt64}
    (guard : Query ι len.toNat Unit) (h : VerifiedCpiEffectHandler ι len α β)
    (x : Query.Inputs ι) (slot : UInt64) (a : α) (bVal : β) (fs₁ fs₂ : Contract.Words) :
    (h.withPreRead guard).eval x slot = .ok (a, bVal, fs₁, fs₂) ↔
      guard.eval x = .ok () ∧ h.eval x slot = .ok (a, bVal, fs₁, fs₂) := by
  unfold withPreRead eval VerifiedCpiHandler2.eval Query.CpiUpdate2.eval toCpiHandler
    VerifiedCpiHandler2.toCpiUpdate2
  dsimp only
  by_cases hIx : x.ix.size < len.toNat
  · simp [hIx, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  · simp only [hIx, ↓reduceIte, succeeds_bind, guardedRead_eval_ok_iff,
      Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    have hSeq : ∀ a', (guard *> h.read).eval x = .ok a' ↔ guard.eval x = .ok () ∧ h.read.eval x = .ok a' := by
      intro a'
      change (guard.eval x >>= fun _ => h.read.eval x) = .ok a' ↔ _
      cases hG : guard.eval x with
      | error e => simp [Bind.bind, Except.bind]
      | ok u =>
        cases u
        simp [Bind.bind, Except.bind]
    constructor
    · rintro ⟨a', ⟨hSat, hDist, hGR⟩, b', hC, rfl, rfl, rfl, rfl⟩
      obtain ⟨hG, hR⟩ := (hSeq a').mp hGR
      exact ⟨hG, a', ⟨hSat, hDist, hR⟩, b', hC, rfl, rfl, rfl, rfl⟩
    · rintro ⟨hG, a', ⟨hSat, hDist, hR⟩, b', hC, rfl, rfl, rfl, rfl⟩
      exact ⟨a', ⟨hSat, hDist, (hSeq a').mpr ⟨hG, hR⟩⟩, b', hC, rfl, rfl, rfl, rfl⟩

theorem withPreRead_bounded {ι α β : Type} {len : UInt64}
    (guard : Query ι len.toNat Unit) (h : VerifiedCpiEffectHandler ι len α β)
    (hWf : ∀ p ∈ h.specs, p.2.WellFormed)
    (hGuardB : ∀ x, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → guard.bounded x)
    (hReadB : ∀ x, len.toNat ≤ x.ix.size → (∀ p ∈ h.specs, p.2.Sat x p.1) →
      (∀ p ∈ h.distinct, x.key p.1 ≠ x.key p.2) → guard.eval x = .ok () → h.read.bounded x) :
    (h.withPreRead guard).toCpiUpdate2.Bounded :=
  (h.withPreRead guard).bounded hWf fun x hIx hSat hDist =>
    ⟨hGuardB x hIx hSat hDist, fun _ hG => hReadB x hIx hSat hDist hG⟩

theorem withPreRead_safe {ι α β : Type} {len : UInt64}
    (guard : Query ι len.toNat Unit) (h : VerifiedCpiEffectHandler ι len α β)
    (hSafe : h.toCpiUpdate2.Safe) : (h.withPreRead guard).toCpiUpdate2.Safe := by
  intro x slot a bVal fs₁ fs₂ hOk
  have hBase := ((h.withPreRead_eval_ok_iff guard x slot a bVal fs₁ fs₂).mp hOk).2
  exact hSafe x slot a bVal fs₁ fs₂ hBase

end GenericSlotTransfers
end VerifiedCpiEffectHandler
end LeanSVM.Verify.DslCpiEffect
