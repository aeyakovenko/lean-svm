import LeanSVM.Verify.VerifiedCpiHandler
import LeanSVM.Verify.Token2022Specs
import LeanSVM.Verify.CpiChainStepAuto

/-!
First-class declarative CPI effect combinator (`CpiEffect`) and Token-2022 170B+ ATA + mint TLV
extension guards layered cleanly over `VerifiedCpiHandler2` and `Query.CpiUpdate2`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiEffect

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.Token2022Specs LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame
open LeanSVM.Verify.CpiInvokeAuto CpiCommitAuto CpiSlotEffect CpiCallerTransport
open LeanSVM.AccountView (dataPtr)

/-! ### 1. Token-2022 165B / 170B+ ATA Layout Guard & Mint Policy Helpers -/

/-- Canonical Token-2022 ATA size with the 4-byte `ImmutableOwner` TLV extension (165 + 1 + 4 = 170B). -/
abbrev TOKEN2022_ATA_SIZE : UInt64 := 170

/-- Validate a classic 165B SPL token account OR an extended Token-2022 token account (incl. 170B ATA). -/
@[inline] def requireTokenAccount2022 (acc tokProg : AccountView)
    (ownerErr : UInt64 := Err.illegalOwner) (lenErr : UInt64 := Err.invalidAccountData) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr acc) (AccountView.keyPtr tokProg)) ownerErr
  let len ← AccountView.dataLen acc
  if len == BASE_ACCOUNT_SIZE then
    pure ()
  else
    SolanaM.require (← keyIsToken2022 (AccountView.keyPtr tokProg)) lenErr
    SolanaM.require (TLV_START_OFF <= len && len != 355) lenErr
    SolanaM.require ((← loadU8 (AccountView.dataPtr acc) ACCOUNT_TYPE_OFF) == ACCT_TYPE_ACCOUNT) lenErr

/-- Pure predicate characterizing a valid 165B classic or 166B+/170B+ Token-2022 token account. -/
def TokenAccount2022Valid (s : SvmState) (acc tokProg : AccountView) : Prop :=
  let len := s.readU64 (acc + ABI.accDataLenOffset)
  accOwner s acc = accKey s tokProg ∧
  (len = BASE_ACCOUNT_SIZE ∨
    (accKey s tokProg = splToken2022ProgId ∧ TLV_START_OFF ≤ len ∧ len ≠ 355 ∧
     s.readU8 (AccountView.dataPtr acc + ACCOUNT_TYPE_OFF) = ACCT_TYPE_ACCOUNT))

/-- Exact soundness and completeness of `requireTokenAccount2022`. -/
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
      rw [keyIsToken2022_spec] at h22
      obtain ⟨_, rfl⟩ := h22
      obtain ⟨h22, h⟩ := bind_require_ok h
      obtain ⟨hBound, h⟩ := bind_require_ok h
      obtain ⟨hTy, rfl⟩ := (require_ok_iff ..).mp (bind_loadU8_ok h)
      simp only [decide_eq_true_eq] at h22
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hBound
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
      have hBound : (decide (TLV_START_OFF ≤ s.readU64 (acc + ABI.accDataLenOffset)) &&
          s.readU64 (acc + ABI.accDataLenOffset) != 355) = true := by simp [h166, h355]
      simp only [hNeB, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, h22Run, hBound,
        loadU8, rawLoadU8, beq_iff_eq.mpr hTy, SolanaM.pure]

instance (acc tokProg : AccountView) (ownerErr lenErr : UInt64) :
    PureOp (requireTokenAccount2022 acc tokProg ownerErr lenErr) :=
  ⟨fun _ _ _ h => (requireTokenAccount2022_ok_iff.mp (by simpa using h)).1⟩

/-- Classic 165-byte SPL token accounts satisfy `requireTokenAccount2022`. -/
theorem requireTokenAccount2022_accepts_165 {acc tokProg : AccountView} {ownerErr lenErr : UInt64}
    {s : SvmState} (hOwn : accOwner s acc = accKey s tokProg)
    (hLen : s.readU64 (acc + ABI.accDataLenOffset) = BASE_ACCOUNT_SIZE) :
    requireTokenAccount2022 acc tokProg ownerErr lenErr s = .ok () s :=
  requireTokenAccount2022_ok_iff.mpr ⟨rfl, hOwn, Or.inl hLen⟩

/-- Token-2022 170-byte ATAs (with `ACCT_TYPE_ACCOUNT` tag at offset 165) satisfy `requireTokenAccount2022`. -/
theorem requireTokenAccount2022_accepts_170 {acc tokProg : AccountView} {ownerErr lenErr : UInt64}
    {s : SvmState} (hOwn : accOwner s acc = accKey s tokProg)
    (h22 : accKey s tokProg = splToken2022ProgId)
    (hLen : s.readU64 (acc + ABI.accDataLenOffset) = TOKEN2022_ATA_SIZE)
    (hTy : s.readU8 (AccountView.dataPtr acc + ACCOUNT_TYPE_OFF) = ACCT_TYPE_ACCOUNT) :
    requireTokenAccount2022 acc tokProg ownerErr lenErr s = .ok () s :=
  requireTokenAccount2022_ok_iff.mpr
    ⟨rfl, hOwn, Or.inr ⟨h22, hLen ▸ (by decide), hLen ▸ (by decide), hTy⟩⟩

/-- Any account shorter than 165 bytes is rejected by `requireTokenAccount2022`. -/
theorem requireTokenAccount2022_rejects_short {acc tokProg : AccountView} {ownerErr lenErr : UInt64}
    {s s' : SvmState} (hShort : s.readU64 (acc + ABI.accDataLenOffset) < BASE_ACCOUNT_SIZE) :
    requireTokenAccount2022 acc tokProg ownerErr lenErr s ≠ .ok () s' := by
  intro h
  obtain ⟨_, _, hBody⟩ := requireTokenAccount2022_ok_iff.mp h
  rw [UInt64.lt_iff_toNat_lt] at hShort
  rcases hBody with hBase | ⟨_, h166, _, _⟩
  · rw [hBase] at hShort
    exact Nat.lt_irrefl _ hShort
  · rw [UInt64.le_iff_toNat_le] at h166
    have h165 : BASE_ACCOUNT_SIZE.toNat = 165 := rfl
    have h166v : TLV_START_OFF.toNat = 166 := rfl
    omega

/-- Existential-free safety predicate extracted from `Token2022.requireCollateralMint`. -/
def CollateralMintSafe (s : SvmState) (mint tokProg : AccountView) (decimals : UInt8) (allowKyc : Bool) : Prop :=
  let ptr := AccountView.dataPtr mint
  let len := s.readU64 (mint + ABI.accDataLenOffset)
  accOwner s mint = accKey s tokProg ∧ s.readU8 (ptr + 45) = 1 ∧ s.readU8 (ptr + 44) = decimals ∧
  (allowKyc = false → s.readU32 (ptr + 46) = 0) ∧
  (len = BASE_MINT_SIZE ∨
    (accKey s tokProg = splToken2022ProgId ∧ TLV_START_OFF ≤ len ∧ len ≠ 355 ∧ ptr ≤ ptr + len ∧
     s.readU8 (ptr + ACCOUNT_TYPE_OFF) = ACCT_TYPE_MINT ∧
     (∀ ty payload, ExtensionAt s ptr ty (len - TLV_START_OFF) TLV_START_OFF payload →
       if allowKyc then isRejectedKycMintExtension ty = false else isRejectedMintExtension ty = false)))

theorem collateralMintSafe_of_requireCollateralMint {mint tokProg : AccountView} {decimals : UInt8}
    {allowKyc : Bool} {ownerErr lenErr uninitErr paramErr : UInt64} {s s' : SvmState}
    (h : requireCollateralMint mint tokProg decimals allowKyc ownerErr lenErr uninitErr paramErr s = .ok () s') :
    s' = s ∧ CollateralMintSafe s mint tokProg decimals allowKyc := by
  obtain ⟨rfl, hOwn, hInit, hDec, hFrz, hBody⟩ := requireCollateralMint_sound h
  refine ⟨rfl, hOwn, hInit, hDec, hFrz, ?_⟩
  rcases hBody with hBase | ⟨h22, h166, h355, hPtr, hTy, hAllowed, _⟩
  · exact Or.inl hBase
  · exact Or.inr ⟨h22, h166, h355, hPtr, hTy, hAllowed⟩

/-! ### 2. Named Callee Contract Premise (`CalleePostSpec`) & Declarative `CpiEffect` -/

/-- Named callee contract premise for a declarative module→Core or matcher CPI call. -/
structure CalleePostSpec (ι α β : Type) where
  invoke     : α → UInt64 → β → Query.Cursor ι → SolanaM Unit
  childScope : Query.Inputs ι → Scope
  body       : AccountDb → Query.Inputs ι → α → UInt64 → β → Contract
  Post       : Query.Inputs ι → α → UInt64 → β → SvmState → SvmState → Prop

/-- First-class declarative CPI effect attached to a 2-target verified handler. -/
inductive CpiEffect (ι α β : Type) where
  | none
  | splTransfer (call : SplTransferCall ι α β)
  | splTransfer2022 (call : SplTransferCall ι α β) (allowKyc : Bool := false)
  | calleeCall (calleeProg : ι) (writableSlots : List ι) (contract : CalleePostSpec ι α β)

namespace CpiEffect
variable {ι α β : Type}
def writableSlots : CpiEffect ι α β → List ι
  | .none => []
  | .splTransfer call => [call.src, call.dst]
  | .splTransfer2022 call _ => [call.src, call.dst]
  | .calleeCall _ ws _ => ws
def footprint (first second : ι) (eff : CpiEffect ι α β) : List ι := first :: second :: eff.writableSlots
def calleeProg? : CpiEffect ι α β → Option ι
  | .none => Option.none
  | .splTransfer call => some call.tokProg
  | .splTransfer2022 call _ => some call.tokProg
  | .calleeCall prog _ _ => some prog
/-- Token-2022 guard + `TransferChecked` CPI body for `.splTransfer2022`. -/
@[inline] def runSplTransfer2022 (call : SplTransferCall ι α β) (allowKyc : Bool)
    (a : α) (b : β) (cur : Query.Cursor ι) : SolanaM Unit := do
  requireTokenAccount2022 (cur.slot call.src) (cur.slot call.tokProg)
  requireTokenAccount2022 (cur.slot call.dst) (cur.slot call.tokProg)
  requireCollateralMint (cur.slot call.mint) (cur.slot call.tokProg) (call.decimals a) allowKyc
    Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount Err.invalidArgument
  call.run a b cur
@[inline] def toAfter : CpiEffect ι α β → α → UInt64 → β → Query.Cursor ι → SolanaM Unit
  | .none => fun _ _ _ _ => pure ()
  | .splTransfer call => call.after
  | .splTransfer2022 call allowKyc => fun a _ b cur => runSplTransfer2022 call allowKyc a b cur
  | .calleeCall _ _ spec => spec.invoke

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
    (collateralMintSafe_of_requireCollateralMint hMint).2, hRun⟩

/-- Extended Token-2022 mints carrying any of the 11 accounting/ABI-breaking extensions are rejected. -/
theorem runSplTransfer2022_rejects_accounting_ext {call : SplTransferCall ι α β} {allowKyc : Bool}
    {a : α} {b : β} {cur : Query.Cursor ι} {mid post : SvmState} {ty : UInt16} {payload : UInt64}
    (hLong : mid.readU64 (cur.slot call.mint + ABI.accDataLenOffset) ≠ BASE_MINT_SIZE)
    (hTy : ty ∈ [TransferFeeConfig, TransferHook, Pausable, ScaledUiAmount,
      InterestBearingConfig, NonTransferable, ConfidentialTransferMint,
      ConfidentialTransferFeeConfig, ConfidentialMintBurn, MintCloseAuthority, PermissionedBurn])
    (hExt : ExtensionAt mid (AccountView.dataPtr (cur.slot call.mint)) ty
      (mid.readU64 (cur.slot call.mint + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) :
    runSplTransfer2022 call allowKyc a b cur mid ≠ .ok () post := by
  intro hOk
  unfold runSplTransfer2022 at hOk
  obtain ⟨_, _, hOk⟩ := SvmPeel.bind_pureM_ok hOk
  obtain ⟨_, _, hOk⟩ := SvmPeel.bind_pureM_ok hOk
  obtain ⟨_, hMint, _⟩ := SvmPeel.bind_pureM_ok hOk
  exact requireCollateralMint_rejects_accounting_extensions hLong hTy hExt hMint

/-- Existential-free operational post-condition for a single `CpiEffect` executing from `mid` to `post`. -/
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
  | .calleeCall _ _ spec => spec.invoke a slot b cur mid = .ok () post

theorem afterPost_of_toAfter (eff : CpiEffect ι α β)
    {a : α} {slot : UInt64} {b : β} {cur : Query.Cursor ι} {mid post : SvmState}
    (hOk : eff.toAfter a slot b cur mid = .ok () post) : eff.AfterPost a slot b cur mid post := by
  cases eff with
  | none => exact ((pure_ok_iff ..).mp hOk).2
  | splTransfer call => exact hOk
  | splTransfer2022 call allowKyc => exact runSplTransfer2022_ok hOk
  | calleeCall prog ws spec => exact hOk

def CalleeFootprintSafe (ws : List ι) (spec : CalleePostSpec ι α β) (x : Query.Inputs ι)
    (a : α) (slot : UInt64) (b : β) (midDb : AccountDb) : Prop :=
  ∀ k, (∀ i ∈ ws, k ≠ x.key i) → (spec.body midDb x a slot b).apply midDb k = midDb k

end CpiEffect

/-! ### 3. `VerifiedCpiEffectHandler`: `runP_cpi_split`, `backward_ok`, and Footprint Framing -/

/-- Declarative 2-target handler parameterized by a first-class `CpiEffect`. -/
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
  | .splTransfer2022 call _ => h.toCpiHandler.splModel call x slot db
  | .calleeCall _ _ spec =>
    h.toCpiHandler.cpiModel x slot (spec.childScope x)
      (VerifiedCpiHandler.ofExcept (h.eval x slot) fun r =>
        spec.body ((h.localModel x slot).apply db) x r.1 slot r.2.1)
def midState (cur : Query.Cursor ι) (w : SvmState) (a : α) (slot : UInt64) (b : β) : SvmState :=
  Contract.writeWords (dataPtr (cur.slot h.second))
    (Contract.writeWords (dataPtr (cur.slot h.first)) w (h.fields₁ a slot b).words)
    (h.fields₂ a slot b).words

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

/-- Existential-free `runP-cpi` post-specification splitting execution into `w → mid` and `mid → post`. -/
def EffectPostSpec (x : Query.Inputs ι) (slot : UInt64) (cur : Query.Cursor ι) (w post : SvmState) : Prop :=
  len.toNat ≤ x.ix.size ∧ (∀ q ∈ h.specs, q.2.Sat x q.1) ∧ (∀ q ∈ h.distinct, x.key q.1 ≠ x.key q.2) ∧
  match h.read.eval x with
  | .error _ => False
  | .ok a =>
    match (h.compute a slot).eval with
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

/-- Generic `runP-cpi` split theorem (`backward_ok`). -/
theorem runP_cpi_split (bound : h.toCpiUpdate2.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w) (hOk : h.run clock cur s = .ok () post) :
    h.EffectPostSpec x slot cur w post :=
  h.effectPostSpec_of_postSpec (h.toCpiHandler.backward_ok bound packet reads time hOk)

theorem backward_ok (bound : h.toCpiUpdate2.Bounded) {x : Query.Inputs ι} {cur : Query.Cursor ι}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : len.toNat ≤ x.ix.size → Query.Decodes len.toNat x cur s)
    (time : clock s = .ok slot w) (hOk : h.run clock cur s = .ok () post) :
    h.EffectPostSpec x slot cur w post :=
  h.runP_cpi_split bound packet reads time hOk

/-- Named callee-contract specialization of `runP_cpi_split` for `.calleeCall`. -/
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
    | .ok a =>
      match (h.compute a slot).eval with
      | .error _ => False
      | .ok b => spec.Post x a slot b (h.midState cur w a slot b) post := by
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
      exact hPremise a b (h.midState cur w a slot b) hRest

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

/-! ### 4. Chain-Level Footprint Framing (`nonFootprint_unchanged`) & Protection (`protects_effect`) -/

section FootprintFrame
variable {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
  {ok : Bool} {result : Pubkey → Option ChainAcct} {owner k : Pubkey}

private theorem apply_ofExcept_other {γ : Type} (e : Except UInt64 γ) (f : γ → Contract)
    (db : AccountDb) (key : Pubkey) (hKeep : ∀ r, e = .ok r → (f r).apply db key = db key) :
    (VerifiedCpiHandler.ofExcept e f).apply db key = db key := by
  cases e with
  | error _ => rfl
  | ok r => exact hKeep r rfl

private theorem apply_splModel_other (call : SplTransferCall ι α β) (x : Query.Inputs ι) (slot : UInt64)
    (hLocalEq : (h.localModel x slot).apply c.acctOrEmpty k = c.acctOrEmpty k)
    (hSrc : k ≠ x.key call.src) (hDst : k ≠ x.key call.dst) :
    (h.toCpiHandler.splModel call x slot c.acctOrEmpty).apply c.acctOrEmpty k = c.acctOrEmpty k := by
  simp only [VerifiedCpiHandler2.splModel, VerifiedCpiHandler2.cpiModel,
    VerifiedCpiHandler2.splBody, SplTransferCall.contract, Contract.apply]
  rw [apply_ofExcept_other (h.toCpiHandler.eval x slot) _ _ k (fun _ _ =>
    Contract.splTransfer_apply_other hSrc hDst)]
  exact hLocalEq

/-- Generic footprint frame theorem: every account key `k` outside `h.footprint` is unchanged. -/
theorem nonFootprint_unchanged (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hOut : ∀ i ∈ h.footprint, k ≠ x.key i)
    (hCallee : match h.effect with
      | .calleeCall _ ws spec =>
        ∀ a b fs₁ fs₂, h.eval x slot = .ok (a, b, fs₁, fs₂) →
          CpiEffect.CalleeFootprintSafe ws spec x a slot b ((h.localModel x slot).apply c.acctOrEmpty)
      | _ => True)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k := by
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
    simpa [model, hEff] using h.apply_splModel_other call x slot hLocalEq
      (hOutWs call.src (by simp [hEff, CpiEffect.writableSlots]))
      (hOutWs call.dst (by simp [hEff, CpiEffect.writableSlots]))
  | splTransfer2022 call allowKyc =>
    simpa [model, hEff] using h.apply_splModel_other call x slot hLocalEq
      (hOutWs call.src (by simp [hEff, CpiEffect.writableSlots]))
      (hOutWs call.dst (by simp [hEff, CpiEffect.writableSlots]))
  | calleeCall prog ws spec =>
    rw [hEff] at hCallee
    simp only [model, hEff, VerifiedCpiHandler2.cpiModel, Contract.apply]
    change (VerifiedCpiHandler.ofExcept (h.eval x slot) fun r =>
      spec.body ((h.localModel x slot).apply c.acctOrEmpty) x r.1 slot r.2.1).apply
      ((h.localModel x slot).apply c.acctOrEmpty) k = c.acctOrEmpty k
    rw [apply_ofExcept_other (h.eval x slot) _ _ k (fun r hEv =>
      hCallee r.1 r.2.1 r.2.2.1 r.2.2.2 hEv k (by simpa [hEff, CpiEffect.writableSlots] using hOutWs))]
    exact hLocalEq

/-- Foreign-owner protection across any `CpiEffect`. -/
theorem protects_effect (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (otherLocal : s.program ≠ owner)
    (otherCallee : match h.effect with
      | .none => True
      | .splTransfer call => x.key call.tokProg ≠ owner
      | .splTransfer2022 call _ => x.key call.tokProg ≠ owner
      | .calleeCall _ _ spec =>
        (spec.childScope x).program ≠ owner ∧
        ∀ a b fs₁ fs₂, h.eval x slot = .ok (a, b, fs₁, fs₂) →
          (spec.body ((h.localModel x slot).apply c.acctOrEmpty) x a slot b).Foreign owner
            (spec.childScope x).program)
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
  | splTransfer2022 call allowKyc =>
    rw [model, hEff] at step
    rw [hEff] at otherCallee
    exact h.toCpiHandler.protects_spl call x slot step otherLocal otherCallee live
  | calleeCall prog ws spec =>
    rw [model, hEff] at step
    rw [hEff] at otherCallee
    refine h.toCpiHandler.protects_cpi x slot step otherLocal ?_ live
    exact ofExcept_foreign (h.eval x slot) _ otherCallee.1 fun r hEv =>
      otherCallee.2 r.1 r.2.1 r.2.2.1 r.2.2.2 hEv

end FootprintFrame

/-! ### 5. Runtime Memory Footprint Frame & Prefix SPL/Callee Bridges -/

section PrefixBridges
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}

/-- Prefix-entry SPL `TransferFrame` + `AuthOk` extractor for `.splTransfer` effects. -/
theorem backward_spl_ok_prefix (h : VerifiedCpiEffectHandler (Fin n) len α β)
    (spl : SplTransferCall (Fin n) α β) (hEff : h.effect = .splTransfer spl)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (b : TxSlotBundle c ms sg ix pid ms.length) {st : SvmState} {hCpi : VerifyCpiHandler}
    (hPol : CpiPolicyAgave pid hCpi) (hMem : st.mem = b.sPre.mem) (dupErr : UInt64)
    (hLen : n ≤ ms.length) (hNd : ∀ j : Fin n, b.nonDup (prefixIndex n hLen j) = true)
    (hNeSD : spl.src ≠ spl.dst) (hTokKey : b.key (prefixIndex n hLen spl.tokProg) = splTokenProgId)
    (hCleanSrc₁ : spl.src ≠ h.first) (hCleanSrc₂ : spl.src ≠ h.second)
    (hCleanDst₁ : spl.dst ≠ h.first) (hCleanDst₂ : spl.dst ≠ h.second)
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

private theorem not_stackOrDirty_of_sub {b : TxSlotBundle c ms sg ix pid ms.length}
    {ds₁ ds₂ : List (Fin ms.length)} {p : Ptr}
    (hSub : ∀ j, j ∈ List.map Fin.val ds₁ → j ∈ List.map Fin.val ds₂)
    (hp : ¬ stackOrRegion (dirtyData b ds₂) p) : ¬ stackOrRegion (dirtyData b ds₁) p := by
  rintro (hSt | ⟨j, hj, hIn⟩)
  · exact hp (Or.inl hSt)
  · exact hp (Or.inr ⟨j, hSub j.val hj, hIn⟩)

/-- Runtime memory footprint framing: composes local writes with callee CPI writes. -/
theorem calleeCall_mem_frame (b : TxSlotBundle c ms sg ix pid ms.length)
    {st mid post : SvmState} {localDirty calleeDirty : List (Fin ms.length)}
    (hLocal : MemStackOr st mid (dirtyData b localDirty))
    (hCallee : MemStackOr mid post (dirtyData b calleeDirty)) :
    MemStackOr st post (dirtyData b (localDirty ++ calleeDirty)) := fun p hp =>
  (hCallee p (not_stackOrDirty_of_sub (fun _ hj => List.map_append ▸ List.mem_append_right _ hj) hp)).trans
    (hLocal p (not_stackOrDirty_of_sub (fun _ hj => List.map_append ▸ List.mem_append_left _ hj) hp))

/-- Chain-level CPI verification bridge for `.calleeCall` over `Query.CpiUpdate2.verify_cpi_state`. -/
theorem verify_effect_callee (h : VerifiedCpiEffectHandler ι len α β)
    {prog : ι} {ws : List ι} {spec : CalleePostSpec ι α β} (hEff : h.effect = .calleeCall prog ws spec)
    (safe : h.toCpiUpdate2.Safe) (bound : h.toCpiUpdate2.Bounded)
    (bs : TxSlotBundle c ms sg ix pid ms.length) (index : ι → Fin ms.length)
    (full : ∀ q, bs.nonDup (index q) = true) {st w : SvmState} {clock : SolanaM UInt64}
    {entryProg : Ptr → SolanaM Unit} {pda : Pubkey → Pubkey → Prop}
    (hMem : st.mem = bs.sPre.mem) (slot : UInt64) (time : TxExecState (fun _ => False) clock st slot w)
    (route : entryProg ACC_MEM_LO st = h.run clock (Query.slotCursor bs index) st)
    (after_req : ∀ v res fs₁ fs₂ t, let x := Query.inputs c ms sg ix pid index
      h.eval x slot = .ok (v, res, fs₁, fs₂) →
      spec.invoke v slot res (Query.slotCursor bs index) (h.toCpiUpdate2.midState bs index w fs₁ fs₂) = .ok () t →
      (⟨pid, ms, sg⟩ : Scope).grants (spec.childScope x) pda ∧
        (spec.body ((h.localModel x slot).apply c.acctOrEmpty) x v slot res).Enabled pda
          (spec.childScope x) ((h.localModel x slot).apply c.acctOrEmpty))
    (after_ok : ∀ v res fs₁ fs₂, let x := Query.inputs c ms sg ix pid index
      h.eval x slot = .ok (v, res, fs₁, fs₂) → (⟨pid, ms, sg⟩ : Scope).grants (spec.childScope x) pda →
      (spec.body ((h.localModel x slot).apply c.acctOrEmpty) x v slot res).Enabled pda
        (spec.childScope x) ((h.localModel x slot).apply c.acctOrEmpty) →
      ∃ t, spec.invoke v slot res (Query.slotCursor bs index) (h.toCpiUpdate2.midState bs index w fs₁ fs₂) = .ok () t ∧
        Query.CpiUpdate2.CpiWriteback c ⟨pid, ms, sg⟩ (spec.childScope x) (h.localModel x slot)
          (spec.body ((h.localModel x slot).apply c.acctOrEmpty) x v slot res)
          (h.toCpiUpdate2.midState bs index w fs₁ fs₂) t) :
    (h.model (Query.inputs c ms sg ix pid index) slot c.acctOrEmpty).Validates pda ⟨pid, ms, sg⟩ c
      (entryProg ACC_MEM_LO st) := by
  let x := Query.inputs c ms sg ix pid index
  let cBody := VerifiedCpiHandler.ofExcept (h.eval x slot) fun r =>
    spec.body ((h.localModel x slot).apply c.acctOrEmpty) x r.1 slot r.2.1
  have hVal : (Contract.seq (h.toCpiUpdate2.localModel x slot) (.invoke (spec.childScope x) cBody)).Validates
      pda ⟨pid, ms, sg⟩ c (entryProg ACC_MEM_LO st) := by
    apply h.toCpiUpdate2.verify_cpi_state safe bound bs index full hMem slot time route
    · intro v res fs₁ fs₂ t hEv hAfter
      obtain ⟨hGr, hEn⟩ := after_req v res fs₁ fs₂ t hEv
        (by simpa [toCpiUpdate2, toCpiHandler, VerifiedCpiHandler2.toCpiUpdate2, hEff, CpiEffect.toAfter] using hAfter)
      refine ⟨hGr, ?_⟩
      change cBody.Enabled pda (spec.childScope x) ((h.localModel x slot).apply c.acctOrEmpty)
      simp only [cBody, show h.eval x slot = .ok (v, res, fs₁, fs₂) from hEv, VerifiedCpiHandler.ofExcept]
      exact hEn
    · intro v res fs₁ fs₂ hEv hGr hEn
      have hEn' : (spec.body ((h.localModel x slot).apply c.acctOrEmpty) x v slot res).Enabled pda
          (spec.childScope x) ((h.localModel x slot).apply c.acctOrEmpty) := by
        change cBody.Enabled pda (spec.childScope x) ((h.localModel x slot).apply c.acctOrEmpty) at hEn
        simpa only [cBody, show h.eval x slot = .ok (v, res, fs₁, fs₂) from hEv, VerifiedCpiHandler.ofExcept] using hEn
      obtain ⟨t, hInv, hWb⟩ := after_ok v res fs₁ fs₂ hEv hGr hEn'
      refine ⟨t, by simpa [toCpiUpdate2, toCpiHandler, VerifiedCpiHandler2.toCpiUpdate2,
        hEff, CpiEffect.toAfter] using hInv, ?_⟩
      change Query.CpiUpdate2.CpiWriteback c ⟨pid, ms, sg⟩ (spec.childScope x) (h.localModel x slot) cBody _ t
      simpa only [cBody, show h.eval x slot = .ok (v, res, fs₁, fs₂) from hEv, VerifiedCpiHandler.ofExcept] using hWb
  exact show (h.model x slot c.acctOrEmpty).Validates pda ⟨pid, ms, sg⟩ c (entryProg ACC_MEM_LO st) from by
    simpa [model, hEff, cBody, VerifiedCpiHandler2.cpiModel,
      VerifiedCpiHandler2.localModel, localModel, toCpiUpdate2] using hVal

end PrefixBridges

end VerifiedCpiEffectHandler

end LeanSVM.Verify.DslCpiEffect
