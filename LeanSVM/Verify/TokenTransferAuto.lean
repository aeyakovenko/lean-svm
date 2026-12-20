/-
  LeanSVM.Verify.TokenTransferAuto
  Modeled SPL Token v1 + Token-2022 CPI verification kit.
  Exact modeled handler coverage:
    - SPL Token v1 (`defaultCpiHandler` / `SplTransferAuto`):
      `Transfer` (op 3), `TransferChecked` (op 12), `MintTo` (op 7), `Burn` (op 8).
    - Token-2022 (`token2022CpiHandler` / `Token2022Cpi`):
      `TransferChecked` (op 12) (alongside `InitializeAccount3` op 18 in `Token2022Cpi`).
      Token-2022 `Transfer` (op 3), `MintTo` (op 7), and `Burn` (op 8) are NOT modeled.
  `UnifiedTokenCpiPrep` / `UnifiedMintBurnPrep` are conditional post-CPI `commitTx`-lifting
  bundles whose premises MUST be discharged by the modeled CPI-execution constructors below.
-/
import LeanSVM.Verify.TokenCpiBridge
import LeanSVM.Verify.Hygiene

set_option autoImplicit false
namespace LeanSVM.Verify.TokenTransferAuto
open LeanSVM

export TokenCpiBridge (SlotPtr SlotNonDup CpiWritableSlot NonParticipantAgree
  SlotHeaderPreserved TokenSlotMetaPreserved MintSlotMetaPreserved)
open TokenCpiBridge

/-! ### 1. Unified Token-Account & Mint Readback / Conservation Predicates -/

inductive TokenProgramKind where | splV1 | token2022 deriving DecidableEq, Repr
def TokenProgramKind.progId : TokenProgramKind → Pubkey
  | .splV1 => splTokenProgId | .token2022 => splToken2022ProgId
theorem tokenProgram_v1_ne_2022 : splTokenProgId ≠ splToken2022ProgId := by decide
theorem TokenProgramKind.progId_valid (k : TokenProgramKind) :
    k.progId = splTokenProgId ∨ k.progId = splToken2022ProgId := by
  cases k with | splV1 => exact Or.inl rfl | token2022 => exact Or.inr rfl
theorem TokenProgramKind.progId_injective {k1 k2 : TokenProgramKind} (h : k1.progId = k2.progId) : k1 = k2 := by
  cases k1 with
  | splV1 => cases k2 with | splV1 => rfl | token2022 => exact absurd h tokenProgram_v1_ne_2022
  | token2022 => cases k2 with | splV1 => exact absurd h.symm tokenProgram_v1_ne_2022 | token2022 => rfl

def SplTokBalance (a : ChainAcct) : UInt64 := a.splAmount
theorem SplTokBalance.eq_readU64 (a : ChainAcct) : SplTokBalance a = byteArrayReadU64 a.data 64 := rfl
def splDelegateOpt (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 72
def splDelegate (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data 76
def splDelegatedAmt (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data 121
def splMintAuthOpt (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 0
def splMintAuth (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data 4
def splMintSupply (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data 36
def splMintDecimals (a : ChainAcct) : UInt8 := byteArrayRead a.data 44
def splMintInitialized (a : ChainAcct) : UInt8 := byteArrayRead a.data 45

structure Tok22AccountLayout (a : ChainAcct) (tokProg mint owner : Pubkey) : Prop where
  progValid : tokProg = splTokenProgId ∨ tokProg = splToken2022ProgId
  ownerEq : a.owner = tokProg
  sizeGe : 165 ≤ a.data.size
  v1Exact : tokProg = splTokenProgId → a.data.size = 165
  mintEq : a.splMint = mint
  tokOwnEq : a.splOwner = owner
  stateOk : a.splState = 1 ∨ a.splState = 2

structure Tok22MintLayout (a : ChainAcct) (tokProg : Pubkey) (decimals : UInt8) : Prop where
  progValid : tokProg = splTokenProgId ∨ tokProg = splToken2022ProgId
  ownerEq : a.owner = tokProg
  sizeGe : 82 ≤ a.data.size
  v1Exact : tokProg = splTokenProgId → a.data.size = 82
  decEq : splMintDecimals a = decimals
  initEq : splMintInitialized a = 1

theorem Tok22AccountLayout.of_isInitSplTokenV1 {a : ChainAcct} (h : a.isInitSplTokenV1) :
    Tok22AccountLayout a splTokenProgId a.splMint a.splOwner :=
  ⟨Or.inl rfl, h.1, Nat.le_of_eq h.2.1.symm, fun _ => h.2.1, rfl, rfl, Or.inl h.2.2⟩
theorem Tok22AccountLayout.of_isInitToken2022Base165 {a : ChainAcct} (h : a.isInitToken2022Base165) :
    Tok22AccountLayout a splToken2022ProgId a.splMint a.splOwner :=
  ⟨Or.inr rfl, h.1, Nat.le_of_eq h.2.1.symm, fun e => absurd e.symm tokenProgram_v1_ne_2022, rfl, rfl, h.2.2⟩
theorem Tok22AccountLayout.of_isInitToken2022Account {a : ChainAcct} (h : a.isInitToken2022Account) :
    Tok22AccountLayout a splToken2022ProgId a.splMint a.splOwner :=
  ⟨Or.inr rfl, h.1, h.size_ge_165, fun e => absurd e.symm tokenProgram_v1_ne_2022, rfl, rfl, h.2.2⟩
theorem Tok22AccountLayout.of_isInitCollateralToken {a : ChainAcct} (h : a.isInitCollateralToken) :
    Tok22AccountLayout a a.owner a.splMint a.splOwner := by
  rcases h with hV1 | h22
  · rw [hV1.1]
    exact of_isInitSplTokenV1 hV1
  · rw [h22.1]
    exact of_isInitToken2022Account h22
theorem Tok22AccountLayout.to_isInitSplTokenV1 {a : ChainAcct} {mint owner : Pubkey}
    (h : Tok22AccountLayout a splTokenProgId mint owner) (hA : a.splState = 1) : a.isInitSplTokenV1 :=
  ⟨h.ownerEq, h.v1Exact rfl, hA⟩
theorem Tok22AccountLayout.to_isTransferableCollateralToken {a : ChainAcct} {tokProg mint owner : Pubkey}
    (h : Tok22AccountLayout a tokProg mint owner) (hSz : a.data.size = 165) (hA : a.splState = 1) :
    a.isTransferableCollateralToken := by
  refine ⟨?_, hA⟩
  rcases h.progValid with rfl | rfl
  · exact Or.inl ⟨h.ownerEq, hSz, hA⟩
  · exact Or.inr ⟨h.ownerEq, Or.inl hSz, h.stateOk⟩
theorem Tok22AccountLayout.to_isTransferableCollateralToken_ext {a : ChainAcct} {mint owner : Pubkey}
    (h : Tok22AccountLayout a splToken2022ProgId mint owner)
    (hExt : 166 ≤ a.data.size ∧ a.data.size ≠ 355 ∧
      byteArrayRead a.data 165 = LeanSVM.Token2022.ACCT_TYPE_ACCOUNT)
    (hA : a.splState = 1) : a.isTransferableCollateralToken :=
  ⟨Or.inr ⟨h.ownerEq, Or.inr hExt, h.stateOk⟩, hA⟩

theorem no_wrap_add_sub {src dst amt : UInt64} (hLe : amt.toNat ≤ src.toNat) (hNo : dst.toNat + amt.toNat < 2 ^ 64) :
    (src - amt).toNat = src.toNat - amt.toNat ∧ (dst + amt).toNat = dst.toNat + amt.toNat ∧
    (src - amt).toNat + (dst + amt).toNat = src.toNat + dst.toNat :=
  ⟨u64_sub_toNat_noWrap hLe, u64_add_toNat_noWrap hNo,
    by rw [u64_sub_toNat_noWrap hLe, u64_add_toNat_noWrap hNo]
       omega⟩
theorem transfer_conserves_sum {src dst src' dst' amt : UInt64}
    (hLe : amt.toNat ≤ src.toNat) (hNo : dst.toNat + amt.toNat < 2 ^ 64) (hS : src' = src - amt)
    (hD : dst' = dst + amt) : src'.toNat + dst'.toNat = src.toNat + dst.toNat := by
  subst hS
  subst hD
  exact (no_wrap_add_sub hLe hNo).2.2
theorem transfer_self_preserves {bal amt : UInt64} (hLe : amt.toNat ≤ bal.toNat) :
    (bal - amt) + amt = bal ∧ ((bal - amt) + amt).toNat = bal.toNat := by
  have hSub := u64_sub_toNat_noWrap hLe
  have hLt := bal.toNat_lt
  have hAdd := u64_add_toNat_noWrap (a := bal - amt) (b := amt) (by omega)
  have hNat : ((bal - amt) + amt).toNat = bal.toNat := by omega
  exact ⟨UInt64.toNat_inj.mp hNat, hNat⟩
theorem mintTo_adds_supply_and_bal {sup bal sup' bal' amt : UInt64}
    (hSO : sup.toNat + amt.toNat < 2 ^ 64) (hBO : bal.toNat + amt.toNat < 2 ^ 64)
    (hS : sup' = sup + amt) (hB : bal' = bal + amt) :
    sup'.toNat = sup.toNat + amt.toNat ∧ bal'.toNat = bal.toNat + amt.toNat ∧
    (bal.toNat ≤ sup.toNat → bal'.toNat ≤ sup'.toNat ∧ sup'.toNat - bal'.toNat = sup.toNat - bal.toNat) := by
  subst hS
  subst hB
  have h1 := u64_add_toNat_noWrap hSO
  have h2 := u64_add_toNat_noWrap hBO
  exact ⟨h1, h2, fun _ => ⟨by omega, by omega⟩⟩
theorem burn_subs_supply_and_bal {sup bal sup' bal' amt : UInt64}
    (hSL : amt.toNat ≤ sup.toNat) (hBL : amt.toNat ≤ bal.toNat)
    (hS : sup' = sup - amt) (hB : bal' = bal - amt) :
    sup'.toNat = sup.toNat - amt.toNat ∧ bal'.toNat = bal.toNat - amt.toNat ∧
    (bal.toNat ≤ sup.toNat → bal'.toNat ≤ sup'.toNat ∧ sup'.toNat - bal'.toNat = sup.toNat - bal.toNat) := by
  subst hS
  subst hB
  have h1 := u64_sub_toNat_noWrap hSL
  have h2 := u64_sub_toNat_noWrap hBL
  exact ⟨h1, h2, fun _ => ⟨by omega, by omega⟩⟩

/-! ### 2. Opcodes, Bound Authority, and Transfer `commitTx` Lifting -/

inductive TokenTransferOp where | transfer3 | transferChecked12 deriving DecidableEq, Repr
def TokenTransferOp.opcode : TokenTransferOp → UInt8 | .transfer3 => 3 | .transferChecked12 => 12
def TokenProgramKind.canonicalTransferOp : TokenProgramKind → TokenTransferOp
  | .splV1 => .transfer3 | .token2022 => .transferChecked12
def TokenTransferOp.supportedBy : TokenProgramKind → TokenTransferOp → Prop
  | .splV1, .transfer3 => True | .splV1, .transferChecked12 => True
  | .token2022, .transferChecked12 => True | .token2022, .transfer3 => False

inductive MintBurnOp where | mintTo | burn deriving DecidableEq, Repr
def MintBurnOp.opcode : MintBurnOp → UInt8 | .mintTo => 7 | .burn => 8

inductive TokenAuthMode where
  | userSigner (authKey : Pubkey) | pdaSigned (authKey : Pubkey) (seeds : List UInt8)
def TokenAuthMode.key : TokenAuthMode → Pubkey | .userSigner k => k | .pdaSigned k _ => k
def TokenSignerValid (signers : List Pubkey) (progId : Pubkey) : TokenAuthMode → Prop
  | .userSigner k => k ∈ signers
  | .pdaSigned k seeds =>
      k ∈ signers ∨ (pdaDerive seeds (pubkeyToBytes progId) = pubkeyToBytes k ∧ ConcreteIsOffCurvePda k)
def TokenAccountAuthBound (src : ChainAcct) (amt : UInt64) (authKey : Pubkey) : Prop :=
  src.splOwner = authKey ∨
    (splDelegateOpt src = 1 ∧ splDelegate src = authKey ∧ amt.toNat ≤ (splDelegatedAmt src).toNat)
def MintAuthBound (mint : ChainAcct) (authKey : Pubkey) : Prop :=
  splMintAuthOpt mint = 1 ∧ splMintAuth mint = authKey
def TokenAuthValid (signers : List Pubkey) (progId : Pubkey) (src : ChainAcct)
    (amt : UInt64) (auth : TokenAuthMode) : Prop :=
  TokenSignerValid signers progId auth ∧ TokenAccountAuthBound src amt auth.key
def MintBurnAuthValid (op : MintBurnOp) (signers : List Pubkey) (progId : Pubkey)
    (mint tok : ChainAcct) (amt : UInt64) (auth : TokenAuthMode) : Prop :=
  TokenSignerValid signers progId auth ∧
    match op with | .mintTo => MintAuthBound mint auth.key | .burn => TokenAccountAuthBound tok amt auth.key

private theorem commitTx_token_slot_readback {c metas signers ix progId sPost tokProg expectedMint}
    (hB : AgaveTxBounds c metas signers ix) (S : CpiWritableSlot c metas signers)
    (hLayout : Tok22AccountLayout S.acct tokProg expectedMint S.acct.splOwner)
    (hMeta : TokenSlotMetaPreserved c metas signers ix progId sPost S.idx)
    (hLamNz : sPost.readU64 (S.ptr + ABI.accLamportsOffset) ≠ 0) {newAmt : UInt64}
    (hAmtPost : sPost.readU64 (AccountView.dataPtr S.ptr + 64) = newAmt) :
    ∃ a', (commitTx c metas signers sPost).accts S.key = some a' ∧
      a'.owner = S.acct.owner ∧ a'.data.size = S.acct.data.size ∧
      a'.splMint = S.acct.splMint ∧ a'.splOwner = S.acct.splOwner ∧
      a'.splState = S.acct.splState ∧ SplTokBalance a' = newAmt ∧
      Tok22AccountLayout a' tokProg expectedMint S.acct.splOwner := by
  obtain ⟨a', hC, hOwn, hSz, hM, hO, hSt, hBal⟩ :=
    commitTx_token_slot_core hB S hLayout.sizeGe hMeta hLamNz hAmtPost
  exact ⟨a', hC, hOwn, hSz, hM, hO, hSt, hBal,
    ⟨hLayout.progValid, hOwn.trans hLayout.ownerEq, hSz.symm ▸ hLayout.sizeGe,
     fun hV1 => hSz.trans (hLayout.v1Exact hV1), hM.trans hLayout.mintEq, hO, hSt.symm ▸ hLayout.stateOk⟩⟩

/-- Conditional post-CPI `commitTx`-lifting bundle for SPL Token v1 (`Transfer` op 3 /
    `TransferChecked` op 12) and Token-2022 (`TransferChecked` op 12).
    IMPORTANT: Its premises MUST be discharged from an actual modeled CPI execution via
    `UnifiedTokenCpiPrep.of_splTransfer_cpi` or `UnifiedTokenCpiPrep.of_token2022_transferChecked_cpi`. -/
structure UnifiedTokenCpiPrep (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (sPost : SvmState)
    (IsExtraDirty : Pubkey → Prop := fun _ => False) where
  kind : TokenProgramKind
  op : TokenTransferOp
  hOpValid : op.supportedBy kind
  auth : TokenAuthMode
  hBounds : AgaveTxBounds c metas signers ix
  src : CpiWritableSlot c metas signers
  dst : CpiWritableSlot c metas signers
  hDistinct : src.key ≠ dst.key
  expectedMint : Pubkey
  amount : UInt64
  hSrcLayout : Tok22AccountLayout src.acct kind.progId expectedMint src.acct.splOwner
  hDstLayout : Tok22AccountLayout dst.acct kind.progId expectedMint dst.acct.splOwner
  hSrcActive : src.acct.splState = 1
  hDstActive : dst.acct.splState = 1
  hAuthValid : TokenAuthValid signers progId src.acct amount auth
  hDebitLe : amount.toNat ≤ src.acct.splAmount.toNat
  hCreditNoOv : dst.acct.splAmount.toNat + amount.toNat < 2 ^ 64
  hSrcMeta : TokenSlotMetaPreserved c metas signers ix progId sPost src.idx
  hDstMeta : TokenSlotMetaPreserved c metas signers ix progId sPost dst.idx
  hSrcLamPost : sPost.readU64 (src.ptr + ABI.accLamportsOffset) ≠ 0
  hDstLamPost : sPost.readU64 (dst.ptr + ABI.accLamportsOffset) ≠ 0
  hSrcBalPost : sPost.readU64 (AccountView.dataPtr src.ptr + 64) = src.acct.splAmount - amount
  hDstBalPost : sPost.readU64 (AccountView.dataPtr dst.ptr + 64) = dst.acct.splAmount + amount
  hOtherAgree : NonParticipantAgree c metas signers ix progId sPost src.key dst.key IsExtraDirty
  hOtherLive : ∀ k a, k ≠ src.key → k ≠ dst.key → ¬ IsExtraDirty k → c.accts k = some a →
    metaIsWritable metas k = true → a.lamports ≠ 0

def TokenSlotCommitPost (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) (S : CpiWritableSlot c metas signers) (tokProg mint : Pubkey)
    (newBal : UInt64) (newBalNat : Nat) : Prop :=
  ∃ a', (commitTx c metas signers sPost).accts S.key = some a' ∧
    a'.owner = S.acct.owner ∧ a'.data.size = S.acct.data.size ∧
    a'.splMint = mint ∧ a'.splOwner = S.acct.splOwner ∧ a'.splState = 1 ∧
    SplTokBalance a' = newBal ∧ (SplTokBalance a').toNat = newBalNat ∧
    Tok22AccountLayout a' tokProg mint S.acct.splOwner

namespace UnifiedTokenCpiPrep
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {progId : Pubkey} {sPost : SvmState} {IsExtraDirty : Pubkey → Prop}
theorem commitTx_src (P : UnifiedTokenCpiPrep c metas signers ix progId sPost IsExtraDirty) :
    TokenSlotCommitPost c metas signers sPost P.src P.kind.progId P.expectedMint
      (P.src.acct.splAmount - P.amount) (P.src.acct.splAmount.toNat - P.amount.toNat) := by
  obtain ⟨src', hC, hOwn, hSz, hM, hO, hSt, hBal, hLay⟩ :=
    commitTx_token_slot_readback P.hBounds P.src P.hSrcLayout P.hSrcMeta P.hSrcLamPost P.hSrcBalPost
  refine ⟨src', hC, hOwn, hSz, hM.trans P.hSrcLayout.mintEq, hO, hSt.trans P.hSrcActive, hBal, ?_, hLay⟩
  rw [hBal]
  exact u64_sub_toNat_noWrap P.hDebitLe
theorem commitTx_dst (P : UnifiedTokenCpiPrep c metas signers ix progId sPost IsExtraDirty) :
    TokenSlotCommitPost c metas signers sPost P.dst P.kind.progId P.expectedMint
      (P.dst.acct.splAmount + P.amount) (P.dst.acct.splAmount.toNat + P.amount.toNat) := by
  obtain ⟨dst', hC, hOwn, hSz, hM, hO, hSt, hBal, hLay⟩ :=
    commitTx_token_slot_readback P.hBounds P.dst P.hDstLayout P.hDstMeta P.hDstLamPost P.hDstBalPost
  refine ⟨dst', hC, hOwn, hSz, hM.trans P.hDstLayout.mintEq, hO, hSt.trans P.hDstActive, hBal, ?_, hLay⟩
  rw [hBal]
  exact u64_add_toNat_noWrap P.hCreditNoOv
theorem commitTx_untouched (P : UnifiedTokenCpiPrep c metas signers ix progId sPost IsExtraDirty)
    {k : Pubkey} {a : ChainAcct} (hkS : k ≠ P.src.key) (hkD : k ≠ P.dst.key)
    (hkClean : ¬ IsExtraDirty k) (hGet : c.accts k = some a) :
    (commitTx c metas signers sPost).accts k = some a :=
  commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k a P.hBounds hGet
    (fun hW => P.hOtherLive k a hkS hkD hkClean hGet hW) (P.hOtherAgree k a hkS hkD hkClean hGet)
theorem commitTx_post (P : UnifiedTokenCpiPrep c metas signers ix progId sPost IsExtraDirty) :
    P.op.supportedBy P.kind ∧ TokenAuthValid signers progId P.src.acct P.amount P.auth ∧
    (∃ src' dst', (commitTx c metas signers sPost).accts P.src.key = some src' ∧
      (commitTx c metas signers sPost).accts P.dst.key = some dst' ∧
      SplTokBalance src' = P.src.acct.splAmount - P.amount ∧
      SplTokBalance dst' = P.dst.acct.splAmount + P.amount ∧
      (SplTokBalance src').toNat + (SplTokBalance dst').toNat =
        P.src.acct.splAmount.toNat + P.dst.acct.splAmount.toNat ∧
      src'.splMint = P.expectedMint ∧ dst'.splMint = P.expectedMint ∧
      src'.splOwner = P.src.acct.splOwner ∧ dst'.splOwner = P.dst.acct.splOwner ∧
      src'.splState = 1 ∧ dst'.splState = 1 ∧
      Tok22AccountLayout src' P.kind.progId P.expectedMint P.src.acct.splOwner ∧
      Tok22AccountLayout dst' P.kind.progId P.expectedMint P.dst.acct.splOwner) ∧
    (∀ k a, k ≠ P.src.key → k ≠ P.dst.key → ¬ IsExtraDirty k → c.accts k = some a →
      (commitTx c metas signers sPost).accts k = some a) := by
  obtain ⟨src', hCS, _, _, hMS, hOS, hStS, hBS, _, hLayS⟩ := P.commitTx_src
  obtain ⟨dst', hCD, _, _, hMD, hOD, hStD, hBD, _, hLayD⟩ := P.commitTx_dst
  exact ⟨P.hOpValid, P.hAuthValid,
    ⟨src', dst', hCS, hCD, hBS, hBD, transfer_conserves_sum P.hDebitLe P.hCreditNoOv hBS hBD,
      hMS, hMD, hOS, hOD, hStS, hStD, hLayS, hLayD⟩,
    fun k a h1 h2 h3 h4 => P.commitTx_untouched h1 h2 h3 h4⟩
end UnifiedTokenCpiPrep

theorem commitTx_self_transfer_ok {c metas signers ix progId sPost k acct}
    (hB : AgaveTxBounds c metas signers ix) (hGet : c.accts k = some acct)
    (hLamNz : metaIsWritable metas k = true → acct.lamports ≠ 0)
    (hAgree : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      SlotNonDup c metas signers j hj →
      ∀ x : UInt64, inSpanNat (SlotPtr c metas signers j + 40) (48 + acct.data.size) x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    ∃ acct', (commitTx c metas signers sPost).accts k = some acct' ∧
      acct' = acct ∧ SplTokBalance acct' = SplTokBalance acct ∧
      acct'.splMint = acct.splMint ∧ acct'.splOwner = acct.splOwner ∧ acct'.splState = acct.splState :=
  ⟨acct, commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k acct hB hGet hLamNz hAgree,
    rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. Modeled CPI-Execution Constructors for `UnifiedTokenCpiPrep` -/

private theorem slot_read_splAmount {c metas signers ix progId} (hB : AgaveTxBounds c metas signers ix)
    (S : CpiWritableSlot c metas signers) (hSz : 165 ≤ S.acct.data.size) :
    memReadU64 (serializeTx c metas signers ix progId).mem (AccountView.dataPtr S.ptr + 64) = S.acct.splAmount :=
  slot_readU64 hB S 64 (by omega)
private theorem slot_read_mintSupply {c metas signers ix progId} (hB : AgaveTxBounds c metas signers ix)
    (S : CpiWritableSlot c metas signers) (hSz : 82 ≤ S.acct.data.size) :
    memReadU64 (serializeTx c metas signers ix progId).mem (AccountView.dataPtr S.ptr + 36) = splMintSupply S.acct :=
  slot_readU64 hB S 36 (by omega)

private theorem slot_accountAuthBound_of_mem {c metas signers ix progId}
    (hB : AgaveTxBounds c metas signers ix) (S : CpiWritableSlot c metas signers)
    (hSz : 165 ≤ S.acct.data.size) {authKeyPtr : Ptr} {authKey : Pubkey} {amt : UInt64}
    (hAK : readPubkey (serializeTx c metas signers ix progId) authKeyPtr = authKey)
    (hRaw : memEq32 (serializeTx c metas signers ix progId).mem (AccountView.dataPtr S.ptr + 32) authKeyPtr = true ∨
      (memReadU32 (serializeTx c metas signers ix progId).mem (AccountView.dataPtr S.ptr + 72) = 1 ∧
       memEq32 (serializeTx c metas signers ix progId).mem (AccountView.dataPtr S.ptr + 76) authKeyPtr = true ∧
       amt.toNat ≤ (memReadU64 (serializeTx c metas signers ix progId).mem (AccountView.dataPtr S.ptr + 121)).toNat)) :
    TokenAccountAuthBound S.acct amt authKey := by
  rcases hRaw with hOwn | ⟨hOpt, hDel, hAmt⟩
  · exact Or.inl ((slot_readPubkey hB S 32 (by omega)).symm.trans
      (((memEq32_iff_readPubkey (serializeTx c metas signers ix progId) _ _).mp hOwn).trans hAK))
  · refine Or.inr ⟨(slot_readU32 hB S 72 (by omega)).symm.trans hOpt,
      (slot_readPubkey hB S 76 (by omega)).symm.trans
        (((memEq32_iff_readPubkey (serializeTx c metas signers ix progId) _ _).mp hDel).trans hAK), ?_⟩
    have hAmtEq : splDelegatedAmt S.acct =
        memReadU64 (serializeTx c metas signers ix progId).mem (AccountView.dataPtr S.ptr + 121) :=
      (slot_readU64 hB S 121 (by omega)).symm
    rw [hAmtEq]
    exact hAmt

/-- **Modeled SPL Token v1 `TransferChecked` CPI Constructor (`UnifiedTokenCpiPrep.of_splTransfer_cpi`)**:
    Derives balances, no-wrap bounds, frame, and owner/delegate-bound authority directly from a
    successful `defaultCpiHandler` execution (`SplTransferAuto` / `TokenCpiBridge`). -/
noncomputable def UnifiedTokenCpiPrep.of_splTransfer_cpi {c metas signers ix progId sPost IsExtraDirty}
    (hBounds : AgaveTxBounds c metas signers ix) (src dst : CpiWritableSlot c metas signers)
    (hDistinct : src.key ≠ dst.key) (expectedMint : Pubkey) (auth : TokenAuthMode)
    (hSrcLayout : Tok22AccountLayout src.acct splTokenProgId expectedMint src.acct.splOwner)
    (hDstLayout : Tok22AccountLayout dst.acct splTokenProgId expectedMint dst.acct.splOwner)
    (hSrcActive : src.acct.splState = 1) (hDstActive : dst.acct.splState = 1)
    (hSigner : TokenSignerValid signers progId auth)
    (inv : CpiInvocation) (srcInfo mintInfo dstInfo authInfo : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hSrcPtrs : srcInfo.keyPtr = AccountView.keyPtr src.ptr ∧
      srcInfo.dataPtr = AccountView.dataPtr src.ptr ∧ srcInfo.lamportsPtr = src.ptr + 72)
    (hDstPtrs : dstInfo.keyPtr = AccountView.keyPtr dst.ptr ∧
      dstInfo.dataPtr = AccountView.dataPtr dst.ptr ∧ dstInfo.lamportsPtr = dst.ptr + 72)
    (hAuthKey : readPubkey (serializeTx c metas signers ix progId) authInfo.keyPtr = auth.key)
    (hProg : isSplTokenV1Inv (serializeTx c metas signers ix progId).mem inv)
    (hLen : inv.dataLen ≥ 10) (hOp : (serializeTx c metas signers ix progId).mem inv.dataPtr = 12)
    (hResolved : resolveDefaultCpiInfos (serializeTx c metas signers ix progId).mem inv =
      some (srcInfo :: mintInfo :: dstInfo :: authInfo :: rest))
    (hCpiOk : defaultCpiHandler (serializeTx c metas signers ix progId).mem inv = (0, sPost.mem))
    (hSrcLamPost : sPost.readU64 (src.ptr + ABI.accLamportsOffset) ≠ 0)
    (hDstLamPost : sPost.readU64 (dst.ptr + ABI.accLamportsOffset) ≠ 0)
    (hOtherLive : ∀ k a, k ≠ src.key → k ≠ dst.key → ¬ IsExtraDirty k → c.accts k = some a →
      metaIsWritable metas k = true → a.lamports ≠ 0) :
    UnifiedTokenCpiPrep c metas signers ix progId sPost IsExtraDirty := by
  let sPre := serializeTx c metas signers ix progId
  let amt := memReadU64 sPre.mem (inv.dataPtr + 1)
  obtain ⟨hSNW, hSPD⟩ := slot_bounds (progId := progId) hBounds src
  obtain ⟨hDNW, hDPD⟩ := slot_bounds (progId := progId) hBounds dst
  have hSrcSz := hSrcLayout.sizeGe
  have hDstSz := hDstLayout.sizeGe
  have hNotSelf : memEq32 sPre.mem srcInfo.keyPtr dstInfo.keyPtr = false := by
    refine Bool.eq_false_iff.mpr (fun h => hDistinct ?_)
    have hEq := (memEq32_iff_readPubkey sPre _ _).mp h
    rw [hSrcPtrs.1, hDstPtrs.1] at hEq
    exact (serializeTx_slot_info c metas signers ix progId hBounds src.hLt src.hNd).2.2.2.1.symm.trans
      (hEq.trans (serializeTx_slot_info c metas signers ix progId hBounds dst.hLt dst.hNd).2.2.2.1)
  have hGeom := splHandlerGeom_of_slots (progId := progId) hBounds src dst hDistinct hSrcSz hDstSz
    hSrcPtrs.2.1 hSrcPtrs.2.2 hDstPtrs.2.1 hDstPtrs.2.2
  obtain ⟨hAuthRaw, hLe, hNoOv, hSB, hDB, hSt, hFrRaw⟩ :=
    splV1_transferChecked_handler_effect hProg hLen hOp hResolved hNotSelf hGeom hCpiOk
  rw [hSrcPtrs.2.1, slot_read_splAmount (progId := progId) hBounds src hSrcSz] at hLe hSB
  rw [hDstPtrs.2.1, slot_read_splAmount (progId := progId) hBounds dst hDstSz] at hNoOv hDB
  rw [hSrcPtrs.2.1] at hAuthRaw hSt
  have hS64 : (AccountView.dataPtr src.ptr + 64).toNat = src.ptr.toNat + 152 := by
    rw [u64_add_val (k := 64) rfl (by omega), hSPD]
  have hD64 : (AccountView.dataPtr dst.ptr + 64).toNat = dst.ptr.toNat + 152 := by
    rw [u64_add_val (k := 64) rfl (by omega), hDPD]
  have hS72 : (src.ptr + 72).toNat = src.ptr.toNat + 72 := u64_add_val (k := 72) rfl (by omega)
  have hD72 : (dst.ptr + 72).toNat = dst.ptr.toNat + 72 := u64_add_val (k := 72) rfl (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  obtain ⟨hSrcMeta, hDstMeta, hOther⟩ := transfer_frame_metas (IsExtraDirty := IsExtraDirty) hBounds src dst
    hDistinct hSrcSz hDstSz (fun x h1 h2 h3 h4 => by
      rw [hSrcPtrs.2.1, hSrcPtrs.2.2, hDstPtrs.2.1, hDstPtrs.2.2] at hFrRaw
      exact hFrRaw x (fun ⟨hL, hR⟩ => h1 ⟨by omega, by omega⟩) (fun ⟨hL, hR⟩ => h2 ⟨by omega, by omega⟩)
        (fun ⟨hL, hR⟩ => h3 ⟨by omega, by omega⟩) (fun ⟨hL, hR⟩ => h4 ⟨by omega, by omega⟩)) hSt
  exact ⟨.splV1, .transferChecked12, trivial, auth, hBounds, src, dst, hDistinct, expectedMint, amt,
    hSrcLayout, hDstLayout, hSrcActive, hDstActive,
    ⟨hSigner, slot_accountAuthBound_of_mem hBounds src hSrcSz hAuthKey hAuthRaw⟩,
    hLe, hNoOv, hSrcMeta, hDstMeta, hSrcLamPost, hDstLamPost, hSB, hDB, hOther, hOtherLive⟩

/-- **Modeled Token-2022 `TransferChecked` CPI Constructor (`UnifiedTokenCpiPrep.of_token2022_transferChecked_cpi`)**:
    Derives balances, no-wrap bounds, frame, and owner/delegate-bound authority directly from a
    successful `token2022CpiHandler` execution (`Token2022Cpi` / `TokenCpiBridge`). -/
noncomputable def UnifiedTokenCpiPrep.of_token2022_transferChecked_cpi
    {c metas signers ix progId sPost IsExtraDirty}
    (hBounds : AgaveTxBounds c metas signers ix) (src dst : CpiWritableSlot c metas signers)
    (hDistinct : src.key ≠ dst.key) (expectedMint : Pubkey) (auth : TokenAuthMode)
    (hSrcLayout : Tok22AccountLayout src.acct splToken2022ProgId expectedMint src.acct.splOwner)
    (hDstLayout : Tok22AccountLayout dst.acct splToken2022ProgId expectedMint dst.acct.splOwner)
    (hSrcActive : src.acct.splState = 1) (hDstActive : dst.acct.splState = 1)
    (hSigner : TokenSignerValid signers progId auth)
    (inv : CpiInvocation) (srcInfo mintInfo dstInfo authInfo : CpiAccountInfo)
    (hSrcData : srcInfo.dataPtr = AccountView.dataPtr src.ptr)
    (hDstData : dstInfo.dataPtr = AccountView.dataPtr dst.ptr)
    (hSrcKey : readPubkey (serializeTx c metas signers ix progId) srcInfo.keyPtr = src.key)
    (hDstKey : readPubkey (serializeTx c metas signers ix progId) dstInfo.keyPtr = dst.key)
    (hAuthKey : readPubkey (serializeTx c metas signers ix progId) authInfo.keyPtr = auth.key)
    (h22 : isToken2022Inv (serializeTx c metas signers ix progId).mem inv)
    (hOp : (serializeTx c metas signers ix progId).mem inv.dataPtr = 12)
    (hInfos : inv.infos = [srcInfo, mintInfo, dstInfo, authInfo])
    (hNoPermDel : Token2022Cpi.permanentDelegate (serializeTx c metas signers ix progId).mem
      mintInfo authInfo = false)
    (hZeroFee : Token2022Cpi.transferFee (serializeTx c metas signers ix progId).mem inv mintInfo
      (memReadU64 (serializeTx c metas signers ix progId).mem (inv.dataPtr + 1)) = 0)
    (hCpiOk : token2022CpiHandler (serializeTx c metas signers ix progId).mem inv = (0, sPost.mem))
    (hSrcLamPost : sPost.readU64 (src.ptr + ABI.accLamportsOffset) ≠ 0)
    (hDstLamPost : sPost.readU64 (dst.ptr + ABI.accLamportsOffset) ≠ 0)
    (hOtherLive : ∀ k a, k ≠ src.key → k ≠ dst.key → ¬ IsExtraDirty k → c.accts k = some a →
      metaIsWritable metas k = true → a.lamports ≠ 0) :
    UnifiedTokenCpiPrep c metas signers ix progId sPost IsExtraDirty := by
  let sPre := serializeTx c metas signers ix progId
  let amt := memReadU64 sPre.mem (inv.dataPtr + 1)
  have hNeIdx : src.idx ≠ dst.idx := fun h => hDistinct (by simp only [CpiWritableSlot.key, h])
  have hDistinctKey : memEq32 sPre.mem srcInfo.keyPtr dstInfo.keyPtr = false := by
    rw [Bool.eq_false_iff, Ne, memEq32_iff_readPubkey sPre, hSrcKey, hDstKey]
    exact hDistinct
  obtain ⟨hSNW, hSPD⟩ := slot_bounds (progId := progId) hBounds src
  obtain ⟨hDNW, hDPD⟩ := slot_bounds (progId := progId) hBounds dst
  have hSrcSz := hSrcLayout.sizeGe
  have hDstSz := hDstLayout.sizeGe
  have hSD := slot_nonDup_disj (progId := progId) hBounds src dst.hLt dst.hNd hNeIdx
  rw [slot_acctOrEmpty dst] at hSD
  obtain ⟨hAuthRaw, hLe, hNoOv, hSB, hDB, hFrRaw⟩ :=
    tok22_transferChecked_handler_effect h22 hOp hInfos (hSrcData ▸ by omega) (hDstData ▸ by omega)
      hDistinctKey hNoPermDel hZeroFee hCpiOk
  rw [hSrcData, slot_read_splAmount (progId := progId) hBounds src hSrcSz] at hLe hSB
  rw [hDstData, slot_read_splAmount (progId := progId) hBounds dst hDstSz] at hNoOv hDB
  rw [hSrcData] at hAuthRaw hFrRaw
  rw [hDstData] at hFrRaw
  have hS108 : (AccountView.dataPtr src.ptr + 108).toNat = src.ptr.toNat + 196 := by
    rw [u64_add_val (k := 108) rfl (by omega), hSPD]
  obtain ⟨hSrcMeta, hDstMeta, hOther⟩ := transfer_frame_metas (IsExtraDirty := IsExtraDirty) hBounds src dst
    hDistinct hSrcSz hDstSz (fun x h1 h2 _ _ => hFrRaw x (by omega) (by omega)) (by
      dsimp only [CpiWritableSlot.ptr] at hSD hS108 hSPD hDPD hFrRaw ⊢
      rcases hSD with h | h
      · exact hFrRaw _ (by omega) (by omega)
      · exact hFrRaw _ (by omega) (by omega))
  exact ⟨.token2022, .transferChecked12, trivial, auth, hBounds, src, dst, hDistinct, expectedMint, amt,
    hSrcLayout, hDstLayout, hSrcActive, hDstActive,
    ⟨hSigner, slot_accountAuthBound_of_mem hBounds src hSrcSz hAuthKey hAuthRaw⟩,
    hLe, hNoOv, hSrcMeta, hDstMeta, hSrcLamPost, hDstLamPost, hSB, hDB, hOther, hOtherLive⟩

/-! ### 4. Modeled SPL Token v1 MintTo / Burn CPI Discharge -/

private theorem commitTx_mint_slot_readback {c metas signers ix progId sPost tokProg decimals}
    (hB : AgaveTxBounds c metas signers ix) (S : CpiWritableSlot c metas signers)
    (hLayout : Tok22MintLayout S.acct tokProg decimals)
    (hMeta : MintSlotMetaPreserved c metas signers ix progId sPost S.idx)
    (hLamNz : sPost.readU64 (S.ptr + ABI.accLamportsOffset) ≠ 0) {newSupply : UInt64}
    (hSupPost : sPost.readU64 (AccountView.dataPtr S.ptr + 36) = newSupply) :
    ∃ m', (commitTx c metas signers sPost).accts S.key = some m' ∧
      m'.owner = S.acct.owner ∧ m'.data.size = S.acct.data.size ∧
      splMintDecimals m' = decimals ∧ splMintInitialized m' = 1 ∧
      splMintSupply m' = newSupply ∧ Tok22MintLayout m' tokProg decimals := by
  obtain ⟨m', hC, hOwn, hSz, hDec, hInit, hSup⟩ :=
    commitTx_mint_slot_core hB S hLayout.sizeGe hMeta hLamNz hSupPost
  exact ⟨m', hC, hOwn, hSz, hDec.trans hLayout.decEq, hInit.trans hLayout.initEq, hSup,
    ⟨hLayout.progValid, hOwn.trans hLayout.ownerEq, hSz.symm ▸ hLayout.sizeGe,
     fun hV1 => hSz.trans (hLayout.v1Exact hV1), hDec.trans hLayout.decEq, hInit.trans hLayout.initEq⟩⟩

/-- Conditional post-CPI `commitTx`-lifting bundle for SPL Token v1 `MintTo` (op 7) or `Burn`
    (op 8) under `defaultCpiHandler`. Token-2022 MintTo/Burn is not modeled by `token2022CpiHandler`.
    IMPORTANT: Its premises MUST be discharged from an actual modeled CPI execution via
    `UnifiedMintBurnPrep.of_splMintTo_cpi` or `UnifiedMintBurnPrep.of_splBurn_cpi`. -/
structure UnifiedMintBurnPrep (op : MintBurnOp) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (sPost : SvmState)
    (IsExtraDirty : Pubkey → Prop := fun _ => False) where
  auth : TokenAuthMode
  hBounds : AgaveTxBounds c metas signers ix
  mint : CpiWritableSlot c metas signers
  tok : CpiWritableSlot c metas signers
  hDistinct : mint.key ≠ tok.key
  decimals : UInt8
  amount : UInt64
  hMintLayout : Tok22MintLayout mint.acct splTokenProgId decimals
  hTokLayout : Tok22AccountLayout tok.acct splTokenProgId mint.key tok.acct.splOwner
  hTokActive : tok.acct.splState = 1
  hAuthValid : MintBurnAuthValid op signers progId mint.acct tok.acct amount auth
  hArithOk : match op with
    | .mintTo => (splMintSupply mint.acct).toNat + amount.toNat < 2 ^ 64 ∧
        tok.acct.splAmount.toNat + amount.toNat < 2 ^ 64
    | .burn => amount.toNat ≤ (splMintSupply mint.acct).toNat ∧ amount.toNat ≤ tok.acct.splAmount.toNat
  hMintMeta : MintSlotMetaPreserved c metas signers ix progId sPost mint.idx
  hTokMeta : TokenSlotMetaPreserved c metas signers ix progId sPost tok.idx
  hMintLamPost : sPost.readU64 (mint.ptr + ABI.accLamportsOffset) ≠ 0
  hTokLamPost : sPost.readU64 (tok.ptr + ABI.accLamportsOffset) ≠ 0
  hSupPost : sPost.readU64 (AccountView.dataPtr mint.ptr + 36) =
    match op with | .mintTo => splMintSupply mint.acct + amount | .burn => splMintSupply mint.acct - amount
  hBalPost : sPost.readU64 (AccountView.dataPtr tok.ptr + 64) =
    match op with | .mintTo => tok.acct.splAmount + amount | .burn => tok.acct.splAmount - amount
  hOtherAgree : NonParticipantAgree c metas signers ix progId sPost mint.key tok.key IsExtraDirty
  hOtherLive : ∀ k a, k ≠ mint.key → k ≠ tok.key → ¬ IsExtraDirty k → c.accts k = some a →
    metaIsWritable metas k = true → a.lamports ≠ 0

def MintBurnCommitPost {op c metas signers ix progId sPost IsExtraDirty}
    (P : UnifiedMintBurnPrep op c metas signers ix progId sPost IsExtraDirty)
    (newSup newBal : UInt64) (newSupNat newBalNat cap : Nat) : Prop :=
  MintBurnAuthValid op signers progId P.mint.acct P.tok.acct P.amount P.auth ∧
  (∃ m' t', (commitTx c metas signers sPost).accts P.mint.key = some m' ∧
    (commitTx c metas signers sPost).accts P.tok.key = some t' ∧
    splMintSupply m' = newSup ∧ SplTokBalance t' = newBal ∧
    (splMintSupply m').toNat = newSupNat ∧ (SplTokBalance t').toNat = newBalNat ∧
    (splMintSupply m').toNat ≤ cap ∧ Tok22MintLayout m' splTokenProgId P.decimals ∧
    Tok22AccountLayout t' splTokenProgId P.mint.key P.tok.acct.splOwner ∧ t'.splState = 1 ∧
    (P.tok.acct.splAmount.toNat ≤ (splMintSupply P.mint.acct).toNat →
      (SplTokBalance t').toNat ≤ (splMintSupply m').toNat ∧
      (splMintSupply m').toNat - (SplTokBalance t').toNat =
        (splMintSupply P.mint.acct).toNat - P.tok.acct.splAmount.toNat)) ∧
  (∀ k a, k ≠ P.mint.key → k ≠ P.tok.key → ¬ IsExtraDirty k → c.accts k = some a →
    (commitTx c metas signers sPost).accts k = some a)

namespace UnifiedMintBurnPrep
variable {op : MintBurnOp} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {sPost : SvmState} {IsExtraDirty : Pubkey → Prop}
theorem commitTx_untouched (P : UnifiedMintBurnPrep op c metas signers ix progId sPost IsExtraDirty)
    {k : Pubkey} {a : ChainAcct} (hkM : k ≠ P.mint.key) (hkT : k ≠ P.tok.key)
    (hkClean : ¬ IsExtraDirty k) (hGet : c.accts k = some a) :
    (commitTx c metas signers sPost).accts k = some a :=
  commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k a P.hBounds hGet
    (fun hW => P.hOtherLive k a hkM hkT hkClean hGet hW) (P.hOtherAgree k a hkM hkT hkClean hGet)
theorem commitTx_mintTo (P : UnifiedMintBurnPrep .mintTo c metas signers ix progId sPost IsExtraDirty)
    (cap : Nat) (hCap : (splMintSupply P.mint.acct).toNat + P.amount.toNat ≤ cap) :
    MintBurnCommitPost P (splMintSupply P.mint.acct + P.amount) (P.tok.acct.splAmount + P.amount)
      ((splMintSupply P.mint.acct).toNat + P.amount.toNat)
      (P.tok.acct.splAmount.toNat + P.amount.toNat) cap := by
  obtain ⟨m', hCM, _, _, _, _, hSupEq, hMLay⟩ :=
    commitTx_mint_slot_readback P.hBounds P.mint P.hMintLayout P.hMintMeta P.hMintLamPost P.hSupPost
  obtain ⟨t', hCT, _, _, _, _, hStEq, hBalEq, hTLay⟩ :=
    commitTx_token_slot_readback P.hBounds P.tok P.hTokLayout P.hTokMeta P.hTokLamPost P.hBalPost
  obtain ⟨hSNat, hBNat, hGap⟩ := mintTo_adds_supply_and_bal P.hArithOk.1 P.hArithOk.2 hSupEq hBalEq
  exact ⟨P.hAuthValid,
    ⟨m', t', hCM, hCT, hSupEq, hBalEq, hSNat, hBNat, by omega, hMLay, hTLay,
      hStEq.trans P.hTokActive, hGap⟩,
    fun k a h1 h2 h3 h4 => P.commitTx_untouched h1 h2 h3 h4⟩
theorem commitTx_burn (P : UnifiedMintBurnPrep .burn c metas signers ix progId sPost IsExtraDirty)
    (cap : Nat) (hCap : (splMintSupply P.mint.acct).toNat ≤ cap) :
    MintBurnCommitPost P (splMintSupply P.mint.acct - P.amount) (P.tok.acct.splAmount - P.amount)
      ((splMintSupply P.mint.acct).toNat - P.amount.toNat)
      (P.tok.acct.splAmount.toNat - P.amount.toNat) cap := by
  obtain ⟨m', hCM, _, _, _, _, hSupEq, hMLay⟩ :=
    commitTx_mint_slot_readback P.hBounds P.mint P.hMintLayout P.hMintMeta P.hMintLamPost P.hSupPost
  obtain ⟨t', hCT, _, _, _, _, hStEq, hBalEq, hTLay⟩ :=
    commitTx_token_slot_readback P.hBounds P.tok P.hTokLayout P.hTokMeta P.hTokLamPost P.hBalPost
  obtain ⟨hSNat, hBNat, hGap⟩ := burn_subs_supply_and_bal P.hArithOk.1 P.hArithOk.2 hSupEq hBalEq
  exact ⟨P.hAuthValid,
    ⟨m', t', hCM, hCT, hSupEq, hBalEq, hSNat, hBNat, by omega, hMLay, hTLay,
      hStEq.trans P.hTokActive, hGap⟩,
    fun k a h1 h2 h3 h4 => P.commitTx_untouched h1 h2 h3 h4⟩
theorem commitTx_cap_preserved (P : UnifiedMintBurnPrep op c metas signers ix progId sPost IsExtraDirty)
    (cap : Nat) (hCap : match op with
      | .mintTo => (splMintSupply P.mint.acct).toNat + P.amount.toNat ≤ cap
      | .burn => (splMintSupply P.mint.acct).toNat ≤ cap) :
    ∃ m', (commitTx c metas signers sPost).accts P.mint.key = some m' ∧ (splMintSupply m').toNat ≤ cap := by
  cases op with
  | mintTo =>
    obtain ⟨_, ⟨m', _, hCM, _, _, _, _, _, hLe, _⟩, _⟩ := P.commitTx_mintTo cap hCap
    exact ⟨m', hCM, hLe⟩
  | burn =>
    obtain ⟨_, ⟨m', _, hCM, _, _, _, _, _, hLe, _⟩, _⟩ := P.commitTx_burn cap hCap
    exact ⟨m', hCM, hLe⟩
end UnifiedMintBurnPrep

private theorem mintTok_slot_geom {c metas signers ix}
    (hB : AgaveTxBounds c metas signers ix) (mint tok : CpiWritableSlot c metas signers)
    (hD : mint.key ≠ tok.key) (hMSz : 82 ≤ mint.acct.data.size) (hTSz : 165 ≤ tok.acct.data.size) :
    (AccountView.dataPtr mint.ptr + 36).toNat = mint.ptr.toNat + 124 ∧
    (AccountView.dataPtr tok.ptr + 64).toNat = tok.ptr.toNat + 152 ∧
    (AccountView.dataPtr tok.ptr + 72).toNat = tok.ptr.toNat + 160 ∧
    (AccountView.dataPtr tok.ptr + 121).toNat = tok.ptr.toNat + 209 ∧
    spansDisjoint (AccountView.dataPtr mint.ptr + 36) 8 (AccountView.dataPtr tok.ptr + 64) 8 ∧
    spansDisjoint (AccountView.dataPtr tok.ptr + 64) 8 (AccountView.dataPtr mint.ptr + 36) 8 := by
  have hNe : mint.idx ≠ tok.idx := fun h => hD (by simp only [CpiWritableSlot.key, h])
  obtain ⟨hMNW, hMPD⟩ := slot_bounds (progId := Pubkey.zero) hB mint
  obtain ⟨hTNW, hTPD⟩ := slot_bounds (progId := Pubkey.zero) hB tok
  have hMT := slot_nonDup_disj (progId := Pubkey.zero) hB mint tok.hLt tok.hNd hNe
  rw [slot_acctOrEmpty tok] at hMT
  have hM36 : (AccountView.dataPtr mint.ptr + 36).toNat = mint.ptr.toNat + 124 := by
    rw [u64_add_val (k := 36) rfl (by omega), hMPD]
  have hT64 : (AccountView.dataPtr tok.ptr + 64).toNat = tok.ptr.toNat + 152 := by
    rw [u64_add_val (k := 64) rfl (by omega), hTPD]
  have hT72 : (AccountView.dataPtr tok.ptr + 72).toNat = tok.ptr.toNat + 160 := by
    rw [u64_add_val (k := 72) rfl (by omega), hTPD]
  have hT121 : (AccountView.dataPtr tok.ptr + 121).toNat = tok.ptr.toNat + 209 := by
    rw [u64_add_val (k := 121) rfl (by omega), hTPD]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨hM36, hT64, hT72, hT121, ?_, ?_⟩
  · unfold spansDisjoint
    dsimp only [CpiWritableSlot.ptr] at hM36 hT64 hMT ⊢
    exact hMT.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  · unfold spansDisjoint
    dsimp only [CpiWritableSlot.ptr] at hM36 hT64 hMT ⊢
    exact hMT.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))

/-- **Modeled SPL Token v1 `MintTo` (op 7) CPI Constructor (`UnifiedMintBurnPrep.of_splMintTo_cpi`)**:
    Derives `MintAuthBound`, no-overflow bounds, post-CPI supply & recipient balance, and frame
    directly from a successful `defaultCpiHandler` execution (`TokenCpiBridge`). -/
noncomputable def UnifiedMintBurnPrep.of_splMintTo_cpi {c metas signers ix progId sPost IsExtraDirty}
    (hBounds : AgaveTxBounds c metas signers ix) (mint tok : CpiWritableSlot c metas signers)
    (hDistinct : mint.key ≠ tok.key) (decimals : UInt8) (auth : TokenAuthMode)
    (hMintLayout : Tok22MintLayout mint.acct splTokenProgId decimals)
    (hTokLayout : Tok22AccountLayout tok.acct splTokenProgId mint.key tok.acct.splOwner)
    (hTokActive : tok.acct.splState = 1) (hSigner : TokenSignerValid signers progId auth)
    (inv : CpiInvocation) (mintInfo tokInfo authInfo : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hMintData : mintInfo.dataPtr = AccountView.dataPtr mint.ptr)
    (hTokData : tokInfo.dataPtr = AccountView.dataPtr tok.ptr)
    (hAuthKey : readPubkey (serializeTx c metas signers ix progId) authInfo.keyPtr = auth.key)
    (hProg : isSplTokenV1Inv (serializeTx c metas signers ix progId).mem inv)
    (hLen : inv.dataLen ≥ 9) (hOp : (serializeTx c metas signers ix progId).mem inv.dataPtr = 7)
    (hResolved : resolveDefaultCpiInfos (serializeTx c metas signers ix progId).mem inv =
      some (mintInfo :: tokInfo :: authInfo :: rest))
    (hCpiOk : defaultCpiHandler (serializeTx c metas signers ix progId).mem inv = (0, sPost.mem))
    (hMintLamPost : sPost.readU64 (mint.ptr + ABI.accLamportsOffset) ≠ 0)
    (hTokLamPost : sPost.readU64 (tok.ptr + ABI.accLamportsOffset) ≠ 0)
    (hOtherLive : ∀ k a, k ≠ mint.key → k ≠ tok.key → ¬ IsExtraDirty k → c.accts k = some a →
      metaIsWritable metas k = true → a.lamports ≠ 0) :
    UnifiedMintBurnPrep .mintTo c metas signers ix progId sPost IsExtraDirty := by
  let sPre := serializeTx c metas signers ix progId
  let amt := memReadU64 sPre.mem (inv.dataPtr + 1)
  have hMintSz := hMintLayout.sizeGe
  have hTokSz := hTokLayout.sizeGe
  obtain ⟨hMNW, _⟩ := slot_bounds (progId := progId) hBounds mint
  obtain ⟨hTNW, _⟩ := slot_bounds (progId := progId) hBounds tok
  obtain ⟨hM36, hT64, _, _, _, hDisj⟩ := mintTok_slot_geom hBounds mint tok hDistinct hMintSz hTokSz
  have h8 : (8 : UInt64).toNat = 8 := rfl
  obtain ⟨hOpt, hKeyEq, hSOv, hBOv, hSup, hBal, hFrRaw⟩ := splV1_mintTo_handler_effect hProg hLen hOp hResolved
    (hMintData ▸ by omega) (hTokData ▸ by omega) (hMintData ▸ hTokData ▸ hDisj) hCpiOk
  have hOptPre : memReadU32 sPre.mem (AccountView.dataPtr mint.ptr) = splMintAuthOpt mint.acct := by
    have hP : memReadU32 sPre.mem (AccountView.dataPtr mint.ptr + 0) = splMintAuthOpt mint.acct :=
      slot_readU32 (progId := progId) hBounds mint 0 (by omega)
    rw [u64_add_0] at hP
    exact hP
  rw [hMintData, slot_read_mintSupply (progId := progId) hBounds mint hMintSz] at hSOv hSup
  rw [hTokData, slot_read_splAmount (progId := progId) hBounds tok hTokSz] at hBOv hBal
  rw [hMintData] at hOpt hKeyEq hFrRaw
  rw [hTokData] at hFrRaw
  have hAuthB : MintAuthBound mint.acct auth.key :=
    ⟨hOptPre.symm.trans hOpt, (slot_readPubkey (progId := progId) hBounds mint 4 (by omega)).symm.trans
      (((memEq32_iff_readPubkey sPre _ _).mp hKeyEq).trans hAuthKey)⟩
  obtain ⟨hMintMeta, hTokMeta, hOther⟩ := mintBurn_frame_metas (IsExtraDirty := IsExtraDirty) hBounds mint tok
    hDistinct hMintSz hTokSz (fun x hM hT =>
      hFrRaw x (fun ⟨hL, hR⟩ => hM ⟨by omega, by omega⟩) (fun ⟨hL, hR⟩ => hT ⟨by omega, by omega⟩))
  exact ⟨auth, hBounds, mint, tok, hDistinct, decimals, amt, hMintLayout, hTokLayout, hTokActive,
    ⟨hSigner, hAuthB⟩, ⟨hSOv, hBOv⟩, hMintMeta, hTokMeta, hMintLamPost, hTokLamPost,
    hSup, hBal, hOther, hOtherLive⟩

/-- **Modeled SPL Token v1 `Burn` (op 8) CPI Constructor (`UnifiedMintBurnPrep.of_splBurn_cpi`)**:
    Derives owner/delegate-bound authority, no-underflow bounds, post-CPI supply & holder balance,
    and frame directly from a successful `defaultCpiHandler` execution (`TokenCpiBridge`). -/
noncomputable def UnifiedMintBurnPrep.of_splBurn_cpi {c metas signers ix progId sPost IsExtraDirty}
    (hBounds : AgaveTxBounds c metas signers ix) (mint tok : CpiWritableSlot c metas signers)
    (hDistinct : mint.key ≠ tok.key) (decimals : UInt8) (auth : TokenAuthMode)
    (hMintLayout : Tok22MintLayout mint.acct splTokenProgId decimals)
    (hTokLayout : Tok22AccountLayout tok.acct splTokenProgId mint.key tok.acct.splOwner)
    (hTokActive : tok.acct.splState = 1) (hSigner : TokenSignerValid signers progId auth)
    (inv : CpiInvocation) (tokInfo mintInfo authInfo : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hTokData : tokInfo.dataPtr = AccountView.dataPtr tok.ptr)
    (hMintData : mintInfo.dataPtr = AccountView.dataPtr mint.ptr)
    (hAuthKey : readPubkey (serializeTx c metas signers ix progId) authInfo.keyPtr = auth.key)
    (hProg : isSplTokenV1Inv (serializeTx c metas signers ix progId).mem inv)
    (hLen : inv.dataLen ≥ 9) (hOp : (serializeTx c metas signers ix progId).mem inv.dataPtr = 8)
    (hResolved : resolveDefaultCpiInfos (serializeTx c metas signers ix progId).mem inv =
      some (tokInfo :: mintInfo :: authInfo :: rest))
    (hCpiOk : defaultCpiHandler (serializeTx c metas signers ix progId).mem inv = (0, sPost.mem))
    (hMintLamPost : sPost.readU64 (mint.ptr + ABI.accLamportsOffset) ≠ 0)
    (hTokLamPost : sPost.readU64 (tok.ptr + ABI.accLamportsOffset) ≠ 0)
    (hOtherLive : ∀ k a, k ≠ mint.key → k ≠ tok.key → ¬ IsExtraDirty k → c.accts k = some a →
      metaIsWritable metas k = true → a.lamports ≠ 0) :
    UnifiedMintBurnPrep .burn c metas signers ix progId sPost IsExtraDirty := by
  let sPre := serializeTx c metas signers ix progId
  let amt := memReadU64 sPre.mem (inv.dataPtr + 1)
  have hMintSz := hMintLayout.sizeGe
  have hTokSz := hTokLayout.sizeGe
  obtain ⟨hMNW, _⟩ := slot_bounds (progId := progId) hBounds mint
  obtain ⟨hTNW, _⟩ := slot_bounds (progId := progId) hBounds tok
  obtain ⟨hM36, hT64, hT72, hT121, hDisj, _⟩ := mintTok_slot_geom hBounds mint tok hDistinct hMintSz hTokSz
  have h8 : (8 : UInt64).toNat = 8 := rfl
  obtain ⟨hAuthRaw, hSLe, hBLe, hSup, hBal, hFrRaw⟩ := splV1_burn_handler_effect hProg hLen hOp hResolved
    (hMintData ▸ by omega) (hTokData ▸ by omega) (hMintData ▸ hTokData ▸ hDisj) hCpiOk
  rw [hMintData, slot_read_mintSupply (progId := progId) hBounds mint hMintSz] at hSLe hSup
  rw [hTokData, slot_read_splAmount (progId := progId) hBounds tok hTokSz] at hBLe hBal
  rw [hMintData] at hFrRaw
  rw [hTokData] at hAuthRaw hFrRaw
  obtain ⟨hMintMeta, hTokMeta, hOther⟩ := mintBurn_frame_metas (IsExtraDirty := IsExtraDirty) hBounds mint tok
    hDistinct hMintSz hTokSz (fun x hM hT =>
      hFrRaw x (fun ⟨hL, hR⟩ => hM ⟨by omega, by omega⟩) (fun ⟨hL, hR⟩ => hT ⟨by omega, by omega⟩)
        (fun ⟨hL, hR⟩ => hT ⟨by omega, by omega⟩) (fun ⟨hL, hR⟩ => hT ⟨by omega, by omega⟩))
  exact ⟨auth, hBounds, mint, tok, hDistinct, decimals, amt, hMintLayout, hTokLayout, hTokActive,
    ⟨hSigner, slot_accountAuthBound_of_mem hBounds tok hTokSz hAuthKey hAuthRaw⟩,
    ⟨hSLe, hBLe⟩, hMintMeta, hTokMeta, hMintLamPost, hTokLamPost, hSup, hBal, hOther, hOtherLive⟩

/-! ### 5. Positive + Negative Kernel Sanity Lemmas -/

private def sampleTokenBytes (sz : Nat) (st : UInt8) : ByteArray :=
  ByteArray.mk ((Array.replicate sz 0).set! 108 st)
private def sampleTokenAcct (owner : Pubkey) (sz : Nat) (st : UInt8) : ChainAcct :=
  { key := Pubkey.zero, owner := owner, lamports := 2039280, data := sampleTokenBytes sz st }
private theorem sampleTokenBytes_size (sz : Nat) (st : UInt8) : (sampleTokenBytes sz st).size = sz := by
  simp [sampleTokenBytes, ByteArray.size, Array.set!]
private theorem sampleTokenBytes_read (sz : Nat) (st : UInt8) (hSz : 165 ≤ sz) (k : Nat) (hk : k < 165) :
    byteArrayRead (sampleTokenBytes sz st) k = if k = 108 then st else 0 := by
  have hkSz : k < sz := Nat.lt_of_lt_of_le hk hSz
  have hSize2 := sampleTokenBytes_size sz st
  unfold byteArrayRead
  rw [dite_eq_left (by omega)]
  change ((Array.replicate sz (0 : UInt8)).setIfInBounds 108 st)[k]'(by simp [hkSz]) = _
  rw [Array.getElem_setIfInBounds]
  · by_cases h1 : k = 108
    · subst h1
      simp
    · simp only [h1, Ne.symm h1, ↓reduceIte]
      exact Array.getElem_replicate _
  · simp [hkSz]
private theorem sampleTokenBytes_fields (sz : Nat) (st : UInt8) (hSz : 165 ≤ sz) :
    byteArrayReadPubkey (sampleTokenBytes sz st) 0 = Pubkey.zero ∧
    byteArrayReadPubkey (sampleTokenBytes sz st) 32 = Pubkey.zero ∧
    byteArrayReadU64 (sampleTokenBytes sz st) 64 = 0 ∧
    byteArrayReadU32 (sampleTokenBytes sz st) 72 = 0 ∧
    byteArrayRead (sampleTokenBytes sz st) 108 = st := by
  have hB0 (i : Nat) (hi : i < 165) (h1 : i ≠ 108) : byteArrayRead (sampleTokenBytes sz st) i = 0 := by
    rw [sampleTokenBytes_read sz st hSz i hi]
    simp [h1]
  have hZ32 (off : Nat) (hOff : off + 4 ≤ 108) : byteArrayReadU32 (sampleTokenBytes sz st) off = 0 := by
    unfold byteArrayReadU32
    rw [hB0 off (by omega) (by omega), hB0 (off + 1) (by omega) (by omega),
      hB0 (off + 2) (by omega) (by omega), hB0 (off + 3) (by omega) (by omega)]
    rfl
  have hZ64 (off : Nat) (hOff : off + 8 ≤ 108) : byteArrayReadU64 (sampleTokenBytes sz st) off = 0 := by
    unfold byteArrayReadU64
    rw [hZ32 off (by omega), hZ32 (off + 4) (by omega)]
    rfl
  have hPk (off : Nat) (hOff : off + 32 ≤ 108) : byteArrayReadPubkey (sampleTokenBytes sz st) off = Pubkey.zero := by
    unfold byteArrayReadPubkey Pubkey.zero
    rw [hZ64 off (by omega), hZ64 (off + 8) (by omega), hZ64 (off + 16) (by omega), hZ64 (off + 24) (by omega)]
  refine ⟨hPk 0 (by decide), hPk 32 (by decide), hZ64 64 (by decide), hZ32 72 (by decide), ?_⟩
  rw [sampleTokenBytes_read sz st hSz 108 (by decide)]
  rfl

theorem sanity_splV1_tok22_layout_agree :
    let a := sampleTokenAcct splTokenProgId 165 1
    Tok22AccountLayout a splTokenProgId Pubkey.zero Pubkey.zero ∧ SplTokBalance a = 0 ∧ a.splState = 1 := by
  obtain ⟨hM, hO, hB, _, hSt⟩ := sampleTokenBytes_fields 165 1 (by decide)
  exact ⟨⟨Or.inl rfl, rfl, by simp [sampleTokenAcct, sampleTokenBytes_size],
    fun _ => sampleTokenBytes_size 165 1, hM, hO, Or.inl hSt⟩, hB, hSt⟩
theorem sanity_token2022_extended_layout_agree :
    let a := sampleTokenAcct splToken2022ProgId 180 1
    Tok22AccountLayout a splToken2022ProgId Pubkey.zero Pubkey.zero ∧ SplTokBalance a = 0 ∧ a.splState = 1 := by
  obtain ⟨hM, hO, hB, _, hSt⟩ := sampleTokenBytes_fields 180 1 (by decide)
  exact ⟨⟨Or.inr rfl, rfl, by simp [sampleTokenAcct, sampleTokenBytes_size],
    fun h => absurd h.symm tokenProgram_v1_ne_2022, hM, hO, Or.inl hSt⟩, hB, hSt⟩
theorem sanity_transfer_conservation_concrete :
    ((1000 : UInt64) - 300).toNat + ((250 : UInt64) + 300).toNat = (1000 : UInt64).toNat + (250 : UInt64).toNat ∧
    (1000 : UInt64) - 300 = 700 ∧ (250 : UInt64) + 300 = 550 :=
  ⟨transfer_conserves_sum (by decide) (by decide) rfl rfl, by decide, by decide⟩
theorem sanity_mintTo_burn_roundtrip_concrete :
    ((500 : UInt64) + 400).toNat ≤ 1000 ∧ (((500 : UInt64) + 400) - 150).toNat = 750 ∧
    (((100 : UInt64) + 400) - 150).toNat = 350 ∧
    (((500 : UInt64) + 400) - 150).toNat - (((100 : UInt64) + 400) - 150).toNat =
      (500 : UInt64).toNat - (100 : UInt64).toNat := by decide
theorem sanity_opcodes_distinct :
    TokenTransferOp.transfer3.opcode ≠ TokenTransferOp.transferChecked12.opcode ∧
    TokenTransferOp.transfer3.opcode ≠ MintBurnOp.mintTo.opcode ∧
    TokenTransferOp.transfer3.opcode ≠ MintBurnOp.burn.opcode ∧
    TokenTransferOp.transferChecked12.opcode ≠ MintBurnOp.mintTo.opcode ∧
    TokenTransferOp.transferChecked12.opcode ≠ MintBurnOp.burn.opcode ∧
    MintBurnOp.mintTo.opcode ≠ MintBurnOp.burn.opcode := by decide
theorem sanity_token2022_only_transferChecked (op : TokenTransferOp) (h : op.supportedBy .token2022) :
    op = .transferChecked12 := by
  cases op with | transfer3 => exact absurd h (fun h => h) | transferChecked12 => rfl
theorem sanity_reject_unbound_transfer_auth :
    ¬ TokenAuthValid [splTokenProgId] Pubkey.zero (sampleTokenAcct splTokenProgId 165 1) 1
      (.userSigner splTokenProgId) := fun ⟨_, h⟩ =>
  let ⟨_, hO, _, hOptZ, _⟩ := sampleTokenBytes_fields 165 1 (by decide)
  h.elim (fun hOwn => absurd (hO.symm.trans hOwn) (by decide))
    (fun ⟨hOpt, _, _⟩ => absurd (hOptZ.symm.trans hOpt) (by decide))
theorem sanity_reject_v1_oversized :
    ¬ Tok22AccountLayout (sampleTokenAcct splTokenProgId 180 1) splTokenProgId Pubkey.zero Pubkey.zero := fun h =>
  absurd ((sampleTokenBytes_size 180 1).symm.trans (h.v1Exact rfl)) (by decide)
theorem sanity_reject_wrong_program :
    ¬ Tok22AccountLayout (sampleTokenAcct Pubkey.zero 165 1) Pubkey.zero Pubkey.zero Pubkey.zero := fun h =>
  h.progValid.elim (fun h1 => absurd h1 (by decide)) (fun h2 => absurd h2 (by decide))
theorem sanity_reject_uninitialized_state :
    ¬ Tok22AccountLayout (sampleTokenAcct splToken2022ProgId 165 0) splToken2022ProgId Pubkey.zero Pubkey.zero :=
  let h0 : (sampleTokenAcct splToken2022ProgId 165 0).splState = 0 :=
    (sampleTokenBytes_fields 165 0 (by decide)).2.2.2.2
  fun h => h.stateOk.elim (fun h1 => absurd (h0.symm.trans h1) (by decide))
    (fun h2 => absurd (h0.symm.trans h2) (by decide))
theorem sanity_reject_mint_overflow :
    ¬ ((18446744073709551615 : UInt64).toNat + (1 : UInt64).toNat < 2 ^ 64) := by decide
end LeanSVM.Verify.TokenTransferAuto
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TokenTransferAuto."
