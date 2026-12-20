import LeanSVM.Verify.DslCpiEffect
import LeanSVM.Verify.Hygiene

/-!
Unit, framing, Token-2022 170B ATA, TLV rejection, and hygiene tests for `DslCpiEffect`.
Exercises all four `CpiEffect` modes: `.none`, `.splTransfer` (user & PDA-signed),
`.splTransfer2022` (165B classic + 170B Token-2022 ATA + mint TLV policy), and
`.calleeCall` (named `CalleePostSpec` + footprint framing).
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiEffectTest

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.Token2022Specs LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

/-! ### 1. Token-2022 165B & 170B ATA Guard Witnesses (Feature #8) -/

private def tokAccView : AccountView := ACC_MEM_LO + 0x1000
private def tokProgView : AccountView := ACC_MEM_LO + 0x2000

private def writePubkey (s : SvmState) (ptr : Ptr) (k : Pubkey) : SvmState :=
  (((s.writeU64 ptr k.w0).writeU64 (ptr + 8) k.w1).writeU64 (ptr + 16) k.w2).writeU64 (ptr + 24) k.w3

private def mkTokState (progKey : Pubkey) (dataLen : UInt64) (acctType : UInt8) : SvmState :=
  let s0 : SvmState := { mem := fun _ => 0 }
  let s1 := writePubkey s0 (AccountView.keyPtr tokProgView) progKey
  let s2 := writePubkey s1 (AccountView.ownerPtr tokAccView) progKey
  let s3 := s2.writeU64 (tokAccView + ABI.accDataLenOffset) dataLen
  s3.writeU8 (AccountView.dataPtr tokAccView + ACCOUNT_TYPE_OFF) acctType

/-- Classic 165-byte SPL Token account passes `requireTokenAccount2022`. -/
theorem ata_165_accepted :
    let s := mkTokState splTokenProgId BASE_ACCOUNT_SIZE 0
    requireTokenAccount2022 tokAccView tokProgView Err.illegalOwner Err.invalidAccountData s = .ok () s := by
  dsimp only
  apply requireTokenAccount2022_accepts_165
  · decide +kernel
  · decide +kernel

/-- Token-2022 170-byte ATA (`ImmutableOwner` TLV, `ACCT_TYPE_ACCOUNT = 2`) passes `requireTokenAccount2022`. -/
theorem ata_170_accepted :
    let s := mkTokState splToken2022ProgId TOKEN2022_ATA_SIZE ACCT_TYPE_ACCOUNT
    requireTokenAccount2022 tokAccView tokProgView Err.illegalOwner Err.invalidAccountData s = .ok () s := by
  dsimp only
  apply requireTokenAccount2022_accepts_170
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Truncated 164-byte token account is rejected by `requireTokenAccount2022`. -/
theorem ata_164_rejected {s' : SvmState} :
    let s := mkTokState splToken2022ProgId 164 ACCT_TYPE_ACCOUNT
    requireTokenAccount2022 tokAccView tokProgView Err.illegalOwner Err.invalidAccountData s ≠ .ok () s' := by
  dsimp only
  apply requireTokenAccount2022_rejects_short
  decide +kernel

/-- Token-2022 170-byte account with wrong account-type byte (`ACCT_TYPE_MINT`) is rejected. -/
theorem ata_170_wrong_type_rejected {s' : SvmState} :
    let s := mkTokState splToken2022ProgId TOKEN2022_ATA_SIZE ACCT_TYPE_MINT
    requireTokenAccount2022 tokAccView tokProgView Err.illegalOwner Err.invalidAccountData s ≠ .ok () s' := by
  dsimp only
  intro h
  obtain ⟨_, _, hBody⟩ := requireTokenAccount2022_ok_iff.mp h
  rcases hBody with hBase | ⟨_, _, _, hTy⟩
  · exact (by decide +kernel :
      (mkTokState splToken2022ProgId TOKEN2022_ATA_SIZE ACCT_TYPE_MINT).readU64
        (tokAccView + ABI.accDataLenOffset) ≠ BASE_ACCOUNT_SIZE) hBase
  · exact (by decide +kernel :
      (mkTokState splToken2022ProgId TOKEN2022_ATA_SIZE ACCT_TYPE_MINT).readU8
        (AccountView.dataPtr tokAccView + ACCOUNT_TYPE_OFF) ≠ ACCT_TYPE_ACCOUNT) hTy

/-- Token-2022 mint carrying `TransferFeeConfig` is unconditionally rejected by `runSplTransfer2022`. -/
theorem transfer2022_rejects_transfer_fee {ι α β : Type} {call : SplTransferCall ι α β}
    {allowKyc : Bool} {a : α} {b : β} {cur : Query.Cursor ι} {mid post : SvmState} {payload : UInt64}
    (hLong : mid.readU64 (cur.slot call.mint + ABI.accDataLenOffset) ≠ BASE_MINT_SIZE)
    (hExt : ExtensionAt mid (AccountView.dataPtr (cur.slot call.mint)) TransferFeeConfig
      (mid.readU64 (cur.slot call.mint + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) :
    CpiEffect.runSplTransfer2022 call allowKyc a b cur mid ≠ .ok () post :=
  CpiEffect.runSplTransfer2022_rejects_accounting_ext hLong (by simp) hExt

/-! ### 2. Declarative `VerifiedCpiEffectHandler` Fixtures (All 4 `CpiEffect` Modes) -/

/-- Shared 6-slot account index: `0=vault, 1=user, 2=srcTok, 3=dstTok, 4=mint, 5=calleeProg`. -/
abbrev Slot6 := Fin 6
private abbrev sVault : Slot6 := ⟨0, by decide⟩
private abbrev sUser  : Slot6 := ⟨1, by decide⟩
private abbrev sSrc   : Slot6 := ⟨2, by decide⟩
private abbrev sDst   : Slot6 := ⟨3, by decide⟩
private abbrev sMint  : Slot6 := ⟨4, by decide⟩
private abbrev sProg  : Slot6 := ⟨5, by decide⟩

private def baseSpecs : List (Slot6 × AccountSpec Slot6) :=
  [ (sVault, { writable := true, owner := .program, minSize := 16 })
  , (sUser,  { writable := true, owner := .program, minSize := 16 }) ]

private def baseRead : Query Slot6 8 (UInt64 × UInt64 × UInt64) := do
  let v ← Query.word sVault 0
  let u ← Query.word sUser 0
  let amt ← Query.arg 0
  return (v, u, amt)

private def baseCompute (a : UInt64 × UInt64 × UInt64) (_slot : UInt64) : Scalar UInt64 :=
  return a.2.2

private def baseFields₁ (a : UInt64 × UInt64 × UInt64) (_slot : UInt64) (amt : UInt64) : Writes :=
  Writes.put 0 (a.1 + amt) Writes.nil

private def baseFields₂ (a : UInt64 × UInt64 × UInt64) (_slot : UInt64) (amt : UInt64) : Writes :=
  Writes.put 0 (a.2.1 + amt) Writes.nil

private def pdaCall : SplTransferCall Slot6 (UInt64 × UInt64 × UInt64) UInt64 where
  tokProg  := sProg
  src      := sSrc
  mint     := sMint
  dst      := sDst
  auth     := .pda sVault 0x5641554c sUser (fun _ => 255)
  amount   := fun _ amt => amt
  decimals := fun _ => 6

/-- Mode 1 (`.none`): zero-CPI declarative handler. -/
private def zeroCpiHandler : VerifiedCpiEffectHandler Slot6 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first    := sVault
  second   := sUser
  specs    := baseSpecs
  distinct := [(sVault, sUser)]
  read     := baseRead
  compute  := baseCompute
  fields₁  := baseFields₁
  fields₂  := baseFields₂
  effect   := .none

/-- Mode 2 (`.splTransfer`): PDA-signed SPL Token v1 declarative handler. -/
private def pdaSplHandler : VerifiedCpiEffectHandler Slot6 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first    := sVault
  second   := sUser
  specs    := baseSpecs
  distinct := [(sVault, sUser)]
  read     := baseRead
  compute  := baseCompute
  fields₁  := baseFields₁
  fields₂  := baseFields₂
  effect   := .splTransfer pdaCall

/-- Mode 3 (`.splTransfer2022`): Token-2022 170B ATA + mint TLV guarded handler. -/
private def token2022Handler : VerifiedCpiEffectHandler Slot6 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first    := sVault
  second   := sUser
  specs    := baseSpecs
  distinct := [(sVault, sUser)]
  read     := baseRead
  compute  := baseCompute
  fields₁  := baseFields₁
  fields₂  := baseFields₂
  effect   := .splTransfer2022 pdaCall false

/-- Named callee contract for a module→Core matcher CPI writing only slot `sDst`. -/
private def matcherSpec (invokeFn : (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → Query.Cursor Slot6 → SolanaM Unit)
    (postRel : Query.Inputs Slot6 → (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → SvmState → SvmState → Prop) :
    CalleePostSpec Slot6 (UInt64 × UInt64 × UInt64) UInt64 where
  invoke := invokeFn
  childScope := fun x => ⟨x.key sProg, [⟨x.key sDst, true⟩], [x.key sVault]⟩
  body := fun _ x _ _ amt => Contract.words (x.key sDst) [(0, amt)]
  Post := postRel

/-- Mode 4 (`.calleeCall`): module→Core / matcher CPI handler with explicit writable slot `[sDst]`. -/
private def matcherHandler
    (invokeFn : (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → Query.Cursor Slot6 → SolanaM Unit)
    (postRel : Query.Inputs Slot6 → (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → SvmState → SvmState → Prop) :
    VerifiedCpiEffectHandler Slot6 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first    := sVault
  second   := sUser
  specs    := baseSpecs
  distinct := [(sVault, sUser)]
  read     := baseRead
  compute  := baseCompute
  fields₁  := baseFields₁
  fields₂  := baseFields₂
  effect   := .calleeCall sProg [sDst] (matcherSpec invokeFn postRel)

private theorem base_bounded (h : VerifiedCpiEffectHandler Slot6 8 (UInt64 × UInt64 × UInt64) UInt64)
    (hSpecs : h.specs = baseSpecs) (hRead : h.read = baseRead) :
    h.toCpiUpdate2.Bounded := by
  apply h.bounded
  · rw [hSpecs]
    intro p hp
    simp only [baseSpecs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · decide
    · decide
  · intro x _ hSat _
    rw [hSpecs] at hSat
    have hV := UInt64.le_iff_toNat_le.mp
      ((hSat (sVault, { writable := true, owner := .program, minSize := 16 }) List.mem_cons_self).minSize (by decide))
    have hU := UInt64.le_iff_toNat_le.mp
      ((hSat (sUser, { writable := true, owner := .program, minSize := 16 })
        (List.mem_cons_of_mem _ List.mem_cons_self)).minSize (by decide))
    rw [hRead]
    refine ⟨Nat.le_trans (by decide) hV, ?_⟩
    intro _ _
    refine ⟨Nat.le_trans (by decide) hU, ?_⟩
    intro _ _
    refine ⟨trivial, ?_⟩
    intro _ _
    trivial

/-! ### 3. Generic `runP_cpi_split`, Named Premise, and Footprint Frame Tests -/

/-- `.none` handler's `runP_cpi_split` yields exact equality `post = mid`. -/
theorem zeroCpi_split_eq_mid {x : Query.Inputs Slot6} {cur : Query.Cursor Slot6}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : 8 ≤ x.ix.size → Query.Decodes 8 x cur s)
    (time : clock s = .ok slot w) (hOk : zeroCpiHandler.run clock cur s = .ok () post) :
    zeroCpiHandler.EffectPostSpec x slot cur w post :=
  zeroCpiHandler.runP_cpi_split (base_bounded zeroCpiHandler rfl rfl) packet reads time hOk

/-- `.splTransfer` (PDA-signed) preserves every account outside `[sVault, sUser, sSrc, sDst]`. -/
theorem pdaSpl_nonFootprint_unchanged {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {k : Pubkey}
    (x : Query.Inputs Slot6) (slot : UInt64)
    (step : (pdaSplHandler.model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (neV : k ≠ x.key sVault) (neU : k ≠ x.key sUser)
    (neS : k ≠ x.key sSrc) (neD : k ≠ x.key sDst)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    result k = c.accts k := by
  refine pdaSplHandler.nonFootprint_unchanged x slot step ?_ trivial live
  intro i hi
  simp only [VerifiedCpiEffectHandler.footprint, CpiEffect.footprint, CpiEffect.writableSlots,
    pdaSplHandler, pdaCall, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact neV
  · exact neU
  · exact neS
  · exact neD

/-- `.splTransfer2022` preserves foreign-owned accounts outside caller and `sProg`. -/
theorem token2022_protects_foreign {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {owner : Pubkey}
    (x : Query.Inputs Slot6) (slot : UInt64)
    (step : (token2022Handler.model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (otherLocal : s.program ≠ owner) (otherTok : x.key sProg ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result :=
  token2022Handler.protects_effect x slot step otherLocal otherTok live

/-- `.calleeCall` preserves every account outside `[sVault, sUser, sDst]` (even `sSrc` and `sMint`!). -/
theorem matcher_nonFootprint_unchanged
    (invokeFn : (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → Query.Cursor Slot6 → SolanaM Unit)
    (postRel : Query.Inputs Slot6 → (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → SvmState → SvmState → Prop)
    {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {k : Pubkey}
    (x : Query.Inputs Slot6) (slot : UInt64)
    (step : ((matcherHandler invokeFn postRel).model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (neV : k ≠ x.key sVault) (neU : k ≠ x.key sUser) (neD : k ≠ x.key sDst)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    result k = c.accts k := by
  refine (matcherHandler invokeFn postRel).nonFootprint_unchanged x slot step ?_ ?_ live
  · intro i hi
    simp only [VerifiedCpiEffectHandler.footprint, CpiEffect.footprint, CpiEffect.writableSlots,
      matcherHandler, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact neV
    · exact neU
    · exact neD
  · intro a b fs₁ fs₂ _ key hOut
    have hNeD : key ≠ x.key sDst := hOut sDst (by simp)
    exact Query.Update2.words_other (x.key sDst) key [(0, b)] _ hNeD

/-- `.calleeCall` discharges its named `postRel` premise directly via `backward_callee_ok`. -/
theorem matcher_discharges_named_premise
    (invokeFn : (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → Query.Cursor Slot6 → SolanaM Unit)
    (postRel : Query.Inputs Slot6 → (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → SvmState → SvmState → Prop)
    {x : Query.Inputs Slot6} {cur : Query.Cursor Slot6}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : 8 ≤ x.ix.size → Query.Decodes 8 x cur s)
    (time : clock s = .ok slot w)
    (hPremise : ∀ a b mid, invokeFn a slot b cur mid = .ok () post → postRel x a slot b mid post)
    (hOk : (matcherHandler invokeFn postRel).run clock cur s = .ok () post) :
    8 ≤ x.ix.size ∧
    (∀ q ∈ baseSpecs, q.2.Sat x q.1) ∧
    (∀ q ∈ [(sVault, sUser)], x.key q.1 ≠ x.key q.2) ∧
    match baseRead.eval x with
    | .error _ => False
    | .ok a =>
      match (baseCompute a slot).eval with
      | .error _ => False
      | .ok b => postRel x a slot b ((matcherHandler invokeFn postRel).midState cur w a slot b) post := by
  exact (matcherHandler invokeFn postRel).backward_callee_ok rfl
    (base_bounded (matcherHandler invokeFn postRel) rfl rfl) packet reads time hPremise hOk

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiEffect."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiEffectTest."

end LeanSVM.Verify.DslCpiEffectTest
