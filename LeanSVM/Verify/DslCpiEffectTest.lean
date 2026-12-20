import LeanSVM.Verify.DslCpiEffect
import LeanSVM.Verify.Hygiene

/-!
Unit, framing, Token-2022 170B ATA (with real `ImmutableOwner` TLV), `PermanentDelegate` rejection
under both `allowKyc = false` and `allowKyc = true`, `calleeProg` pinning, concrete succeeding
witnesses, and hygiene tests for `DslCpiEffect`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiEffectTest

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.Token2022Specs LeanSVM.Verify.DslCpiEffect
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward TxCommitFrame

/-! ### 1. Token-2022 165B & 170B ATA (with `ImmutableOwner` TLV) & `PermanentDelegate` Witnesses -/

private def tokAccView : AccountView := ACC_MEM_LO + 0x1000
private def tokProgView : AccountView := ACC_MEM_LO + 0x2000
private def matcherProgId : Pubkey := ⟨0x4D415443, 0x48455201, 0x00000001, 0x00000002⟩
private def spoofProgId : Pubkey := ⟨0x53504F4F, 0x46454400, 0x00000009, 0x00000009⟩

/-- Build a Token-2022 / classic SPL token account state (reusing `LeanSVM.Verify.writePubkey`).
    For 170-byte Token-2022 ATAs, stamps the real 4-byte `ImmutableOwner` TLV header
    (`[type=7u16_le, len=0u16_le]`) at bytes 166..169. -/
private def mkTokState (progKey : Pubkey) (dataLen : UInt64) (acctType : UInt8) : SvmState :=
  let s0 : SvmState := { mem := fun _ => 0 }
  let s1 := writePubkey s0 (AccountView.keyPtr tokProgView) progKey
  let s2 := writePubkey s1 (AccountView.ownerPtr tokAccView) progKey
  let s3 := s2.writeU64 (tokAccView + ABI.accDataLenOffset) dataLen
  let s4 := s3.writeU8 (AccountView.dataPtr tokAccView + ACCOUNT_TYPE_OFF) acctType
  let s5 := s4.writeU16 (AccountView.dataPtr tokAccView + TLV_START_OFF) ImmutableOwner
  s5.writeU16 (AccountView.dataPtr tokAccView + (TLV_START_OFF + 2)) 0

/-- Classic 165-byte SPL Token account passes `requireTokenAccount2022`. -/
theorem ata_165_accepted :
    let s := mkTokState splTokenProgId BASE_ACCOUNT_SIZE 0
    requireTokenAccount2022 tokAccView tokProgView Err.illegalOwner Err.invalidAccountData s = .ok () s := by
  dsimp only
  apply requireTokenAccount2022_accepts_165
  · decide +kernel
  · decide +kernel

/-- Real 170-byte Token-2022 ATA with `ACCT_TYPE_ACCOUNT = 2` and `ImmutableOwner` TLV header
    (`[7, 0, 0, 0]` at bytes 166..169) passes `requireTokenAccount2022` AND `findExtensionOffset`. -/
theorem ata_170_immutableOwner_accepted :
    let s := mkTokState splToken2022ProgId TOKEN2022_ATA_SIZE ACCT_TYPE_ACCOUNT
    requireTokenAccount2022 tokAccView tokProgView Err.illegalOwner Err.invalidAccountData s = .ok () s ∧
    s.readU16 (AccountView.dataPtr tokAccView + TLV_START_OFF) = ImmutableOwner ∧
    s.readU16 (AccountView.dataPtr tokAccView + (TLV_START_OFF + 2)) = 0 := by
  dsimp only
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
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

/-- P0 #1: `PermanentDelegate` (type 12) is rejected UNCONDITIONALLY by `runSplTransfer2022`,
    for BOTH `allowKyc = false` AND `allowKyc = true`. -/
theorem transfer2022_rejects_permanentDelegate_both {ι α β : Type} {call : SplTransferCall ι α β}
    {a : α} {b : β} {cur : Query.Cursor ι} {mid post : SvmState} {payload : UInt64}
    (hLong : mid.readU64 (cur.slot call.mint + ABI.accDataLenOffset) ≠ BASE_MINT_SIZE)
    (hExt : ExtensionAt mid (AccountView.dataPtr (cur.slot call.mint)) PermanentDelegate
      (mid.readU64 (cur.slot call.mint + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) :
    CpiEffect.runSplTransfer2022 call false a b cur mid ≠ .ok () post ∧
    CpiEffect.runSplTransfer2022 call true a b cur mid ≠ .ok () post :=
  ⟨CpiEffect.runSplTransfer2022_rejects_permanentDelegate false hLong hExt,
   CpiEffect.runSplTransfer2022_rejects_permanentDelegate true hLong hExt⟩

/-- Token-2022 mint carrying `TransferFeeConfig` is unconditionally rejected by `runSplTransfer2022`. -/
theorem transfer2022_rejects_transfer_fee {ι α β : Type} {call : SplTransferCall ι α β}
    {allowKyc : Bool} {a : α} {b : β} {cur : Query.Cursor ι} {mid post : SvmState} {payload : UInt64}
    (hLong : mid.readU64 (cur.slot call.mint + ABI.accDataLenOffset) ≠ BASE_MINT_SIZE)
    (hExt : ExtensionAt mid (AccountView.dataPtr (cur.slot call.mint)) TransferFeeConfig
      (mid.readU64 (cur.slot call.mint + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) :
    CpiEffect.runSplTransfer2022 call allowKyc a b cur mid ≠ .ok () post :=
  CpiEffect.runSplTransfer2022_rejects_accounting_ext hLong (by simp) hExt

/-- Concrete model-level Token-2022 mint policy witness:
    - `PermanentDelegate` mint is rejected under BOTH `allowKyc = false` and `allowKyc = true`,
    - `DefaultAccountState` mint is rejected under `allowKyc = false` and ACCEPTED under `allowKyc = true`. -/
private def mkExtendedMintAcct (extTy : UInt16) : ChainAcct :=
  let base := Array.replicate 170 (0 : UInt8)
  let d1 := base.set! 44 6
  let d2 := d1.set! 45 1
  let d3 := d2.set! 165 ACCT_TYPE_MINT
  let d4 := d3.set! 166 (extTy.toNat % 256).toUInt8
  let d5 := d4.set! 167 ((extTy.toNat / 256) % 256).toUInt8
  { key := ⟨1, 2, 3, 4⟩, owner := splToken2022ProgId, lamports := 1000, data := ⟨d5⟩, executable := false }

theorem model_mint2022_policy_witness :
    mint2022BytesOk (mkExtendedMintAcct PermanentDelegate) splToken2022ProgId 6 false = false ∧
    mint2022BytesOk (mkExtendedMintAcct PermanentDelegate) splToken2022ProgId 6 true = false ∧
    mint2022BytesOk (mkExtendedMintAcct DefaultAccountState) splToken2022ProgId 6 false = false ∧
    mint2022BytesOk (mkExtendedMintAcct DefaultAccountState) splToken2022ProgId 6 true = true := by
  decide +kernel

/-- Concrete `calleeProg` pinning witness: `requirePubkeyEq` accepts `matcherProgId` and rejects `spoofProgId`. -/
theorem calleeProg_pinning_witness :
    let sGood := writePubkey { mem := fun _ => 0 } (AccountView.keyPtr tokProgView) matcherProgId
    let sBad := writePubkey { mem := fun _ => 0 } (AccountView.keyPtr tokProgView) spoofProgId
    requirePubkeyEq tokProgView matcherProgId Err.incorrectProgramId sGood = .ok () sGood ∧
    (∀ t, requirePubkeyEq tokProgView matcherProgId Err.incorrectProgramId sBad ≠ .ok () t) := by
  dsimp only
  refine ⟨requirePubkeyEq_ok_iff.mpr ⟨rfl, by decide +kernel⟩, fun t h => ?_⟩
  exact (by decide +kernel : accKey (writePubkey { mem := fun _ => 0 }
    (AccountView.keyPtr tokProgView) spoofProgId) tokProgView ≠ matcherProgId) (requirePubkeyEq_ok_iff.mp h).2

/-! ### 2. Declarative `VerifiedCpiEffectHandler` Fixtures (All 4 `CpiEffect` Modes) -/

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

private def baseCompute (a : UInt64 × UInt64 × UInt64) (_slot : UInt64) : Scalar UInt64 := return a.2.2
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

private def zeroCpiHandler : VerifiedCpiEffectHandler Slot6 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first := sVault
  second := sUser
  specs := baseSpecs
  distinct := [(sVault, sUser)]
  read := baseRead
  compute := baseCompute
  fields₁ := baseFields₁
  fields₂ := baseFields₂
  effect := .none

private def pdaSplHandler : VerifiedCpiEffectHandler Slot6 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first := sVault
  second := sUser
  specs := baseSpecs
  distinct := [(sVault, sUser)]
  read := baseRead
  compute := baseCompute
  fields₁ := baseFields₁
  fields₂ := baseFields₂
  effect := .splTransfer pdaCall

private def token2022Handler : VerifiedCpiEffectHandler Slot6 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first := sVault
  second := sUser
  specs := baseSpecs
  distinct := [(sVault, sUser)]
  read := baseRead
  compute := baseCompute
  fields₁ := baseFields₁
  fields₂ := baseFields₂
  effect := .splTransfer2022 pdaCall false

private def matcherSpec (invokeFn : (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → Query.Cursor Slot6 → SolanaM Unit)
    (postRel : Query.Inputs Slot6 → (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → SvmState → SvmState → Prop) :
    CalleePostSpec Slot6 (UInt64 × UInt64 × UInt64) UInt64 where
  programId := matcherProgId
  invoke := invokeFn
  childScope := fun x => ⟨x.key sProg, [⟨x.key sDst, true⟩], [x.key sVault]⟩
  body := fun _ x _ _ amt => Contract.words (x.key sDst) [(0, amt)]
  Post := postRel

private def matcherHandler
    (invokeFn : (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → Query.Cursor Slot6 → SolanaM Unit)
    (postRel : Query.Inputs Slot6 → (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → SvmState → SvmState → Prop) :
    VerifiedCpiEffectHandler Slot6 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first := sVault
  second := sUser
  specs := baseSpecs
  distinct := [(sVault, sUser)]
  read := baseRead
  compute := baseCompute
  fields₁ := baseFields₁
  fields₂ := baseFields₂
  effect := .calleeCall sProg [sDst] (matcherSpec invokeFn postRel)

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

/-! ### 3. Generic `runP_cpi_split`, Named Premise, Concrete Execution, and Footprint Frame Tests -/

theorem zeroCpi_split_eq_mid {x : Query.Inputs Slot6} {cur : Query.Cursor Slot6}
    {s w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (packet : cur.ix.len.toNat = x.ix.size) (reads : 8 ≤ x.ix.size → Query.Decodes 8 x cur s)
    (time : clock s = .ok slot w) (hOk : zeroCpiHandler.run clock cur s = .ok () post) :
    zeroCpiHandler.EffectPostSpec x slot cur w post :=
  zeroCpiHandler.runP_cpi_split (base_bounded zeroCpiHandler rfl rfl) packet reads time hOk

theorem pdaSpl_nonFootprint_unchanged {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {k : Pubkey} (x : Query.Inputs Slot6) (slot : UInt64)
    (step : (pdaSplHandler.model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (neV : k ≠ x.key sVault) (neU : k ≠ x.key sUser) (neS : k ≠ x.key sSrc) (neD : k ≠ x.key sDst)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k := by
  refine pdaSplHandler.nonFootprint_unchanged x slot step ?_ trivial live
  intro i hi
  simp only [VerifiedCpiEffectHandler.footprint, CpiEffect.footprint, CpiEffect.writableSlots,
    pdaSplHandler, pdaCall, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact neV
  · exact neU
  · exact neS
  · exact neD

theorem token2022_protects_foreign {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} {owner : Pubkey} (x : Query.Inputs Slot6) (slot : UInt64)
    (step : (token2022Handler.model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (otherLocal : s.program ≠ owner) (otherTok : x.key sProg ≠ owner)
    (live : ∀ k, metaIsWritable s.metas k = true → ∀ r, c.accts k = some r → r.lamports ≠ 0) :
    Contract.Protects owner c result :=
  token2022Handler.protects_effect x slot step otherLocal otherTok live

theorem matcher_nonFootprint_unchanged
    (invokeFn : (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → Query.Cursor Slot6 → SolanaM Unit)
    (postRel : Query.Inputs Slot6 → (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → SvmState → SvmState → Prop)
    {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
    {result : Pubkey → Option ChainAcct} {k : Pubkey} (x : Query.Inputs Slot6) (slot : UInt64)
    (step : ((matcherHandler invokeFn postRel).model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (neV : k ≠ x.key sVault) (neU : k ≠ x.key sUser) (neD : k ≠ x.key sDst)
    (live : ∀ r, c.accts k = some r → r.lamports ≠ 0) : result k = c.accts k := by
  refine (matcherHandler invokeFn postRel).nonFootprint_unchanged x slot step ?_ ?_ live
  · intro i hi
    simp only [VerifiedCpiEffectHandler.footprint, CpiEffect.footprint, CpiEffect.writableSlots,
      matcherHandler, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact neV
    · exact neU
    · exact neD
  · intro a b fs₁ fs₂ _ key hOut
    exact Query.Update2.words_other (x.key sDst) key [(0, b)] _ (hOut sDst (by simp))

/-- `.calleeCall` pins `accKey mid (cur.slot sProg) = matcherProgId` AND discharges `postRel`. -/
theorem matcher_discharges_named_premise
    (invokeFn : (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → Query.Cursor Slot6 → SolanaM Unit)
    (postRel : Query.Inputs Slot6 → (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → SvmState → SvmState → Prop)
    {x : Query.Inputs Slot6} {cur : Query.Cursor Slot6} {s w post : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} (packet : cur.ix.len.toNat = x.ix.size)
    (reads : 8 ≤ x.ix.size → Query.Decodes 8 x cur s) (time : clock s = .ok slot w)
    (hPremise : ∀ a b mid, invokeFn a slot b cur mid = .ok () post → postRel x a slot b mid post)
    (hOk : (matcherHandler invokeFn postRel).run clock cur s = .ok () post) :
    8 ≤ x.ix.size ∧ (∀ q ∈ baseSpecs, q.2.Sat x q.1) ∧ (∀ q ∈ [(sVault, sUser)], x.key q.1 ≠ x.key q.2) ∧
    match baseRead.eval x with
    | .error _ => False
    | .ok a => match (baseCompute a slot).eval with
      | .error _ => False
      | .ok b =>
        accKey ((matcherHandler invokeFn postRel).midState cur w a slot b) (cur.slot sProg) = matcherProgId ∧
        postRel x a slot b ((matcherHandler invokeFn postRel).midState cur w a slot b) post := by
  exact (matcherHandler invokeFn postRel).backward_callee_ok rfl
    (base_bounded (matcherHandler invokeFn postRel) rfl rfl) packet reads time hPremise hOk

/-- Concrete succeeding `.calleeCall` `toAfter` witness: verifies `requireKeyEq` pins `sProg`
    and the callee writes `amt = 77` to `sDst` while leaving `sMint` untouched. -/
private def demoCur : Query.Cursor Slot6 where
  slot := fun i => ACC_MEM_LO + UInt64.ofNat (i.val + 1) * 0x1000
  ix   := ⟨ACC_MEM_LO + 0x9000, 8⟩
  pid  := ACC_MEM_LO + 0xA000

private def concreteMatcherInvoke (_a : UInt64 × UInt64 × UInt64) (_slot : UInt64) (amt : UInt64)
    (cur : Query.Cursor Slot6) : SolanaM Unit :=
  AccountView.writeDataU64 (cur.slot sDst) 0 amt

theorem concrete_calleeCall_succeeds :
    let eff : CpiEffect Slot6 (UInt64 × UInt64 × UInt64) UInt64 :=
      .calleeCall sProg [sDst] (matcherSpec concreteMatcherInvoke (fun _ _ _ _ _ _ => True))
    let mid0 := writePubkey { mem := fun _ => 0 } (AccountView.keyPtr (demoCur.slot sProg)) matcherProgId
    let post := mid0.writeU64 (AccountView.dataPtr (demoCur.slot sDst) + 0) 77
    eff.toAfter (10, 20, 77) 5 77 demoCur mid0 = .ok () post ∧
    post.readU64 (AccountView.dataPtr (demoCur.slot sDst)) = 77 ∧
    post.readU64 (AccountView.dataPtr (demoCur.slot sMint)) = 0 := by
  dsimp only
  have hPin : requirePubkeyEq (demoCur.slot sProg) matcherProgId Err.incorrectProgramId
      (writePubkey { mem := fun _ => 0 } (AccountView.keyPtr (demoCur.slot sProg)) matcherProgId) =
      .ok () (writePubkey { mem := fun _ => 0 } (AccountView.keyPtr (demoCur.slot sProg)) matcherProgId) :=
    requirePubkeyEq_ok_iff.mpr ⟨rfl, by decide +kernel⟩
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  simp only [CpiEffect.toAfter, matcherSpec, Bind.bind, SolanaM.bind, hPin,
    concreteMatcherInvoke, AccountView.writeDataU64, rawStoreU64, AccountView.dataPtr,
    u64_add_0]

/-- Concrete succeeding PDA-signed `.splTransfer` witness: verifies `pdaSplHandler.eval` succeeds,
    `pdaSplHandler.model` commits BOTH local writes (`vault: 100 → 140`, `user: 200 → 240`) AND the
    SPL token debit/credit (`src: 500 → 460`, `dst: 50 → 90`), while `mint` stays untouched. -/
private def mkSplAcct (key : Pubkey) (bal : UInt64) : ChainAcct :=
  let d0 := Array.replicate 165 (0 : UInt8)
  let d1 := (patch ⟨d0⟩ 64 (u64ToLeBytes bal)).data
  ⟨key, splTokenProgId, 2000, ⟨d1⟩, false⟩

private def mkProgAcct (key pid : Pubkey) (v : UInt64) : ChainAcct :=
  ⟨key, pid, 2000, patch ⟨Array.replicate 16 0⟩ 0 (u64ToLeBytes v), false⟩

private def mkTestChain (entries : List ChainAcct) (slot : UInt64) : Chain where
  accts := fun k => entries.find? (fun a => a.key == k)
  slot := slot
  keysConsistent := by
    intro k a ha
    exact beq_iff_eq.mp (List.find?_some (p := fun x : ChainAcct => x.key == k) ha)

theorem concrete_pda_splTransfer_succeeds :
    let pid : Pubkey := ⟨1, 1, 1, 1⟩
    let kV : Pubkey := ⟨2, 2, 2, 2⟩
    let kU : Pubkey := ⟨3, 3, 3, 3⟩
    let kS : Pubkey := ⟨4, 4, 4, 4⟩
    let kD : Pubkey := ⟨5, 5, 5, 5⟩
    let kM : Pubkey := ⟨6, 6, 6, 6⟩
    let c := mkTestChain
      [ mkProgAcct kV pid 100, mkProgAcct kU pid 200, mkSplAcct kS 500, mkSplAcct kD 50
      , ⟨kM, splTokenProgId, 2000, ⟨Array.replicate 82 0⟩, false⟩ ] 10
    let x : Query.Inputs Slot6 := {
      key := fun i => match i.val with | 0 => kV | 1 => kU | 2 => kS | 3 => kD | 4 => kM | _ => splTokenProgId
      acct := fun i => c.acctOrEmpty (match i.val with
        | 0 => kV | 1 => kU | 2 => kS | 3 => kD | 4 => kM | _ => splTokenProgId)
      writable := fun i => i == sVault || i == sUser || i == sSrc || i == sDst
      signer := fun _ => false
      ix := ⟨(u64ToLeBytes 40).toArray⟩
      pid := pid }
    let sc : Scope := ⟨pid, [⟨kV, true⟩, ⟨kU, true⟩, ⟨kS, true⟩, ⟨kD, true⟩, ⟨kM, false⟩, ⟨splTokenProgId, false⟩], []⟩
    let post := (pdaSplHandler.model x 10 c.acctOrEmpty).commit sc c
    pdaSplHandler.eval x 10 = .ok ((100, 200, 40), 40, [(0, 140)], [(0, 240)]) ∧
    (post kV).map (fun a => byteArrayRead a.data 0) = some 140 ∧
    (post kU).map (fun a => byteArrayRead a.data 0) = some 240 ∧
    (post kS).map (fun a => a.splAmount) = some 460 ∧
    (post kD).map (fun a => a.splAmount) = some 90 ∧
    post kM = c.accts kM := by
  exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiEffect."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiEffectTest."

end LeanSVM.Verify.DslCpiEffectTest
