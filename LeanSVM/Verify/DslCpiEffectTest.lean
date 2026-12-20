import LeanSVM.Verify.DslCpiEffect
import LeanSVM.Verify.DslLoop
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

private def matcherSpec
    (invokeFn : AccountView → (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → Query.Cursor Slot6 → SolanaM Unit)
    (postRel : Query.Inputs Slot6 → (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → SvmState → SvmState → Prop) :
    CalleePostSpec Slot6 (UInt64 × UInt64 × UInt64) UInt64 where
  programId := matcherProgId
  invoke := invokeFn
  childScope := fun x => ⟨x.key sProg, [⟨x.key sDst, true⟩], [x.key sVault]⟩
  body := fun _ x _ _ amt => Contract.words (x.key sDst) [(0, amt)]
  Post := postRel

private def matcherHandler
    (invokeFn : AccountView → (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → Query.Cursor Slot6 → SolanaM Unit)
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
    (invokeFn : AccountView → (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → Query.Cursor Slot6 → SolanaM Unit)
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
    (invokeFn : AccountView → (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → Query.Cursor Slot6 → SolanaM Unit)
    (postRel : Query.Inputs Slot6 → (UInt64 × UInt64 × UInt64) → UInt64 → UInt64 → SvmState → SvmState → Prop)
    {x : Query.Inputs Slot6} {cur : Query.Cursor Slot6} {s w post : SvmState}
    {clock : SolanaM UInt64} {slot : UInt64} (packet : cur.ix.len.toNat = x.ix.size)
    (reads : 8 ≤ x.ix.size → Query.Decodes 8 x cur s) (time : clock s = .ok slot w)
    (hPremise : ∀ a b mid, invokeFn (cur.slot sProg) a slot b cur mid = .ok () post → postRel x a slot b mid post)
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

/-- Concrete succeeding `.calleeCall` witness via real `CpiInvokeAuto.invokeSigned` targeting the pinned
    `progAcc` (`cur.slot sProg`): verifies `matcherCpiHandler` checks `inv.progKeyPtr = matcherProgId`,
    writes `amt = 77` to `sDst`, records 1 CPI trace entry, and leaves `sMint` untouched. -/
private def demoCur : Query.Cursor Slot6 where
  slot := fun i => ACC_MEM_LO + UInt64.ofNat (i.val + 1) * 0x1000
  ix   := ⟨ACC_MEM_LO + 0x9000, 8⟩
  pid  := ACC_MEM_LO + 0xA000

private def concreteMatcherInvoke (progAcc : AccountView) (_a : UInt64 × UInt64 × UInt64)
    (_slot : UInt64) (_amt : UInt64) (cur : Query.Cursor Slot6) : SolanaM Unit :=
  CpiInvokeAuto.invokeSigned 184 progAcc cur.ix [(cur.slot sDst, 1, 0)] [cur.slot sDst] 0 0

private def matcherCpiHandler : VerifyCpiHandler := fun mem inv =>
  let progOk := memReadU64 mem inv.progKeyPtr == matcherProgId.w0 &&
    memReadU64 mem (inv.progKeyPtr + 8) == matcherProgId.w1 &&
    memReadU64 mem (inv.progKeyPtr + 16) == matcherProgId.w2 &&
    memReadU64 mem (inv.progKeyPtr + 24) == matcherProgId.w3
  if !progOk || inv.dataLen < 8 then (1, mem)
  else match inv.infos with
    | acc :: _ => (0, memWriteU64 mem acc.dataPtr (memReadU64 mem inv.dataPtr))
    | [] => (1, mem)

private def mkSlotBytes (isSig isWr : UInt8) (key owner : Pubkey) (lam : UInt64) (data : ByteArray) : ByteArray :=
  let kB := (pubkeyToBytes key).toArray
  let oB := (pubkeyToBytes owner).toArray
  let lB := (u64ToLeBytes lam).toArray
  let sB := (u64ToLeBytes (UInt64.ofNat data.size)).toArray
  ⟨Array.ofFn fun i : Fin (88 + data.size) =>
    if i.val == 0 then 0xFF
    else if i.val == 1 then isSig
    else if i.val == 2 then isWr
    else if i.val < 8 then 0
    else if i.val < 40 then kB.getD (i.val - 8) 0
    else if i.val < 72 then oB.getD (i.val - 40) 0
    else if i.val < 80 then lB.getD (i.val - 72) 0
    else if i.val < 88 then sB.getD (i.val - 80) 0
    else byteArrayRead data (i.val - 88)⟩

private def flatSlotMem6 (slots : Slot6 → ByteArray) (ixBytes pidBytes : ByteArray) (addr : UInt64) : UInt8 :=
  if addr < ACC_MEM_LO then 0
  else
    let rel := (addr - ACC_MEM_LO).toNat
    let page := rel / 0x1000
    let off := rel % 0x1000
    if h : 1 ≤ page ∧ page ≤ 6 then byteArrayRead (slots ⟨page - 1, by omega⟩) off
    else if page == 9 then byteArrayRead ixBytes off
    else if page == 10 then byteArrayRead pidBytes off
    else 0

private def demoCalleeState : SvmState :=
  let kDst : Pubkey := ⟨5, 5, 5, 5⟩
  let slots : Slot6 → ByteArray := fun i =>
    if i == sDst then mkSlotBytes 0 1 kDst matcherProgId 2000 ⟨Array.replicate 16 0⟩
    else if i == sProg then mkSlotBytes 0 0 matcherProgId systemProgId 1 ByteArray.empty
    else ByteArray.empty
  let priv : Ptr → Option (Bool × Bool) := fun p =>
    if p == demoCur.slot sDst + ABI.accLamportsOffset then some (false, true) else none
  { mem := flatSlotMem6 slots ⟨(u64ToLeBytes 77).toArray⟩ ByteArray.empty
    stackSp := STACK_MEM_HI
    cpiHandler := matcherCpiHandler
    callerSlotPrivileges := pinCpiCallerSlots priv }

theorem concrete_calleeCall_succeeds :
    let eff : CpiEffect Slot6 (UInt64 × UInt64 × UInt64) UInt64 :=
      .calleeCall sProg [sDst] (matcherSpec concreteMatcherInvoke (fun _ _ _ _ _ _ => True))
    match eff.toAfter (10, 20, 77) 5 77 demoCur demoCalleeState with
    | .ok () post =>
      post.readU64 (AccountView.dataPtr (demoCur.slot sDst)) = 77 ∧
      post.readU64 (AccountView.dataPtr (demoCur.slot sMint)) = 0 ∧
      post.cpiTrace.length = 1
    | .err _ _ => False := by
  dsimp only
  have hCheck : (match (CpiEffect.calleeCall sProg [sDst]
      (matcherSpec concreteMatcherInvoke (fun _ _ _ _ _ _ => True))).toAfter (10, 20, 77) 5 77 demoCur
      demoCalleeState with
    | .ok () p =>
      (p.readU64 (AccountView.dataPtr (demoCur.slot sDst)) == 77) &&
      (p.readU64 (AccountView.dataPtr (demoCur.slot sMint)) == 0) &&
      (p.cpiTrace.length == 1)
    | .err _ _ => false) = true := by decide +kernel
  cases hRun : (CpiEffect.calleeCall sProg [sDst]
      (matcherSpec concreteMatcherInvoke (fun _ _ _ _ _ _ => True))).toAfter (10, 20, 77) 5 77 demoCur
      demoCalleeState with
  | err _ _ =>
    rw [hRun] at hCheck
    exact Bool.noConfusion hCheck
  | ok u post =>
    cases u
    rw [hRun] at hCheck
    simp only [Bool.and_eq_true, beq_iff_eq] at hCheck
    exact ⟨hCheck.1.1, hCheck.1.2, hCheck.2⟩

/-- Valid initialized SPL Token v1 account layout: `mint` at `0..31`, `owner` at `32..63`,
    `amount` at `64..71`, and `state = 1` (Initialized) at `108`. -/
private def mkSplAcct (key mintKey ownerKey : Pubkey) (bal : UInt64) : ChainAcct :=
  let mB := (pubkeyToBytes mintKey).toArray
  let oB := (pubkeyToBytes ownerKey).toArray
  let aB := (u64ToLeBytes bal).toArray
  let arr := Array.ofFn fun i : Fin 165 =>
    if i.val < 32 then mB.getD i.val 0
    else if i.val < 64 then oB.getD (i.val - 32) 0
    else if i.val < 72 then aB.getD (i.val - 64) 0
    else if i.val == 108 then 1 else 0
  ⟨key, splTokenProgId, 2000, ⟨arr⟩, false⟩

private def mkMintAcct (key : Pubkey) (decimals : UInt8) : ChainAcct :=
  let arr := Array.ofFn fun i : Fin 82 =>
    if i.val == 44 then decimals else if i.val == 45 then 1 else 0
  ⟨key, splTokenProgId, 2000, ⟨arr⟩, false⟩

private def mkProgAcct (key pid : Pubkey) (v : UInt64) : ChainAcct :=
  ⟨key, pid, 2000, patch ⟨Array.replicate 16 0⟩ 0 (u64ToLeBytes v), false⟩

private def mkTestChain (entries : List ChainAcct) (slot : UInt64) : Chain where
  accts := fun k => entries.find? (fun a => a.key == k)
  slot := slot
  keysConsistent := by
    intro k a ha
    exact beq_iff_eq.mp (List.find?_some (p := fun x : ChainAcct => x.key == k) ha)

private def userSplHandler : VerifiedCpiEffectHandler Slot6 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first := sVault
  second := sUser
  specs := baseSpecs
  distinct := [(sVault, sUser)]
  read := baseRead
  compute := baseCompute
  fields₁ := baseFields₁
  fields₂ := baseFields₂
  effect := .splTransfer { pdaCall with auth := .signer sVault }

private def mkInfo (slot : AccountView) (dataLen : UInt64) (isSig isWr : Bool) : CpiAccountInfo where
  infoPtr     := slot
  keyPtr      := AccountView.keyPtr slot
  lamportsPtr := slot + ABI.accLamportsOffset
  dataLen     := dataLen
  dataPtr     := AccountView.dataPtr slot
  ownerPtr    := AccountView.ownerPtr slot
  isSigner    := isSig
  isWritable  := isWr

private def mkMetaBytes (entries : List (Ptr × UInt8 × UInt8)) : ByteArray :=
  entries.foldl (fun acc e =>
    ⟨acc.data ++ (u64ToLeBytes e.1 ++ [e.2.1, e.2.2, 0, 0, 0, 0, 0, 0]).toArray⟩) ByteArray.empty

/-- Direct O(1)-memory `defaultCpiHandler` SPL Token v1 `TransferChecked` (op 12) fixture:
    validates initialized 165B SPL token accounts (`mint = kM`, `owner = kV`, `state = 1`) +
    initialized 82B mint (`decimals = 6`, `isInit = 1`) through the real Agave-faithful `defaultCpiHandler`! -/
private def mkSplCpiFixture (pid kV kU kS kD kM : Pubkey) : (UInt64 → UInt8) × CpiInvocation :=
  let priv : Ptr → Option (Bool × Bool) := fun p =>
    if p == demoCur.slot sVault + ABI.accLamportsOffset then some (true, true)
    else if p == demoCur.slot sSrc + ABI.accLamportsOffset then some (false, true)
    else if p == demoCur.slot sDst + ABI.accLamportsOffset then some (false, true)
    else if p == demoCur.slot sMint + ABI.accLamportsOffset then some (false, false)
    else none
  let slots : Slot6 → ByteArray := fun i =>
    match i.val with
    | 0 => mkSlotBytes 1 1 kV pid 2000 (mkProgAcct kV pid 100).data
    | 1 => mkSlotBytes 0 1 kU pid 2000 (mkProgAcct kU pid 200).data
    | 2 => mkSlotBytes 0 1 kS splTokenProgId 2000 (mkSplAcct kS kM kV 500).data
    | 3 => mkSlotBytes 0 1 kD splTokenProgId 2000 (mkSplAcct kD kM kU 50).data
    | 4 => mkSlotBytes 0 0 kM splTokenProgId 2000 (mkMintAcct kM 6).data
    | _ => mkSlotBytes 0 0 splTokenProgId systemProgId 1 ByteArray.empty
  let metasBytes := mkMetaBytes
    [ (AccountView.keyPtr (demoCur.slot sSrc), 1, 0)
    , (AccountView.keyPtr (demoCur.slot sMint), 0, 0)
    , (AccountView.keyPtr (demoCur.slot sDst), 1, 0)
    , (AccountView.keyPtr (demoCur.slot sVault), 0, 1) ]
  let ixBytes : ByteArray := ⟨([12] ++ u64ToLeBytes 40 ++ [6]).toArray⟩
  let mem : UInt64 → UInt8 := fun addr =>
    if addr < ACC_MEM_LO then 0
    else
      let rel := (addr - ACC_MEM_LO).toNat
      let page := rel / 0x1000
      let off := rel % 0x1000
      if h : 1 ≤ page ∧ page ≤ 6 then byteArrayRead (slots ⟨page - 1, by omega⟩) off
      else if page == 7 then byteArrayRead metasBytes off
      else if page == 9 then byteArrayRead ixBytes off
      else 0
  let inv : CpiInvocation :=
    { progKeyPtr := AccountView.keyPtr (demoCur.slot sProg)
      metasPtr := ACC_MEM_LO + 0x7000
      metasLen := 4
      dataPtr := demoCur.ix.ptr
      dataLen := 10
      infos :=
        [ mkInfo (demoCur.slot sSrc) 165 false true
        , mkInfo (demoCur.slot sMint) 82 false false
        , mkInfo (demoCur.slot sDst) 165 false true
        , mkInfo (demoCur.slot sVault) 16 true true ]
      seedsPtr := 0
      seedsLen := 0
      callerProgramId := pubkeyToBytes pid
      callerSlotPrivileges := pinCpiCallerSlots priv }
  (mem, inv)

private def splDemoPid : Pubkey := ⟨1, 1, 1, 1⟩
private def splDemoKV  : Pubkey := ⟨2, 2, 2, 2⟩
private def splDemoKU  : Pubkey := ⟨3, 3, 3, 3⟩
private def splDemoKS  : Pubkey := ⟨4, 4, 4, 4⟩
private def splDemoKD  : Pubkey := ⟨5, 5, 5, 5⟩
private def splDemoKM  : Pubkey := ⟨6, 6, 6, 6⟩

private def splDemoChain : Chain :=
  mkTestChain
    [ mkProgAcct splDemoKV splDemoPid 100, mkProgAcct splDemoKU splDemoPid 200
    , mkSplAcct splDemoKS splDemoKM splDemoKV 500, mkSplAcct splDemoKD splDemoKM splDemoKU 50
    , mkMintAcct splDemoKM 6, ⟨splTokenProgId, systemProgId, 1, ByteArray.empty, true⟩ ] 10

private def splDemoMetas : List TxAccMeta :=
  [ ⟨splDemoKV, true⟩, ⟨splDemoKU, true⟩, ⟨splDemoKS, true⟩
  , ⟨splDemoKD, true⟩, ⟨splDemoKM, false⟩, ⟨splTokenProgId, false⟩ ]

private def splDemoInputs : Query.Inputs Slot6 where
  key := fun i => match i.val with
    | 0 => splDemoKV | 1 => splDemoKU | 2 => splDemoKS
    | 3 => splDemoKD | 4 => splDemoKM | _ => splTokenProgId
  acct := fun i => splDemoChain.acctOrEmpty (match i.val with
    | 0 => splDemoKV | 1 => splDemoKU | 2 => splDemoKS
    | 3 => splDemoKD | 4 => splDemoKM | _ => splTokenProgId)
  writable := fun i => i == sVault || i == sUser || i == sSrc || i == sDst
  signer := fun i => i == sVault
  ix := ⟨(u64ToLeBytes 40).toArray⟩
  pid := splDemoPid

private def splDemoCpiRes : UInt64 × (UInt64 → UInt8) :=
  let f := mkSplCpiFixture splDemoPid splDemoKV splDemoKU splDemoKS splDemoKD splDemoKM
  defaultCpiHandler f.1 f.2

/-- Concrete succeeding SPL transfer witnesses (model + REAL `defaultCpiHandler` execution):
    uses valid initialized SPL accounts with matching `mint = splDemoKM`, `owner = splDemoKV`, `state = 1`,
    and initialized 6-decimal mint, proving BOTH `pdaSplHandler` model commit AND real `defaultCpiHandler`
    `TransferChecked` (op 12) execution debiting `src: 500 → 460`, crediting `dst: 50 → 90`, and leaving
    `mint` untouched! -/
theorem concrete_pda_splTransfer_succeeds :
    let sc : Scope := ⟨splDemoPid, splDemoMetas, [splDemoKV]⟩
    let post := (pdaSplHandler.model splDemoInputs 10 splDemoChain.acctOrEmpty).commit sc splDemoChain
    pdaSplHandler.eval splDemoInputs 10 = .ok ((100, 200, 40), 40, [(0, 140)], [(0, 240)]) ∧
    (post splDemoKV).map (fun a => byteArrayRead a.data 0) = some 140 ∧
    (post splDemoKU).map (fun a => byteArrayRead a.data 0) = some 240 ∧
    (post splDemoKS).map (fun a => a.splAmount) = some 460 ∧
    (post splDemoKD).map (fun a => a.splAmount) = some 90 ∧
    post splDemoKM = splDemoChain.accts splDemoKM ∧
    splDemoCpiRes.1 = 0 ∧
    memReadU64 splDemoCpiRes.2 (AccountView.dataPtr (demoCur.slot sSrc) + 64) = 460 ∧
    memReadU64 splDemoCpiRes.2 (AccountView.dataPtr (demoCur.slot sDst) + 64) = 90 ∧
    splDemoCpiRes.2 (AccountView.dataPtr (demoCur.slot sMint) + 45) = 1 := by
  dsimp only
  have hSpl :
      ((splDemoCpiRes.1 == 0) &&
       (memReadU64 splDemoCpiRes.2 (AccountView.dataPtr (demoCur.slot sSrc) + 64) == 460) &&
       (memReadU64 splDemoCpiRes.2 (AccountView.dataPtr (demoCur.slot sDst) + 64) == 90) &&
       (splDemoCpiRes.2 (AccountView.dataPtr (demoCur.slot sMint) + 45) == 1)) = true := by decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq] at hSpl
  have hRo : metaIsWritable splDemoMetas splDemoKM = false := by decide +kernel
  have hMintKeep : (pdaSplHandler.model splDemoInputs 10 splDemoChain.acctOrEmpty).commit
      ⟨splDemoPid, splDemoMetas, [splDemoKV]⟩ splDemoChain splDemoKM = splDemoChain.accts splDemoKM := by
    simp only [Contract.commit, hRo, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    hMintKeep, hSpl.1.1.1, hSpl.1.1.2, hSpl.1.2, hSpl.2⟩
  have hEv : (match pdaSplHandler.eval splDemoInputs 10 with
      | .ok r => r == ((100, 200, 40), 40, [(0, 140)], [(0, 240)])
      | .error _ => false) = true := by decide +kernel
  cases hE : pdaSplHandler.eval splDemoInputs 10 with
  | error _ =>
    rw [hE] at hEv
    exact Bool.noConfusion hEv
  | ok r =>
    rw [hE] at hEv
    exact congrArg Except.ok (beq_iff_eq.mp hEv)

/-! ### 5. Generic Non-`Fin` Slot Index `ι` (`DepositSlot`) Tests for Classic SPL & Token-2022 -/

private inductive DepositSlot where
  | vault | user | src | dst | mint | tokProg
  deriving DecidableEq

private def depSpecs : List (DepositSlot × AccountSpec DepositSlot) :=
  [(.vault, { writable := true, owner := .program, minSize := 16 }),
   (.user,  { writable := true, owner := .program, minSize := 16 })]

private def depRead : Query DepositSlot 8 (UInt64 × UInt64 × UInt64) := do
  let v ← Query.word .vault 0
  let u ← Query.word .user 0
  let amt ← Query.arg 0
  return (v, u, amt)

private def depCall : SplTransferCall DepositSlot (UInt64 × UInt64 × UInt64) UInt64 where
  tokProg := .tokProg
  src := .src
  mint := .mint
  dst := .dst
  auth := .signer .user
  amount := fun _ amt => amt
  decimals := fun _ => 6

private def depClassicHandler :
    VerifiedCpiEffectHandler DepositSlot 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first := .vault
  second := .user
  specs := depSpecs
  distinct := [(.vault, .user)]
  read := depRead
  compute := baseCompute
  fields₁ := baseFields₁
  fields₂ := baseFields₂
  effect := .splTransfer depCall

private def depTok22Handler :
    VerifiedCpiEffectHandler DepositSlot 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first := .vault
  second := .user
  specs := depSpecs
  distinct := [(.vault, .user)]
  read := depRead
  compute := baseCompute
  fields₁ := baseFields₁
  fields₂ := baseFields₂
  effect := .splTransfer2022 depCall false

private theorem dep_bounded (h : VerifiedCpiEffectHandler DepositSlot 8 (UInt64 × UInt64 × UInt64) UInt64)
    (hSpecs : h.specs = depSpecs) (hRead : h.read = depRead) : h.toCpiUpdate2.Bounded := by
  apply h.bounded
  · rw [hSpecs]
    intro p hp
    simp only [depSpecs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · decide
    · decide
  · intro x _ hSat _
    rw [hSpecs] at hSat
    have hV := UInt64.le_iff_toNat_le.mp
      ((hSat (.vault, { writable := true, owner := .program, minSize := 16 }) List.mem_cons_self).minSize (by decide))
    have hU := UInt64.le_iff_toNat_le.mp
      ((hSat (.user, { writable := true, owner := .program, minSize := 16 })
        (List.mem_cons_of_mem _ List.mem_cons_self)).minSize (by decide))
    rw [hRead]
    refine ⟨Nat.le_trans (by decide) hV, fun _ _ =>
      ⟨Nat.le_trans (by decide) hU, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩

private theorem dep_safe (h : VerifiedCpiEffectHandler DepositSlot 8 (UInt64 × UInt64 × UInt64) UInt64)
    (hFirst : h.first = .vault) (hSecond : h.second = .user)
    (hSpecs : h.specs = depSpecs) (hDist : h.distinct = [(.vault, .user)])
    (hF1 : h.fields₁ = baseFields₁) (hF2 : h.fields₂ = baseFields₂) : h.toCpiUpdate2.Safe := by
  apply h.safe (spec₁ := { writable := true, owner := .program, minSize := 16 })
    (spec₂ := { writable := true, owner := .program, minSize := 16 })
  · rw [hFirst, hSecond, hDist]
    exact Or.inl List.mem_cons_self
  · rw [hFirst, hSpecs]
    exact List.mem_cons_self
  · rfl
  · rfl
  · rw [hSecond, hSpecs]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rfl
  · rfl
  · intro _ _ _ _ _ _ _ _ _
    rw [hF1, hF2]
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [baseFields₁, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      dsimp only
      decide
    · intro p hp
      simp only [baseFields₂, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      dsimp only
      decide

/-- Generic non-`Fin` (`DepositSlot`) classic SPL (`defaultCpiHandler`) commit theorem reuse. -/
theorem depClassic_commit_reuses_slots {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (idx : DepositSlot → Fin ms.length) {st w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (hMem : st.mem = b.sPre.mem) (hNd : ∀ j, b.nonDup (idx j) = true)
    (hNeSD : idx .src ≠ idx .dst) (hTokKey : b.key (idx .tokProg) = splTokenProgId)
    (hCleanSrc₁ : idx .src ≠ idx .vault) (hCleanSrc₂ : idx .src ≠ idx .user)
    (hCleanDst₁ : idx .dst ≠ idx .vault) (hCleanDst₂ : idx .dst ≠ idx .user)
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = defaultCpiHandler) (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : 376 ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbsent : CoversAbsentWritable b [idx .src, idx .dst, idx .vault, idx .user])
    (hLive₁ : (b.acct (idx .vault)).lamports ≠ 0) (hLive₂ : (b.acct (idx .user)).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (idx .src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (idx .dst).val + ABI.accLamportsOffset) ≠ 0)
    (hOk : depClassicHandler.run clock (Query.slotCursor b idx) st = .ok () post) :
    depClassicHandler.SplPostSpecSlots depCall b idx slot w post :=
  depClassicHandler.backward_spl_ok_defaultCpiHandler depCall rfl
    (dep_safe depClassicHandler rfl rfl rfl rfl rfl rfl) (dep_bounded depClassicHandler rfl rfl)
    b idx hMem hNd hNeSD hTokKey hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ time hHand hCaller hPriv
    hSpLo hSpHi hAbsent hLive₁ hLive₂ hLive hSrcLam hDstLam hOk

/-- Generic non-`Fin` (`DepositSlot`) dual classic SPL / Token-2022 (`token2022CpiHandler`) commit reuse. -/
theorem depTok22_commit_reuses_slots {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (idx : DepositSlot → Fin ms.length) {st w post : SvmState} {clock : SolanaM UInt64} {slot : UInt64}
    (hMem : st.mem = b.sPre.mem) (hNd : ∀ j, b.nonDup (idx j) = true)
    (hNeSD : idx .src ≠ idx .dst)
    (hTok : b.key (idx .tokProg) = splTokenProgId ∨ b.key (idx .tokProg) = splToken2022ProgId)
    (hCleanSrc₁ : idx .src ≠ idx .vault) (hCleanSrc₂ : idx .src ≠ idx .user)
    (hCleanDst₁ : idx .dst ≠ idx .vault) (hCleanDst₂ : idx .dst ≠ idx .user)
    (time : TxExecState (fun _ => False) clock st slot w)
    (hHand : w.cpiHandler = token2022CpiHandler) (hCaller : w.callerProgramId = pubkeyToBytes pid)
    (hPriv : w.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : 376 ≤ w.stackSp.toNat) (hSpHi : w.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAbsent : CoversAbsentWritable b [idx .src, idx .dst, idx .vault, idx .user])
    (hLive₁ : (b.acct (idx .vault)).lamports ≠ 0) (hLive₂ : (b.acct (idx .user)).lamports ≠ 0)
    (hLive : ∀ key, metaIsWritable ms key = true → ∀ a, c.accts key = some a → a.lamports ≠ 0)
    (hSrcLam : post.readU64 (b.slotPtr (idx .src).val + ABI.accLamportsOffset) ≠ 0)
    (hDstLam : post.readU64 (b.slotPtr (idx .dst).val + ABI.accLamportsOffset) ≠ 0)
    (hOk : depTok22Handler.run clock (Query.slotCursor b idx) st = .ok () post) :
    depTok22Handler.SplPostSpecSlots depCall b idx slot w post :=
  depTok22Handler.backward_spl2022_ok_token2022CpiHandler depCall false rfl
    (dep_safe depTok22Handler rfl rfl rfl rfl rfl rfl) (dep_bounded depTok22Handler rfl rfl)
    b idx hMem hNd hNeSD hTok hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ time hHand hCaller hPriv
    hSpLo hSpHi hAbsent hLive₁ hLive₂ hLive hSrcLam hDstLam hOk

/-! ### 6. Item #15: Read-Stage 8-Leg Loop Guard Inside `VerifiedCpiEffectHandler` (`withPreRead`) -/

private def legTable : DslLoop.SlotTable DepositSlot :=
  DslLoop.SlotTable.mk' .vault 16 16 8

/-- 8-leg freshness walk composed directly inside `read : Query DepositSlot 8 ...` before `compute`
    via `DslLoop.SlotTable.allSlotsPred` + `VerifiedCpiEffectHandler.withPreRead` (zero clock smuggling!). -/
private def legFreshPred (i : Fin legTable.count) : Query DepositSlot (8 : UInt64).toNat Bool := do
  let flag ← legTable.word i 0
  return flag != 0

private def legFreshGuard : Query DepositSlot (8 : UInt64).toNat Unit :=
  legTable.allSlotsPred legFreshPred Err.invalidAccountData

private def depSpecsWithLegs : List (DepositSlot × AccountSpec DepositSlot) :=
  [(.vault, { writable := true, owner := .program, minSize := 144 }),
   (.user,  { writable := true, owner := .program, minSize := 16 })]

private def depTok22WithLegs :
    VerifiedCpiEffectHandler DepositSlot 8 (UInt64 × UInt64 × UInt64) UInt64 :=
  { depTok22Handler with specs := depSpecsWithLegs }

private def depFreshHandler :
    VerifiedCpiEffectHandler DepositSlot 8 (UInt64 × UInt64 × UInt64) UInt64 :=
  depTok22WithLegs.withPreRead legFreshGuard

theorem depFreshHandler_eval_requires_all_8_legs (x : Query.Inputs DepositSlot) (slot : UInt64)
    (a : UInt64 × UInt64 × UInt64) (bVal : UInt64) (fs₁ fs₂ : Contract.Words)
    (hOk : (depTok22WithLegs.withPreRead legFreshGuard).eval x slot = .ok (a, bVal, fs₁, fs₂)) :
    legFreshGuard.eval x = .ok () ∧
    ∀ i : Fin 8, byteArrayReadU64 (x.acct .vault).data (legTable.fieldOff i.val 0).toNat ≠ 0 := by
  have hGuard : legFreshGuard.eval x = .ok () :=
    ((VerifiedCpiEffectHandler.withPreRead_eval_ok_iff legFreshGuard depTok22WithLegs x slot a bVal fs₁ fs₂).mp hOk).1
  refine ⟨hGuard, fun i => ?_⟩
  have hAll := (DslLoop.SlotTable.allSlotsPred_eval_ok_iff (t := legTable)
    (pred := legFreshPred) (err := Err.invalidAccountData)
    (p := fun j => byteArrayReadU64 (x.acct .vault).data (legTable.fieldOff j.val 0).toNat != 0)
    x (fun _ => rfl)).mp hGuard i
  exact bne_iff_ne.mp hAll

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiEffect."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCpiEffectTest."

end LeanSVM.Verify.DslCpiEffectTest
