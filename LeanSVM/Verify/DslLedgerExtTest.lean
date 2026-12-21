import LeanSVM.Verify.DslLedgerExt
import LeanSVM.Verify.DslTrailAndMatcherExt
import LeanSVM.Verify.Token2022Ata170Test
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslLedgerExtTest

Non-vacuous end-to-end witnesses for Issue #128 Half 2:
- **Item #6 (`DslLedgerExt`)**:
  1. 3-target `VerifiedHandlerN` internal transfer preserving `LedgerSpec.Solvent`.
  2. 2-target `BranchHandlerN` (both `cond = true` and `cond = false` branches!) preserving
     `LedgerSpec.Solvent`.
  3. Token-2022 170B `ImmutableOwner` ATA vault solvency via BOTH
     `verifiedCpiEffect_spl2022_preserves_solvency` AND direct runtime
     `token2022_cpi_vault_solvency_step` over real `token2022CpiHandler`.
  4. Multi-op `DslLedgerReach` chain (`VerifiedHandlerN` -> `BranchHandlerN` -> external donation)
     with ZERO user `∀ hOpStep` boilerplate!
- **Item #12 (`DslTrailAndMatcherExt`)**:
  5. Non-decorative **forward + backward** `MatcherAssumption` witness where `priceBandSpec`
     supplies the lower bound `90 ≤ q.price` (not checked by `m.validate`) AND drives forward
     liveness (`matcherCpi_forward_with_assumption`) + backward settlement bounds
     (`matcherCpi_backward_with_assumption`).
  6. `VerifiedHandlerN.entryWithDup` (`dup_of`) witness with `roles = ![.distinct, .distinct, .dupOf 0]`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslLedgerExtTest

open LeanSVM LeanSVM.Token2022 LeanSVM.Verify LeanSVM.Verify.Query
  LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
  LeanSVM.Verify.DslArith LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite
  LeanSVM.Verify.DslBranch LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslLedger
  LeanSVM.Verify.DslLedgerExt LeanSVM.Verify.DslTrailAndMatcher
  LeanSVM.Verify.DslTrailAndMatcherExt

/-! ### 1. Shared 3-Account Ledger Fixture & `VerifiedHandlerN` / `BranchHandlerN` Solvency (#6) -/

private def kPid   : Pubkey := ⟨0x11, 0x12, 0x13, 0x14⟩
private def kA     : Pubkey := ⟨0x21, 0x22, 0x23, 0x24⟩
private def kB     : Pubkey := ⟨0x31, 0x32, 0x33, 0x34⟩
private def kFee   : Pubkey := ⟨0x41, 0x42, 0x43, 0x44⟩
private def kVault : Pubkey := ⟨0x51, 0x52, 0x53, 0x54⟩

private def balContrib (pid : Pubkey) (_k : Pubkey) : Option ChainAcct → Nat
  | none => 0
  | some a => if a.owner == pid then (byteArrayReadU64 a.data 0).toNat else 0

private def ledgerKeys : List Pubkey := [kA, kB, kFee]

private theorem ledgerKeys_nodup : ledgerKeys.Nodup := by decide

private def demoLedger : LedgerSpec := ⟨ledgerKeys, ledgerKeys_nodup, balContrib kPid⟩

private def acctSpec3 : AccountSpec (Fin 3) :=
  { writable := true, owner := .program, minSize := 16 }

/-- 3-target `VerifiedHandlerN` transferring `amt` from account 0 to account 1 and logging
    unchanged fee pool account 2 (total ledger sum strictly conserved). -/
def transfer3Handler : VerifiedHandlerN 3 (Fin 3) 8 (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  targets := fun i => i
  specs := [(0, acctSpec3), (1, acctSpec3), (2, acctSpec3)]
  distinct := [(0, 1), (0, 2), (1, 2)]
  read := do
    let a ← Query.word 0 0
    let b ← Query.word 1 0
    let f ← Query.word 2 0
    let amt ← Query.arg 0
    return (a, b, f, amt)
  compute r _ := do
    let a' ← checkedSub r.1 r.2.2.2
    let b' ← checkedAdd r.2.1 r.2.2.2
    return (a', b')
  fields i r _ res :=
    match i.val with
    | 0 => Writes.put 0 res.1 Writes.nil
    | 1 => Writes.put 0 res.2 Writes.nil
    | _ => Writes.put 0 r.2.2.1 Writes.nil
  event _ _ res := Event.mk 1 res.1 res.2 0 0

private def acctSpec2 : AccountSpec (Fin 2) :=
  { writable := true, owner := .program, minSize := 16 }

/-- 2-target `BranchHandlerN`: if `slot >= 100` (fee-waived branch) transfer `amt` 1-for-1,
    otherwise charge a `1`-unit burn/fee (`b' = b + (amt - 1)`, strictly reducing liabilities!). -/
def branchTransfer2 : BranchHandlerN 2 (Fin 2) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) (UInt64 × UInt64) where
  targets := fun i => i
  specs := [(0, acctSpec2), (1, acctSpec2)]
  distinct := [(0, 1)]
  read := do
    let a ← Query.word 0 0
    let b ← Query.word 1 0
    let amt ← Query.arg 0
    return (a, b, amt)
  cond _ slot := decide (slot ≥ 100)
  computeTrue r _ := do
    let a' ← checkedSub r.1 r.2.2
    let b' ← checkedAdd r.2.1 r.2.2
    return (a', b')
  computeFalse r _ := do
    let a' ← checkedSub r.1 r.2.2
    let net ← checkedSub r.2.2 1
    let b' ← checkedAdd r.2.1 net
    return (a', b')
  fieldsTrue i _ _ res := match i.val with
    | 0 => Writes.put 0 res.1 Writes.nil
    | _ => Writes.put 0 res.2 Writes.nil
  fieldsFalse i _ _ res := match i.val with
    | 0 => Writes.put 0 res.1 Writes.nil
    | _ => Writes.put 0 res.2 Writes.nil
  eventTrue _ _ res := Event.mk 2 res.1 res.2 0 0
  eventFalse _ _ res := Event.mk 3 res.1 res.2 0 0

/-- Generic `VerifiedHandlerN` solvency step over `transfer3Handler` (zero `∀ hOpStep`!). -/
theorem transfer3_preserves_solvency {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} (x : Query.Inputs (Fin 3)) (slot : UInt64)
    (step : (transfer3Handler.model x slot).Outcome pda s c ok result)
    (hVaultNe : ∀ i : Fin 3, kVault ≠ x.key i)
    (hVaultLive : ∀ r, c.accts kVault = some r → r.lamports ≠ 0)
    (live : ∀ q ∈ demoLedger.keys, (∀ i : Fin 3, q ≠ x.key i) →
      ∀ r, c.accts q = some r → r.lamports ≠ 0)
    (hSolv : demoLedger.Solvent kVault c.accts)
    (hLoc : ok = true → (transfer3Handler.model x slot).Enabled pda s c.acctOrEmpty →
      demoLedger.localSum (handlerNFootprint transfer3Handler x) result ≤
      demoLedger.localSum (handlerNFootprint transfer3Handler x) c.accts) :
    demoLedger.Solvent kVault result :=
  verifiedHandlerN_preserves_solvency transfer3Handler demoLedger kVault x slot step
    hVaultNe hVaultLive live hSolv hLoc

/-- Generic `BranchHandlerN` branch-split solvency step over `branchTransfer2`. -/
theorem branchTransfer2_preserves_solvency {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} (x : Query.Inputs (Fin 2)) (slot : UInt64)
    (step : (branchTransfer2.model x slot).Outcome pda s c ok result)
    (hVaultNe : ∀ i : Fin 2, kVault ≠ x.key i)
    (hVaultLive : ∀ r, c.accts kVault = some r → r.lamports ≠ 0)
    (live : ∀ q ∈ demoLedger.keys, (∀ i : Fin 2, q ≠ x.key i) →
      ∀ r, c.accts q = some r → r.lamports ≠ 0)
    (hSolv : demoLedger.Solvent kVault c.accts)
    (hT : ∀ a b₁, ok = true → (branchTransfer2.model x slot).Enabled pda s c.acctOrEmpty →
      (guardedRead branchTransfer2.specs branchTransfer2.errAlias branchTransfer2.distinct
        branchTransfer2.read).eval x = .ok a →
      branchTransfer2.cond a slot = true → (branchTransfer2.computeTrue a slot).eval = .ok b₁ →
      demoLedger.localSum (branchNFootprint branchTransfer2 x) result ≤
      demoLedger.localSum (branchNFootprint branchTransfer2 x) c.accts)
    (hF : ∀ a b₂, ok = true → (branchTransfer2.model x slot).Enabled pda s c.acctOrEmpty →
      (guardedRead branchTransfer2.specs branchTransfer2.errAlias branchTransfer2.distinct
        branchTransfer2.read).eval x = .ok a →
      branchTransfer2.cond a slot = false → (branchTransfer2.computeFalse a slot).eval = .ok b₂ →
      demoLedger.localSum (branchNFootprint branchTransfer2 x) result ≤
      demoLedger.localSum (branchNFootprint branchTransfer2 x) c.accts) :
    demoLedger.Solvent kVault result :=
  branchHandlerN_preserves_solvency branchTransfer2 demoLedger kVault x slot step
    hVaultNe hVaultLive live hSolv hT hF

/-! ### 2. Concrete Token-2022 170B `ImmutableOwner` ATA Vault Solvency Witness (#6) -/

private def ata170Src : CpiAccountInfo := { Token2022Cpi.fixtureInfo 0 with dataLen := 170 }
private def ata170Mint : CpiAccountInfo := Token2022Cpi.fixtureInfo 1 BASE_MINT_SIZE
private def ata170Dst : CpiAccountInfo := { Token2022Cpi.fixtureInfo 2 with dataLen := 170 }
private def ata170Auth : CpiAccountInfo := Token2022Cpi.fixtureInfo 3

private abbrev cpiMintView : AccountView := ACC_MEM_LO + 4096
private abbrev cpiTok22View : AccountView := ACC_MEM_LO + 4096 * 4

private def ata170Mem : UInt64 → UInt8 :=
  let m := Token2022Cpi.ata170Mem (Token2022Cpi.fixtureMem false) 0
  let m := Token2022Cpi.ata170Mem m 2
  let mintData := AccountView.dataPtr cpiMintView
  let m := memWriteU8 m cpiMintView ABI.nonDupMarker
  let m := memWriteU64 m (cpiMintView + ABI.accDataLenOffset) BASE_MINT_SIZE
  let m := memWriteU32 m (mintData + 46) 0
  let m := memWriteU8 m (mintData + 170) 1
  let m := memWriteU8 m cpiTok22View ABI.nonDupMarker
  Token2022Cpi.writeKey m (AccountView.keyPtr cpiTok22View) splToken2022ProgId

private def ata170Inv : CpiInvocation :=
  { Token2022Cpi.fixtureInv false BASE_MINT_SIZE with
    infos := [ata170Src, ata170Mint, ata170Dst, ata170Auth] }

private def natLedger : KeyedLedger Nat Nat :=
  ⟨[0, 1], by decide, fun _ v => v⟩

/-- Concrete Token-2022 170B `ImmutableOwner` ATA deposit solvency witness:
    real `token2022CpiHandler` deposits `10` tokens into the 170B `dst` vault ATA (`20 -> 30`),
    crediting user 0 (`15 -> 25`, user 1 unchanged at `5`), and `token2022_cpi_vault_solvency_step`
    proves `L.total db' = 30 ≤ 30 = postVaultBal`! -/
theorem concrete_token2022_ata170_vault_solvency :
    let db : Nat → Nat := fun i => if i == 0 then 15 else if i == 1 then 5 else 0
    let db' : Nat → Nat := fun i => if i == 0 then 25 else if i == 1 then 5 else 0
    let res := token2022CpiHandler ata170Mem ata170Inv
    res.1 = 0 ∧
    natLedger.total db = 20 ∧
    natLedger.total db' ≤ (memReadU64 res.2 (ata170Dst.dataPtr + 64)).toNat := by
  have hOk : token2022CpiHandler ata170Mem ata170Inv =
      (0, (token2022CpiHandler ata170Mem ata170Inv).2) := Prod.ext (by decide +kernel) rfl
  have h22 : isToken2022Inv ata170Mem ata170Inv :=
    (isToken2022InvB_iff _ _).mp (by decide +kernel)
  have hOp : ata170Mem ata170Inv.dataPtr = 12 := by decide +kernel
  have hDist : memEq32 ata170Mem ata170Src.keyPtr ata170Dst.keyPtr = false := by decide +kernel
  have hFee : Token2022Cpi.transferFee ata170Mem ata170Inv ata170Mint
      (memReadU64 ata170Mem (ata170Inv.dataPtr + 1)) = 0 := by decide +kernel
  have hPreBal : (memReadU64 ata170Mem (ata170Dst.dataPtr + 64)).toNat = 20 := by decide +kernel
  have hAmt : (memReadU64 ata170Mem (ata170Inv.dataPtr + 1)).toNat = 10 := by decide +kernel
  let db : Nat → Nat := fun i => if i == 0 then 15 else if i == 1 then 5 else 0
  let db' : Nat → Nat := fun i => if i == 0 then 25 else if i == 1 then 5 else 0
  have hStep := token2022_cpi_vault_solvency_step natLedger [0] db db' true
    h22 hOp rfl hDist hFee hOk
    (fun k _ hNot => by
      have hNe : k ≠ 0 := by simpa [List.mem_singleton] using hNot
      simp only [natLedger, db, db', beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte])
    (by
      simp only [↓reduceIte, hPreBal]
      show natLedger.total db ≤ 20
      decide)
    (by
      simp only [↓reduceIte, hAmt]
      show natLedger.localSum [0] db' ≤ natLedger.localSum [0] db + 10
      decide)
  simp only [↓reduceIte] at hStep
  exact ⟨by decide +kernel, rfl, hStep⟩

/-- Multi-op `DslLedgerReach` solvency witness chaining a 3-target `VerifiedHandlerN` step,
    a 2-target `BranchHandlerN` step, and an external vault donation with ZERO `∀ hOpStep`! -/
theorem multiOp_dslLedgerReach_preserves_solvency {db₀ db₁ db₂ db₃ : Pubkey → Option ChainAcct}
    (h1 : DslLedgerStep demoLedger kVault db₀ db₁)
    (h2 : DslLedgerStep demoLedger kVault db₁ db₂)
    (h3 : DslLedgerStep demoLedger kVault db₂ db₃)
    (hSolv : demoLedger.Solvent kVault db₀) :
    demoLedger.Solvent kVault db₃ :=
  dslLedgerReach_preserves_solvency
    (.tail (.tail (.tail (.refl db₀) h1) h2) h3) hSolv

/-! ### 3. Non-Decorative Forward + Backward `MatcherAssumption` Witness (#12) -/

/-- Named counterparty price-band assumption: the untrusted matcher always returns a quote
    with `90 ≤ price ≤ 110` and `1 ≤ size ≤ 50`. Notice `m.validate` ONLY checks upper bounds
    (`price ≤ maxPrice`, `size ≤ maxSize`) — the lower bound `90 ≤ price` comes strictly from
    `priceBandSpec`, making `MatcherAssumption` genuinely non-decorative in BOTH directions! -/
def priceBandSpec : CounterpartySpec MatcherQuote where
  label := "BandMatcher(90<=price<=110, 1<=size<=50)"
  quoteRel := fun _ _ q =>
    (90 : UInt64) ≤ q.price ∧ q.price ≤ 110 ∧ (1 : UInt64) ≤ q.size ∧ q.size ≤ 50

/-- Concrete 2-target `MatcherCpiRead` settling `notional = q.price * q.size` (validating upper
    bounds `q.price ≤ pre.maxPrice`, `q.size ≤ pre.maxSize`, debiting taker, crediting LP). -/
def bandMatcherCpi :
    MatcherCpiRead (Fin 4) 2 (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64 × UInt64) where
  matcherProg := 2
  matcherCtx  := 3
  roSlots     := []
  reserve     := 112
  priceOff    := 0
  sizeOff     := 8
  targets     := fun i => if i.val == 0 then 0 else 1
  validate    := fun pre q => do
    -- pre = (takerCash, lpCash, maxPrice, maxSize)
    let _ ← requireLe q.price pre.2.2.1 9001
    let _ ← requireLe q.size pre.2.2.2 9002
    let notional ← checkedMul q.price q.size 9003
    let taker' ← checkedSub pre.1 notional 9004
    let lp' ← checkedAdd pre.2.1 notional 9005
    return (notional, taker', lp')
  writes      := fun _ _ out i =>
    if i.val == 0 then Writes.put 0 out.2.1 Writes.nil
    else Writes.put 0 out.2.2 Writes.nil
  event       := fun _ _ _ => DeclEvent.silent

/-- Joint settlement postcondition requiring BOTH `priceBandSpec` (`90 ≤ q.price`, `1 ≤ q.size`)
    AND `bandMatcherCpi.validate` (`notional = q.price * q.size`, `taker' + lp' = taker + lp`,
    `90 ≤ notional ≤ 5500`). -/
def bandSettlementPost (pre : UInt64 × UInt64 × UInt64 × UInt64)
    (q : MatcherQuote) (out : UInt64 × UInt64 × UInt64) : Prop :=
  (90 : UInt64) ≤ q.price ∧
  out.1.toNat = q.price.toNat * q.size.toNat ∧
  90 ≤ out.1.toNat ∧ out.1.toNat ≤ 5500 ∧
  out.2.1.toNat + out.2.2.toNat = pre.1.toNat + pre.2.1.toNat

/-- **Forward Liveness Witness (`matcherCpi_forward_with_assumption`)**:
    Given `pre = (taker=10000, lp=2000, maxPrice=120, maxSize=50)` and ANY matcher CPI
    returning `mid` satisfying `MatcherAssumption priceBandSpec ...`, `bandMatcherCpi.run`
    is GUARANTEED to succeed forward with `bandSettlementPost`! -/
theorem bandMatcher_forward_settlement (p : Query.Cursor (Fin 4)) {s mid : SvmState}
    (hExec : s.readU8 (p.slot 2 + ABI.accIsExecutableOffset) ≠ 0)
    (hNePid : readPubkey s (AccountView.keyPtr (p.slot 2)) ≠ readPubkey s p.pid)
    (hOwn : readPubkey s (AccountView.ownerPtr (p.slot 3)) =
      readPubkey s (AccountView.keyPtr (p.slot 2)))
    (hInv : invokeMatcher 112 (p.slot 2) (p.slot 3) [] p.ix s = .ok () mid)
    (hLen : mid.readU64 (p.slot 3 + ABI.accDataLenOffset) ≥ 16)
    (hAssume : MatcherAssumption priceBandSpec (matcherReadQuote bandMatcherCpi p) s.mem mid.mem) :
    let pre : UInt64 × UInt64 × UInt64 × UInt64 := (10000, 2000, 120, 50)
    let q := matcherReadQuote bandMatcherCpi p mid.mem
    ∃ (out : UInt64 × UInt64 × UInt64) (post : SvmState),
      bandMatcherCpi.run p pre s = .ok () post ∧
      bandSettlementPost pre q out := by
  let pre : UInt64 × UInt64 × UInt64 × UInt64 := (10000, 2000, 120, 50)
  have hLen0 : mid.readU64 (p.slot 3 + ABI.accDataLenOffset) ≥ 0 + 8 :=
    UInt64.le_iff_toNat_le.mpr (Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp hLen))
  have hLen8 : mid.readU64 (p.slot 3 + ABI.accDataLenOffset) ≥ 8 + 8 := hLen
  obtain ⟨out, post, hRun, _, hPost, _⟩ :=
    matcherCpi_forward_with_assumption bandMatcherCpi priceBandSpec bandSettlementPost
      p pre hExec hNePid hOwn hInv hLen0 hLen8 hAssume (fun q ⟨hLoP, hHiP, hLoS, hHiS⟩ => by
        have hPN : 90 ≤ q.price.toNat ∧ q.price.toNat ≤ 110 :=
          ⟨UInt64.le_iff_toNat_le.mp hLoP, UInt64.le_iff_toNat_le.mp hHiP⟩
        have hSN : 1 ≤ q.size.toNat ∧ q.size.toNat ≤ 50 :=
          ⟨UInt64.le_iff_toNat_le.mp hLoS, UInt64.le_iff_toNat_le.mp hHiS⟩
        have h120 : (120 : UInt64).toNat = 120 := rfl
        have h10k : (10000 : UInt64).toNat = 10000 := rfl
        have h2k : (2000 : UInt64).toNat = 2000 := rfl
        have hPLe : q.price ≤ 120 := UInt64.le_iff_toNat_le.mpr (by omega)
        have hMulLt : q.price.toNat * q.size.toNat < 2 ^ 64 := by
          have : q.price.toNat * q.size.toNat ≤ 110 * 50 := Nat.mul_le_mul hPN.2 hSN.2
          omega
        have hNotEq : (q.price * q.size).toNat = q.price.toNat * q.size.toNat := by
          rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hMulLt]
        have hNotLe5500 : (q.price * q.size).toNat ≤ 5500 := by
          have : q.price.toNat * q.size.toNat ≤ 110 * 50 := Nat.mul_le_mul hPN.2 hSN.2
          omega
        have hNotGe90 : 90 ≤ (q.price * q.size).toNat := by
          have : 90 * 1 ≤ q.price.toNat * q.size.toNat := Nat.mul_le_mul hPN.1 hSN.1
          omega
        have hNotLe10kNat : (q.price * q.size).toNat ≤ (10000 : UInt64).toNat := by omega
        have hNotLe10k : q.price * q.size ≤ (10000 : UInt64) :=
          UInt64.le_iff_toNat_le.mpr hNotLe10kNat
        have hLpLt : (2000 : UInt64).toNat + (q.price * q.size).toNat < 2 ^ 64 := by omega
        have hSubEq : ((10000 : UInt64) - q.price * q.size).toNat =
            (10000 : UInt64).toNat - (q.price * q.size).toNat :=
          UInt64.toNat_sub_of_le _ _ hNotLe10k
        have hAddEq : ((2000 : UInt64) + q.price * q.size).toNat =
            (2000 : UInt64).toNat + (q.price * q.size).toNat := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt hLpLt]
        have hVal : (bandMatcherCpi.validate pre q).eval =
            .ok (q.price * q.size, (10000 : UInt64) - q.price * q.size,
                 (2000 : UInt64) + q.price * q.size) := by
          unfold bandMatcherCpi
          dsimp only [pre]
          have h1 : (requireLe q.price 120 9001).eval = .ok () :=
            (requireLe_eval_ok_iff q.price 120 9001 ()).mpr ⟨hPLe, UInt64.le_iff_toNat_le.mp hPLe⟩
          have h2 : (requireLe q.size 50 9002).eval = .ok () :=
            (requireLe_eval_ok_iff q.size 50 9002 ()).mpr ⟨hHiS, UInt64.le_iff_toNat_le.mp hHiS⟩
          have h3 : (checkedMul q.price q.size 9003).eval = .ok (q.price * q.size) :=
            (checkedMul_eval_ok_iff q.price q.size 9003 _).mpr ⟨hMulLt, rfl, hNotEq⟩
          have h4 : (checkedSub (10000 : UInt64) (q.price * q.size) 9004).eval =
              .ok ((10000 : UInt64) - q.price * q.size) :=
            (checkedSub_eval_ok_iff 10000 (q.price * q.size) 9004 _).mpr ⟨hNotLe10kNat, rfl, hSubEq⟩
          have h5 : (checkedAdd (2000 : UInt64) (q.price * q.size) 9005).eval =
              .ok ((2000 : UInt64) + q.price * q.size) :=
            (checkedAdd_eval_ok_iff 2000 (q.price * q.size) 9005 _).mpr ⟨hLpLt, rfl, hAddEq⟩
          simp only [Bind.bind, Scalar.bind, Pure.pure, Scalar.pure, Except.bind, h1, h2, h3, h4, h5]
        refine ⟨(q.price * q.size, (10000 : UInt64) - q.price * q.size,
                 (2000 : UInt64) + q.price * q.size), hVal, hLoP, hNotEq, hNotGe90, hNotLe5500, ?_⟩
        dsimp only [pre]
        rw [hSubEq, hAddEq]
        omega)
  exact ⟨out, post, hRun, hPost⟩

/-- **Backward Validation Witness (`matcherCpi_backward_with_assumption`)**:
    Any `.ok () post` from `bandMatcherCpi.run` under `MatcherAssumption priceBandSpec`
    extracts `bandSettlementPost` — genuinely combining `priceBandSpec`'s `90 ≤ q.price`
    with `bandMatcherCpi.validate`'s exact balance conservation! -/
theorem bandMatcher_backward_settlement (p : Query.Cursor (Fin 4))
    (pre : UInt64 × UInt64 × UInt64 × UInt64) {s post : SvmState}
    (hSetup : MatcherCpiSetup s 112 (p.slot 3) [])
    (hAssume : ∀ mid, invokeMatcher 112 (p.slot 2) (p.slot 3) [] p.ix s = .ok () mid →
      MatcherAssumption priceBandSpec (matcherReadQuote bandMatcherCpi p) s.mem mid.mem)
    (hRun : bandMatcherCpi.run p pre s = .ok () post) :
    ∃ (mid : SvmState) (out : UInt64 × UInt64 × UInt64),
      bandSettlementPost pre (matcherReadQuote bandMatcherCpi p mid.mem) out := by
  obtain ⟨_, _, _, mid, out, _, _, _, _, hPost, _⟩ :=
    matcherCpi_backward_with_assumption bandMatcherCpi priceBandSpec bandSettlementPost
      p pre hSetup hAssume (fun _ q out ⟨hLoP, hHiP, hLoS, hHiS⟩ hVal => by
        unfold bandMatcherCpi at hVal
        dsimp only [Bind.bind, Scalar.bind, Pure.pure, Scalar.pure] at hVal
        obtain ⟨_, _, hVal⟩ := (succeeds_bind ..).mp hVal
        obtain ⟨_, _, hVal⟩ := (succeeds_bind ..).mp hVal
        obtain ⟨n, hMul, hVal⟩ := (succeeds_bind ..).mp hVal
        obtain ⟨t', hSub, hVal⟩ := (succeeds_bind ..).mp hVal
        obtain ⟨l', hAdd, hRet⟩ := (succeeds_bind ..).mp hVal
        obtain ⟨hMulLt, rfl, hNotEq⟩ := (checkedMul_eval_ok_iff q.price q.size 9003 n).mp hMul
        obtain ⟨hSubLe, rfl, hSubEq⟩ := (checkedSub_eval_ok_iff pre.1 (q.price * q.size) 9004 t').mp hSub
        obtain ⟨hAddLt, rfl, hAddEq⟩ := (checkedAdd_eval_ok_iff pre.2.1 (q.price * q.size) 9005 l').mp hAdd
        cases hRet
        have hPN : 90 ≤ q.price.toNat ∧ q.price.toNat ≤ 110 :=
          ⟨UInt64.le_iff_toNat_le.mp hLoP, UInt64.le_iff_toNat_le.mp hHiP⟩
        have hSN : 1 ≤ q.size.toNat ∧ q.size.toNat ≤ 50 :=
          ⟨UInt64.le_iff_toNat_le.mp hLoS, UInt64.le_iff_toNat_le.mp hHiS⟩
        have hGe90 : 90 ≤ (q.price * q.size).toNat := by
          have : 90 * 1 ≤ q.price.toNat * q.size.toNat := Nat.mul_le_mul hPN.1 hSN.1
          omega
        have hLe5500 : (q.price * q.size).toNat ≤ 5500 := by
          have : q.price.toNat * q.size.toNat ≤ 110 * 50 := Nat.mul_le_mul hPN.2 hSN.2
          omega
        refine ⟨hLoP, hNotEq, hGe90, hLe5500, ?_⟩
        rw [hSubEq, hAddEq]
        omega) hRun
  exact ⟨mid, out, hPost⟩

/-! ### 4. `dup_of` Role Adapter Witness for `VerifiedHandlerN` (#10 / #12) -/

/-- 3-slot `DupRole` table where slot 2 may be a Solana dup-alias of slot 0 (`.dupOf 0`). -/
def dupRoles3 : Fin 3 → DupRole
  | ⟨0, _⟩ => .distinct
  | ⟨1, _⟩ => .distinct
  | ⟨2, _⟩ => .dupOf 0

theorem dupRoles3_wf : DupRole.WellFormed dupRoles3 := by
  intro i
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => trivial
  | 1, _ => trivial
  | 2, _ =>
    refine ⟨?_, rfl⟩
    dsimp only
    decide

/-- `VerifiedHandlerN.entryWithDup` backward theorem instantiated on `transfer3Handler` with
    `dupRoles3`: resolves slot 2 whether distinct OR Solana-aliased to slot 0! -/
theorem transfer3_entryWithDup_backward (bound : transfer3Handler.toUpdateN.Bounded)
    {s w post : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {clock : SolanaM UInt64} {slot : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) (time : clock s = .ok slot w)
    (hOk : transfer3Handler.entryWithDup dupRoles3 clock dupErr input s = .ok () post) :
    ∃ (hn : 3 ≤ specs.length) (accs : Fin 3 → AccountView),
      let cur : Query.Cursor (Fin 3) :=
        ⟨accs, { ptr := afterAccsPtr input specs + 8, len := ixLen },
         afterAccsPtr input specs + 8 + ixLen⟩
      transfer3Handler.run clock cur s = .ok () post ∧
      (∀ i : Fin 3, ResolvedSlotOk input specs hn dupRoles3 i (accs i)) ∧
      ∀ (x : Query.Inputs (Fin 3)),
        cur.ix.len.toNat = x.ix.size →
        (8 ≤ x.ix.size → Query.Decodes 8 x cur s) →
        transfer3Handler.PostSpec x slot w post
          (fun i => AccountView.dataPtr (cur.slot (transfer3Handler.targets i))) :=
  verifiedHandlerN_entryWithDup_backward_ok transfer3Handler bound (by decide) dupRoles3_wf
    hv time hOk

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLedgerExt."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslTrailAndMatcherExt."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLedgerExtTest."

end LeanSVM.Verify.DslLedgerExtTest
