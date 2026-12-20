import LeanSVM.Verify.DslLedger

/-!
# LeanSVM.Verify.DslLedgerTest

End-to-end verification tests for `LeanSVM.Verify.DslLedger` covering:
1. Core-like 5-bucket solvency (`C + I + R + S + F ≤ vault.splAmount`) across `VerifiedHandler`
   (1-target rebalance), `VerifiedHandler2` (2-target fee accrual), `VerifiedCpiHandler2`
   (SPL deposit & withdraw via `splAfter`), and multi-op `LeanSVM.Svm.Reach` lifting over
   declared `Svm.H` effects + foreign `OwnRule` + unsolicited vault donations.
2. Share-pool (Insurance / Vault) share-sum conservation (`VerifiedHandler2`) and NAV solvency
   (`VerifiedCpiHandler2` + `MultiOpLedger.chainTrace_preserves_solvency` over `ChainTrace`).
3. Hygiene & strict 3-axiom audit of both `LeanSVM.Verify.DslLedger.` and `LeanSVM.Verify.DslLedgerTest.`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslLedgerTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslLedger

/-! ### 1. Core-Like 5-Bucket Solvency + Capital/Lock Ledger -/

def MAGIC_MKT : UInt64 := 0x4D4B5431
def MAGIC_USR : UInt64 := 0x55535231

/-- 5-bucket per-account contribution: Market accounts contribute `I + R + F`, User accounts
    contribute `C + S`, foreign/uninitialized/SPL accounts contribute `0`. -/
def coreContrib (pid : Pubkey) (_k : Pubkey) : Option ChainAcct → Nat
  | none => 0
  | some a =>
    if a.owner != pid then 0
    else if byteArrayReadU64 a.data 0 == MAGIC_MKT then
      (byteArrayReadU64 a.data 8).toNat + (byteArrayReadU64 a.data 16).toNat +
        (byteArrayReadU64 a.data 24).toNat
    else if byteArrayReadU64 a.data 0 == MAGIC_USR then
      (byteArrayReadU64 a.data 8).toNat + (byteArrayReadU64 a.data 16).toNat
    else 0

def coreLedger (pid : Pubkey) (ks : List Pubkey) (hNd : ks.Nodup) : LedgerSpec :=
  ⟨ks, hNd, coreContrib pid⟩

private def usrSpec {n : Nat} : AccountSpec (Fin n) where
  writable := true
  owner    := .program
  minSize  := 24
  magic    := some (0, MAGIC_USR)

private def mktSpec {n : Nat} : AccountSpec (Fin n) where
  writable := true
  owner    := .program
  minSize  := 32
  magic    := some (0, MAGIC_MKT)

private def sigSpec {n : Nat} : AccountSpec (Fin n) where
  signer := true

/-- Op 1a (`VerifiedHandler`): 1-target Capital-to-Lock rebalance (`C' = C - amt`, `S' = S + amt`). -/
def rebalanceLock : VerifiedHandler (Fin 2) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  target   := 0
  specs    := [(0, usrSpec), (1, sigSpec)]
  distinct := [(0, 1)]
  read     := do
    let cap ← Query.word 0 8
    let lck ← Query.word 0 16
    let amt ← Query.arg 0
    return (cap, lck, amt)
  compute  := fun v _ => do
    let c' ← Scalar.sub v.1 v.2.2
    let s' ← Scalar.add v.2.1 v.2.2
    return (c', s')
  fields   := fun _ _ r => Writes.put 8 r.1 (Writes.put 16 r.2 Writes.nil)
  event    := fun _ _ r => ⟨1, r.1, r.2, 0, 0⟩

/-- Op 1b (`VerifiedHandler2`): 2-target Fee Accrual (`user.C -= amt`, `mkt.F += amt`). -/
def accrueFee : VerifiedHandler2 (Fin 3) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  first    := 0
  second   := 1
  specs    := [(0, usrSpec), (1, mktSpec), (2, sigSpec)]
  distinct := [(0, 1), (0, 2), (1, 2)]
  read     := do
    let cap ← Query.word 0 8
    let fee ← Query.word 1 24
    let amt ← Query.arg 0
    return (cap, fee, amt)
  compute  := fun v _ => do
    let c' ← Scalar.sub v.1 v.2.2
    let f' ← Scalar.add v.2.1 v.2.2
    return (c', f')
  fields₁  := fun _ _ r => Writes.put 8 r.1 Writes.nil
  fields₂  := fun _ _ r => Writes.put 24 r.2 Writes.nil
  event    := fun _ _ r => ⟨2, r.1, r.2, 0, 0⟩

/-- Declarative SPL deposit transfer (slot 4 = user ATA, slot 6 = vault ATA, slot 7 = user auth). -/
def coreDepositSpl : SplTransferCall (Fin 8) (UInt64 × UInt64) UInt64 where
  tokProg  := 3
  src      := 4
  mint     := 5
  dst      := 6
  auth     := .signer 7
  amount   := fun a _ => a.2
  decimals := fun _ => 6

/-- Declarative SPL withdraw transfer (slot 4 = vault ATA, slot 6 = user ATA, slot 7 = vault PDA). -/
def coreWithdrawSpl : SplTransferCall (Fin 8) (UInt64 × UInt64) UInt64 where
  tokProg  := 3
  src      := 4
  mint     := 5
  dst      := 6
  auth     := .pda 7 0x5641554C 1 (fun _ => 255)
  amount   := fun a _ => a.2
  decimals := fun _ => 6

/-- Op 1c (`VerifiedCpiHandler2`): Margin deposit (`user.C += amt`, `splAfter` user → vault). -/
def depositMargin : VerifiedCpiHandler2 (Fin 8) 8 (UInt64 × UInt64) UInt64 where
  first    := 0
  second   := 1
  specs    := [(0, usrSpec), (1, mktSpec)]
  distinct := [(0, 1)]
  read     := do
    let cap ← Query.word 0 8
    let amt ← Query.arg 0
    return (cap, amt)
  compute  := fun v _ => Scalar.add v.1 v.2
  fields₁  := fun _ _ c' => Writes.put 8 c' Writes.nil
  fields₂  := fun _ _ _ => Writes.nil
  after    := splAfter coreDepositSpl

/-- Op 1d (`VerifiedCpiHandler2`): Margin withdraw (`user.C -= amt`, `splAfter` vault → user). -/
def withdrawMargin : VerifiedCpiHandler2 (Fin 8) 8 (UInt64 × UInt64) UInt64 where
  first    := 0
  second   := 1
  specs    := [(0, usrSpec), (1, mktSpec)]
  distinct := [(0, 1)]
  read     := do
    let cap ← Query.word 0 8
    let amt ← Query.arg 0
    return (cap, amt)
  compute  := fun v _ => Scalar.sub v.1 v.2
  fields₁  := fun _ _ c' => Writes.put 8 c' Writes.nil
  fields₂  := fun _ _ _ => Writes.nil
  after    := splAfter coreWithdrawSpl

/-- Core 1-target rebalance preserves 5-bucket solvency via `VerifiedHandler.preserves_solvency_of_local_vc`. -/
theorem core_rebalance_preserves_solvency {pid vaultKey : Pubkey} {ks : List Pubkey} (hNd : ks.Nodup)
    {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
    {result : Pubkey → Option ChainAcct} (x : Query.Inputs (Fin 2)) (slot : UInt64)
    (step : (rebalanceLock.model x slot).Outcome pda s c ok result)
    (hVaultNe : vaultKey ≠ x.key 0) (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (live : ∀ k ∈ ks, k ≠ x.key 0 → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hSolv : (coreLedger pid ks hNd).Solvent vaultKey c.accts)
    (hLocal : ok = true → (rebalanceLock.model x slot).Enabled pda s c.acctOrEmpty →
      (coreLedger pid ks hNd).singleContrib (x.key 0) result =
        (coreLedger pid ks hNd).singleContrib (x.key 0) c.accts) :
    (coreLedger pid ks hNd).Solvent vaultKey result :=
  LeanSVM.Verify.DslLedger.VerifiedHandler.preserves_solvency_of_local_vc rebalanceLock
    (coreLedger pid ks hNd) vaultKey x slot step hVaultNe hVaultLive live hSolv
    (fun hOk hEn => Nat.le_of_eq (hLocal hOk hEn))

/-- Core 2-target fee accrual conserves 5-bucket total & preserves solvency via `VerifiedHandler2`. -/
theorem core_accrueFee_preserves_solvency {pid vaultKey : Pubkey} {ks : List Pubkey} (hNd : ks.Nodup)
    {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
    {result : Pubkey → Option ChainAcct} (x : Query.Inputs (Fin 3)) (slot : UInt64)
    (step : (accrueFee.model x slot).Outcome pda s c ok result)
    (hVaultNe₁ : vaultKey ≠ x.key 0) (hVaultNe₂ : vaultKey ≠ x.key 1)
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (live : ∀ k ∈ ks, k ≠ x.key 0 → k ≠ x.key 1 → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hSolv : (coreLedger pid ks hNd).Solvent vaultKey c.accts)
    (hLocal : ok = true → (accrueFee.model x slot).Enabled pda s c.acctOrEmpty →
      (coreLedger pid ks hNd).singleContrib (x.key 0) result +
        (coreLedger pid ks hNd).singleContrib (x.key 1) result =
      (coreLedger pid ks hNd).singleContrib (x.key 0) c.accts +
        (coreLedger pid ks hNd).singleContrib (x.key 1) c.accts) :
    (coreLedger pid ks hNd).total result = (coreLedger pid ks hNd).total c.accts ∧
      (coreLedger pid ks hNd).Solvent vaultKey result :=
  ⟨LeanSVM.Verify.DslLedger.VerifiedHandler2.preserves_ledger_eq_of_local_vc accrueFee
    (coreLedger pid ks hNd) x slot step (Or.inl (by simp [accrueFee])) live hLocal,
   LeanSVM.Verify.DslLedger.VerifiedHandler2.preserves_solvency_of_local_vc accrueFee
    (coreLedger pid ks hNd) vaultKey x slot step (Or.inl (by simp [accrueFee]))
    hVaultNe₁ hVaultNe₂ hVaultLive live hSolv
    (fun hOk hEn => Nat.le_of_eq (hLocal hOk hEn))⟩

/-- Core CPI margin deposit preserves 5-bucket solvency via `VerifiedCpiHandler2.preserves_solvency_of_spl_vc`. -/
theorem core_deposit_preserves_solvency {pid vaultKey : Pubkey} {ks : List Pubkey} (hNd : ks.Nodup)
    {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
    {result : Pubkey → Option ChainAcct} (x : Query.Inputs (Fin 8)) (slot : UInt64)
    (step : (depositMargin.splModel coreDepositSpl x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hVaultDst : vaultKey = x.key 6) (hVaultNe₁ : vaultKey ≠ x.key 0) (hVaultNe₂ : vaultKey ≠ x.key 1)
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (hSplNotIn : x.key 4 ∉ ks ∧ x.key 6 ∉ ks)
    (live : ∀ k ∈ ks, k ≠ x.key 0 → k ≠ x.key 1 → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hSolv : (coreLedger pid ks hNd).Solvent vaultKey c.accts)
    (hLocal : ∀ a b fs₁ fs₂, ok = true → depositMargin.eval x slot = .ok (a, b, fs₁, fs₂) →
      (coreLedger pid ks hNd).singleContrib (x.key 0) result +
        (coreLedger pid ks hNd).singleContrib (x.key 1) result ≤
      (coreLedger pid ks hNd).singleContrib (x.key 0) c.accts +
        (coreLedger pid ks hNd).singleContrib (x.key 1) c.accts + a.2.toNat) :
    (coreLedger pid ks hNd).Solvent vaultKey result :=
  LeanSVM.Verify.DslLedger.VerifiedCpiHandler2.preserves_solvency_of_spl_vc depositMargin true
    (coreLedger pid ks hNd) vaultKey coreDepositSpl x slot step (Or.inl (by simp [depositMargin]))
    hVaultDst hVaultNe₁ hVaultNe₂ hVaultLive
    (fun k hk _ _ hSide => False.elim (hSide.elim (fun e => hSplNotIn.1 (e ▸ hk))
      (fun e => hSplNotIn.2 (e ▸ hk))))
    (fun k hk h1 h2 _ _ => live k hk h1 h2) hSolv hLocal

/-- Core CPI margin withdraw preserves 5-bucket solvency via `VerifiedCpiHandler2.preserves_solvency_of_spl_vc`. -/
theorem core_withdraw_preserves_solvency {pid vaultKey : Pubkey} {ks : List Pubkey} (hNd : ks.Nodup)
    {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
    {result : Pubkey → Option ChainAcct} (x : Query.Inputs (Fin 8)) (slot : UInt64)
    (step : (withdrawMargin.splModel coreWithdrawSpl x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hVaultSrc : vaultKey = x.key 4) (hVaultNe₁ : vaultKey ≠ x.key 0) (hVaultNe₂ : vaultKey ≠ x.key 1)
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (hSplNotIn : x.key 4 ∉ ks ∧ x.key 6 ∉ ks)
    (live : ∀ k ∈ ks, k ≠ x.key 0 → k ≠ x.key 1 → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hSolv : (coreLedger pid ks hNd).Solvent vaultKey c.accts)
    (hLocal : ∀ a b fs₁ fs₂, ok = true → withdrawMargin.eval x slot = .ok (a, b, fs₁, fs₂) →
      (coreLedger pid ks hNd).singleContrib (x.key 0) result +
        (coreLedger pid ks hNd).singleContrib (x.key 1) result + a.2.toNat ≤
      (coreLedger pid ks hNd).singleContrib (x.key 0) c.accts +
        (coreLedger pid ks hNd).singleContrib (x.key 1) c.accts) :
    (coreLedger pid ks hNd).Solvent vaultKey result :=
  LeanSVM.Verify.DslLedger.VerifiedCpiHandler2.preserves_solvency_of_spl_vc withdrawMargin false
    (coreLedger pid ks hNd) vaultKey coreWithdrawSpl x slot step (Or.inl (by simp [withdrawMargin]))
    hVaultSrc hVaultNe₁ hVaultNe₂ hVaultLive
    (fun k hk _ _ hSide => False.elim (hSide.elim (fun e => hSplNotIn.1 (e ▸ hk))
      (fun e => hSplNotIn.2 (e ▸ hk))))
    (fun k hk h1 h2 _ _ => live k hk h1 h2) hSolv hLocal

/-! ### 2. Multi-Op `LeanSVM.Svm.Reach` Lifting Over Declared `Svm.H` Effects -/

/-- Clean-room `Svm.Db` 5-bucket contribution: requires `owner = pid` and nonzero magic tag
    (`1` = Market `I+R+F`, `2` = User `C+S`), so foreign & zero-initialized accounts contribute `0`. -/
def svmCoreContrib (pid : LeanSVM.Svm.Key) (_k : LeanSVM.Svm.Key) (a : LeanSVM.Svm.Acct) : Nat :=
  if a.owner != pid then 0
  else if LeanSVM.Svm.rd a.data 0 8 == 1 then
    LeanSVM.Svm.rd a.data 8 8 + LeanSVM.Svm.rd a.data 16 8 + LeanSVM.Svm.rd a.data 24 8
  else if LeanSVM.Svm.rd a.data 0 8 == 2 then
    LeanSVM.Svm.rd a.data 8 8 + LeanSVM.Svm.rd a.data 16 8
  else 0

def svmCoreLedger (pid : LeanSVM.Svm.Key) (ks : List LeanSVM.Svm.Key) (hNd : ks.Nodup) : SvmLedgerSpec :=
  ⟨ks, hNd, svmCoreContrib pid⟩

private theorem rd_zero_of_all_bt_zero {d : ByteArray} (hZ : ∀ j, LeanSVM.Svm.bt d j = 0)
    (o w : Nat) : LeanSVM.Svm.rd d o w = 0 := by
  induction w generalizing o with
  | zero => rfl
  | succ w ih => simp [LeanSVM.Svm.rd, hZ o, ih (o + 1)]

/-- `svmCoreLedger` satisfies `SvmContribProtected`: foreign programs obeying `Svm.OwnRule`
    (including freshly assigned zero-data accounts!) cannot inflate the 5-bucket ledger. -/
theorem svmCoreLedger_protected (pid : LeanSVM.Svm.Key) (ks : List LeanSVM.Svm.Key) (hNd : ks.Nodup) :
    MultiOpLedger.SvmContribProtected pid (svmCoreLedger pid ks hNd) := by
  refine ⟨fun _ _ a₁ a₂ ho hd => by simp [svmCoreLedger, svmCoreContrib, ho, hd],
    fun _ _ a hNe => by simp [svmCoreLedger, svmCoreContrib, hNe],
    fun _ _ a hZ => ?_⟩
  simp [svmCoreLedger, svmCoreContrib, rd_zero_of_all_bt_zero hZ 0 8]

/-- Declared `Svm.H` handler for 1-account capital↔lock rebalance (`C' = C - amt`, `S' = S + amt`). -/
def svmRebalanceH : LeanSVM.Svm.H where
  checks :=
    [ (.eq (.owner 0) .prog, 1)
    , (.le (.lit 24) (.dlen 0), 2)
    , (.eq (.fld 0 0 8) (.lit 2), 3)
    , (.le (.arg 1 8) (.fld 0 8 8), 4)
    , (.noCarry (.fld 0 16 8) (.arg 1 8), 5) ]
  effs :=
    [ .put 0 8 8 (.sub (.fld 0 8 8) (.arg 1 8))
    , .put 0 16 8 (.add (.fld 0 16 8) (.arg 1 8)) ]
  cpi := none

/-- Declared `Svm.H` handler for 2-account fee accrual (`user.C -= amt`, `mkt.F += amt`). -/
def svmFeeAccrualH : LeanSVM.Svm.H where
  checks :=
    [ (.nodup 2, 1)
    , (.eq (.owner 0) .prog, 2)
    , (.eq (.owner 1) .prog, 3)
    , (.le (.lit 24) (.dlen 0), 4)
    , (.le (.lit 32) (.dlen 1), 5)
    , (.eq (.fld 0 0 8) (.lit 2), 6)
    , (.eq (.fld 1 0 8) (.lit 1), 7)
    , (.le (.arg 1 8) (.fld 0 8 8), 8)
    , (.noCarry (.fld 1 24 8) (.arg 1 8), 9) ]
  effs :=
    [ .put 0 8 8 (.sub (.fld 0 8 8) (.arg 1 8))
    , .put 1 24 8 (.add (.fld 1 24 8) (.arg 1 8)) ]
  cpi := none

/-- 2-op routed `Svm` program dispatching opcode byte `0` to `svmRebalanceH` and `1` to `svmFeeAccrualH`. -/
def svmCoreProg (Wd : LeanSVM.Svm.World) (ix : LeanSVM.Svm.Ix) (db : LeanSVM.Svm.Db) :
    Except Nat LeanSVM.Svm.Db :=
  match LeanSVM.Svm.bt ix.data 0 with
  | 0 => LeanSVM.Svm.run Wd svmRebalanceH ix db
  | 1 => LeanSVM.Svm.run Wd svmFeeAccrualH ix db
  | _ => .error 99

private theorem svmRun_noCpi_outside {Wd : LeanSVM.Svm.World} {h : LeanSVM.Svm.H} (hNo : h.cpi = none)
    {ix : LeanSVM.Svm.Ix} {db post : LeanSVM.Svm.Db} (hOk : LeanSVM.Svm.run Wd h ix db = .ok post)
    {k : LeanSVM.Svm.Key} (hOut : k ∉ effsFootprint ix h.effs) : post k = db k := by
  unfold LeanSVM.Svm.run at hOk
  cases hf : LeanSVM.Svm.firstFail ix db h.checks with
  | some _ =>
    rw [hf] at hOk
    cases hOk
  | none =>
    rw [hf, hNo] at hOk
    cases hOk
    exact applyE_outside_footprint ix db h.effs db hOut

/-- Multi-op `LeanSVM.Svm.Reach` solvency theorem lifting both declared `Svm.H` handlers +
    foreign-program `OwnRule` non-interference + unsolicited vault donations to arbitrary traces. -/
theorem svmCore_reach_preserves_solvency {Wd : LeanSVM.Svm.World} {pid : LeanSVM.Svm.Key}
    {ks : List LeanSVM.Svm.Key} (hNd : ks.Nodup) {backing : LeanSVM.Svm.Db → Nat}
    (hBackOwn : ∀ ix db post, ix.prog = pid → svmCoreProg Wd ix db = .ok post → backing db ≤ backing post)
    (hBackExt : ∀ q ix db post, q ≠ pid → (Wd q).1 ix db = .ok post → backing db ≤ backing post)
    (hRebLocal : ∀ ix db post, ix.prog = pid → LeanSVM.Svm.run Wd svmRebalanceH ix db = .ok post →
      (svmCoreLedger pid ks hNd).localSum (effsFootprint ix svmRebalanceH.effs) post ≤
        (svmCoreLedger pid ks hNd).localSum (effsFootprint ix svmRebalanceH.effs) db)
    (hFeeLocal : ∀ ix db post, ix.prog = pid → LeanSVM.Svm.run Wd svmFeeAccrualH ix db = .ok post →
      (svmCoreLedger pid ks hNd).localSum (effsFootprint ix svmFeeAccrualH.effs) post ≤
        (svmCoreLedger pid ks hNd).localSum (effsFootprint ix svmFeeAccrualH.effs) db)
    {db0 dbN : LeanSVM.Svm.Db} (hR : LeanSVM.Svm.Reach Wd pid (svmCoreProg Wd) db0 dbN)
    (hInit : (svmCoreLedger pid ks hNd).Solvent backing db0) :
    (svmCoreLedger pid ks hNd).Solvent backing dbN := by
  refine MultiOpLedger.reach_preserves_solvency (L := svmCoreLedger pid ks hNd) (backing := backing)
    (fun ix => LeanSVM.Svm.bt ix.data 0) ?_ (svmCoreLedger_protected pid ks hNd) hBackExt hR hInit
  intro op
  cases op with
  | zero =>
    refine ⟨fun ix => effsFootprint ix svmRebalanceH.effs, ?_, ?_⟩
    · intro ix db post _ hOk k _ hOut
      split at hOk
      · rename_i hR0
        simp only [svmCoreProg, hR0] at hOk
        rw [svmRun_noCpi_outside rfl hOk hOut]
      · cases hOk
    · intro ix db post hProg hOk _
      split at hOk
      · rename_i hR0
        have hB := hBackOwn ix db post hProg hOk
        simp only [svmCoreProg, hR0] at hOk
        have hL := hRebLocal ix db post hProg hOk
        omega
      · cases hOk
  | succ op' =>
    cases op' with
    | zero =>
      refine ⟨fun ix => effsFootprint ix svmFeeAccrualH.effs, ?_, ?_⟩
      · intro ix db post _ hOk k _ hOut
        split at hOk
        · rename_i hR1
          simp only [svmCoreProg, hR1] at hOk
          rw [svmRun_noCpi_outside rfl hOk hOut]
        · cases hOk
      · intro ix db post hProg hOk _
        split at hOk
        · rename_i hR1
          have hB := hBackOwn ix db post hProg hOk
          simp only [svmCoreProg, hR1] at hOk
          have hL := hFeeLocal ix db post hProg hOk
          omega
        · cases hOk
    | succ k =>
      refine ⟨fun _ => [], ?_, ?_⟩
      · intro ix db post _ hOk
        split at hOk
        · rename_i hRk
          simp only [svmCoreProg, hRk] at hOk
          cases hOk
        · cases hOk
      · intro ix db post _ hOk
        split at hOk
        · rename_i hRk
          simp only [svmCoreProg, hRk] at hOk
          cases hOk
        · cases hOk

/-! ### 3. Share-Pool (Insurance / Vault) Share-Sum + NAV Solvency Ledger -/

def MAGIC_POOL : UInt64 := 0x504F4F4C
def MAGIC_LP   : UInt64 := 0x4C505348

/-- Share-sum projection across LP accounts (`MAGIC_LP` offset 8). -/
def shareContrib (pid : Pubkey) (_k : Pubkey) : Option ChainAcct → Nat
  | none => 0
  | some a =>
    if a.owner == pid && byteArrayReadU64 a.data 0 == MAGIC_LP then
      (byteArrayReadU64 a.data 8).toNat
    else 0

/-- NAV solvency projection: pool reserve (`MAGIC_POOL` offset 16) + LP NAV claims (`MAGIC_LP` offset 16). -/
def navContrib (pid : Pubkey) (_k : Pubkey) : Option ChainAcct → Nat
  | none => 0
  | some a =>
    if a.owner != pid then 0
    else if byteArrayReadU64 a.data 0 == MAGIC_POOL then (byteArrayReadU64 a.data 16).toNat
    else if byteArrayReadU64 a.data 0 == MAGIC_LP then (byteArrayReadU64 a.data 16).toNat
    else 0

def shareSumLedger (pid : Pubkey) (ks : List Pubkey) (hNd : ks.Nodup) : LedgerSpec :=
  ⟨ks, hNd, shareContrib pid⟩

def navSolvencyLedger (pid : Pubkey) (ks : List Pubkey) (hNd : ks.Nodup) : LedgerSpec :=
  ⟨ks, hNd, navContrib pid⟩

private def lpSpec {n : Nat} : AccountSpec (Fin n) where
  writable := true
  owner    := .program
  minSize  := 24
  magic    := some (0, MAGIC_LP)

private def poolSpec {n : Nat} : AccountSpec (Fin n) where
  writable := true
  owner    := .program
  minSize  := 24
  magic    := some (0, MAGIC_POOL)

/-- Share-pool Op 1 (`VerifiedHandler2`): LP-to-LP share transfer (`lp0.shares -= amt`, `lp1.shares += amt`). -/
def transferShares : VerifiedHandler2 (Fin 3) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  first    := 0
  second   := 1
  specs    := [(0, lpSpec), (1, lpSpec), (2, sigSpec)]
  distinct := [(0, 1), (0, 2), (1, 2)]
  read     := do
    let s0 ← Query.word 0 8
    let s1 ← Query.word 1 8
    let amt ← Query.arg 0
    return (s0, s1, amt)
  compute  := fun v _ => do
    let s0' ← Scalar.sub v.1 v.2.2
    let s1' ← Scalar.add v.2.1 v.2.2
    return (s0', s1')
  fields₁  := fun _ _ r => Writes.put 8 r.1 Writes.nil
  fields₂  := fun _ _ r => Writes.put 8 r.2 Writes.nil
  event    := fun _ _ r => ⟨10, r.1, r.2, 0, 0⟩

/-- Share-pool Op 2 (`VerifiedCpiHandler2` + `splAfter`): LP deposit crediting pool shares + LP NAV claim. -/
def poolDeposit : VerifiedCpiHandler2 (Fin 8) 8 (UInt64 × UInt64) UInt64 where
  first    := 0
  second   := 1
  specs    := [(0, lpSpec), (1, poolSpec)]
  distinct := [(0, 1)]
  read     := do
    let claim ← Query.word 0 16
    let amt ← Query.arg 0
    return (claim, amt)
  compute  := fun v _ => Scalar.add v.1 v.2
  fields₁  := fun _ _ claim' => Writes.put 16 claim' Writes.nil
  fields₂  := fun _ _ _ => Writes.nil
  after    := splAfter coreDepositSpl

/-- LP-to-LP share transfer conserves the global share-pool share sum via `VerifiedHandler2`. -/
theorem pool_transferShares_conserves_sum {pid : Pubkey} {ks : List Pubkey} (hNd : ks.Nodup)
    {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
    {result : Pubkey → Option ChainAcct} (x : Query.Inputs (Fin 3)) (slot : UInt64)
    (step : (transferShares.model x slot).Outcome pda s c ok result)
    (live : ∀ k ∈ ks, k ≠ x.key 0 → k ≠ x.key 1 → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hLocal : ok = true → (transferShares.model x slot).Enabled pda s c.acctOrEmpty →
      (shareSumLedger pid ks hNd).singleContrib (x.key 0) result +
        (shareSumLedger pid ks hNd).singleContrib (x.key 1) result =
      (shareSumLedger pid ks hNd).singleContrib (x.key 0) c.accts +
        (shareSumLedger pid ks hNd).singleContrib (x.key 1) c.accts) :
    (shareSumLedger pid ks hNd).total result = (shareSumLedger pid ks hNd).total c.accts :=
  LeanSVM.Verify.DslLedger.VerifiedHandler2.preserves_ledger_eq_of_local_vc transferShares
    (shareSumLedger pid ks hNd) x slot step (Or.inl (by simp [transferShares])) live hLocal

/-- Share-pool CPI deposit preserves NAV solvency (`poolReserve + sum(lp.navClaim) ≤ vault.splAmount`). -/
theorem pool_deposit_preserves_nav_solvency {pid vaultKey : Pubkey} {ks : List Pubkey} (hNd : ks.Nodup)
    {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool}
    {result : Pubkey → Option ChainAcct} (x : Query.Inputs (Fin 8)) (slot : UInt64)
    (step : (poolDeposit.splModel coreDepositSpl x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hVaultDst : vaultKey = x.key 6) (hVaultNe₁ : vaultKey ≠ x.key 0) (hVaultNe₂ : vaultKey ≠ x.key 1)
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (hSplNotIn : x.key 4 ∉ ks ∧ x.key 6 ∉ ks)
    (live : ∀ k ∈ ks, k ≠ x.key 0 → k ≠ x.key 1 → ∀ r, c.accts k = some r → r.lamports ≠ 0)
    (hSolv : (navSolvencyLedger pid ks hNd).Solvent vaultKey c.accts)
    (hLocal : ∀ a b fs₁ fs₂, ok = true → poolDeposit.eval x slot = .ok (a, b, fs₁, fs₂) →
      (navSolvencyLedger pid ks hNd).singleContrib (x.key 0) result +
        (navSolvencyLedger pid ks hNd).singleContrib (x.key 1) result ≤
      (navSolvencyLedger pid ks hNd).singleContrib (x.key 0) c.accts +
        (navSolvencyLedger pid ks hNd).singleContrib (x.key 1) c.accts + a.2.toNat) :
    (navSolvencyLedger pid ks hNd).Solvent vaultKey result :=
  LeanSVM.Verify.DslLedger.VerifiedCpiHandler2.preserves_solvency_of_spl_vc poolDeposit true
    (navSolvencyLedger pid ks hNd) vaultKey coreDepositSpl x slot step (Or.inl (by simp [poolDeposit]))
    hVaultDst hVaultNe₁ hVaultNe₂ hVaultLive
    (fun k hk _ _ hSide => False.elim (hSide.elim (fun e => hSplNotIn.1 (e ▸ hk))
      (fun e => hSplNotIn.2 (e ▸ hk))))
    (fun k hk h1 h2 _ _ => live k hk h1 h2) hSolv hLocal

/-- Multi-op `ChainTrace` NAV solvency lift for a Share-Pool protocol: slot ticks, Agave foreign
    ownership, lamport credits, and unsolicited SPL vault donations are discharged automatically. -/
theorem pool_chainTrace_preserves_nav_solvency {progId vaultKey : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {ks : List Pubkey} (hNd : ks.Nodup) (footprint : UInt8 → List TxAccMeta → List Pubkey)
    (hOpStep : ∀ op c metas signers ix sPost, byteArrayRead ix 0 = op →
      MultiOpLedger.ChainLedgerInv progId (navSolvencyLedger progId ks hNd) vaultKey
        isOffCurve isProgPda allowedSigners c →
      (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost →
      let c' := commitTx c metas signers sPost
      (∀ k ∈ ks, k ∉ footprint op metas →
        navContrib progId k (c'.accts k) = navContrib progId k (c.accts k)) ∧
      ((navSolvencyLedger progId ks hNd).localSum (footprint op metas) c'.accts +
          vaultSplBalance c.accts vaultKey ≤
        (navSolvencyLedger progId ks hNd).localSum (footprint op metas) c.accts +
          vaultSplBalance c'.accts vaultKey) ∧
      MultiOpLedger.AllProgOwned progId (navSolvencyLedger progId ks hNd) c' ∧
      MultiOpLedger.VaultPdaGuarded isOffCurve isProgPda allowedSigners vaultKey c')
    {c0 cN : Chain}
    (hTr : ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c0 cN)
    (hInit : MultiOpLedger.ChainLedgerInv progId (navSolvencyLedger progId ks hNd) vaultKey
      isOffCurve isProgPda allowedSigners c0) :
    MultiOpLedger.ChainLedgerInv progId (navSolvencyLedger progId ks hNd) vaultKey
      isOffCurve isProgPda allowedSigners cN :=
  MultiOpLedger.chainTrace_preserves_solvency (L := navSolvencyLedger progId ks hNd)
    (fun ix => byteArrayRead ix 0) footprint (fun _ _ _ _ => rfl) hOpStep hTr hInit

/-- Concrete non-vacuous multi-step execution witness on `svmCoreProg` (`svmRebalanceH` then
    `svmFeeAccrualH`): verifies footprint framing, actual state mutation, and 5-bucket conservation. -/
private def wPid : LeanSVM.Svm.Key := LeanSVM.Svm.keyOf 1
private def wMkt : LeanSVM.Svm.Key := LeanSVM.Svm.keyOf 10
private def wU0  : LeanSVM.Svm.Key := LeanSVM.Svm.keyOf 20
private def wU1  : LeanSVM.Svm.Key := LeanSVM.Svm.keyOf 30
private def wKeys : List LeanSVM.Svm.Key := [wMkt, wU0, wU1]
private theorem wKeys_nodup : wKeys.Nodup := by decide

private def wDb0 : LeanSVM.Svm.Db := fun k =>
  if k = wMkt then ⟨wPid, 1000, LeanSVM.Svm.bytesOf 32 [(0, 8, 1), (8, 8, 100), (16, 8, 200), (24, 8, 50)]⟩
  else if k = wU0 then ⟨wPid, 1000, LeanSVM.Svm.bytesOf 24 [(0, 8, 2), (8, 8, 400), (16, 8, 100)]⟩
  else if k = wU1 then ⟨wPid, 1000, LeanSVM.Svm.bytesOf 24 [(0, 8, 2), (8, 8, 150), (16, 8, 0)]⟩
  else ⟨0, 0, ByteArray.empty⟩

private def wWorld : LeanSVM.Svm.World := fun _ =>
  ⟨fun _ db => .ok db, fun _ _ _ h => by
    cases h
    intro k
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun hne => False.elim (hne rfl)⟩⟩

private def wIxReb : LeanSVM.Svm.Ix :=
  ⟨wPid, #[wU0], #[true], #[true], LeanSVM.Svm.bytesOf 9 [(0, 1, 0), (1, 8, 150)], 1⟩

private def wIxFee : LeanSVM.Svm.Ix :=
  ⟨wPid, #[wU0, wMkt], #[true, false], #[true, true], LeanSVM.Svm.bytesOf 9 [(0, 1, 1), (1, 8, 50)], 2⟩

private def wDb1 : LeanSVM.Svm.Db := LeanSVM.Svm.applyE wIxReb wDb0 svmRebalanceH.effs wDb0
private def wDb2 : LeanSVM.Svm.Db := LeanSVM.Svm.applyE wIxFee wDb1 svmFeeAccrualH.effs wDb1

private theorem wStep1_ok : svmCoreProg wWorld wIxReb wDb0 = .ok wDb1 := by
  have hBt : LeanSVM.Svm.bt wIxReb.data 0 = 0 := by decide +kernel
  have hFail : LeanSVM.Svm.firstFail wIxReb wDb0 svmRebalanceH.checks = none := by decide +kernel
  unfold svmCoreProg LeanSVM.Svm.run
  rw [hBt, hFail]
  rfl

private theorem wStep2_ok : svmCoreProg wWorld wIxFee wDb1 = .ok wDb2 := by
  have hBt : LeanSVM.Svm.bt wIxFee.data 0 = 1 := by decide +kernel
  have hFail : LeanSVM.Svm.firstFail wIxFee wDb1 svmFeeAccrualH.checks = none := by decide +kernel
  unfold svmCoreProg LeanSVM.Svm.run
  rw [hBt, hFail]
  rfl

theorem svmCore_concrete_witness :
    let L := svmCoreLedger wPid wKeys wKeys_nodup
    LeanSVM.Svm.Reach wWorld wPid (svmCoreProg wWorld) wDb0 wDb2 ∧
    LeanSVM.Svm.rd (wDb2 wU0).data 8 8 = 200 ∧
    LeanSVM.Svm.rd (wDb2 wU0).data 16 8 = 250 ∧
    LeanSVM.Svm.rd (wDb2 wMkt).data 24 8 = 100 ∧
    wDb2 wU1 = wDb0 wU1 ∧
    L.total wDb0 = 1000 ∧ L.total wDb1 = 1000 ∧ L.total wDb2 = 1000 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ((LeanSVM.Svm.Reach.refl wDb0).step (.own wIxReb rfl wStep1_ok)).step
      (.own wIxFee rfl wStep2_ok)
  · unfold wDb2 wDb1
    rw [applyE_outside_footprint wIxFee _ svmFeeAccrualH.effs _ (by decide +kernel),
      applyE_outside_footprint wIxReb _ svmRebalanceH.effs _ (by decide +kernel)]

end LeanSVM.Verify.DslLedgerTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLedger."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLedgerTest."
