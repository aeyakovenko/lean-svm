import LeanSVM.Verify.DslLedgerExt
import LeanSVM.Verify.Token2022Ata170Test
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslLedgerExtTest

Non-vacuous end-to-end witnesses for Issue #128 Item #6 (`LeanSVM.Verify.DslLedgerExt`):
1. 3-target `VerifiedHandlerN` (`transfer3Handler`) solvency theorem with local conservation
   concretely discharged from `checkedSub` / `checkedAdd` (no free `hLoc` parameter).
2. 2-target `BranchHandlerN` (`branchTransfer2`) solvency theorem concretely discharging BOTH
   `cond = true` (1-for-1) and `cond = false` (1-unit fee burn) branches (no free `hT`/`hF`).
3. Concrete Token-2022 deposit solvency via BOTH `verifiedCpiEffect_spl2022_preserves_solvency`
   and `verifiedCpiClock_spl2022_preserves_solvency` (zero free `hLocal`!) AND direct runtime
   `token2022_cpi_vault_solvency_step` over real 170B `ImmutableOwner` ATAs (`token2022CpiHandler`).
4. Concrete 3-step `DslLedgerReach` chain built from real `transfer3Handler` ->
   `branchTransfer2` (fee-burning `slot = 50`) -> `externalDonation` steps
   (zero arbitrary `hStep` parameters, zero `∀ hOpStep` boilerplate!).
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslLedgerExtTest

open LeanSVM LeanSVM.Token2022 LeanSVM.Verify LeanSVM.Verify.Query
  LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
  LeanSVM.Verify.DslArith LeanSVM.Verify.DslEvent LeanSVM.Verify.DslMultiWrite
  LeanSVM.Verify.DslBranch LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslCpiEffectExt
  LeanSVM.Verify.DslLedger LeanSVM.Verify.DslLedgerExt

/-! ### 1. Shared 3-Account Ledger Fixture & Concrete Local-Conservation Helpers (#6) -/

private def kPid   : Pubkey := ⟨0x11, 0x12, 0x13, 0x14⟩
private def kA     : Pubkey := ⟨0x21, 0x22, 0x23, 0x24⟩
private def kB     : Pubkey := ⟨0x31, 0x32, 0x33, 0x34⟩
private def kFee   : Pubkey := ⟨0x41, 0x42, 0x43, 0x44⟩
private def kVault : Pubkey := ⟨0x51, 0x52, 0x53, 0x54⟩
private def kUserA : Pubkey := ⟨0x61, 0x62, 0x63, 0x64⟩
private def kAuth  : Pubkey := ⟨0x81, 0x82, 0x83, 0x84⟩

private def balContrib (pid : Pubkey) (_k : Pubkey) : Option ChainAcct → Nat
  | none => 0
  | some a => if a.owner == pid then (byteArrayReadU64 a.data 0).toNat else 0

private def ledgerKeys : List Pubkey := [kA, kB, kFee]
private def demoLedger : LedgerSpec := ⟨ledgerKeys, by decide, balContrib kPid⟩
private abbrev liveAt (c : Chain) (k : Pubkey) : Prop := ∀ r, c.accts k = some r → r.lamports ≠ 0
private def mkAcctData (bal : UInt64) : ByteArray := ⟨(u64ToLeBytes bal ++ u64ToLeBytes 0).toArray⟩
private def mkSplData (bal : UInt64) : ByteArray :=
  ⟨(List.replicate 64 (0 : UInt8) ++ u64ToLeBytes bal ++ List.replicate 93 (0 : UInt8)).toArray⟩

private theorem balContrib_patch0 (k : Pubkey) (a : ChainAcct) (v : UInt64)
    (hOwn : a.owner = kPid) (hSz : 8 ≤ a.data.size) :
    balContrib kPid k (some { a with data := patch a.data 0 (u64ToLeBytes v) }) = v.toNat := by
  simp only [balContrib, hOwn, beq_self_eq_true, ↓reduceIte, Contract.byteArrayReadU64_patch_u64 hSz]

private theorem acct_of_spec {n : Nat} {c : Chain} {x : Query.Inputs (Fin n)} {i : Fin n}
    (hPid : x.pid = kPid) (hSync : x.acct i = c.acctOrEmpty (x.key i))
    (hS : AccountSpec.Sat x i { writable := true, owner := .program, minSize := 16 }) :
    16 ≤ (c.acctOrEmpty (x.key i)).data.size ∧
    (c.acctOrEmpty (x.key i)).owner = kPid ∧
    c.accts (x.key i) = some (c.acctOrEmpty (x.key i)) := by
  have hSz : 16 ≤ (c.acctOrEmpty (x.key i)).data.size := by simpa [hSync] using hS.minSize_le
  refine ⟨hSz, by simpa [hSync, hPid] using hS.owner, ?_⟩
  cases h : c.accts (x.key i) with
  | none => simp [Chain.acctOrEmpty, h] at hSz
  | some _ => simp [Chain.acctOrEmpty, h]

private theorem commit_word0 {a : Contract} {pda : Pubkey → Pubkey → Prop} {s : Scope} {c : Chain}
    {result : Pubkey → Option ChainAcct} {k : Pubkey} {v : UInt64}
    (step : a.Outcome pda s c true result) (hWr : metaIsWritable s.metas k = true)
    (hSome : c.accts k = some (c.acctOrEmpty k)) (hLive : liveAt c k)
    (hApp : a.apply c.acctOrEmpty k =
      { c.acctOrEmpty k with data := patch (c.acctOrEmpty k).data 0 (u64ToLeBytes v) }) :
    result k = some { c.acctOrEmpty k with data := patch (c.acctOrEmpty k).data 0 (u64ToLeBytes v) } := by
  have hLamp : (c.acctOrEmpty k).lamports ≠ 0 := hLive _ hSome
  simp only [step.2, Contract.commit, hWr, ↓reduceIte, hApp, beq_iff_eq, hLamp]

private theorem localSum_3 (db : Pubkey → Option ChainAcct) :
    demoLedger.localSum [kA, kB, kFee] db =
      balContrib kPid kA (db kA) + (balContrib kPid kB (db kB) + (balContrib kPid kFee (db kFee) + 0)) := by
  simp [KeyedLedger.localSum, demoLedger, ledgerKeys, sumKeys,
    show kA ≠ kB by decide, show kA ≠ kFee by decide, show kB ≠ kFee by decide]

private theorem localSum_2 (db : Pubkey → Option ChainAcct) :
    demoLedger.localSum [kA, kB] db =
      balContrib kPid kA (db kA) + (balContrib kPid kB (db kB) + 0) := by
  simp [KeyedLedger.localSum, demoLedger, ledgerKeys, sumKeys,
    show kA ≠ kB by decide, show kFee ≠ kA by decide, show kFee ≠ kB by decide]

private theorem singleContrib_kA (db : Pubkey → Option ChainAcct) :
    demoLedger.singleContrib kA db = balContrib kPid kA (db kA) := by
  simp [KeyedLedger.singleContrib, demoLedger, ledgerKeys]
private theorem singleContrib_kB (db : Pubkey → Option ChainAcct) :
    demoLedger.singleContrib kB db = balContrib kPid kB (db kB) := by
  simp [KeyedLedger.singleContrib, demoLedger, ledgerKeys]

/-! ### 2. Concrete `VerifiedHandlerN` & `BranchHandlerN` Solvency Theorems (Zero Free `hLoc`!) -/

private def acctSpec {n : Nat} : AccountSpec (Fin n) :=
  { writable := true, owner := .program, minSize := 16 }

/-- 3-target `VerifiedHandlerN` transferring `amt` from account 0 to account 1 and preserving
    fee pool account 2 (total ledger sum strictly conserved). -/
def transfer3Handler :
    VerifiedHandlerN 3 (Fin 3) 8 (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64) where
  targets := fun i => i
  specs := [(0, acctSpec), (1, acctSpec), (2, acctSpec)]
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

/-- 2-target `BranchHandlerN`: if `slot >= 100` (fee-waived branch) transfer `amt` 1-for-1,
    otherwise charge a `1`-unit burn/fee (`b' = b + (amt - 1)`, strictly reducing liabilities!). -/
def branchTransfer2 :
    BranchHandlerN 2 (Fin 2) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) (UInt64 × UInt64) where
  targets := fun i => i
  specs := [(0, acctSpec), (1, acctSpec)]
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

private theorem transfer3_local_conserved {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {result : Pubkey → Option ChainAcct} (x : Query.Inputs (Fin 3)) (slot : UInt64)
    (hPid : x.pid = kPid) (hSync : ∀ i : Fin 3, x.acct i = c.acctOrEmpty (x.key i))
    (hKeys : x.key 0 = kA ∧ x.key 1 = kB ∧ x.key 2 = kFee)
    (hLive : ∀ k ∈ demoLedger.keys, liveAt c k)
    (step : (transfer3Handler.model x slot).Outcome pda s c true result) :
    demoLedger.localSum (handlerNFootprint transfer3Handler x) result ≤
      demoLedger.localSum (handlerNFootprint transfer3Handler x) c.accts := by
  have hEn := step.1.mp rfl
  unfold VerifiedHandlerN.model UpdateN.model at hEn step
  cases hEv : transfer3Handler.toUpdateN.eval x slot with
  | error e => exact absurd (hEv ▸ hEn) (by simp [UpdateN.contract, Contract.Enabled])
  | ok fs =>
    rw [hEv] at hEn step
    obtain ⟨_, v, hFull, r, hComp, rfl⟩ := (UpdateN.eval_ok ..).mp hEv
    obtain ⟨hSat, _, hRd⟩ := (guardedRead_eval_ok_iff ..).mp hFull
    obtain ⟨hSz0, hOwn0, hSome0⟩ := acct_of_spec hPid (hSync 0) (hSat (0, acctSpec) (by simp [transfer3Handler]))
    obtain ⟨hSz1, hOwn1, hSome1⟩ := acct_of_spec hPid (hSync 1) (hSat (1, acctSpec) (by simp [transfer3Handler]))
    obtain ⟨hSz2, hOwn2, hSome2⟩ := acct_of_spec hPid (hSync 2) (hSat (2, acctSpec) (by simp [transfer3Handler]))
    rw [hKeys.1] at hSz0 hOwn0 hSome0
    rw [hKeys.2.1] at hSz1 hOwn1 hSome1
    rw [hKeys.2.2] at hSz2 hOwn2 hSome2
    have hV : v = (byteArrayReadU64 (c.acctOrEmpty kA).data 0,
        byteArrayReadU64 (c.acctOrEmpty kB).data 0,
        byteArrayReadU64 (c.acctOrEmpty kFee).data 0, byteArrayReadU64 x.ix 0) := by
      simp only [transfer3Handler, Bind.bind, Query.bind, Pure.pure, Query.pure, Query.word,
        Query.arg, Except.bind, Except.ok.injEq] at hRd
      rw [← hRd, hSync 0, hSync 1, hSync 2, hKeys.1, hKeys.2.1, hKeys.2.2]
      rfl
    subst hV
    dsimp only [transfer3Handler, Bind.bind, Scalar.bind, Pure.pure, Scalar.pure] at hComp
    obtain ⟨a', hSub, hRest⟩ := (succeeds_bind ..).mp hComp
    obtain ⟨b', hAdd, hRet⟩ := (succeeds_bind ..).mp hRest
    obtain ⟨hLe, rfl, hSubN⟩ := (checkedSub_eval_ok_iff ..).mp hSub
    obtain ⟨hLt, rfl, hAddN⟩ := (checkedAdd_eval_ok_iff ..).mp hAdd
    cases hRet
    simp only [UpdateN.contract, contractN, contractNGo, Contract.Enabled,
      VerifiedHandlerN.toUpdateN, transfer3Handler, hKeys.1, Writes.put, Writes.nil] at hEn
    have hWr1 : metaIsWritable s.metas kB = true := by
      simpa [show (Fin.succ (0 : Fin 2) : Fin 3) = 1 from rfl, hKeys.2.1] using hEn.1.2.1.1
    have hWr2 : metaIsWritable s.metas kFee = true := by
      simpa [show ((Fin.succ (0 : Fin 1)).succ : Fin 3) = 2 from rfl, hKeys.2.2] using hEn.2.1.1
    have hNeAB : kA ≠ kB := by decide
    have hNeAF : kA ≠ kFee := by decide
    have hNeBF : kB ≠ kFee := by decide
    let w0 := byteArrayReadU64 (c.acctOrEmpty kA).data 0
    let w1 := byteArrayReadU64 (c.acctOrEmpty kB).data 0
    let amt := byteArrayReadU64 x.ix 0
    have hR0 : result kA = some { c.acctOrEmpty kA with
        data := patch (c.acctOrEmpty kA).data 0 (u64ToLeBytes (w0 - amt)) } :=
      commit_word0 step hEn.1.1.2.1.1 hSome0 (hLive kA (by simp [demoLedger, ledgerKeys])) (by
        simp [UpdateN.contract, contractN, contractNGo, Contract.apply, Contract.words,
          VerifiedHandlerN.toUpdateN, Writes.put, Writes.nil, transfer3Handler,
          hKeys.1, hKeys.2.1, hKeys.2.2, hNeAB, hNeAF, w0, amt])
    have hR1 : result kB = some { c.acctOrEmpty kB with
        data := patch (c.acctOrEmpty kB).data 0 (u64ToLeBytes (w1 + amt)) } :=
      commit_word0 step hWr1 hSome1 (hLive kB (by simp [demoLedger, ledgerKeys])) (by
        simp [UpdateN.contract, contractN, contractNGo, Contract.apply, Contract.words,
          VerifiedHandlerN.toUpdateN, Writes.put, Writes.nil, transfer3Handler,
          hKeys.1, hKeys.2.1, hKeys.2.2, hNeAB.symm, hNeBF, w1, amt])
    have hR2 : result kFee = some { c.acctOrEmpty kFee with
        data := patch (c.acctOrEmpty kFee).data 0 (u64ToLeBytes (byteArrayReadU64 (c.acctOrEmpty kFee).data 0)) } :=
      commit_word0 step hWr2 hSome2 (hLive kFee (by simp [demoLedger, ledgerKeys])) (by
        simp [UpdateN.contract, contractN, contractNGo, Contract.apply, Contract.words,
          VerifiedHandlerN.toUpdateN, Writes.put, Writes.nil, transfer3Handler,
          hKeys.1, hKeys.2.1, hKeys.2.2, hNeAF.symm, hNeBF.symm])
    have hFp : handlerNFootprint transfer3Handler x = [kA, kB, kFee] := by
      simp [handlerNFootprint, slotsListN, transfer3Handler, hKeys.1, hKeys.2.1, hKeys.2.2]
    rw [hFp, localSum_3, localSum_3, hR0, hR1, hR2,
      balContrib_patch0 kA _ _ hOwn0 (Nat.le_trans (by decide) hSz0),
      balContrib_patch0 kB _ _ hOwn1 (Nat.le_trans (by decide) hSz1),
      balContrib_patch0 kFee _ _ hOwn2 (Nat.le_trans (by decide) hSz2), hSome0, hSome1, hSome2]
    simp only [balContrib, hOwn0, hOwn1, hOwn2, beq_self_eq_true, ↓reduceIte]
    dsimp only [w0, w1, amt] at hLe hLt hSubN hAddN ⊢
    omega

/-- Concrete `VerifiedHandlerN` solvency theorem over `transfer3Handler` (ZERO free `hLoc`!). -/
theorem transfer3_preserves_solvency {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} (x : Query.Inputs (Fin 3)) (slot : UInt64)
    (hPid : x.pid = kPid) (hSync : ∀ i : Fin 3, x.acct i = c.acctOrEmpty (x.key i))
    (hKeys : x.key 0 = kA ∧ x.key 1 = kB ∧ x.key 2 = kFee)
    (hVaultLive : liveAt c kVault) (hLive : ∀ k ∈ demoLedger.keys, liveAt c k)
    (hSolv : demoLedger.Solvent kVault c.accts)
    (step : (transfer3Handler.model x slot).Outcome pda s c ok result) :
    demoLedger.Solvent kVault result :=
  verifiedHandlerN_preserves_solvency transfer3Handler demoLedger kVault x slot step
    (fun i => match i with
      | ⟨0, _⟩ => hKeys.1.symm ▸ (by decide)
      | ⟨1, _⟩ => hKeys.2.1.symm ▸ (by decide)
      | ⟨2, _⟩ => hKeys.2.2.symm ▸ (by decide))
    hVaultLive (fun q hq _ => hLive q hq) hSolv
    (fun hOk _ => transfer3_local_conserved x slot hPid hSync hKeys hLive (hOk ▸ step))

private theorem branchTransfer2_local_conserved {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {result : Pubkey → Option ChainAcct} (x : Query.Inputs (Fin 2)) (slot : UInt64)
    (hPid : x.pid = kPid) (hSync : ∀ i : Fin 2, x.acct i = c.acctOrEmpty (x.key i))
    (hKeys : x.key 0 = kA ∧ x.key 1 = kB) (hLive : ∀ k ∈ demoLedger.keys, liveAt c k)
    (step : (branchTransfer2.model x slot).Outcome pda s c true result) :
    demoLedger.localSum (branchNFootprint branchTransfer2 x) result ≤
      demoLedger.localSum (branchNFootprint branchTransfer2 x) c.accts := by
  have hEn := step.1.mp rfl
  unfold BranchHandlerN.model BranchUpdateN.model at hEn step
  cases hEv : branchTransfer2.toUpdate.eval x slot with
  | error e => exact absurd (hEv ▸ hEn) (by simp [BranchUpdateN.contract, Contract.Enabled])
  | ok fs =>
    rw [hEv] at hEn step
    obtain ⟨_, v, hFull, hBranch⟩ := (BranchUpdateN.eval_ok ..).mp hEv
    obtain ⟨hSat, _, hRd⟩ := (guardedRead_eval_ok_iff ..).mp hFull
    obtain ⟨hSz0, hOwn0, hSome0⟩ := acct_of_spec hPid (hSync 0) (hSat (0, acctSpec) (by simp [branchTransfer2]))
    obtain ⟨hSz1, hOwn1, hSome1⟩ := acct_of_spec hPid (hSync 1) (hSat (1, acctSpec) (by simp [branchTransfer2]))
    rw [hKeys.1] at hSz0 hOwn0 hSome0
    rw [hKeys.2] at hSz1 hOwn1 hSome1
    have hV : v = (byteArrayReadU64 (c.acctOrEmpty kA).data 0,
        byteArrayReadU64 (c.acctOrEmpty kB).data 0, byteArrayReadU64 x.ix 0) := by
      simp only [branchTransfer2, Bind.bind, Query.bind, Pure.pure, Query.pure, Query.word,
        Query.arg, Except.bind, Except.ok.injEq] at hRd
      rw [← hRd, hSync 0, hSync 1, hKeys.1, hKeys.2]
      rfl
    subst hV
    have hNeAB : kA ≠ kB := by decide
    have hFp : branchNFootprint branchTransfer2 x = [kA, kB] := by
      simp [branchNFootprint, slotsListN, branchTransfer2, hKeys.1, hKeys.2]
    have hFinish : ∀ (v0 v1 : UInt64),
        fs = (fun i : Fin 2 =>
          (match i.val with | 0 => Writes.put 0 v0 Writes.nil | _ => Writes.put 0 v1 Writes.nil).words) →
        v0.toNat + v1.toNat ≤ (byteArrayReadU64 (c.acctOrEmpty kA).data 0).toNat +
          (byteArrayReadU64 (c.acctOrEmpty kB).data 0).toNat →
        demoLedger.localSum (branchNFootprint branchTransfer2 x) result ≤
          demoLedger.localSum (branchNFootprint branchTransfer2 x) c.accts := by
      intro v0 v1 hFs hSum
      subst hFs
      simp only [BranchUpdateN.contract, contractN, contractNGo, Contract.Enabled,
        BranchHandlerN.toUpdate, branchTransfer2, hKeys.1, Writes.put, Writes.nil] at hEn
      have hR0 : result kA = some { c.acctOrEmpty kA with data := patch (c.acctOrEmpty kA).data 0 (u64ToLeBytes v0) } :=
        commit_word0 step hEn.1.2.1.1 hSome0 (hLive kA (by simp [demoLedger, ledgerKeys])) (by
          simp [BranchUpdateN.contract, contractN, contractNGo, Contract.apply, Contract.words,
            BranchHandlerN.toUpdate, Writes.put, Writes.nil, branchTransfer2, hKeys.1, hKeys.2, hNeAB])
      have hR1 : result kB = some { c.acctOrEmpty kB with data := patch (c.acctOrEmpty kB).data 0 (u64ToLeBytes v1) } :=
        commit_word0 step (by simpa [show (Fin.succ (0 : Fin 1) : Fin 2) = 1 from rfl, hKeys.2] using hEn.2.1.1)
          hSome1 (hLive kB (by simp [demoLedger, ledgerKeys])) (by
          simp [BranchUpdateN.contract, contractN, contractNGo, Contract.apply, Contract.words,
            BranchHandlerN.toUpdate, Writes.put, Writes.nil, branchTransfer2, hKeys.1, hKeys.2, hNeAB.symm])
      rw [hFp, localSum_2, localSum_2, hR0, hR1,
        balContrib_patch0 kA _ _ hOwn0 (Nat.le_trans (by decide) hSz0),
        balContrib_patch0 kB _ _ hOwn1 (Nat.le_trans (by decide) hSz1), hSome0, hSome1]
      simp only [balContrib, hOwn0, hOwn1, beq_self_eq_true, ↓reduceIte]
      omega
    rcases hBranch with ⟨_, r, hComp, rfl⟩ | ⟨_, r, hComp, rfl⟩
    · dsimp only [branchTransfer2, Bind.bind, Scalar.bind, Pure.pure, Scalar.pure] at hComp
      obtain ⟨a', hSub, hRest⟩ := (succeeds_bind ..).mp hComp
      obtain ⟨b', hAdd, hRet⟩ := (succeeds_bind ..).mp hRest
      obtain ⟨hLe, rfl, hSubN⟩ := (checkedSub_eval_ok_iff ..).mp hSub
      obtain ⟨hLt, rfl, hAddN⟩ := (checkedAdd_eval_ok_iff ..).mp hAdd
      cases hRet
      exact hFinish _ _ rfl (by
        dsimp only at hLe hLt hSubN hAddN ⊢
        omega)
    · dsimp only [branchTransfer2, Bind.bind, Scalar.bind, Pure.pure, Scalar.pure] at hComp
      obtain ⟨a', hSub, hRest⟩ := (succeeds_bind ..).mp hComp
      obtain ⟨net, hSub1, hRest2⟩ := (succeeds_bind ..).mp hRest
      obtain ⟨b', hAdd, hRet⟩ := (succeeds_bind ..).mp hRest2
      obtain ⟨hLe, rfl, hSubN⟩ := (checkedSub_eval_ok_iff ..).mp hSub
      obtain ⟨hLe1, rfl, hNetN⟩ := (checkedSub_eval_ok_iff ..).mp hSub1
      obtain ⟨hLt, rfl, hAddN⟩ := (checkedAdd_eval_ok_iff ..).mp hAdd
      cases hRet
      exact hFinish _ _ rfl (by
        dsimp only at hLe hLe1 hLt hSubN hNetN hAddN ⊢
        omega)

/-- Concrete `BranchHandlerN` solvency theorem over `branchTransfer2` (ZERO free `hT`/`hF`!). -/
theorem branchTransfer2_preserves_solvency {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} (x : Query.Inputs (Fin 2)) (slot : UInt64)
    (hPid : x.pid = kPid) (hSync : ∀ i : Fin 2, x.acct i = c.acctOrEmpty (x.key i))
    (hKeys : x.key 0 = kA ∧ x.key 1 = kB)
    (hVaultLive : liveAt c kVault) (hLive : ∀ k ∈ demoLedger.keys, liveAt c k)
    (hSolv : demoLedger.Solvent kVault c.accts)
    (step : (branchTransfer2.model x slot).Outcome pda s c ok result) :
    demoLedger.Solvent kVault result :=
  branchHandlerN_preserves_solvency branchTransfer2 demoLedger kVault x slot step
    (fun i => match i with | ⟨0, _⟩ => hKeys.1.symm ▸ (by decide) | ⟨1, _⟩ => hKeys.2.symm ▸ (by decide))
    hVaultLive (fun q hq _ => hLive q hq) hSolv
    (fun _ _ hOk _ _ _ _ => branchTransfer2_local_conserved x slot hPid hSync hKeys hLive (hOk ▸ step))
    (fun _ _ hOk _ _ _ _ => branchTransfer2_local_conserved x slot hPid hSync hKeys hLive (hOk ▸ step))

/-! ### 3. Token-2022 Deposit `VerifiedCpiEffectHandler` & `VerifiedCpiClockHandler` + Concrete `DslLedgerReach` -/

private def t22DepSpl : SplTransferCall (Fin 7) (UInt64 × UInt64 × UInt64) UInt64 :=
  { src := 3, mint := 4, dst := 2, tokProg := 6, auth := .signer 5,
    amount := fun a _ => a.2.2, decimals := fun _ => 6 }

def t22DepositHandler : VerifiedCpiEffectHandler (Fin 7) 8 (UInt64 × UInt64 × UInt64) UInt64 where
  first := 0
  second := 1
  specs := [(0, acctSpec), (1, acctSpec)]
  distinct := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  read := do
    let a ← Query.word 0 0
    let b ← Query.word 1 0
    let amt ← Query.arg 0
    return (a, b, amt)
  compute r _ := checkedAdd r.1 r.2.2
  fields₁ _ _ a' := Writes.put 0 a' Writes.nil
  fields₂ r _ _ := Writes.put 0 r.2.1 Writes.nil
  effect := .splTransfer2022 t22DepSpl false

/-- Clock-guarded Token-2022 deposit handler requiring `slot ≥ 10`. -/
def t22DepositClockHandler : VerifiedCpiClockHandler (Fin 7) 8 (UInt64 × UInt64 × UInt64) UInt64 :=
  t22DepositHandler.withPreReadClock
    (allSlotsClockPred (DslLoop.SlotTable.mk' 0 0 8 1) (fun slot _ => Query.pure (decide (10 ≤ slot))) 7001)

private theorem t22Deposit_local_bound {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {result : Pubkey → Option ChainAcct} (x : Query.Inputs (Fin 7)) (slot : UInt64)
    (hPid : x.pid = kPid) (hSync : ∀ i : Fin 7, x.acct i = c.acctOrEmpty (x.key i))
    (hKeys : x.key 0 = kA ∧ x.key 1 = kB ∧ x.key 2 = kVault ∧ x.key 3 = kUserA)
    (hLive : ∀ k ∈ demoLedger.keys, liveAt c k)
    (step : (t22DepositHandler.model x slot c.acctOrEmpty).Outcome pda s c true result)
    (a : UInt64 × UInt64 × UInt64) (a' : UInt64) (fs₁ fs₂ : Contract.Words)
    (hEv : t22DepositHandler.eval x slot = .ok (a, a', fs₁, fs₂)) :
    demoLedger.singleContrib (x.key 0) result + demoLedger.singleContrib (x.key 1) result ≤
      demoLedger.singleContrib (x.key 0) c.accts + demoLedger.singleContrib (x.key 1) c.accts +
        (t22DepSpl.amount a a').toNat := by
  have hEn := step.1.mp rfl
  obtain ⟨_, hFull, hComp, rfl, rfl⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
  obtain ⟨hSat, _, hRd⟩ := (guardedRead_eval_ok_iff ..).mp hFull
  obtain ⟨hSz0, hOwn0, hSome0⟩ := acct_of_spec hPid (hSync 0)
    (hSat (0, acctSpec) (by simp [VerifiedCpiEffectHandler.toCpiHandler, t22DepositHandler]))
  obtain ⟨hSz1, hOwn1, hSome1⟩ := acct_of_spec hPid (hSync 1)
    (hSat (1, acctSpec) (by simp [VerifiedCpiEffectHandler.toCpiHandler, t22DepositHandler]))
  rw [hKeys.1] at hSz0 hOwn0 hSome0
  rw [hKeys.2.1] at hSz1 hOwn1 hSome1
  have hV : a = (byteArrayReadU64 (c.acctOrEmpty kA).data 0,
      byteArrayReadU64 (c.acctOrEmpty kB).data 0, byteArrayReadU64 x.ix 0) := by
    simp only [VerifiedCpiEffectHandler.toCpiHandler, t22DepositHandler, Bind.bind, Query.bind,
      Pure.pure, Query.pure, Query.word, Query.arg, Except.bind, Except.ok.injEq] at hRd
    rw [← hRd, hSync 0, hSync 1, hKeys.1, hKeys.2.1]
    rfl
  subst hV
  obtain ⟨hAddLt, rfl, hAddN⟩ := (checkedAdd_eval_ok_iff ..).mp hComp
  have hLocEn : (t22DepositHandler.localModel x slot).Enabled pda s c.acctOrEmpty := by
    unfold VerifiedCpiEffectHandler.model VerifiedCpiHandler2.cpiModel at hEn
    exact hEn.1
  have hEv' : t22DepositHandler.toCpiHandler.toCpiUpdate2.eval x slot = .ok (_, _, _, _) := hEv
  unfold VerifiedCpiEffectHandler.localModel VerifiedCpiHandler2.localModel
    Query.CpiUpdate2.localModel at hLocEn
  rw [hEv'] at hLocEn
  simp only [Query.CpiUpdate2.localContract, Contract.Enabled,
    VerifiedCpiEffectHandler.toCpiHandler, VerifiedCpiHandler2.toCpiUpdate2,
    t22DepositHandler, Writes.put, Writes.nil, hKeys.1, hKeys.2.1] at hLocEn
  have hNeAB : kA ≠ kB := by decide
  have hNeAV : kA ≠ kVault := by decide
  have hNeAU : kA ≠ kUserA := by decide
  have hNeBV : kB ≠ kVault := by decide
  have hNeBU : kB ≠ kUserA := by decide
  have hAppOther : ∀ (k : Pubkey), k ≠ kVault → k ≠ kUserA →
      (t22DepositHandler.model x slot c.acctOrEmpty).apply c.acctOrEmpty k =
        (t22DepositHandler.localModel x slot).apply c.acctOrEmpty k := fun k hNV hNU => by
    unfold VerifiedCpiEffectHandler.model
    rw [show t22DepositHandler.effect = .splTransfer2022 t22DepSpl false from rfl]
    simp only [VerifiedCpiHandler2.cpiModel, VerifiedCpiHandler.ofExcept, guardContract,
      Contract.apply, hEv, SplTransferCall.contract, Contract.splTransfer,
      t22DepSpl, hKeys.2.2.1, hKeys.2.2.2, hNU, hNV, ↓reduceIte]
    rfl
  let w0 := byteArrayReadU64 (c.acctOrEmpty kA).data 0
  let amt := byteArrayReadU64 x.ix 0
  have hR0 : result kA = some { c.acctOrEmpty kA with
      data := patch (c.acctOrEmpty kA).data 0 (u64ToLeBytes (w0 + amt)) } :=
    commit_word0 step hLocEn.1.1.1 hSome0 (hLive kA (by simp [demoLedger, ledgerKeys])) (by
      rw [hAppOther kA hNeAV hNeAU]
      unfold VerifiedCpiEffectHandler.localModel VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel
      rw [hEv']
      simp [Query.CpiUpdate2.localContract, Contract.apply, Contract.words,
        VerifiedCpiEffectHandler.toCpiHandler, VerifiedCpiHandler2.toCpiUpdate2,
        t22DepositHandler, Writes.put, Writes.nil, hKeys.1, hKeys.2.1, hNeAB, w0, amt])
  have hR1 : result kB = some { c.acctOrEmpty kB with
      data := patch (c.acctOrEmpty kB).data 0 (u64ToLeBytes (byteArrayReadU64 (c.acctOrEmpty kB).data 0)) } :=
    commit_word0 step hLocEn.2.1.1 hSome1 (hLive kB (by simp [demoLedger, ledgerKeys])) (by
      rw [hAppOther kB hNeBV hNeBU]
      unfold VerifiedCpiEffectHandler.localModel VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel
      rw [hEv']
      simp [Query.CpiUpdate2.localContract, Contract.apply, Contract.words,
        VerifiedCpiEffectHandler.toCpiHandler, VerifiedCpiHandler2.toCpiUpdate2,
        t22DepositHandler, Writes.put, Writes.nil, hKeys.1, hKeys.2.1, hNeAB.symm])
  rw [hKeys.1, hKeys.2.1, singleContrib_kA, singleContrib_kB, singleContrib_kA, singleContrib_kB,
    hR0, hR1, balContrib_patch0 kA _ _ hOwn0 (Nat.le_trans (by decide) hSz0),
    balContrib_patch0 kB _ _ hOwn1 (Nat.le_trans (by decide) hSz1), hSome0, hSome1]
  simp only [balContrib, hOwn0, hOwn1, beq_self_eq_true, ↓reduceIte, t22DepSpl]
  dsimp only [w0, amt] at hAddLt hAddN ⊢
  omega

private theorem ledgerKey_ne_spl {q : Pubkey} (hq : q ∈ demoLedger.keys) :
    q ≠ kVault ∧ q ≠ kUserA := by
  simp only [demoLedger, ledgerKeys, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals exact ⟨by decide, by decide⟩

private theorem clockDep_base_outcome {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {result : Pubkey → Option ChainAcct} {x : Query.Inputs (Fin 7)} {slot : UInt64}
    (step : (t22DepositClockHandler.model x slot c.acctOrEmpty).Outcome pda s c true result) :
    (t22DepositHandler.model x slot c.acctOrEmpty).Outcome pda s c true result := by
  have hEn := (guardContract_enabled ..).mp (step.1.mp rfl)
  refine ⟨iff_of_true rfl hEn.2, ?_⟩
  have h2 := step.2
  simp only [VerifiedCpiClockHandler.model, guardContract, ite_true] at h2 ⊢
  exact h2.trans (funext fun _ => rfl)

/-- Exercises `verifiedCpiEffect_spl2022_preserves_solvency` directly on `t22DepositHandler`
    with ZERO free `hLocal` hypothesis! -/
theorem t22Deposit_preserves_solvency {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} (x : Query.Inputs (Fin 7)) (slot : UInt64)
    (hPid : x.pid = kPid) (hSync : ∀ i : Fin 7, x.acct i = c.acctOrEmpty (x.key i))
    (hKeys : x.key 0 = kA ∧ x.key 1 = kB ∧ x.key 2 = kVault ∧ x.key 3 = kUserA)
    (hVaultLive : liveAt c kVault) (hLive : ∀ k ∈ demoLedger.keys, liveAt c k)
    (hSolv : demoLedger.Solvent kVault c.accts)
    (step : (t22DepositHandler.model x slot c.acctOrEmpty).Outcome pda s c ok result) :
    demoLedger.Solvent kVault result :=
  verifiedCpiEffect_spl2022_preserves_solvency true t22DepositHandler demoLedger kVault
    t22DepSpl false rfl x slot step (Or.inl (by simp [t22DepositHandler]))
    (by simp [t22DepSpl, hKeys.2.2.1]) (hKeys.1.symm ▸ by decide) (hKeys.2.1.symm ▸ by decide)
    hVaultLive
    (fun q hq _ _ hEq => by
      obtain ⟨hNV, hNU⟩ := ledgerKey_ne_spl hq
      simp only [t22DepSpl, hKeys.2.2.1, hKeys.2.2.2] at hEq
      exact hEq.elim (fun h => absurd h hNU) (fun h => absurd h hNV))
    (fun q hq _ _ _ _ => hLive q hq) hSolv
    (fun a bVal fs₁ fs₂ hOk hEv => t22Deposit_local_bound x slot hPid hSync hKeys hLive
      (hOk ▸ step) a bVal fs₁ fs₂ hEv)

/-- Exercises `verifiedCpiClock_spl2022_preserves_solvency` directly on `t22DepositClockHandler`
    with ZERO free `hLocal` hypothesis! -/
theorem t22DepositClock_preserves_solvency {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {ok : Bool} {result : Pubkey → Option ChainAcct} (x : Query.Inputs (Fin 7)) (slot : UInt64)
    (hPid : x.pid = kPid) (hSync : ∀ i : Fin 7, x.acct i = c.acctOrEmpty (x.key i))
    (hKeys : x.key 0 = kA ∧ x.key 1 = kB ∧ x.key 2 = kVault ∧ x.key 3 = kUserA)
    (hVaultLive : liveAt c kVault) (hLive : ∀ k ∈ demoLedger.keys, liveAt c k)
    (hSolv : demoLedger.Solvent kVault c.accts)
    (step : (t22DepositClockHandler.model x slot c.acctOrEmpty).Outcome pda s c ok result) :
    demoLedger.Solvent kVault result :=
  verifiedCpiClock_spl2022_preserves_solvency true t22DepositClockHandler demoLedger kVault
    t22DepSpl false rfl x slot step
    (Or.inl (by simp [t22DepositClockHandler, VerifiedCpiEffectHandler.withPreReadClock, t22DepositHandler]))
    (by simp [t22DepSpl, hKeys.2.2.1]) (hKeys.1.symm ▸ by decide) (hKeys.2.1.symm ▸ by decide)
    hVaultLive
    (fun q hq _ _ hEq => by
      obtain ⟨hNV, hNU⟩ := ledgerKey_ne_spl hq
      simp only [t22DepSpl, hKeys.2.2.1, hKeys.2.2.2] at hEq
      exact hEq.elim (fun h => absurd h hNU) (fun h => absurd h hNV))
    (fun q hq _ _ _ _ => hLive q hq) hSolv
    (fun a bVal fs₁ fs₂ hOk _ hEv => t22Deposit_local_bound x slot hPid hSync hKeys hLive
      (clockDep_base_outcome (hOk ▸ step)) a bVal fs₁ fs₂ hEv)

/-! ### 4. Concrete Multi-Op `DslLedgerReach` Chain (3 Real Handler Steps, Zero Arbitrary `hStep`!) -/

private def mkDemoDb (balA balB balFee balVault balUser : UInt64) : Pubkey → Option ChainAcct :=
  fun k =>
    if k == kA then some ⟨kA, kPid, 1000, mkAcctData balA, false⟩
    else if k == kB then some ⟨kB, kPid, 1000, mkAcctData balB, false⟩
    else if k == kFee then some ⟨kFee, kPid, 1000, mkAcctData balFee, false⟩
    else if k == kVault then some ⟨kVault, splToken2022ProgId, 1000, mkSplData balVault, false⟩
    else if k == kUserA then some ⟨kUserA, splToken2022ProgId, 1000, mkSplData balUser, false⟩
    else none

private theorem mkDemoDb_live_and_key (balA balB balFee balVault balUser : UInt64) :
    ∀ k r, mkDemoDb balA balB balFee balVault balUser k = some r → r.lamports ≠ 0 ∧ r.key = k := by
  intro k r hr
  have hL : (1000 : UInt64) ≠ 0 := by decide
  unfold mkDemoDb at hr
  split at hr
  · exact Option.some.inj hr ▸ ⟨hL, (beq_iff_eq.mp ‹_›).symm⟩
  · split at hr
    · exact Option.some.inj hr ▸ ⟨hL, (beq_iff_eq.mp ‹_›).symm⟩
    · split at hr
      · exact Option.some.inj hr ▸ ⟨hL, (beq_iff_eq.mp ‹_›).symm⟩
      · split at hr
        · exact Option.some.inj hr ▸ ⟨hL, (beq_iff_eq.mp ‹_›).symm⟩
        · split at hr
          · exact Option.some.inj hr ▸ ⟨hL, (beq_iff_eq.mp ‹_›).symm⟩
          · cases hr

private def mkDemoChain (balA balB balFee balVault balUser slot : UInt64) : Chain :=
  { accts := mkDemoDb balA balB balFee balVault balUser, slot := slot,
    keysConsistent := fun k r hr => (mkDemoDb_live_and_key balA balB balFee balVault balUser k r hr).2 }

private def chain0 : Chain := mkDemoChain 60 30 10 100 50 40
private def scopeAll : Scope :=
  ⟨kPid, [⟨kA, true⟩, ⟨kB, true⟩, ⟨kFee, true⟩, ⟨kVault, true⟩, ⟨kUserA, true⟩, ⟨kAuth, false⟩], [kAuth]⟩

private def xfer3Inputs (c : Chain) (amt : UInt64) : Query.Inputs (Fin 3) :=
  ⟨fun i => match i.val with | 0 => kA | 1 => kB | _ => kFee,
   fun i => c.acctOrEmpty (match i.val with | 0 => kA | 1 => kB | _ => kFee),
   fun _ => true, fun _ => false, ⟨(u64ToLeBytes amt).toArray⟩, kPid, []⟩

private def branch2Inputs (c : Chain) (amt : UInt64) : Query.Inputs (Fin 2) :=
  ⟨fun i => match i.val with | 0 => kA | _ => kB,
   fun i => c.acctOrEmpty (match i.val with | 0 => kA | _ => kB),
   fun _ => true, fun _ => false, ⟨(u64ToLeBytes amt).toArray⟩, kPid, []⟩

private theorem except_ok_of_beq {α : Type} [BEq α] [LawfulBEq α] {e : Except UInt64 α} {v : α}
    (h : (match e with | .ok a => a == v | .error _ => false) = true) : e = .ok v := by
  cases e with
  | error _ => exact Bool.noConfusion h
  | ok a => exact congrArg Except.ok (beq_iff_eq.mp h)

private theorem fits_word0 (v : UInt64) : Contract.Fits 16 [(0, v)] := fun p hM => by
  simp only [List.mem_singleton] at hM
  subst hM
  exact show (0 : UInt64).toNat + 8 ≤ 16 from by decide

private theorem patch0_60_50 : patch (mkAcctData 60) 0 (u64ToLeBytes 50) = mkAcctData 50 := by decide +kernel
private theorem patch0_30_40 : patch (mkAcctData 30) 0 (u64ToLeBytes 40) = mkAcctData 40 := by decide +kernel
private theorem patch0_10_10 : patch (mkAcctData 10) 0 (u64ToLeBytes 10) = mkAcctData 10 := by decide +kernel
private theorem patch0_50_40 : patch (mkAcctData 50) 0 (u64ToLeBytes 40) = mkAcctData 40 := by decide +kernel
private theorem patch0_40_49 : patch (mkAcctData 40) 0 (u64ToLeBytes 49) = mkAcctData 49 := by decide +kernel

/-- Concrete 3-step heterogeneous `DslLedgerReach` solvency witness (ZERO arbitrary `hStep`!):
    1. `DslLedgerStep.handlerN transfer3Handler`: `kA: 60->50, kB: 30->40, kFee: 10, vault: 100`.
    2. `DslLedgerStep.branchN branchTransfer2` (`slot = 50`, fee-burning): `kA: 50->40, kB: 40->49`.
    3. `DslLedgerStep.externalDonation`: vault `+15` (`100 -> 115`), ending with `total = 99 ≤ 115`! -/
theorem multiOp_concrete_dslLedgerReach_solvency :
    let db1 := (transfer3Handler.model (xfer3Inputs chain0 10) 40).commit scopeAll chain0
    let c1 : Chain := mkDemoChain 50 40 10 100 50 50
    let db2 := (branchTransfer2.model (branch2Inputs c1 10) 50).commit scopeAll c1
    let c2 : Chain := mkDemoChain 40 49 10 100 50 60
    let db3 := mkDemoDb 40 49 10 115 50
    db1 = c1.accts ∧ db2 = c2.accts ∧
    DslLedgerReach demoLedger kVault chain0.accts db3 ∧
    demoLedger.Solvent kVault db3 := by
  let x1 := xfer3Inputs chain0 10
  let db1 := (transfer3Handler.model x1 40).commit scopeAll chain0
  let c1 : Chain := mkDemoChain 50 40 10 100 50 50
  let x2 := branch2Inputs c1 10
  let db2 := (branchTransfer2.model x2 50).commit scopeAll c1
  let c2 : Chain := mkDemoChain 40 49 10 100 50 60
  let db3 := mkDemoDb 40 49 10 115 50
  have hEv1 : transfer3Handler.toUpdateN.eval x1 40 =
      .ok (fun i : Fin 3 => match i.val with | 0 => [(0, 50)] | 1 => [(0, 40)] | _ => [(0, 10)]) :=
    (UpdateN.eval_ok ..).mpr ⟨by decide, (60, 30, 10, 10), except_ok_of_beq (by decide +kernel),
      (50, 40), except_ok_of_beq (by decide +kernel),
      funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl⟩
  have hEn1 : (transfer3Handler.model x1 40).Enabled (fun _ _ => True) scopeAll chain0.acctOrEmpty := by
    rw [VerifiedHandlerN.model, UpdateN.model, hEv1]
    dsimp only [UpdateN.contract, contractN, VerifiedHandlerN.toUpdateN, transfer3Handler]
    exact contractNGo_enabled 3 _ _ (.require true) rfl (fun _ => rfl) (by decide)
      (fun | ⟨0, _⟩ => ⟨rfl, rfl, fits_word0 50⟩
           | ⟨1, _⟩ => ⟨rfl, rfl, fits_word0 40⟩
           | ⟨2, _⟩ => ⟨rfl, rfl, fits_word0 10⟩)
  have hStep1 : (transfer3Handler.model x1 40).Outcome (fun _ _ => True) scopeAll chain0 true db1 :=
    ⟨iff_of_true rfl hEn1, rfl⟩
  have hLive0 : ∀ k ∈ demoLedger.keys, liveAt chain0 k :=
    fun k _ r hr => (mkDemoDb_live_and_key 60 30 10 100 50 k r hr).1
  have hD1 : DslLedgerStep demoLedger kVault chain0.accts db1 :=
    .handlerN transfer3Handler x1 40 hStep1 (by decide)
      (fun r hr => (mkDemoDb_live_and_key 60 30 10 100 50 kVault r hr).1)
      (fun q hq _ => hLive0 q hq)
      (fun hOk _ => transfer3_local_conserved x1 40 rfl (fun _ => rfl) ⟨rfl, rfl, rfl⟩ hLive0 (hOk ▸ hStep1))
  have hDb1Eq : db1 = c1.accts := funext fun k => by
    have hC1 : ∀ q, db1 q = (UpdateN.contract (fun i => x1.key i)
        (transfer3Handler.toUpdateN.eval x1 40)).commit scopeAll chain0 q := fun _ => rfl
    by_cases hA : k = kA
    · subst hA
      rw [hC1, hEv1]
      simp [UpdateN.contract, contractN, contractNGo, Contract.commit, Contract.apply, Contract.words,
        x1, xfer3Inputs, chain0, c1, mkDemoChain, scopeAll, mkDemoDb, Chain.acctOrEmpty,
        metaIsWritable, show kA ≠ kB by decide, show kA ≠ kFee by decide, patch0_60_50]
    · by_cases hB : k = kB
      · subst hB
        rw [hC1, hEv1]
        simp [UpdateN.contract, contractN, contractNGo, Contract.commit, Contract.apply, Contract.words,
          x1, xfer3Inputs, chain0, c1, mkDemoChain, scopeAll, mkDemoDb, Chain.acctOrEmpty,
          metaIsWritable, show kB ≠ kA by decide, show kB ≠ kFee by decide, patch0_30_40]
      · by_cases hF : k = kFee
        · subst hF
          rw [hC1, hEv1]
          simp [UpdateN.contract, contractN, contractNGo, Contract.commit, Contract.apply, Contract.words,
            x1, xfer3Inputs, chain0, c1, mkDemoChain, scopeAll, mkDemoDb, Chain.acctOrEmpty,
            metaIsWritable, show kFee ≠ kA by decide, show kFee ≠ kB by decide, patch0_10_10]
        · rw [transfer3Handler.nonTarget_unchanged x1 40 hStep1
            (fun | ⟨0, _⟩ => hA | ⟨1, _⟩ => hB | ⟨2, _⟩ => hF)
            (fun r hr => (mkDemoDb_live_and_key 60 30 10 100 50 k r hr).1)]
          simp [chain0, c1, mkDemoChain, mkDemoDb, beq_false_of_ne hA, beq_false_of_ne hB, beq_false_of_ne hF]
  have hEv2 : branchTransfer2.toUpdate.eval x2 50 =
      .ok (fun i : Fin 2 => match i.val with | 0 => [(0, 40)] | _ => [(0, 49)]) :=
    (BranchUpdateN.eval_ok ..).mpr ⟨by decide, (50, 40, 10), except_ok_of_beq (by decide +kernel),
      Or.inr ⟨by rfl, (40, 49), except_ok_of_beq (by decide +kernel),
        funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl⟩⟩
  have hEn2 : (branchTransfer2.model x2 50).Enabled (fun _ _ => True) scopeAll c1.acctOrEmpty := by
    rw [BranchHandlerN.model, BranchUpdateN.model, hEv2]
    dsimp only [BranchUpdateN.contract, contractN, BranchHandlerN.toUpdate, branchTransfer2]
    exact contractNGo_enabled 2 _ _ (.require true) rfl (fun _ => rfl) (by decide)
      (fun | ⟨0, _⟩ => ⟨rfl, rfl, fits_word0 40⟩ | ⟨1, _⟩ => ⟨rfl, rfl, fits_word0 49⟩)
  have hStep2 : (branchTransfer2.model x2 50).Outcome (fun _ _ => True) scopeAll c1 true db2 :=
    ⟨iff_of_true rfl hEn2, rfl⟩
  have hLive1 : ∀ k ∈ demoLedger.keys, liveAt c1 k :=
    fun k _ r hr => (mkDemoDb_live_and_key 50 40 10 100 50 k r hr).1
  have hD2 : DslLedgerStep demoLedger kVault c1.accts db2 :=
    .branchN branchTransfer2 x2 50 hStep2 (by decide)
      (fun r hr => (mkDemoDb_live_and_key 50 40 10 100 50 kVault r hr).1)
      (fun q hq _ => hLive1 q hq)
      (fun _ _ hOk _ _ _ _ => branchTransfer2_local_conserved x2 50 rfl (fun _ => rfl) ⟨rfl, rfl⟩ hLive1 (hOk ▸ hStep2))
      (fun _ _ hOk _ _ _ _ => branchTransfer2_local_conserved x2 50 rfl (fun _ => rfl) ⟨rfl, rfl⟩ hLive1 (hOk ▸ hStep2))
  have hDb2Eq : db2 = c2.accts := funext fun k => by
    have hC2 : ∀ q, db2 q = (BranchUpdateN.contract (fun i => x2.key i)
        (branchTransfer2.toUpdate.eval x2 50)).commit scopeAll c1 q := fun _ => rfl
    by_cases hA : k = kA
    · subst hA
      rw [hC2, hEv2]
      simp [BranchUpdateN.contract, contractN, contractNGo, Contract.commit, Contract.apply, Contract.words,
        x2, branch2Inputs, c1, c2, mkDemoChain, scopeAll, mkDemoDb, Chain.acctOrEmpty,
        metaIsWritable, show kA ≠ kB by decide, patch0_50_40]
    · by_cases hB : k = kB
      · subst hB
        rw [hC2, hEv2]
        simp [BranchUpdateN.contract, contractN, contractNGo, Contract.commit, Contract.apply, Contract.words,
          x2, branch2Inputs, c1, c2, mkDemoChain, scopeAll, mkDemoDb, Chain.acctOrEmpty,
          metaIsWritable, show kB ≠ kA by decide, patch0_40_49]
      · rw [branchTransfer2.nonTarget_unchanged x2 50 hStep2 (fun | ⟨0, _⟩ => hA | ⟨1, _⟩ => hB)
          (fun r hr => (mkDemoDb_live_and_key 50 40 10 100 50 k r hr).1)]
        simp [c1, c2, mkDemoChain, mkDemoDb, beq_false_of_ne hA, beq_false_of_ne hB]
  have hD3 : DslLedgerStep demoLedger kVault c2.accts db3 :=
    .externalDonation
      (fun k hk => by
        obtain ⟨hNV, _⟩ := ledgerKey_ne_spl hk
        simp [c2, mkDemoChain, db3, mkDemoDb, beq_false_of_ne hNV])
      (by
        show vaultSplBalance c2.accts kVault ≤ vaultSplBalance db3 kVault
        decide +kernel)
  have hReach : DslLedgerReach demoLedger kVault chain0.accts db3 :=
    .tail (.tail (.tail (.refl chain0.accts) (hDb1Eq ▸ hD1)) (hDb2Eq ▸ hD2)) hD3
  have hSolv0 : demoLedger.Solvent kVault chain0.accts := by
    show demoLedger.total chain0.accts ≤ vaultSplBalance chain0.accts kVault
    decide +kernel
  exact ⟨hDb1Eq, hDb2Eq, hReach, dslLedgerReach_preserves_solvency hReach hSolv0⟩

/-! ### 5. Concrete Token-2022 170B `ImmutableOwner` ATA Runtime Solvency Witness (#6) -/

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

private def natLedger : KeyedLedger Nat Nat := ⟨[0, 1], by decide, fun _ v => v⟩

theorem concrete_token2022_ata170_vault_solvency :
    let db : Nat → Nat := fun i => if i == 0 then 15 else if i == 1 then 5 else 0
    let db' : Nat → Nat := fun i => if i == 0 then 25 else if i == 1 then 5 else 0
    let res := token2022CpiHandler ata170Mem ata170Inv
    res.1 = 0 ∧ natLedger.total db = 20 ∧
    natLedger.total db' ≤ (memReadU64 res.2 (ata170Dst.dataPtr + 64)).toNat := by
  have hOk : token2022CpiHandler ata170Mem ata170Inv =
      (0, (token2022CpiHandler ata170Mem ata170Inv).2) := Prod.ext (by decide +kernel) rfl
  let db : Nat → Nat := fun i => if i == 0 then 15 else if i == 1 then 5 else 0
  let db' : Nat → Nat := fun i => if i == 0 then 25 else if i == 1 then 5 else 0
  have hPreBal : (memReadU64 ata170Mem (ata170Dst.dataPtr + 64)).toNat = 20 := by decide +kernel
  have hAmt : (memReadU64 ata170Mem (ata170Inv.dataPtr + 1)).toNat = 10 := by decide +kernel
  have hStep := token2022_cpi_vault_solvency_step natLedger [0] db db' true
    ((isToken2022InvB_iff _ _).mp (by decide +kernel)) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) hOk
    (fun k _ hNot => by
      have hNe : k ≠ 0 := by simpa [List.mem_singleton] using hNot
      simp only [natLedger, db, db', beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte])
    (by
      simp only [↓reduceIte, hPreBal]
      exact show natLedger.total db ≤ 20 from by decide)
    (by
      simp only [↓reduceIte, hAmt]
      exact show natLedger.localSum [0] db' ≤ natLedger.localSum [0] db + 10 from by decide)
  simp only [↓reduceIte] at hStep
  exact ⟨by decide +kernel, rfl, hStep⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLedgerExt."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLedgerExtTest."

end LeanSVM.Verify.DslLedgerExtTest
