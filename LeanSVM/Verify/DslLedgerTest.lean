import LeanSVM.Verify.DslLedger
/-! # End-to-End Tests for `LeanSVM.Verify.DslLedger` (Core 5-bucket + `Svm.Reach` + Share-Pool) -/
set_option autoImplicit false
namespace LeanSVM.Verify.DslLedgerTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslLedger
private abbrev withData (a : ChainAcct) (d : ByteArray) : ChainAcct := { a with data := d }
private abbrev liveAt (c : Chain) (k : Pubkey) : Prop := ∀ r, c.accts k = some r → r.lamports ≠ 0
private abbrev CpiVaultDisj (x : Query.Inputs (Fin 8)) (ks : List Pubkey) (vaultKey : Pubkey) (c : Chain) : Prop :=
  vaultKey ≠ x.key 0 ∧ vaultKey ≠ x.key 1 ∧ liveAt c vaultKey ∧ (x.key 4 ∉ ks ∧ x.key 6 ∉ ks) ∧
  (x.key 4 ≠ x.key 0 ∧ x.key 4 ≠ x.key 1 ∧ x.key 6 ≠ x.key 0 ∧ x.key 6 ≠ x.key 1) ∧ (∀ k ∈ ks, liveAt c k)
private abbrev progSpec {n : Nat} (sz : UInt64) (mag : UInt64) : AccountSpec (Fin n) :=
  { writable := true, owner := .program, minSize := sz, magic := some (0, mag) }
private theorem scalar_add_ok {a b r : UInt64} (h : (Scalar.add a b).eval = .ok r) :
    a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b := by
  simp only [Scalar.add] at h
  split at h
  · exact ⟨‹_›, (Except.ok.inj h).symm⟩
  · cases h
private theorem scalar_sub_ok {a b r : UInt64} (h : (Scalar.sub a b).eval = .ok r) : b ≤ a ∧ r = a - b := by
  simp only [Scalar.sub] at h
  split at h
  · exact ⟨‹_›, (Except.ok.inj h).symm⟩
  · cases h
private theorem scalar_sub_add_ok {a b d : UInt64} {r : UInt64 × UInt64}
    (h : (do return (← Scalar.sub a d, ← Scalar.add b d)).eval = .ok r) :
    d ≤ a ∧ b.toNat + d.toNat < 2 ^ 64 ∧ r = (a - d, b + d) := by
  obtain ⟨c', hSub, hRest⟩ := Scalar.eval_ok_bind.mp h
  obtain ⟨f', hAdd, hTup⟩ := Scalar.eval_ok_bind.mp hRest
  obtain ⟨hLe, rfl⟩ := scalar_sub_ok hSub
  obtain ⟨hNw, rfl⟩ := scalar_add_ok hAdd
  exact ⟨hLe, hNw, (Except.ok.inj hTup).symm⟩
private theorem rdByte_patch_disj {ba : ByteArray} {o j : Nat} {v : UInt64} (h : j < o ∨ o + 8 ≤ j) :
    byteArrayRead (patch ba o (u64ToLeBytes v)) j = byteArrayRead ba j := by
  have hLen : (u64ToLeBytes v).length = 8 := rfl
  by_cases hj : j < ba.size
  · rw [patch_byte hj]
    rcases h with hlt | hge
    · simp [byteArrayRead, hj, ite_eq_right (by omega : ¬ o ≤ j)]
    · simp [byteArrayRead, hj, List.getElem?_eq_none (by omega : (u64ToLeBytes v).length ≤ j - o)]
  · simp [byteArrayRead, patch_size, hj]
private theorem rdU64_patch_disj {ba : ByteArray} {o₁ o₂ : Nat} {v : UInt64} (h : o₂ + 8 ≤ o₁ ∨ o₁ + 8 ≤ o₂) :
    byteArrayReadU64 (patch ba o₁ (u64ToLeBytes v)) o₂ = byteArrayReadU64 ba o₂ := by
  simp only [byteArrayReadU64, byteArrayReadU32]
  repeat rw [rdByte_patch_disj (by omega)]
private theorem patch2_reads (ba : ByteArray) (v₁ v₂ : UInt64) (hSz : 24 ≤ ba.size) :
    byteArrayReadU64 (patch (patch ba 8 (u64ToLeBytes v₁)) 16 (u64ToLeBytes v₂)) 0 = byteArrayReadU64 ba 0 ∧
    byteArrayReadU64 (patch (patch ba 8 (u64ToLeBytes v₁)) 16 (u64ToLeBytes v₂)) 8 = v₁ ∧
    byteArrayReadU64 (patch (patch ba 8 (u64ToLeBytes v₁)) 16 (u64ToLeBytes v₂)) 16 = v₂ :=
  ⟨by rw [rdU64_patch_disj (Or.inl (by decide)), rdU64_patch_disj (Or.inl (by decide))],
    by rw [rdU64_patch_disj (Or.inl (by decide)), Contract.byteArrayReadU64_patch_u64 (by omega)],
    Contract.byteArrayReadU64_patch_u64 ((patch_size _ _ _).symm ▸ by omega)⟩
private theorem commit_target_some {a : Contract} {pda : Pubkey → Pubkey → Prop} {s : Scope} {c : Chain}
    {result : Pubkey → Option ChainAcct} {k : Pubkey} (step : a.Outcome pda s c true result)
    (hWr : metaIsWritable s.metas k = true) (hLive : (c.acctOrEmpty k).lamports ≠ 0)
    (hLamp : (a.apply c.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports) :
    result k = some (a.apply c.acctOrEmpty k) := by
  simp only [step.2, Contract.commit, hWr, ↓reduceIte, hLamp, beq_iff_eq, hLive]
private theorem commit_unchanged {a : Contract} {pda : Pubkey → Pubkey → Prop} {s : Scope} {c : Chain}
    {result : Pubkey → Option ChainAcct} {k : Pubkey} (step : a.Outcome pda s c true result)
    (hApp : a.apply c.acctOrEmpty k = c.acctOrEmpty k) (hLive : liveAt c k) : result k = c.accts k := by
  by_cases hWr : metaIsWritable s.metas k = true
  · cases h : c.accts k with
    | none => simp [step.2, Contract.commit, hWr, hApp, Chain.acctOrEmpty, h]
    | some r => simp [step.2, Contract.commit, hWr, hApp, Chain.acctOrEmpty, h, hLive r h]
  · simp [step.2, Contract.commit, hWr]
private theorem acct_spec_sat {n : Nat} {c : Chain} {x : Query.Inputs (Fin n)} {i : Fin n} {pid : Pubkey}
    {sz mag : UInt64} (hPos : 0 < sz.toNat) (hPid : x.pid = pid) (hSync : x.acct i = c.acctOrEmpty (x.key i))
    (hS : AccountSpec.Sat x i (progSpec sz mag)) :
    sz.toNat ≤ (c.acctOrEmpty (x.key i)).data.size ∧ (c.acctOrEmpty (x.key i)).owner = pid ∧
    byteArrayReadU64 (c.acctOrEmpty (x.key i)).data 0 = mag ∧ c.accts (x.key i) = some (c.acctOrEmpty (x.key i)) := by
  have hSz : sz.toNat ≤ (c.acctOrEmpty (x.key i)).data.size := by simpa [hSync] using hS.minSize_le
  refine ⟨hSz, by simpa [hSync, hPid] using hS.owner, by simpa [hSync] using hS.magic 0 mag rfl, ?_⟩
  cases h : c.accts (x.key i) with
  | none => exact absurd (by simpa [Chain.acctOrEmpty, h] using hSz) (Nat.not_le_of_gt hPos)
  | some _ => simp [Chain.acctOrEmpty, h]
private theorem words_put_self (k : Pubkey) (o : UInt64) (on : Nat) (ho : o.toNat = on) (v : UInt64) (db : AccountDb) :
    (Contract.words k (Writes.put o v Writes.nil).words).apply db k =
      withData (db k) (patch (db k).data on (u64ToLeBytes v)) := by
  simp [Writes.put, Writes.nil, Contract.words, Contract.apply, withData, ho]
private def xferHandler (sz1 mag0 mag1 o₂ evTag : UInt64) :
    VerifiedHandler2 (Fin 3) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) :=
  { first := 0, second := 1, specs := [(0, progSpec 24 mag0), (1, progSpec sz1 mag1), (2, { signer := true })]
    distinct := [(0, 1), (0, 2), (1, 2)], read := do return (← Query.word 0 8, ← Query.word 1 o₂, ← Query.arg 0)
    compute := fun v _ => do return (← Scalar.sub v.1 v.2.2, ← Scalar.add v.2.1 v.2.2)
    fields₁ := fun _ _ r => Writes.put 8 r.1 Writes.nil, fields₂ := fun _ _ r => Writes.put o₂ r.2 Writes.nil
    event := fun _ _ r => ⟨evTag, r.1, r.2, 0, 0⟩ }
private theorem xferHandler_commits {sz1 mag0 mag1 o₂ evTag : UInt64} (o2n : Nat) (hPos1 : 0 < sz1.toNat)
    (ho2 : o₂.toNat = o2n) {pid : Pubkey} {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop}
    {result : Pubkey → Option ChainAcct} {x : Query.Inputs (Fin 3)} {slot : UInt64} (hPid : x.pid = pid)
    (hSync0 : x.acct 0 = c.acctOrEmpty (x.key 0)) (hSync1 : x.acct 1 = c.acctOrEmpty (x.key 1))
    (step : ((xferHandler sz1 mag0 mag1 o₂ evTag).model x slot).Outcome pda s c true result)
    (hL0 : liveAt c (x.key 0)) (hL1 : liveAt c (x.key 1)) :
    ((24 : UInt64).toNat ≤ (c.acctOrEmpty (x.key 0)).data.size ∧ (c.acctOrEmpty (x.key 0)).owner = pid ∧
      byteArrayReadU64 (c.acctOrEmpty (x.key 0)).data 0 = mag0 ∧ c.accts (x.key 0) = some (c.acctOrEmpty (x.key 0))) ∧
    (sz1.toNat ≤ (c.acctOrEmpty (x.key 1)).data.size ∧ (c.acctOrEmpty (x.key 1)).owner = pid ∧
      byteArrayReadU64 (c.acctOrEmpty (x.key 1)).data 0 = mag1 ∧ c.accts (x.key 1) = some (c.acctOrEmpty (x.key 1))) ∧
    byteArrayReadU64 x.ix 0 ≤ byteArrayReadU64 (c.acctOrEmpty (x.key 0)).data 8 ∧
    (byteArrayReadU64 (c.acctOrEmpty (x.key 1)).data o2n).toNat + (byteArrayReadU64 x.ix 0).toNat < 2 ^ 64 ∧
    result (x.key 0) = some (withData (c.acctOrEmpty (x.key 0)) (patch (c.acctOrEmpty (x.key 0)).data 8
      (u64ToLeBytes (byteArrayReadU64 (c.acctOrEmpty (x.key 0)).data 8 - byteArrayReadU64 x.ix 0)))) ∧
    result (x.key 1) = some (withData (c.acctOrEmpty (x.key 1)) (patch (c.acctOrEmpty (x.key 1)).data o2n
      (u64ToLeBytes (byteArrayReadU64 (c.acctOrEmpty (x.key 1)).data o2n + byteArrayReadU64 x.ix 0)))) := by
  have hEn := step.1.mp rfl
  unfold VerifiedHandler2.model Query.Update2.model at hEn
  cases hEv : (xferHandler sz1 mag0 mag1 o₂ evTag).toUpdate2.eval x slot with
  | error e => exact absurd (hEv ▸ hEn) (by simp [Query.Update2.contract, Contract.Enabled])
  | ok p =>
    rcases p with ⟨fs₁, fs₂⟩
    rw [hEv] at hEn
    obtain ⟨_, v, hFull, r, hComp, rfl, rfl⟩ := (Query.Update2.eval_ok ..).mp hEv
    obtain ⟨hSat, hDistAll, hRd⟩ := (guardedRead_eval_ok_iff ..).mp hFull
    have hNe01 : x.key 0 ≠ x.key 1 := hDistAll (0, 1) (by simp [xferHandler])
    have hS0 := acct_spec_sat (by decide) hPid hSync0 (hSat (0, progSpec 24 mag0) (by simp [xferHandler]))
    have hS1 := acct_spec_sat hPos1 hPid hSync1 (hSat (1, progSpec sz1 mag1) (by simp [xferHandler]))
    have hV : v = (byteArrayReadU64 (x.acct 0).data 8, byteArrayReadU64 (x.acct 1).data o2n, byteArrayReadU64 x.ix 0) :=
      by simpa [xferHandler, Query.word, Query.arg, Bind.bind, Query.bind, Pure.pure, Query.pure, Except.bind, ho2]
        using hRd.symm
    subst hV
    rw [hSync0, hSync1] at hComp
    obtain ⟨hLe, hNw, rfl⟩ := scalar_sub_add_ok (by simpa [VerifiedHandler2.toUpdate2, xferHandler] using hComp)
    let c0 := c.acctOrEmpty (x.key 0)
    let c1 := c.acctOrEmpty (x.key 1)
    have hApp0 : ((xferHandler sz1 mag0 mag1 o₂ evTag).model x slot).apply c.acctOrEmpty (x.key 0) =
        withData c0 (patch c0.data 8 (u64ToLeBytes (byteArrayReadU64 c0.data 8 - byteArrayReadU64 x.ix 0))) := by
      rw [VerifiedHandler2.model, Query.Update2.model, hEv]
      exact (Query.Update2.words_other (x.key 1) (x.key 0) _ _ hNe01).trans (words_put_self (x.key 0) 8 8 rfl _ _)
    have hApp1 : ((xferHandler sz1 mag0 mag1 o₂ evTag).model x slot).apply c.acctOrEmpty (x.key 1) =
        withData c1 (patch c1.data o2n (u64ToLeBytes (byteArrayReadU64 c1.data o2n + byteArrayReadU64 x.ix 0))) := by
      rw [VerifiedHandler2.model, Query.Update2.model, hEv]
      dsimp only [Query.Update2.contract, Contract.apply, VerifiedHandler2.toUpdate2, xferHandler]
      rw [words_put_self (x.key 1) o₂ o2n ho2, Query.Update2.words_other (x.key 0) (x.key 1) _ _ (Ne.symm hNe01)]
    exact ⟨hS0, hS1, hLe, hNw,
      (commit_target_some (k := x.key 0) step hEn.1.1.1 (hL0 _ hS0.2.2.2) (by rw [hApp0])).trans (congrArg some hApp0),
      (commit_target_some (k := x.key 1) step hEn.2.1.1 (hL1 _ hS1.2.2.2) (by rw [hApp1])).trans (congrArg some hApp1)⟩
private theorem cpi2_targets_apply {n : Nat} {D : UInt64} {α β : Type} (h : VerifiedCpiHandler2 (Fin n) D α β)
    (spl : SplTransferCall (Fin n) α β) {pda : Pubkey → Pubkey → Prop} {s : Scope} {c : Chain}
    {x : Query.Inputs (Fin n)} {slot : UInt64} {a : α} {b : β} {fs₁ fs₂ : Contract.Words}
    (hEv : h.eval x slot = .ok (a, b, fs₁, fs₂)) (hDist : (h.first, h.second) ∈ h.distinct)
    (hDisj : x.key spl.src ≠ x.key h.first ∧ x.key spl.src ≠ x.key h.second ∧
      x.key spl.dst ≠ x.key h.first ∧ x.key spl.dst ≠ x.key h.second)
    (hEn : (h.splModel spl x slot c.acctOrEmpty).Enabled pda s c.acctOrEmpty) :
    (∀ p ∈ h.specs, p.2.Sat x p.1) ∧ x.key h.first ≠ x.key h.second ∧ h.read.eval x = .ok a ∧
    (h.compute a slot).eval = .ok b ∧ (h.fields₁ a slot b).words = fs₁ ∧ (h.fields₂ a slot b).words = fs₂ ∧
    (Contract.words (x.key h.first) fs₁).Enabled pda s c.acctOrEmpty ∧
    (Contract.words (x.key h.second) fs₂).Enabled pda s ((Contract.words (x.key h.first) fs₁).apply c.acctOrEmpty) ∧
    (h.splModel spl x slot c.acctOrEmpty).apply c.acctOrEmpty (x.key h.first) =
      (Contract.words (x.key h.first) fs₁).apply c.acctOrEmpty (x.key h.first) ∧
    (h.splModel spl x slot c.acctOrEmpty).apply c.acctOrEmpty (x.key h.second) =
      (Contract.words (x.key h.second) fs₂).apply ((Contract.words (x.key h.first) fs₁).apply c.acctOrEmpty)
        (x.key h.second) := by
  have hEvU : h.toCpiUpdate2.eval x slot = .ok (a, b, fs₁, fs₂) := hEv
  obtain ⟨_, hFull, hComp, hE₁, hE₂⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEvU
  obtain ⟨hSat, hDistAll, hRd⟩ := (guardedRead_eval_ok_iff ..).mp hFull
  have hNe01 : x.key h.first ≠ x.key h.second := hDistAll _ hDist
  have hL := hEn.1
  rw [VerifiedCpiHandler2.localModel, Query.CpiUpdate2.localModel, hEvU] at hL
  have hSpl : ∀ k, k ≠ x.key spl.src → k ≠ x.key spl.dst → (h.splModel spl x slot c.acctOrEmpty).apply c.acctOrEmpty k =
      ((Contract.words (x.key h.first) fs₁).seq (Contract.words (x.key h.second) fs₂)).apply c.acctOrEmpty k :=
    fun k hNs hNd => by
      unfold VerifiedCpiHandler2.splModel VerifiedCpiHandler2.cpiModel VerifiedCpiHandler2.splBody
        VerifiedCpiHandler.ofExcept VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel
      simp only [Contract.apply, hEv, hEvU, SplTransferCall.contract]
      exact (Contract.splTransfer_apply_other hNs hNd).trans rfl
  exact ⟨hSat, hNe01, hRd, hComp, hE₁, hE₂, hL.1, hL.2,
    (hSpl _ (Ne.symm hDisj.1) (Ne.symm hDisj.2.2.1)).trans
      (Query.Update2.words_other (x.key h.second) (x.key h.first) fs₂ _ hNe01),
    hSpl _ (Ne.symm hDisj.2.1) (Ne.symm hDisj.2.2.2)⟩
/-! ### 1. Core-Like 5-Bucket CPI Deposit & Withdraw (`after = splAfter`, Direct Handler Proofs) -/
def MAGIC_MKT : UInt64 := 0x4D4B5431
def MAGIC_USR : UInt64 := 0x55535231
def coreContrib (pid : Pubkey) (_k : Pubkey) : Option ChainAcct → Nat
  | none => 0
  | some a => if a.owner != pid then 0
    else if byteArrayReadU64 a.data 0 == MAGIC_MKT then
      (byteArrayReadU64 a.data 8).toNat + (byteArrayReadU64 a.data 16).toNat + (byteArrayReadU64 a.data 24).toNat
    else if byteArrayReadU64 a.data 0 == MAGIC_USR then
      (byteArrayReadU64 a.data 8).toNat + (byteArrayReadU64 a.data 16).toNat else 0
def coreLedger (pid : Pubkey) (ks : List Pubkey) (hNd : ks.Nodup) : LedgerSpec := ⟨ks, hNd, coreContrib pid⟩
def rebalanceLock : VerifiedHandler (Fin 2) 8 (UInt64 × UInt64 × UInt64) (UInt64 × UInt64) :=
  { target := 0, specs := [(0, progSpec 24 MAGIC_USR), (1, { signer := true })], distinct := [(0, 1)]
    read := do return (← Query.word 0 8, ← Query.word 0 16, ← Query.arg 0)
    compute := fun v _ => do return (← Scalar.sub v.1 v.2.2, ← Scalar.add v.2.1 v.2.2)
    fields := fun _ _ r => Writes.put 8 r.1 (Writes.put 16 r.2 Writes.nil)
    event := fun _ _ r => ⟨1, r.1, r.2, 0, 0⟩ }
abbrev accrueFee := xferHandler 32 MAGIC_USR MAGIC_MKT 24 2
/-- Core 1-target capital-to-lock rebalance preserves solvency directly via `VerifiedHandler`. -/
theorem core_rebalance_preserves_solvency {pid vaultKey : Pubkey} {ks : List Pubkey} (hNd : ks.Nodup) {c : Chain}
    {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct}
    (x : Query.Inputs (Fin 2)) (slot : UInt64) (hPid : x.pid = pid) (hSync0 : x.acct 0 = c.acctOrEmpty (x.key 0))
    (step : (rebalanceLock.model x slot).Outcome pda s c ok result) (hVNe : vaultKey ≠ x.key 0)
    (hVL : liveAt c vaultKey) (live : ∀ k ∈ ks, k ≠ x.key 0 → liveAt c k) (hL0 : liveAt c (x.key 0))
    (hSolv : (coreLedger pid ks hNd).Solvent vaultKey c.accts) : (coreLedger pid ks hNd).Solvent vaultKey result := by
  refine DslLedger.VerifiedHandler.preserves_solvency_of_local_vc rebalanceLock (coreLedger pid ks hNd) vaultKey x slot
    step hVNe hVL live hSolv fun hOk hEn => ?_
  subst hOk
  unfold VerifiedHandler.model Query.Update.model at hEn
  cases hEv : rebalanceLock.toUpdate.eval x slot with
  | error _ => exact absurd (hEv ▸ hEn) (by simp [Query.Update.contract, Contract.Enabled])
  | ok fs =>
    rw [hEv] at hEn
    obtain ⟨_, v, hFull, r, hComp, rfl⟩ := (Query.Update.eval_ok ..).mp hEv
    obtain ⟨hSat, _, hRd⟩ := (guardedRead_eval_ok_iff ..).mp hFull
    obtain ⟨hSz0, hOwn0, hMag0, hSome0⟩ :=
      acct_spec_sat (by decide) hPid hSync0 (hSat (0, progSpec 24 MAGIC_USR) (by simp [rebalanceLock]))
    have hV : v = (byteArrayReadU64 (x.acct 0).data 8, byteArrayReadU64 (x.acct 0).data 16, byteArrayReadU64 x.ix 0) :=
      by simpa [rebalanceLock, Query.word, Query.arg, Bind.bind, Query.bind, Pure.pure, Query.pure, Except.bind]
        using hRd.symm
    subst hV
    rw [hSync0] at hComp
    obtain ⟨hLe, hNw, rfl⟩ := scalar_sub_add_ok (by simpa [VerifiedHandler.toUpdate, rebalanceLock] using hComp)
    let c0 := c.acctOrEmpty (x.key 0)
    have hApp0 : (rebalanceLock.model x slot).apply c.acctOrEmpty (x.key 0) = withData c0 (patch (patch c0.data 8
        (u64ToLeBytes (byteArrayReadU64 c0.data 8 - byteArrayReadU64 x.ix 0))) 16
        (u64ToLeBytes (byteArrayReadU64 c0.data 16 + byteArrayReadU64 x.ix 0))) := by
      rw [VerifiedHandler.model, Query.Update.model, hEv]
      simp [Query.Update.contract, VerifiedHandler.toUpdate, rebalanceLock, Writes.put, Writes.nil, Contract.words,
        Contract.apply, withData, c0]
    have hRes0 :=
      (commit_target_some (k := x.key 0) step hEn.1.1 (hL0 _ hSome0) (by rw [hApp0])).trans (congrArg some hApp0)
    obtain ⟨hR0, hR8, hR16⟩ := patch2_reads c0.data (byteArrayReadU64 c0.data 8 - byteArrayReadU64 x.ix 0)
      (byteArrayReadU64 c0.data 16 + byteArrayReadU64 x.ix 0) hSz0
    have hLeN := UInt64.le_iff_toNat_le.mp hLe
    simp only [show rebalanceLock.target = 0 from rfl, KeyedLedger.singleContrib, coreLedger, hRes0, hSome0,
      coreContrib, hOwn0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hR0, hR8, hR16, hMag0, c0,
      (by decide : (MAGIC_USR == MAGIC_MKT) = false), BEq.rfl, UInt64.toNat_sub_of_le _ _ hLe, u64_add_toNat_noWrap hNw]
    split
    all_goals omega
/-- Core 2-target fee accrual (`user.C -= amt`, `mkt.F += amt`) preserves solvency directly via `VerifiedHandler2`. -/
theorem core_accrueFee_preserves_solvency {pid vaultKey : Pubkey} {ks : List Pubkey} (hNd : ks.Nodup) {c : Chain}
    {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct}
    (x : Query.Inputs (Fin 3)) (slot : UInt64) (hPid : x.pid = pid) (hSync0 : x.acct 0 = c.acctOrEmpty (x.key 0))
    (hSync1 : x.acct 1 = c.acctOrEmpty (x.key 1)) (hUIn : x.key 0 ∈ ks)
    (step : (accrueFee.model x slot).Outcome pda s c ok result) (hVNe₁ : vaultKey ≠ x.key 0)
    (hVNe₂ : vaultKey ≠ x.key 1) (hVL : liveAt c vaultKey)
    (live : ∀ k ∈ ks, k ≠ x.key 0 → k ≠ x.key 1 → liveAt c k) (hL0 : liveAt c (x.key 0)) (hL1 : liveAt c (x.key 1))
    (hSolv : (coreLedger pid ks hNd).Solvent vaultKey c.accts) : (coreLedger pid ks hNd).Solvent vaultKey result := by
  refine DslLedger.VerifiedHandler2.preserves_solvency_of_local_vc accrueFee (coreLedger pid ks hNd) vaultKey x slot
    step (Or.inl (by simp [accrueFee, xferHandler])) hVNe₁ hVNe₂ hVL live hSolv fun hOk _ => ?_
  subst hOk
  obtain ⟨⟨hSz0, hOwn0, hMag0, hSome0⟩, ⟨hSz1, hOwn1, hMag1, hSome1⟩, hLe, hNw, hRes0, hRes1⟩ :=
    xferHandler_commits 24 (by decide) rfl hPid hSync0 hSync1 step hL0 hL1
  have hLeN := UInt64.le_iff_toNat_le.mp hLe
  simp only [show accrueFee.first = 0 from rfl, show accrueFee.second = 1 from rfl, KeyedLedger.singleContrib,
    coreLedger, hUIn, hRes0, hRes1, hSome0, hSome1, coreContrib, hOwn0, hOwn1, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, hMag0, hMag1, (by decide : (MAGIC_USR == MAGIC_MKT) = false), BEq.rfl,
    rdU64_patch_disj (Or.inl (by decide : 0 + 8 ≤ 8)), rdU64_patch_disj (Or.inr (by decide : 8 + 8 ≤ 16)),
    rdU64_patch_disj (Or.inl (by decide : 0 + 8 ≤ 24)), rdU64_patch_disj (Or.inl (by decide : 8 + 8 ≤ 24)),
    rdU64_patch_disj (Or.inl (by decide : 16 + 8 ≤ 24)),
    Contract.byteArrayReadU64_patch_u64 (Nat.le_trans (by decide : 8 + 8 ≤ (24 : UInt64).toNat) hSz0),
    Contract.byteArrayReadU64_patch_u64 (Nat.le_trans (by decide : 24 + 8 ≤ (32 : UInt64).toNat) hSz1),
    UInt64.toNat_sub_of_le _ _ hLe, u64_add_toNat_noWrap hNw]
  split
  all_goals omega
def coreMarginSpl (isDep : Bool) : SplTransferCall (Fin 8) (UInt64 × UInt64) UInt64 :=
  { tokProg := 3, src := 4, mint := 5, dst := 6, amount := fun a _ => a.2, decimals := fun _ => 6
    auth := if isDep then .signer 7 else .pda 7 0x5641554C 1 (fun _ => 255) }
def coreMarginH (isDep : Bool) : VerifiedCpiHandler2 (Fin 8) 8 (UInt64 × UInt64) UInt64 :=
  { first := 0, second := 1, specs := [(0, progSpec 24 MAGIC_USR), (1, progSpec 32 MAGIC_MKT)], distinct := [(0, 1)]
    read := do return (← Query.word 0 8, ← Query.arg 0)
    compute := fun v _ => if isDep then Scalar.add v.1 v.2 else Scalar.sub v.1 v.2
    fields₁ := fun _ _ b => Writes.put 8 b Writes.nil, fields₂ := fun _ _ _ => Writes.nil
    after := splAfter (coreMarginSpl isDep) }
abbrev coreDepositSpl := coreMarginSpl true
abbrev coreWithdrawSpl := coreMarginSpl false
abbrev depositMargin := coreMarginH true
abbrev withdrawMargin := coreMarginH false
private theorem core_cpi_margin_solvency (isDep : Bool) {pid vaultKey : Pubkey} {ks : List Pubkey} (hNd : ks.Nodup)
    {c : Chain} {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct}
    (x : Query.Inputs (Fin 8)) (slot : UInt64) (hPid : x.pid = pid) (hSync0 : x.acct 0 = c.acctOrEmpty (x.key 0))
    (hMemW : isDep = false → x.key 0 ∈ ks)
    (step : ((coreMarginH isDep).splModel (coreMarginSpl isDep) x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hVK : vaultKey = if isDep then x.key 6 else x.key 4) (hCpi : CpiVaultDisj x ks vaultKey c)
    (hL0 : liveAt c (x.key 0)) (hL1 : liveAt c (x.key 1))
    (hSolv : (coreLedger pid ks hNd).Solvent vaultKey c.accts) : (coreLedger pid ks hNd).Solvent vaultKey result := by
  obtain ⟨hVNe₁, hVNe₂, hVL, hNotIn, hDisj, live⟩ := hCpi
  refine DslLedger.VerifiedCpiHandler2.preserves_solvency_of_spl_vc (coreMarginH isDep) isDep (coreLedger pid ks hNd)
    vaultKey (coreMarginSpl isDep) rfl x slot step (Or.inl (by simp [coreMarginH])) hVK hVNe₁ hVNe₂ hVL
    (fun k hk _ _ hS => False.elim (hS.elim (fun e => hNotIn.1 (e ▸ hk)) (fun e => hNotIn.2 (e ▸ hk))))
    (fun k hk _ _ _ _ => live k hk) hSolv fun a b fs₁ fs₂ hOk hEv => ?_
  subst hOk
  obtain ⟨hSat, hNe01, hRd, hComp, hE₁, hE₂, hEn0, _, hA0, hA1⟩ :=
    cpi2_targets_apply (coreMarginH isDep) (coreMarginSpl isDep) hEv (by simp [coreMarginH]) hDisj (step.1.mp rfl)
  obtain ⟨hSz0, hOwn0, hMag0, hSome0⟩ :=
    acct_spec_sat (by decide) hPid hSync0 (hSat (0, progSpec 24 MAGIC_USR) (by simp [coreMarginH]))
  have ⟨hF0, hF1, hAmt⟩ : (coreMarginH isDep).first = 0 ∧ (coreMarginH isDep).second = 1 ∧
      (coreMarginSpl isDep).amount a b = a.2 := ⟨rfl, rfl, rfl⟩
  rw [hF0, (hE₁.symm : fs₁ = (Writes.put 8 b Writes.nil).words)] at hEn0 hA0
  rw [hF0, hF1, (hE₂.symm : fs₂ = Writes.nil.words)] at hA1
  have hApp0 := hA0.trans (words_put_self (x.key 0) 8 8 rfl b c.acctOrEmpty)
  have hRes0 := (commit_target_some step hEn0.1.1 (hL0 _ hSome0) (by rw [hApp0])).trans (congrArg some hApp0)
  have hApp1 := hA1.trans (Query.Update2.words_other (x.key 0) (x.key 1) fs₁ c.acctOrEmpty (Ne.symm hNe01))
  have hRes1 := commit_unchanged step (by simpa [Writes.nil, Contract.words, Contract.apply] using hApp1) hL1
  have hA : a = (byteArrayReadU64 (x.acct 0).data 8, byteArrayReadU64 x.ix 0) := by
    simpa [coreMarginH, Query.word, Query.arg, Bind.bind, Query.bind, Pure.pure, Query.pure, Except.bind] using hRd.symm
  subst hA
  simp only [hF0, hF1, hAmt, KeyedLedger.singleContrib, coreLedger, hRes0, hRes1, hSome0, coreContrib, hOwn0,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, rdU64_patch_disj (Or.inl (by decide : 0 + 8 ≤ 8)), hMag0,
    (by decide : (MAGIC_USR == MAGIC_MKT) = false), BEq.rfl, rdU64_patch_disj (Or.inr (by decide : 8 + 8 ≤ 16)),
    Contract.byteArrayReadU64_patch_u64 (Nat.le_trans (by decide : 8 + 8 ≤ (24 : UInt64).toNat) hSz0)]
  cases isDep
  · obtain ⟨hLe, rfl⟩ := scalar_sub_ok (by simpa [coreMarginH, hSync0] using hComp)
    have hLeN := UInt64.le_iff_toNat_le.mp hLe
    simp only [UInt64.toNat_sub_of_le _ _ hLe, Bool.false_eq_true, hMemW rfl, ↓reduceIte]
    omega
  · obtain ⟨hNw, rfl⟩ := scalar_add_ok (by simpa [coreMarginH, hSync0] using hComp)
    simp only [u64_add_toNat_noWrap hNw, ↓reduceIte]
    split
    all_goals omega
/-- Core CPI deposit solvency directly from `depositMargin` (`after = splAfter coreDepositSpl`). -/
theorem core_deposit_preserves_solvency {pid vaultKey : Pubkey} {ks : List Pubkey} (hNd : ks.Nodup) {c : Chain}
    {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct}
    (x : Query.Inputs (Fin 8)) (slot : UInt64) (hPid : x.pid = pid) (hSync0 : x.acct 0 = c.acctOrEmpty (x.key 0))
    (step : (depositMargin.splModel coreDepositSpl x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hVD : vaultKey = x.key 6) (hCpi : CpiVaultDisj x ks vaultKey c) (hL0 : liveAt c (x.key 0))
    (hL1 : liveAt c (x.key 1)) (hSolv : (coreLedger pid ks hNd).Solvent vaultKey c.accts) :
    (coreLedger pid ks hNd).Solvent vaultKey result :=
  core_cpi_margin_solvency true hNd x slot hPid hSync0 Bool.noConfusion step hVD hCpi hL0 hL1 hSolv
/-- Core CPI withdraw solvency directly from `withdrawMargin` (`after = splAfter coreWithdrawSpl`). -/
theorem core_withdraw_preserves_solvency {pid vaultKey : Pubkey} {ks : List Pubkey} (hNd : ks.Nodup) {c : Chain}
    {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct}
    (x : Query.Inputs (Fin 8)) (slot : UInt64) (hPid : x.pid = pid) (hSync0 : x.acct 0 = c.acctOrEmpty (x.key 0))
    (hUIn : x.key 0 ∈ ks)
    (step : (withdrawMargin.splModel coreWithdrawSpl x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hVS : vaultKey = x.key 4) (hCpi : CpiVaultDisj x ks vaultKey c) (hL1 : liveAt c (x.key 1))
    (hSolv : (coreLedger pid ks hNd).Solvent vaultKey c.accts) : (coreLedger pid ks hNd).Solvent vaultKey result :=
  core_cpi_margin_solvency false hNd x slot hPid hSync0 (fun _ => hUIn) step hVS hCpi (hCpi.2.2.2.2.2 _ hUIn) hL1 hSolv
/-! ### 2. Clean-Room `Svm.H` Core Multi-Op `Reach` Solvency + Real Backing & Donation Witness -/
def svmCoreContrib (pid _k : Svm.Key) (a : Svm.Acct) : Nat :=
  if a.owner != pid then 0
  else if Svm.rd a.data 0 8 == 1 then Svm.rd a.data 8 8 + Svm.rd a.data 16 8 + Svm.rd a.data 24 8
  else if Svm.rd a.data 0 8 == 2 then Svm.rd a.data 8 8 + Svm.rd a.data 16 8 else 0
def svmCoreLedger (pid : Svm.Key) (ks : List Svm.Key) (hNd : ks.Nodup) : SvmLedgerSpec := ⟨ks, hNd, svmCoreContrib pid⟩
def svmVaultBacking (vaultKey : Svm.Key) (db : Svm.Db) : Nat := Svm.rd (db vaultKey).data 64 8
private theorem rd_zero_of_all_bt_zero {d : ByteArray} (hZ : ∀ j, Svm.bt d j = 0) (o : Nat) : ∀ n, Svm.rd d o n = 0
  | 0 => rfl
  | n + 1 => by simp [Svm.rd, hZ o, rd_zero_of_all_bt_zero hZ (o + 1) n]
theorem svmCoreLedger_protected (pid : Svm.Key) (ks : List Svm.Key) (hNd : ks.Nodup) :
    MultiOpLedger.SvmContribProtected pid (svmCoreLedger pid ks hNd) :=
  ⟨fun _ _ _ _ ho hd => by simp [svmCoreLedger, svmCoreContrib, ho, hd],
   fun _ _ _ hNe => by simp [svmCoreLedger, svmCoreContrib, bne_iff_ne, hNe], fun _ _ _ hZ => by
     simp only [svmCoreLedger, svmCoreContrib, rd_zero_of_all_bt_zero hZ]
     split
     all_goals rfl⟩
def svmRebalanceH : Svm.H :=
  { checks := [(.eq (.owner 0) .prog, 1), (.le (.lit 24) (.dlen 0), 2), (.eq (.fld 0 0 8) (.lit 2), 3),
      (.le (.arg 1 8) (.fld 0 8 8), 4), (.noCarry (.fld 0 16 8) (.arg 1 8), 5)]
    effs := [.put 0 8 8 (.sub (.fld 0 8 8) (.arg 1 8)), .put 0 16 8 (.add (.fld 0 16 8) (.arg 1 8))], cpi := none }
def svmFeeAccrualH : Svm.H :=
  { checks := [(.nodup 2, 1), (.eq (.owner 0) .prog, 2), (.eq (.owner 1) .prog, 3), (.le (.lit 24) (.dlen 0), 4),
      (.le (.lit 32) (.dlen 1), 5), (.eq (.fld 0 0 8) (.lit 2), 6), (.eq (.fld 1 0 8) (.lit 1), 7),
      (.le (.arg 1 8) (.fld 0 8 8), 8), (.noCarry (.fld 1 24 8) (.arg 1 8), 9)]
    effs := [.put 0 8 8 (.sub (.fld 0 8 8) (.arg 1 8)), .put 1 24 8 (.add (.fld 1 24 8) (.arg 1 8))], cpi := none }
def svmCoreProg (ks : List Svm.Key) (Wd : Svm.World) (ix : Svm.Ix) (db : Svm.Db) :=
  match Svm.bt ix.data 0 with
  | 0 => if ix.key 0 ∈ ks then Svm.run Wd svmRebalanceH ix db else .error 90
  | 1 => if ix.key 0 ∈ ks ∧ ix.key 1 ∈ ks then Svm.run Wd svmFeeAccrualH ix db else .error 91
  | _ => .error 99
private theorem svmRun_noCpi_eq {Wd : Svm.World} {h : Svm.H} (hNo : h.cpi = none) {ix : Svm.Ix} {db post : Svm.Db}
    (hOk : Svm.run Wd h ix db = .ok post) :
    (∀ p ∈ h.checks, Svm.evalC ix db p.1 = true) ∧ post = Svm.applyE ix db h.effs db := by
  unfold Svm.run at hOk
  cases hF : Svm.firstFail ix db h.checks with
  | some _ => simp [hF] at hOk
  | none =>
    exact ⟨(Svm.firstFail_none_iff ..).mp hF, (Except.ok.inj (ε := Nat) (by simpa [hF, hNo] using hOk)).symm⟩
private theorem pow256_8 : 256 ^ 8 = Svm.W64 := (Nat.pow_mul 2 8 8).symm
private theorem svm_xfer64 {a b d : Nat} (ha : a < Svm.W64) (hd : d < Svm.W64) (hLe : d ≤ a) (hNw : b + d < Svm.W64) :
    Svm.sub64 a d % 256 ^ 8 + (b + d) % Svm.W64 % 256 ^ 8 = a + b := by
  have hSubLt : a - d < Svm.W64 := Nat.lt_of_le_of_lt (Nat.sub_le a d) ha
  rw [pow256_8, Svm.sub64, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hd, (by omega : a + Svm.W64 - d = (a - d) + Svm.W64),
    Nat.add_mod_right, Nat.mod_eq_of_lt hSubLt, Nat.mod_eq_of_lt hSubLt, Nat.mod_eq_of_lt hNw, Nat.mod_eq_of_lt hNw]
  clear ha hd hNw hSubLt
  omega
private theorem svmRebalanceH_local_eq {Wd : Svm.World} {pid : Svm.Key} {ix : Svm.Ix} {db post : Svm.Db}
    (hProg : ix.prog = pid) (hOk : Svm.run Wd svmRebalanceH ix db = .ok post) :
    svmCoreContrib pid (ix.key 0) (post (ix.key 0)) = svmCoreContrib pid (ix.key 0) (db (ix.key 0)) := by
  obtain ⟨hChk, rfl⟩ := svmRun_noCpi_eq rfl hOk
  have hOwn := beq_iff_eq.mp (hChk (.eq (.owner 0) .prog, 1) (by simp [svmRebalanceH]))
  have hSz := of_decide_eq_true (hChk (.le (.lit 24) (.dlen 0), 2) (by simp [svmRebalanceH]))
  have hMag := beq_iff_eq.mp (hChk (.eq (.fld 0 0 8) (.lit 2), 3) (by simp [svmRebalanceH]))
  have hLe := of_decide_eq_true (hChk (.le (.arg 1 8) (.fld 0 8 8), 4) (by simp [svmRebalanceH]))
  have hNw := of_decide_eq_true (hChk (.noCarry (.fld 0 16 8) (.arg 1 8), 5) (by simp [svmRebalanceH]))
  dsimp only [Svm.eval] at hOwn hSz hMag hLe hNw
  have hSz16 : ∀ v, 16 + 8 ≤ (Svm.wr (db (ix.key 0)).data 8 8 v).size := fun _ => (Svm.wr_size _ _ _ _).symm ▸ by omega
  simp only [Svm.applyE, Svm.ap1, svmRebalanceH, Svm.upd_same, Svm.eval, svmCoreContrib,
    BitVec.eq_of_toNat_eq (hProg ▸ hOwn), bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Svm.rd_wr_disjoint _ 16 8 _ 0 8 (Or.inl (by decide)), Svm.rd_wr_disjoint _ 8 8 _ 0 8 (Or.inl (by decide)),
    hMag, (by decide : (2 == 1) = false), BEq.rfl, Svm.rd_wr_disjoint _ 16 8 _ 8 8 (Or.inl (by decide)),
    Svm.rd_wr_same (db (ix.key 0)).data 8 8 _ (by omega), Svm.rd_wr_same _ 16 8 _ (hSz16 _)]
  exact svm_xfer64 (pow256_8 ▸ Svm.rd_lt _ 8 8) (pow256_8 ▸ Svm.rd_lt _ 1 8) hLe hNw
private theorem svmFeeAccrualH_local_eq {Wd : Svm.World} {pid : Svm.Key} {ix : Svm.Ix} {db post : Svm.Db}
    (hProg : ix.prog = pid) (hOk : Svm.run Wd svmFeeAccrualH ix db = .ok post) :
    ix.key 0 ≠ ix.key 1 ∧
    svmCoreContrib pid (ix.key 0) (post (ix.key 0)) + svmCoreContrib pid (ix.key 1) (post (ix.key 1)) =
      svmCoreContrib pid (ix.key 0) (db (ix.key 0)) + svmCoreContrib pid (ix.key 1) (db (ix.key 1)) := by
  obtain ⟨hChk, rfl⟩ := svmRun_noCpi_eq rfl hOk
  obtain ⟨hNe, _⟩ : ix.key 0 ≠ ix.key 1 ∧ ix.key 1 ≠ ix.key 0 := by
    simpa [Svm.evalC, List.range, List.range.loop] using hChk (.nodup 2, 1) (by simp [svmFeeAccrualH])
  have hOwn0 := beq_iff_eq.mp (hChk (.eq (.owner 0) .prog, 2) (by simp [svmFeeAccrualH]))
  have hOwn1 := beq_iff_eq.mp (hChk (.eq (.owner 1) .prog, 3) (by simp [svmFeeAccrualH]))
  have hSz0 := of_decide_eq_true (hChk (.le (.lit 24) (.dlen 0), 4) (by simp [svmFeeAccrualH]))
  have hSz1 := of_decide_eq_true (hChk (.le (.lit 32) (.dlen 1), 5) (by simp [svmFeeAccrualH]))
  have hMag0 := beq_iff_eq.mp (hChk (.eq (.fld 0 0 8) (.lit 2), 6) (by simp [svmFeeAccrualH]))
  have hMag1 := beq_iff_eq.mp (hChk (.eq (.fld 1 0 8) (.lit 1), 7) (by simp [svmFeeAccrualH]))
  have hLe := of_decide_eq_true (hChk (.le (.arg 1 8) (.fld 0 8 8), 8) (by simp [svmFeeAccrualH]))
  have hNw := of_decide_eq_true (hChk (.noCarry (.fld 1 24 8) (.arg 1 8), 9) (by simp [svmFeeAccrualH]))
  dsimp only [Svm.eval] at hOwn0 hOwn1 hSz0 hSz1 hMag0 hMag1 hLe hNw
  refine ⟨hNe, ?_⟩
  simp only [Svm.applyE, Svm.ap1, svmFeeAccrualH, Svm.upd_ne _ _ _ _ hNe, Svm.upd_ne _ _ _ _ (Ne.symm hNe),
    Svm.upd_same, Svm.eval, svmCoreContrib, BitVec.eq_of_toNat_eq (hProg ▸ hOwn0),
    BitVec.eq_of_toNat_eq (hProg ▸ hOwn1), bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Svm.rd_wr_disjoint _ 8 8 _ 0 8 (Or.inl (by decide)), Svm.rd_wr_disjoint _ 8 8 _ 16 8 (Or.inr (by decide)),
    Svm.rd_wr_disjoint _ 24 8 _ 0 8 (Or.inl (by decide)), Svm.rd_wr_disjoint _ 24 8 _ 8 8 (Or.inl (by decide)),
    Svm.rd_wr_disjoint _ 24 8 _ 16 8 (Or.inl (by decide)), Svm.rd_wr_same (db (ix.key 0)).data 8 8 _ (by omega),
    Svm.rd_wr_same (db (ix.key 1)).data 24 8 _ (by omega), hMag0, hMag1, (by decide : (2 == 1) = false), BEq.rfl]
  have hX := svm_xfer64 (pow256_8 ▸ Svm.rd_lt _ 8 8) (pow256_8 ▸ Svm.rd_lt _ 1 8) hLe hNw
  clear hChk hNe hOwn0 hOwn1 hSz0 hSz1 hMag0 hMag1 hLe hNw
  omega
private theorem svmReb_outside {ix : Svm.Ix} {db : Svm.Db} {k : Svm.Key} (hk : k ≠ ix.key 0) :
    Svm.applyE ix db svmRebalanceH.effs db k = db k :=
  applyE_outside_footprint ix db svmRebalanceH.effs db (by simp [effsFootprint, effKey, svmRebalanceH, hk])
private theorem svmFee_outside {ix : Svm.Ix} {db : Svm.Db} {k : Svm.Key} (h0 : k ≠ ix.key 0) (h1 : k ≠ ix.key 1) :
    Svm.applyE ix db svmFeeAccrualH.effs db k = db k :=
  applyE_outside_footprint ix db svmFeeAccrualH.effs db (by simp [effsFootprint, effKey, svmFeeAccrualH, h0, h1])
private theorem svmCoreProg_route {b : Bool} {ks Wd ix db post}
    (h : (if (Svm.bt ix.data 0 == 0) = b then svmCoreProg ks Wd ix db else .error 0) = .ok post) :
    if b then ix.key 0 ∈ ks ∧ Svm.run Wd svmRebalanceH ix db = .ok post
    else (ix.key 0 ∈ ks ∧ ix.key 1 ∈ ks) ∧ Svm.run Wd svmFeeAccrualH ix db = .ok post := by
  split at h
  · unfold svmCoreProg at h
    split at h
    · cases b
      · simp_all
      · exact if hm : ix.key 0 ∈ ks then ⟨hm, by simpa [hm] using h⟩ else by simp [hm] at h
    · cases b
      · exact if hm : ix.key 0 ∈ ks ∧ ix.key 1 ∈ ks then ⟨hm, by simpa [hm] using h⟩ else by simp [hm] at h
      · simp_all
    · cases h
  · cases h
/-- Multi-op `Svm.Reach` solvency theorem: ZERO assumed own-op delta or backing hypotheses. -/
theorem svmCore_reach_preserves_solvency {Wd : Svm.World} {pid vaultKey : Svm.Key} {ks : List Svm.Key}
    (hNd : ks.Nodup) (hVaultOut : vaultKey ∉ ks)
    (hForeignBack : ∀ q ix db post, q ≠ pid → (Wd q).1 ix db = .ok post →
      svmVaultBacking vaultKey db ≤ svmVaultBacking vaultKey post)
    {db₀ db₁ : Svm.Db} (hReach : Svm.Reach Wd pid (svmCoreProg ks Wd) db₀ db₁)
    (hInit : (svmCoreLedger pid ks hNd).Solvent (svmVaultBacking vaultKey) db₀) :
    (svmCoreLedger pid ks hNd).Solvent (svmVaultBacking vaultKey) db₁ :=
  MultiOpLedger.reach_preserves_solvency (ι := Bool) (fun ix => Svm.bt ix.data 0 == 0)
    (fun b => match b with
      | true =>
        { footprint := fun ix => [ix.key 0]
          framed := fun _ _ _ _ hOk k _ hkOut => congrArg _
            ((congrFun (svmRun_noCpi_eq rfl (svmCoreProg_route hOk).2).2 k).trans
              (svmReb_outside (fun h => hkOut (List.mem_singleton.mpr h))))
          localVc := fun _ _ _ hProg hOk _ => by
            obtain ⟨hIn0, hRun⟩ := svmCoreProg_route hOk
            have hV := (congrFun (svmRun_noCpi_eq rfl hRun).2 vaultKey).trans
              (svmReb_outside (fun h => hVaultOut (h ▸ hIn0)))
            simp only [KeyedLedger.localSum_singleton, KeyedLedger.singleContrib, svmCoreLedger, hIn0,
              ↓reduceIte, svmVaultBacking, hV, svmRebalanceH_local_eq hProg hRun]
            exact Nat.le_refl _ }
      | false =>
        { footprint := fun ix => [ix.key 0, ix.key 1]
          framed := fun _ _ _ _ hOk k _ hkOut => congrArg _
            ((congrFun (svmRun_noCpi_eq rfl (svmCoreProg_route hOk).2).2 k).trans
              (svmFee_outside (fun h => hkOut (List.mem_cons.mpr (Or.inl h)))
                (fun h => hkOut (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr h))))))
          localVc := fun _ _ _ hProg hOk _ => by
            obtain ⟨hIn, hRun⟩ := svmCoreProg_route hOk
            obtain ⟨hNe, hSumEq⟩ := svmFeeAccrualH_local_eq hProg hRun
            have hV := (congrFun (svmRun_noCpi_eq rfl hRun).2 vaultKey).trans
              (svmFee_outside (fun h => hVaultOut (h ▸ hIn.1)) (fun h => hVaultOut (h ▸ hIn.2)))
            simp only [KeyedLedger.localSum_pair _ hNe, KeyedLedger.singleContrib, svmCoreLedger, hIn.1, hIn.2,
              ↓reduceIte, svmVaultBacking, hV, hSumEq]
            exact Nat.le_refl _ })
    (svmCoreLedger_protected pid ks hNd) hForeignBack hReach hInit
private abbrev sk (n : Nat) : Svm.Key := Svm.keyOf n
private def wKeys : List Svm.Key := [sk 10, sk 20, sk 30]
private theorem wKeys_nodup : wKeys.Nodup := by decide
private def wDb0 : Svm.Db := fun k =>
  if k = sk 10 then ⟨sk 1, 1000, Svm.bytesOf 32 [(0, 8, 1), (8, 8, 100), (16, 8, 200), (24, 8, 50)]⟩
  else if k = sk 20 then ⟨sk 1, 1000, Svm.bytesOf 24 [(0, 8, 2), (8, 8, 400), (16, 8, 100)]⟩
  else if k = sk 30 then ⟨sk 1, 1000, Svm.bytesOf 24 [(0, 8, 2), (8, 8, 150), (16, 8, 0)]⟩
  else if k = sk 99 then ⟨sk 2, 2000, Svm.bytesOf 72 [(64, 8, 1200)]⟩
  else ⟨0, 0, ByteArray.empty⟩
private abbrev wDonUpd (amt : Nat) (db : Svm.Db) : Svm.Db :=
  Svm.upd db (sk 99) fun a => { a with data := Svm.wr a.data 64 8 (Svm.rd a.data 64 8 + amt) }
private abbrev wDonOk (ix : Svm.Ix) (db : Svm.Db) : Prop :=
  (db (sk 99)).owner = sk 2 ∧ 72 ≤ (db (sk 99)).data.size ∧ Svm.rd (db (sk 99)).data 64 8 + Svm.rd ix.data 0 8 < Svm.W64
private def wDonate (ix : Svm.Ix) (db : Svm.Db) : Except Nat Svm.Db :=
  if wDonOk ix db then .ok (wDonUpd (Svm.rd ix.data 0 8) db) else .ok db
private theorem own_id {q : Svm.Key} {db : Svm.Db} : Svm.OwnRule q db db :=
  fun _ => ⟨fun _ => ⟨rfl, rfl⟩, fun h => False.elim (h rfl)⟩
private theorem wDonate_ok {ix db post} (h : wDonate ix db = .ok post) :
    post = db ∨ (wDonOk ix db ∧ post = wDonUpd (Svm.rd ix.data 0 8) db) := by
  dsimp only [wDonate] at h
  split at h
  · exact Or.inr ⟨‹_›, (Except.ok.inj h).symm⟩
  · exact Or.inl (Except.ok.inj h).symm
private def wWorld : Svm.World := fun q =>
  if hq : q = sk 2 then ⟨wDonate, fun _ _ _ h => by
    rcases wDonate_ok h with rfl | ⟨hO, rfl⟩
    · exact own_id
    · intro k
      by_cases hk : k = sk 99
      · subst hk
        simp only [wDonUpd, Svm.upd_same]
        exact ⟨fun hne => False.elim (hne (hq ▸ hO.1)), fun hne => False.elim (hne rfl)⟩
      · simp [wDonUpd, Svm.upd_ne _ _ _ _ hk]⟩
  else ⟨fun _ db => .ok db, fun _ _ _ h => (Except.ok.inj h) ▸ own_id⟩
private def wIxReb : Svm.Ix := ⟨sk 1, #[sk 20], #[true], #[true], Svm.bytesOf 9 [(0, 1, 0), (1, 8, 150)], 1⟩
private def wIxDon : Svm.Ix := ⟨sk 2, #[sk 99], #[false], #[true], Svm.bytesOf 8 [(0, 8, 300)], 2⟩
private def wIxFee : Svm.Ix :=
  ⟨sk 1, #[sk 20, sk 10], #[true, false], #[true, true], Svm.bytesOf 9 [(0, 1, 1), (1, 8, 50)], 3⟩
private def wDb1 : Svm.Db := Svm.applyE wIxReb wDb0 svmRebalanceH.effs wDb0
private def wDb2 : Svm.Db := wDonUpd 300 wDb1
private def wDb3 : Svm.Db := Svm.applyE wIxFee wDb2 svmFeeAccrualH.effs wDb2
private theorem wWorld_backing_mono : ∀ q ix db post, q ≠ sk 1 → (wWorld q).1 ix db = .ok post →
    svmVaultBacking (sk 99) db ≤ svmVaultBacking (sk 99) post := fun q ix db post _ hOk => by
  unfold wWorld at hOk
  split at hOk
  · rcases wDonate_ok hOk with rfl | ⟨hO, rfl⟩
    · exact Nat.le_refl _
    · simp only [svmVaultBacking, wDonUpd, Svm.upd_same, Svm.rd_wr_same _ 64 8 _ hO.2.1, pow256_8,
        Nat.mod_eq_of_lt hO.2.2]
      omega
  · exact (Except.ok.inj hOk) ▸ Nat.le_refl _
private theorem svmCore_concrete_witness_steps : Svm.Reach wWorld (sk 1) (svmCoreProg wKeys wWorld) wDb0 wDb3 :=
  (((Svm.Reach.refl wDb0).step (.own wIxReb rfl (by
    simp only [svmCoreProg, Svm.run, (by decide +kernel : Svm.bt wIxReb.data 0 = 0),
      (by decide +kernel : wIxReb.key 0 ∈ wKeys), ↓reduceIte,
      (by decide +kernel : Svm.firstFail wIxReb wDb0 svmRebalanceH.checks = none)]
    rfl) : Svm.Step wWorld (sk 1) (svmCoreProg wKeys wWorld) wDb0 wDb1)).step
    (.other (sk 2) wIxDon (by decide) (by
      simp only [wWorld, ↓reduceDIte, wDonate, eq_true (by decide +kernel : wDonOk wIxDon wDb1), ↓reduceIte]
      exact congrArg Except.ok (congrArg (fun n => wDonUpd n wDb1) (by decide +kernel))) :
        Svm.Step wWorld (sk 1) (svmCoreProg wKeys wWorld) wDb1 wDb2)).step
    (.own wIxFee rfl (by
      simp only [svmCoreProg, Svm.run, (by decide +kernel : Svm.bt wIxFee.data 0 = 1),
        eq_true (by decide +kernel : wIxFee.key 0 ∈ wKeys ∧ wIxFee.key 1 ∈ wKeys), ↓reduceIte,
        (by decide +kernel : Svm.firstFail wIxFee wDb2 svmFeeAccrualH.checks = none)]
      rfl))
/-- Concrete 3-step `Svm.Reach` witness: rebalance → foreign donation (`1200 → 1500`) → fee accrual. -/
theorem svmCore_concrete_witness :
    let L := svmCoreLedger (sk 1) wKeys wKeys_nodup
    Svm.Reach wWorld (sk 1) (svmCoreProg wKeys wWorld) wDb0 wDb3 ∧
    L.Solvent (svmVaultBacking (sk 99)) wDb0 ∧ L.Solvent (svmVaultBacking (sk 99)) wDb3 ∧
    svmVaultBacking (sk 99) wDb0 = 1200 ∧ svmVaultBacking (sk 99) wDb2 = 1500 ∧
    Svm.rd (wDb3 (sk 20)).data 8 8 = 200 ∧ Svm.rd (wDb3 (sk 20)).data 16 8 = 250 ∧
    Svm.rd (wDb3 (sk 10)).data 24 8 = 100 ∧ L.total wDb3 = 1000 ∧ wDb3 (sk 30) = wDb0 (sk 30) := by
  have hInit : (svmCoreLedger (sk 1) wKeys wKeys_nodup).Solvent (svmVaultBacking (sk 99)) wDb0 :=
    show (svmCoreLedger (sk 1) wKeys wKeys_nodup).total wDb0 ≤ svmVaultBacking (sk 99) wDb0 by decide +kernel
  refine ⟨svmCore_concrete_witness_steps, hInit, svmCore_reach_preserves_solvency wKeys_nodup (by decide)
    wWorld_backing_mono svmCore_concrete_witness_steps hInit, ?_, ?_, ?_, ?_, ?_, ?_, by
      unfold wDb3 wDb2 wDb1 wDonUpd
      rw [svmFee_outside (by decide +kernel) (by decide +kernel), Svm.upd_ne _ _ _ _ (by decide +kernel),
        svmReb_outside (by decide +kernel)]⟩
  all_goals decide +kernel
/-! ### 3. Share-Pool NAV Solvency + Share-Sum Concrete Witness + Tightened `ChainTrace` -/
def MAGIC_POOL : UInt64 := 0x504F4F4C
def MAGIC_LP   : UInt64 := 0x4C505348
def shareContrib (pid : Pubkey) (_k : Pubkey) : Option ChainAcct → Nat
  | none => 0
  | some a => if a.owner == pid && byteArrayReadU64 a.data 0 == MAGIC_LP then (byteArrayReadU64 a.data 8).toNat else 0
def navContrib (pid : Pubkey) (_k : Pubkey) : Option ChainAcct → Nat
  | none => 0
  | some a => if a.owner != pid then 0
    else if byteArrayReadU64 a.data 0 == MAGIC_POOL || byteArrayReadU64 a.data 0 == MAGIC_LP then
      (byteArrayReadU64 a.data 16).toNat else 0
def shareSumLedger (pid : Pubkey) (ks : List Pubkey) (hNd : ks.Nodup) : LedgerSpec := ⟨ks, hNd, shareContrib pid⟩
def navSolvencyLedger (pid : Pubkey) (ks : List Pubkey) (hNd : ks.Nodup) : LedgerSpec := ⟨ks, hNd, navContrib pid⟩
abbrev transferShares := xferHandler 24 MAGIC_LP MAGIC_LP 8 10
/-- Share-pool LP-to-LP share transfer conserves the global share sum directly via `VerifiedHandler2`. -/
theorem pool_transferShares_conserves_sum {pid : Pubkey} {ks : List Pubkey} (hNd : ks.Nodup) {c : Chain} {s : Scope}
    {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct} (x : Query.Inputs (Fin 3))
    (slot : UInt64) (hPid : x.pid = pid) (hSync0 : x.acct 0 = c.acctOrEmpty (x.key 0))
    (hSync1 : x.acct 1 = c.acctOrEmpty (x.key 1)) (hIn0 : x.key 0 ∈ ks) (hIn1 : x.key 1 ∈ ks)
    (step : (transferShares.model x slot).Outcome pda s c ok result)
    (live : ∀ k ∈ ks, k ≠ x.key 0 → k ≠ x.key 1 → liveAt c k) (hL0 : liveAt c (x.key 0)) (hL1 : liveAt c (x.key 1)) :
    (shareSumLedger pid ks hNd).total result = (shareSumLedger pid ks hNd).total c.accts := by
  refine DslLedger.VerifiedHandler2.preserves_ledger_eq_of_local_vc transferShares (shareSumLedger pid ks hNd) x slot
    step (Or.inl (by simp [transferShares, xferHandler])) live fun hOk _ => ?_
  subst hOk
  obtain ⟨⟨hSz0, hOwn0, hMag0, hSome0⟩, ⟨hSz1, hOwn1, hMag1, hSome1⟩, hLe, hNw, hRes0, hRes1⟩ :=
    xferHandler_commits 8 (by decide) rfl hPid hSync0 hSync1 step hL0 hL1
  have hLeN := UInt64.le_iff_toNat_le.mp hLe
  simp only [show transferShares.first = 0 from rfl, show transferShares.second = 1 from rfl,
    KeyedLedger.singleContrib, shareSumLedger, hIn0, hIn1, hRes0, hRes1, hSome0, hSome1, shareContrib,
    hOwn0, hOwn1, rdU64_patch_disj (Or.inl (by decide : 0 + 8 ≤ 8)), hMag0, hMag1, BEq.rfl, Bool.and_self,
    ↓reduceIte, Contract.byteArrayReadU64_patch_u64 (Nat.le_trans (by decide : 8 + 8 ≤ (24 : UInt64).toNat) hSz0),
    Contract.byteArrayReadU64_patch_u64 (Nat.le_trans (by decide : 8 + 8 ≤ (24 : UInt64).toNat) hSz1),
    UInt64.toNat_sub_of_le _ _ hLe, u64_add_toNat_noWrap hNw]
  omega
def poolDepositSpl : SplTransferCall (Fin 8) (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64 × UInt64) :=
  { tokProg := 3, src := 4, mint := 5, dst := 6, auth := .signer 7
    amount := fun a _ => a.2.2.2, decimals := fun _ => 6 }
def poolDeposit : VerifiedCpiHandler2 (Fin 8) 8 (UInt64 × UInt64 × UInt64 × UInt64) (UInt64 × UInt64 × UInt64) :=
  { first := 0, second := 1, specs := [(0, progSpec 24 MAGIC_LP), (1, progSpec 24 MAGIC_POOL)], distinct := [(0, 1)]
    read := do return (← Query.word 0 8, ← Query.word 0 16, ← Query.word 1 8, ← Query.arg 0)
    compute := fun v _ => do
      return (← Scalar.add v.1 v.2.2.2, ← Scalar.add v.2.1 v.2.2.2, ← Scalar.add v.2.2.1 v.2.2.2)
    fields₁ := fun _ _ r => Writes.put 8 r.1 (Writes.put 16 r.2.1 Writes.nil)
    fields₂ := fun _ _ r => Writes.put 8 r.2.2 Writes.nil, after := splAfter poolDepositSpl }
/-- Share-pool LP deposit writes BOTH LP `(shares, navClaim)` and Pool `totalShares`, preserving NAV solvency. -/
theorem pool_deposit_preserves_nav_solvency {pid vaultKey : Pubkey} {ks : List Pubkey} (hNd : ks.Nodup) {c : Chain}
    {s : Scope} {pda : Pubkey → Pubkey → Prop} {ok : Bool} {result : Pubkey → Option ChainAcct}
    (x : Query.Inputs (Fin 8)) (slot : UInt64) (hPid : x.pid = pid) (hSync0 : x.acct 0 = c.acctOrEmpty (x.key 0))
    (hSync1 : x.acct 1 = c.acctOrEmpty (x.key 1))
    (step : (poolDeposit.splModel poolDepositSpl x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hVD : vaultKey = x.key 6) (hCpi : CpiVaultDisj x ks vaultKey c) (hL0 : liveAt c (x.key 0))
    (hL1 : liveAt c (x.key 1)) (hSolv : (navSolvencyLedger pid ks hNd).Solvent vaultKey c.accts) :
    (navSolvencyLedger pid ks hNd).Solvent vaultKey result := by
  obtain ⟨hVNe₁, hVNe₂, hVL, hNotIn, hDisj, live⟩ := hCpi
  refine DslLedger.VerifiedCpiHandler2.preserves_solvency_of_spl_vc poolDeposit true (navSolvencyLedger pid ks hNd)
    vaultKey poolDepositSpl rfl x slot step (Or.inl (by simp [poolDeposit])) hVD hVNe₁ hVNe₂ hVL
    (fun k hk _ _ hS => False.elim (hS.elim (fun e => hNotIn.1 (e ▸ hk)) (fun e => hNotIn.2 (e ▸ hk))))
    (fun k hk _ _ _ _ => live k hk) hSolv fun a r fs₁ fs₂ hOk hEv => ?_
  subst hOk
  simp only [↓reduceIte]
  obtain ⟨hSat, hNe01, hRead, hComp, hFs₁, hFs₂, hEn0, hEn1, hA0, hA1⟩ :=
    cpi2_targets_apply poolDeposit poolDepositSpl hEv (by simp [poolDeposit]) hDisj (step.1.mp rfl)
  obtain ⟨hSz0, hOwn0, hMag0, hSome0⟩ :=
    acct_spec_sat (by decide) hPid hSync0 (hSat (0, progSpec 24 MAGIC_LP) (by simp [poolDeposit]))
  obtain ⟨_, hOwn1, hMag1, hSome1⟩ :=
    acct_spec_sat (by decide) hPid hSync1 (hSat (1, progSpec 24 MAGIC_POOL) (by simp [poolDeposit]))
  have hA : a = (byteArrayReadU64 (x.acct 0).data 8, byteArrayReadU64 (x.acct 0).data 16,
      byteArrayReadU64 (x.acct 1).data 8, byteArrayReadU64 x.ix 0) :=
    by simpa [poolDeposit, Query.word, Query.arg, Bind.bind, Query.bind, Pure.pure, Query.pure, Except.bind]
      using hRead.symm
  subst hA
  obtain ⟨sh', _, hRest1⟩ := Scalar.eval_ok_bind.mp hComp
  obtain ⟨nav', hAddNav, hRest2⟩ := Scalar.eval_ok_bind.mp hRest1
  obtain ⟨psh', _, hTup⟩ := Scalar.eval_ok_bind.mp hRest2
  obtain ⟨rfl⟩ : r = (sh', nav', psh') := (Except.ok.inj hTup).symm
  obtain ⟨hNwNav, rfl⟩ := scalar_add_ok (hSync0 ▸ hAddNav)
  have ⟨hF0, hF1, hAmt⟩ : poolDeposit.first = 0 ∧ poolDeposit.second = 1 ∧
      (∀ a₁ a₂ a₃ a₄ r', poolDepositSpl.amount (a₁, a₂, a₃, a₄) r' = a₄) := ⟨rfl, rfl, fun _ _ _ _ _ => rfl⟩
  let c0 := c.acctOrEmpty (x.key 0)
  let v16 := byteArrayReadU64 c0.data 16 + byteArrayReadU64 x.ix 0
  have ⟨hW₁, hW₂⟩ : fs₁ = (Writes.put 8 sh' (Writes.put 16 v16 Writes.nil)).words ∧
      fs₂ = (Writes.put 8 psh' Writes.nil).words := ⟨hFs₁.symm, hFs₂.symm⟩
  rw [hF0, hW₁] at hEn0 hA0
  rw [hF0, hF1, hW₂] at hEn1 hA1
  have hApp0 : (poolDeposit.splModel poolDepositSpl x slot c.acctOrEmpty).apply c.acctOrEmpty (x.key 0) =
      withData c0 (patch (patch c0.data 8 (u64ToLeBytes sh')) 16 (u64ToLeBytes v16)) :=
    by simpa [Writes.put, Writes.nil, Contract.words, Contract.apply, withData, c0] using hA0
  rw [words_put_self (x.key 1) 8 8 rfl, Query.Update2.words_other (x.key 0) (x.key 1) fs₁ _ (Ne.symm hNe01)] at hA1
  have hRes0 := (commit_target_some step hEn0.1.1 (hL0 _ hSome0) (by rw [hApp0])).trans (congrArg some hApp0)
  have hRes1 := (commit_target_some step hEn1.1.1 (hL1 _ hSome1) (by rw [hA1])).trans (congrArg some hA1)
  obtain ⟨hR0, _, hR16⟩ := patch2_reads c0.data sh' v16 hSz0
  simp only [hF0, hF1, hAmt, KeyedLedger.singleContrib, navSolvencyLedger, hRes0, hRes1, hSome0, hSome1, navContrib,
    hOwn0, hOwn1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hR0, hR16, hMag0, hMag1, v16, c0,
    rdU64_patch_disj (Or.inl (by decide : 0 + 8 ≤ 8)), rdU64_patch_disj (Or.inr (by decide : 8 + 8 ≤ 16)),
    BEq.rfl, Bool.or_true, Bool.true_or, u64_add_toNat_noWrap hNwNav]
  split
  all_goals split
  all_goals omega
private abbrev spk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
private def mkData (n : Nat) (fs : List (Nat × UInt64)) : ByteArray :=
  fs.foldl (fun ba p => patch ba p.1 (u64ToLeBytes p.2)) (ByteArray.mk (Array.replicate n 0))
private def pKeys : List Pubkey := [spk 101, spk 102, spk 103]
private theorem pKeys_nodup : pKeys.Nodup := by decide
private def pMetas : List TxAccMeta :=
  [⟨spk 101, true⟩, ⟨spk 102, true⟩, ⟨spk 103, false⟩, ⟨splTokenProgId, false⟩,
   ⟨spk 104, true⟩, ⟨spk 105, false⟩, ⟨spk 106, true⟩, ⟨spk 107, false⟩]
private def pAccts : List ChainAcct :=
  [⟨spk 101, spk 100, 1000, mkData 24 [(0, MAGIC_LP), (8, 300), (16, 300)], false⟩,
   ⟨spk 102, spk 100, 1000, mkData 24 [(0, MAGIC_POOL), (8, 500), (16, 100)], false⟩,
   ⟨spk 103, spk 100, 1000, mkData 24 [(0, MAGIC_LP), (8, 200), (16, 200)], false⟩,
   ⟨spk 104, splTokenProgId, 2000, mkData 165 [(64, 250)], false⟩,
   ⟨spk 106, splTokenProgId, 2000, mkData 165 [(64, 700)], false⟩]
private def pChain : Chain :=
  { slot := 42, accts := fun k => pAccts.find? fun a => a.key == k
    keysConsistent := fun k _ h => beq_iff_eq.mp (List.find?_some (p := fun (x : ChainAcct) => x.key == k) h) }
private def pScope : Scope := ⟨spk 100, pMetas, [spk 107]⟩
private def pX : Query.Inputs (Fin 8) :=
  Query.inputs pChain pMetas [spk 107] ⟨(u64ToLeBytes 150).toArray⟩ (spk 100) fun i => ⟨i.val, i.isLt⟩
private def pPost := (poolDeposit.splModel poolDepositSpl pX 42 pChain.acctOrEmpty).commit pScope pChain
private theorem pChain_live {k : Pubkey} {r : ChainAcct} (hr : pChain.accts k = some r) : r.lamports ≠ 0 := by
  have hM := List.mem_of_find?_eq_some (by simpa [pChain] using hr)
  simp only [pAccts, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl
  all_goals decide
private theorem pool_enabled :
    (poolDeposit.splModel poolDepositSpl pX 42 pChain.acctOrEmpty).Enabled
      (fun _ _ => False) pScope pChain.acctOrEmpty := by
  unfold VerifiedCpiHandler2.splModel VerifiedCpiHandler2.cpiModel VerifiedCpiHandler2.splBody
    VerifiedCpiHandler.ofExcept VerifiedCpiHandler2.localModel Query.CpiUpdate2.localModel
  dsimp only [VerifiedCpiHandler2.eval]
  rw [show poolDeposit.toCpiUpdate2.eval pX 42 =
      .ok ((300, 300, 500, 150), (450, 450, 650), [(8, 450), (16, 450)], [(8, 650)]) from rfl]
  simp only [Query.CpiUpdate2.localContract, Contract.words, Contract.Enabled,
    poolDepositSpl.contract_enabled_token (x := pX) rfl, Contract.splTransfer_enabled]
  simp only [Scope.grants, SplTransferCall.childScope, poolDepositSpl]
  refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, trivial⟩, ⟨⟨?_, ?_, ?_⟩, trivial⟩⟩, ⟨fun k hk => by
    simp only [metaIsWritable, List.any_cons, List.any_nil, Bool.and_false, Bool.and_true, Bool.or_false,
      Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk.imp Eq.symm Eq.symm with rfl | rfl
    all_goals decide +kernel, fun k hk => Or.inl ((List.mem_singleton.mp hk).symm ▸ by decide +kernel)⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel
/-- Concrete Share-Pool deposit witness: `Enabled`, `Outcome`, LP0/Pool/Vault/ATA mutations & NAV solvency. -/
theorem pool_concrete_witness :
    let LS := shareSumLedger (spk 100) pKeys pKeys_nodup
    let LN := navSolvencyLedger (spk 100) pKeys pKeys_nodup
    let M := poolDeposit.splModel poolDepositSpl pX 42 pChain.acctOrEmpty
    M.Enabled (fun _ _ => False) pScope pChain.acctOrEmpty ∧ M.Outcome (fun _ _ => False) pScope pChain true pPost ∧
    LS.total pChain.accts = 500 ∧ LS.total pPost = 650 ∧
    (match pPost (spk 102) with | some a => (byteArrayReadU64 a.data 8).toNat | none => 0) = 650 ∧
    LN.total pChain.accts = 600 ∧ LN.total pPost = 750 ∧ vaultSplBalance pChain.accts (spk 106) = 700 ∧
    vaultSplBalance pPost (spk 106) = 850 ∧ vaultSplBalance pPost (spk 104) = 100 ∧
    pPost (spk 103) = pChain.accts (spk 103) ∧ LN.Solvent (spk 106) pPost := by
  have hOut : (poolDeposit.splModel poolDepositSpl pX 42 pChain.acctOrEmpty).Outcome
      (fun _ _ => False) pScope pChain true pPost := ⟨⟨fun _ => pool_enabled, fun _ => rfl⟩, rfl⟩
  refine ⟨pool_enabled, hOut, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    DslLedger.VerifiedCpiHandler2.splModel_nonTarget_unchanged poolDeposit poolDepositSpl pX 42 hOut
      (by decide) (by decide) (by decide) (by decide) (fun _ hr => pChain_live hr),
    pool_deposit_preserves_nav_solvency pKeys_nodup pX 42 rfl rfl rfl hOut rfl
      ⟨by decide, by decide, fun _ hr => pChain_live hr, by decide, by decide, fun _ _ _ hr => pChain_live hr⟩
      (fun _ hr => pChain_live hr) (fun _ hr => pChain_live hr)
      (show (navSolvencyLedger (spk 100) pKeys pKeys_nodup).total pChain.accts ≤
        vaultSplBalance pChain.accts (spk 106) by decide +kernel)⟩
  all_goals decide +kernel
private abbrev poolNavInv (progId vaultKey vaultMint vaultPdaAuth : Pubkey) (isOffCurve : IsOffCurvePda)
    (isProgPda : Pubkey → Prop) (ks : List Pubkey) (hNd : ks.Nodup) :=
  MultiOpLedger.ChainLedgerInv progId (navSolvencyLedger progId ks hNd) vaultKey vaultMint vaultPdaAuth
    isOffCurve isProgPda
/-- Multi-op `ChainTrace` lift exercising tightened `VaultPdaGuarded` (`externalTx_pda_vault_non_debit`). -/
theorem pool_chainTrace_preserves_nav_solvency {progId vaultKey vaultMint vaultPdaAuth : Pubkey}
    {entrypoint : Ptr → SolanaM Unit} {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {ks : List Pubkey} (hNd : ks.Nodup) (route : ByteArray → Nat) (footprint : Nat → List TxAccMeta → List Pubkey)
    (hOpStep : ∀ i c metas signers ix sPost, route ix = i →
      poolNavInv progId vaultKey vaultMint vaultPdaAuth isOffCurve isProgPda ks hNd c →
      (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost →
      let c' := commitTx c metas signers sPost
      let L := navSolvencyLedger progId ks hNd
      (∀ k ∈ ks, k ∉ footprint i metas → navContrib progId k (c'.accts k) = navContrib progId k (c.accts k)) ∧
      (L.localSum (footprint i metas) c'.accts + vaultSplBalance c.accts vaultKey ≤
        L.localSum (footprint i metas) c.accts + vaultSplBalance c'.accts vaultKey) ∧
      MultiOpLedger.AllProgOwned progId L c' ∧
      MultiOpLedger.VaultPdaGuarded isOffCurve isProgPda vaultKey vaultMint vaultPdaAuth c')
    {c₀ c₁ : Chain} (hTr : ChainTrace progId entrypoint isOffCurve isProgPda allowedSigners c₀ c₁)
    (hInit : poolNavInv progId vaultKey vaultMint vaultPdaAuth isOffCurve isProgPda ks hNd c₀) :
    poolNavInv progId vaultKey vaultMint vaultPdaAuth isOffCurve isProgPda ks hNd c₁ :=
  MultiOpLedger.chainTrace_preserves_solvency route footprint (fun _ _ _ _ => rfl) hOpStep hTr hInit
end LeanSVM.Verify.DslLedgerTest
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLedger."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslLedgerTest."
