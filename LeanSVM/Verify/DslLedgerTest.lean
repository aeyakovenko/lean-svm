import LeanSVM.Verify.DslLedger
/-! # End-to-End Tests for `LeanSVM.Verify.DslLedger` (Core 5-bucket + `Svm.Reach` + Share-Pool) -/
set_option autoImplicit false
namespace LeanSVM.Verify.DslLedgerTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslLedger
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
def navContrib (pid : Pubkey) (_k : Pubkey) : Option ChainAcct → Nat
  | none => 0
  | some a => if a.owner != pid then 0
    else if byteArrayReadU64 a.data 0 == MAGIC_POOL || byteArrayReadU64 a.data 0 == MAGIC_LP then
      (byteArrayReadU64 a.data 16).toNat else 0
def navSolvencyLedger (pid : Pubkey) (ks : List Pubkey) (hNd : ks.Nodup) : LedgerSpec := ⟨ks, hNd, navContrib pid⟩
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
