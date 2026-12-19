import LeanSVM.Verify.HandlerLedger

/-! Native SPL backing and cross-program protection for arbitrary CPI contract trees. -/
namespace LeanSVM.Verify.HandlerContract.Contract

variable {a b : Contract} {s child : Scope} {db : AccountDb} {c next : Chain}
  {pda : Pubkey → Pubkey → Prop} {ok : Bool}

/-- Structural certificate that a contract tree preserves native SPL lamport backing across
    arbitrary `.seq` and `.invoke` nodes (including CPIs to Core and SPL Token). -/
inductive SplNativeSafe : Contract → Scope → AccountDb → Prop where
  | foreign {a : Contract} {s : Scope} {db : AccountDb}
      (other : a.Foreign splTokenProgId s.program) : SplNativeSafe a s db
  | seq {a b : Contract} {s : Scope} {db : AccountDb}
      (first : SplNativeSafe a s db) (second : SplNativeSafe b s (a.apply db)) :
      SplNativeSafe (.seq a b) s db
  | invoke {child : Scope} {body : Contract} {s : Scope} {db : AccountDb}
      (inner : SplNativeSafe body child db) : SplNativeSafe (.invoke child body) s db
  | excess {a : Contract} {s : Scope} {db : AccountDb} (kept : ∀ k, NativeAccount (a.apply db k) →
      NativeAccount (db k) ∧ (a.apply db k).splAmount.toNat + (db k).lamports.toNat ≤
        (db k).splAmount.toNat + (a.apply db k).lamports.toNat) : SplNativeSafe a s db
theorem SplNativeSafe.require (cond : Bool) : SplNativeSafe (.require cond) s db :=
  .excess fun _ h => ⟨h, Nat.le_refl _⟩
theorem SplNativeSafe.signed (key : Pubkey) : SplNativeSafe (.signed key) s db :=
  .excess fun _ h => ⟨h, Nat.le_refl _⟩
theorem SplNativeSafe.store_amount_le {k : Pubkey} {off : Nat} {bytes : List UInt8}
    (safe : let post := { db k with data := patch (db k).data off bytes }
      NativeAccount post → NativeAccount (db k) ∧ post.splAmount.toNat ≤ (db k).splAmount.toNat) :
    SplNativeSafe (.store k off bytes) s db := by
  refine .excess fun x hx => ?_
  by_cases eq : x = k
  · subst eq
    simp only [apply, ↓reduceIte] at hx ⊢
    exact ⟨(safe hx).1, Nat.add_le_add_right (safe hx).2 _⟩
  · simp only [apply, eq, ↓reduceIte] at hx ⊢
    exact ⟨hx, Nat.le_refl _⟩
theorem SplNativeSafe.store_nonNative {k : Pubkey} {off : Nat} {bytes : List UInt8}
    (nonNat : ¬ NativeAccount { db k with data := patch (db k).data off bytes }) :
    SplNativeSafe (.store k off bytes) s db :=
  store_amount_le fun post => False.elim (nonNat post)

/-- Updating bytes outside `[109, 113)` on a non-native SPL account preserves non-nativeness. -/
theorem SplNativeSafe.store_nonNative_disjoint {k : Pubkey} {off : Nat} {bytes : List UInt8}
    (nonNat : ¬ NativeAccount (db k)) (disj : off + bytes.length ≤ 109 ∨ 113 ≤ off) :
    SplNativeSafe (.store k off bytes) s db := by
  refine store_nonNative fun post => nonNat ?_
  have kept (j : Nat) (lo : 109 ≤ j) (hi : j < 113) :
      byteArrayRead (patch (db k).data off bytes) j = byteArrayRead (db k).data j := by
    have clean : ¬ (store k off bytes).Writes k j := fun w => by
      simp only [Writes] at w
      omega
    simpa [apply] using frame (a := store k off bytes) clean db
  have flag : ({ db k with data := patch (db k).data off bytes } : ChainAcct).splIsNative =
      (db k).splIsNative := by
    unfold ChainAcct.splIsNative byteArrayReadU32
    rw [kept 109 (by omega) (by omega), kept 110 (by omega) (by omega),
      kept 111 (by omega) (by omega), kept 112 (by omega) (by omega)]
  exact ⟨post.1, by simpa [patch_size] using post.2.1, flag ▸ post.2.2⟩

theorem SplNativeSafe.transfer_nonNative {src dst : Pubkey} {amount : UInt64}
    (nonNat : ¬ NativeAccount (db src)) (noWrap : (db dst).lamports.toNat + amount.toNat < 2 ^ 64) :
    SplNativeSafe (.transfer src dst amount) s db := by
  refine .excess fun x hx => ?_
  by_cases hs : x = src
  · subst hs
    simp only [apply, ↓reduceIte] at hx
    exact False.elim (nonNat hx)
  · by_cases hd : x = dst
    · subst hd
      simp only [apply, hs, ↓reduceIte] at hx ⊢
      refine ⟨hx, ?_⟩
      change (db x).splAmount.toNat + (db x).lamports.toNat ≤
        (db x).splAmount.toNat + ((db x).lamports + amount).toNat
      rw [u64_add_toNat_noWrap noWrap]
      omega
    · simp only [apply, hs, hd, ↓reduceIte] at hx ⊢
      exact ⟨hx, Nat.le_refl _⟩
theorem SplNativeSafe.excess_of_enabled (safe : a.SplNativeSafe s db) (enabled : a.Enabled pda s db)
    (k : Pubkey) (native : NativeAccount (a.apply db k)) :
    NativeAccount (db k) ∧
      (a.apply db k).splAmount.toNat + (db k).lamports.toNat ≤
        (db k).splAmount.toNat + (a.apply db k).lamports.toNat := by
  induction safe generalizing pda with
  | foreign other =>
    rename_i c0 _ db0
    have own := (c0.metadata db0 k).2.1.symm.trans native.1
    obtain ⟨data, credit⟩ := foreign_frame (k := k) enabled (own.symm ▸ other)
    exact ⟨⟨own, data ▸ native.2.1, by simpa [ChainAcct.splIsNative, data] using native.2.2⟩,
      by simp only [ChainAcct.splAmount, data]
         exact Nat.add_le_add_left credit _⟩
  | seq _ _ ih1 ih2 =>
    simp only [apply] at native ⊢
    obtain ⟨natMid, le2⟩ := ih2 enabled.2 native
    obtain ⟨natPre, le1⟩ := ih1 enabled.1 natMid
    exact ⟨natPre, by omega⟩
  | invoke _ ih => exact ih enabled.2 native
  | excess kept => exact kept k native
/-- Any contract tree satisfying `SplNativeSafe` preserves `NativeAccounting`. -/
theorem Outcome.native_of_splSafe (run : a.Outcome pda s c ok next.accts)
    (safe : a.SplNativeSafe s c.acctOrEmpty) : NativeAccounting c next := by
  intro k b post native
  left
  rcases run.lookup k with eq | ⟨enabled, _, write⟩
  · exact ⟨b, eq.symm.trans post, native, Nat.le_refl _⟩
  rw [write] at post
  split at post
  · contradiction
  cases post
  obtain ⟨old, le⟩ := safe.excess_of_enabled enabled k native
  have existsOld : c.accts k = some (c.acctOrEmpty k) := by
    cases eq : c.accts k
    · exact False.elim (by simpa [Chain.acctOrEmpty, eq] using old.2.1)
    · simp [Chain.acctOrEmpty, eq]
  exact ⟨_, existsOld, old, le⟩
/-- Any contract tree satisfying `SplNativeSafe` preserves `LedgerFunds`. -/
theorem Outcome.ledger_of_splSafe (run : a.Outcome pda s c ok next.accts)
    (safe : a.SplNativeSafe s c.acctOrEmpty) (initial : LedgerFunds c) : LedgerFunds next := by
  refine ⟨fun k b found => ?_, initial.after_native (run.native_of_splSafe safe)⟩
  rcases run.lookup k with eq | ⟨_, _, write⟩
  · exact initial.live k b (eq.symm.trans found)
  rw [write] at found
  split at found
  · contradiction
  rename_i alive
  cases found
  exact fun zero => alive (beq_iff_eq.mpr zero)
/-- Any contract tree protects every program `owner` absent from its call tree (`Foreign`). -/
theorem Outcome.protects_tree {owner : Pubkey} (run : a.Outcome pda s c ok next.accts)
    (other : a.Foreign owner s.program) (initial : LedgerFunds c) : Protects owner c next.accts :=
  run.protects other (fun k _ r hr => initial.live k r hr)
/-- Credit-monotonicity companion to `Outcome.protects_tree` under `LedgerFunds`. -/
theorem Outcome.keep_credit_tree {owner : Pubkey} (run : a.Outcome pda s c ok next.accts)
    (other : a.Foreign owner s.program) (initial : LedgerFunds c)
    (k : Pubkey) (old : ChainAcct) (found : c.accts k = some old) (owns : old.owner = owner) :
    ∃ lam, old.lamports.toNat ≤ lam.toNat ∧ next.accts k = some { old with lamports := lam } :=
  run.keep_credit other (fun k _ r hr => initial.live k r hr) k old found owns

end LeanSVM.Verify.HandlerContract.Contract
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerContract.Contract."
