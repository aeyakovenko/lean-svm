import LeanSVM.Verify.DslCreateRecordChain

/-!
# LeanSVM.Verify.DslCreateRecordFacts

Consequences of `createRecord_commit` that do not depend on the record's contents.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCreateRecord

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract

/-- Creating a record moves lamports only from `payer` to `target`: together they hold what they held. The
    hypotheses are conclusions of `createRecord_commit`, where `b.acct j` is `c.acctOrEmpty (b.key j)`. -/
theorem createRecordEffect_lamports {c : Chain} {pid payer target : Pubkey} {lamports space : UInt64}
    {fields : Contract.Words} (distinct : payer ≠ target)
    (funded : topUp (c.acctOrEmpty target).lamports lamports ≤ (c.acctOrEmpty payer).lamports)
    (fits : (c.acctOrEmpty target).lamports.toNat + (topUp (c.acctOrEmpty target).lamports lamports).toNat <
      2 ^ 64) :
    let after := createRecordEffect c pid payer target lamports space fields
    (after payer).lamports.toNat + (after target).lamports.toNat =
      (c.acctOrEmpty payer).lamports.toNat + (c.acctOrEmpty target).lamports.toNat := by
  have hLe := UInt64.le_iff_toNat_le.mp funded
  unfold createRecordEffect
  dsimp only
  rw [ite_eq_right distinct, ite_eq_left rfl, ite_eq_left rfl]
  dsimp only
  rw [u64_sub_toNat_noWrap hLe, UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  omega

/-- At the end of the transaction every account other than `payer` and `target` is exactly as before, and
    one that did not exist does not exist. `live` says that the chain before held no account without
    lamports, as between two transactions. -/
theorem createRecord_others {after c : Chain} {pid payer target : Pubkey} {lamports space : UInt64}
    {fields : Contract.Words}
    (effect : after.acctOrEmpty = createRecordEffect c pid payer target lamports space fields)
    (live : ∀ k a, c.accts k = some a → a.lamports ≠ 0) {k : Pubkey} (notPayer : k ≠ payer)
    (notTarget : k ≠ target) : (reapZeroLamportAccounts after).accts k = c.accts k := by
  have same : after.acctOrEmpty k = c.acctOrEmpty k := by
    rw [effect]
    unfold createRecordEffect
    dsimp only
    rw [ite_eq_right notTarget, ite_eq_right notPayer]
  refine Option.ext fun a => ?_
  rw [reapZeroLamportAccounts_accts_some]
  unfold Chain.acctOrEmpty at same
  constructor
  · rintro ⟨now, funds⟩
    rw [now] at same
    dsimp only at same
    cases before : c.accts k with
    | none =>
      rw [before] at same
      exact absurd (congrArg ChainAcct.lamports same) funds
    | some old =>
      rw [before] at same
      exact congrArg some same.symm
  · intro before
    have funds := live k a before
    rw [before] at same
    dsimp only at same
    cases now : after.accts k with
    | none =>
      rw [now] at same
      exact absurd (congrArg ChainAcct.lamports same).symm funds
    | some new =>
      rw [now] at same
      exact ⟨congrArg some same, funds⟩

end LeanSVM.Verify.DslCreateRecord

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslCreateRecord."
