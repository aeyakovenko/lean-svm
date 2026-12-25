import LeanSVM.Verify.HandlerContract
import LeanSVM.Verify.AccountFunding

/-! Ledger preservation for fixed-size contracts without SPL calls. -/
namespace LeanSVM.Verify

/-- Reaping an already funded ledger is the identity. -/
theorem LedgerFunds.reap_eq {c : Chain} (h : LedgerFunds c) : reapLedger c = c := by
  have eq : (reapLedger c).accts = c.accts := by
    funext k
    apply Option.ext
    intro a
    exact reapLedger_some.trans ⟨And.left, fun ha => ⟨ha, h.live k a ha⟩⟩
  cases c
  unfold reapLedger
  congr 1

namespace HandlerContract.Contract

variable {a : Contract} {s : Scope} {c next : Chain} {pda : Pubkey → Pubkey → Prop} {ok : Bool}

/-- Calls outside the token program may credit a native account, never eroding its
    reserve. This also covers a rollback and absent keys. -/
theorem Outcome.native (run : a.Outcome pda s c ok next.accts) (token : a.Foreign splTokenProgId s.program) :
    NativeAccounting c next := by
  intro k b post native
  left
  rcases run.lookup k with eq | ⟨enabled, _, write⟩
  · exact ⟨b, eq.symm.trans post, native, Nat.le_refl _⟩
  rw [write] at post
  split at post
  · contradiction
  cases post
  have own := (a.metadata c.acctOrEmpty k).2.1.symm.trans native.1
  have ⟨data, credit⟩ := foreign_frame (k := k) enabled (own.symm ▸ token)
  have old : NativeAccount (c.acctOrEmpty k) := by
    unfold NativeAccount ChainAcct.splIsNative at *
    exact ⟨own, data ▸ native.2⟩
  have existsOld : c.accts k = some (c.acctOrEmpty k) := by
    cases eq : c.accts k with
    | none =>
      have size := old.2.1
      simp [Chain.acctOrEmpty, eq] at size
    | some p => simp [Chain.acctOrEmpty, eq]
  refine ⟨_, existsOld, old, ?_⟩
  simp only [ChainAcct.splAmount, data]
  exact Nat.add_le_add_left credit _

/-- All native backing and liveness obligations follow from the initial ledger. -/
theorem Outcome.ledger (run : a.Outcome pda s c ok next.accts) (token : a.Foreign splTokenProgId s.program)
    (initial : LedgerFunds c) : LedgerFunds next := by
  refine ⟨?_, initial.after_native (run.native token)⟩
  intro k b found
  rcases run.lookup k with eq | ⟨_, _, write⟩
  · exact initial.live k b (eq.symm.trans found)
  rw [write] at found
  split at found
  · contradiction
  rename_i alive
  cases found
  exact fun zero => alive (beq_iff_eq.mpr zero)

/-- Contracts with no foreign subcalls preserve the owner and assignment rules of an external step. -/
theorem Outcome.external {curve : IsOffCurvePda} {pdaKey allowed : Pubkey → Prop}
    (run : a.Outcome pda s c ok next.accts) (localOnly : ∀ pid, s.program ≠ pid → a.Foreign pid s.program)
    (token : s.program ≠ splTokenProgId) (slot : next.slot = c.slot)
    (live : ExitViewAuto.ExistingFunded c s.metas) :
    AgaveExternalIxStep s.program curve pdaKey allowed c next := by
  refine ⟨Nat.le_of_eq (congrArg UInt64.toNat slot.symm), ?_, ?_, ?_, fun bad => (token bad).elim⟩
  · intro k old found own
    exact run.keep_credit (localOnly _ own.symm) live k old found rfl
  intro target k new ne before found own j bound
  have nz : new.data ≠ ByteArray.empty := fun h => by simp [h] at bound
  obtain ⟨old, lam, was, rfl⟩ := (run.protects (localOnly _ ne.symm) live).source k new found own nz
  rcases before with none | ⟨x, someX, other⟩
  · simp [was] at none
  rw [was] at someX
  cases someX
  exact absurd own other
  · intro k own other
    refine absurd ?_ other
    rcases run.lookup k with kept | ⟨-, -, write⟩
    · unfold Chain.acctOrEmpty at own ⊢
      rw [kept]
      exact own
    unfold Chain.acctOrEmpty at own ⊢
    rw [write]
    by_cases empty : ((a.apply c.acctOrEmpty k).lamports == 0) = true
    · rw [ite_eq_left empty]; rfl
    rw [ite_eq_right empty]
    exact (a.metadata c.acctOrEmpty k).2.1.trans own

end HandlerContract.Contract
end LeanSVM.Verify
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.LedgerFunds."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerContract.Contract."
