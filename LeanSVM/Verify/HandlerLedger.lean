import LeanSVM.Verify.HandlerContract
import LeanSVM.Verify.AccountFunding

/-! Ledger preservation for fixed-size contracts without SPL calls. -/
namespace LeanSVM.Verify.HandlerContract.Contract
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

end LeanSVM.Verify.HandlerContract.Contract
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.HandlerContract.Contract."
