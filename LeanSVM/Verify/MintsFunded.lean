import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.CallTokens
import LeanSVM.Verify.TransactionStepFacts

/-!
# A live mint has lamports, along a history (`lean-svm#259`)

`MintsFunded` holds where a history starts, and every entry and every removal of empty accounts keeps it. For an
instruction of another program that is here. For one of our own program it follows from what its proof says of the
accounts: what it wrote (`Wrote`), and what a called program left (`TokensRuled`).
-/

set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM HandlerContract

variable {pid : Pubkey} {c c' : Chain}

private theorem empty_no_mint (k : Pubkey) (none_ : c.accts k = none) : ¬ IsLiveSplMint (c.acctOrEmpty k) := by
  rw [show c.acctOrEmpty k = ⟨k, Pubkey.zero, 0, ByteArray.empty, false⟩ by simp [Chain.acctOrEmpty, none_]]
  exact fun mint => absurd mint.1 (by decide : Pubkey.zero ≠ splTokenProgId)

private theorem acct_of_some {k : Pubkey} {a : ChainAcct} (get : c.accts k = some a) : c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty
  rw [get]

theorem StartsNew.mintsFunded (start : StartsNew pid c) : MintsFunded c := fun k mint => by
  cases get : c.accts k with
  | none => exact absurd mint (empty_no_mint k get)
  | some a =>
    rw [acct_of_some get]
    exact start.funded k a get

/-- What the token program's rule says of every account keeps the mints funded. -/
theorem MintsFunded.of_rule {rentMin : Nat} {signers : List Pubkey} {look : Pubkey → ChainAcct} (funded : MintsFunded c)
    (rule : ∀ k, TokenProgramRule look rentMin signers (c.acctOrEmpty k) (c'.accts k)) : MintsFunded c' := by
  intro k mint
  cases get : c'.accts k with
  | none => exact absurd mint (empty_no_mint k get)
  | some b =>
    rw [acct_of_some get] at mint ⊢
    by_cases was : IsLiveSplMint (c.acctOrEmpty k)
    · obtain ⟨b', after, kept⟩ := (rule k).mint was
      cases get.symm.trans after
      exact kept.live (funded k was)
    · exact (rule k).newMint was b get mint

/-- A call to a program that keeps the token program's rule. -/
theorem MintsFunded.called {d : Deployment} {made : CpiCall} (funded : MintsFunded c)
    (ruled : TokensRuled d made c c') : MintsFunded c' := by
  intro k mint
  obtain ⟨⟨signers, -, rule⟩, -⟩ := ruled
  by_cases was : IsLiveSplMint (c.acctOrEmpty k)
  · obtain ⟨b', after, kept⟩ := (rule k).mint was
    cases after
    exact kept.live (funded k was)
  · exact (rule k).newMint was _ rfl mint

/-- The writes of a program other than the token program. -/
theorem MintsFunded.wrote {writes : List (Pubkey × Contract.Words)} (funded : MintsFunded c)
    (wrote : Wrote c c' pid writes) (notToken : pid ≠ splTokenProgId) (there : pid ≠ Pubkey.zero) :
    MintsFunded c' := by
  intro k mint
  by_cases written : k ∈ writes.map Prod.fst
  case neg =>
    rw [wrote.others k written] at mint ⊢
    exact funded k mint
  case pos =>
    obtain ⟨p, listed, rfl⟩ := List.mem_map.mp written
    have own := wrote.owned p listed
    cases get : c.accts p.1 with
    | none =>
      rw [show c.acctOrEmpty p.1 = ⟨p.1, Pubkey.zero, 0, ByteArray.empty, false⟩ by
        simp [Chain.acctOrEmpty, get]] at own
      exact absurd own.symm there
    | some a =>
      rw [acct_of_some get] at own
      rw [acct_of_some (wrote.written p listed a get)] at mint
      exact absurd (own.symm.trans mint.1) notToken

/-- An instruction of any other program, the token program included. -/
theorem MintsFunded.other {ext : Pubkey} {off : IsOffCurvePda} {pda allowed : Pubkey → Prop} (funded : MintsFunded c)
    (step : AgaveExternalIxStep ext off pda allowed c c') : MintsFunded c' := by
  by_cases token : ext = splTokenProgId
  · obtain ⟨signers, -, rule⟩ := step.splTokenRule token
    exact funded.of_rule rule
  intro k mint
  cases get : c'.accts k with
  | none => exact absurd mint (empty_no_mint k get)
  | some b =>
    rw [acct_of_some get] at mint ⊢
    by_cases held : ∃ a, c.accts k = some a ∧ a.owner = splTokenProgId
    case pos =>
      obtain ⟨a, old, own⟩ := held
      obtain ⟨lam, more, after⟩ := step.ownerRule k a old (by rw [own]; exact Ne.symm token)
      cases get.symm.trans after
      have was : IsLiveSplMint (c.acctOrEmpty k) := by
        rw [acct_of_some old]
        exact mint
      have some_ := funded k was
      rw [acct_of_some old] at some_
      intro zero
      change lam = 0 at zero
      rw [zero] at more
      exact some_ (UInt64.toNat_inj.mp (Nat.le_zero.mp more))
    case neg =>
      have zeroed := step.assignZeroInit splTokenProgId k b (Ne.symm token) (by
        cases old : c.accts k with
        | none => exact .inl rfl
        | some a => exact .inr ⟨a, rfl, fun own => held ⟨a, old, own⟩⟩) get mint.1
      exact absurd mint.2.2 (by rw [zeroed 45 (by rw [mint.2.1]; decide)]; decide)

/-- Removing empty accounts removes no mint. -/
theorem MintsFunded.reap (c : Chain) : MintsFunded (reapZeroLamportAccounts c) := by
  intro k mint
  cases get : (reapZeroLamportAccounts c).accts k with
  | none => exact absurd mint (empty_no_mint k get)
  | some a =>
    rw [acct_of_some get]
    exact (reapZeroLamportAccounts_accts_some.mp get).2

/-- Along a history, if the entries keep it. -/
theorem MintsFunded.history {R : Chain → TxEntry → Chain → Prop} {es : List TxEntry} (path : HistoryPath R c es c')
    (kept : ∀ a e b, R a e b → MintsFunded a → MintsFunded b) (funded : MintsFunded c) : MintsFunded c' := by
  induction path with
  | nil => exact funded
  | entry step _ ih => exact ih (kept _ _ _ step funded)
  | reap _ ih => exact ih (MintsFunded.reap _)
  | @time a b _ _ _ accts _ ih =>
    refine ih fun k mint => ?_
    have same : b.acctOrEmpty k = a.acctOrEmpty k := by
      unfold Chain.acctOrEmpty
      rw [accts]
    rw [same] at mint ⊢
    exact funded k mint

end LeanSVM.Verify
