import LeanSVM.Svm.DeclExt
import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerPosFixtures.DeployedDeadline
import LeanSVM.Verify.TransactionDsl

/-!
# `LeanSVM.Svm.CheckerDslTxTest` (`lean-svm#196`)

A promise stated with `Transactions` about a program written with the DSL passes the audit: once the deadline of
a counter has passed, its count never changes again.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerDslTxTest

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslLiveness LeanSVM.Svm.Decl LeanSVM.Svm.DeclExt
open LeanSVM.Svm.CheckerPosFixtures.DeployedDeadline LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.Query

namespace DeadlineProg

namespace Audit

/-- The account `key` is a counter of the program with lamports, this count and this deadline. -/
def Counter (c : Chain) (key : Pubkey) (count deadline : Nat) : Prop :=
  ∃ a, c.accts key = some a ∧ a.owner = programId ∧ a.data.size = 16 ∧ a.lamports ≠ 0 ∧
    (byteArrayReadU64 a.data 0).toNat = count ∧ (byteArrayReadU64 a.data 8).toNat = deadline

abbrev Run := Pubkey × Nat × Nat × Chain × Chain × List (List TxEntry)

/-- A counter whose deadline has passed, and any transactions from there. -/
def Pre (x : Run) : Prop :=
  Counter x.2.2.2.1 x.1 x.2.1 x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2.1.slot.toNat ∧
    Transactions deployment x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

def Post (x : Run) : Prop := Counter x.2.2.2.2.1 x.1 x.2.1 x.2.2.1

/-- After its deadline the count of a counter is final. -/
def Final : Prop := ∀ x, Pre x → Post x

/-- In the same transactions some other counter goes up. -/
def OtherRose (x : Run) : Prop :=
  ∃ key a a', key ≠ x.1 ∧ x.2.2.2.1.accts key = some a ∧ x.2.2.2.2.1.accts key = some a' ∧
    (byteArrayReadU64 a.data 0).toNat < (byteArrayReadU64 a'.data 0).toNat

/-- Not vacuous: a history that raises an open counter keeps a closed one. -/
def FinalNV : Prop := Witnessed Pre Post OtherRose

def AllPromises : Prop := Final ∧ FinalNV

end Audit

namespace Proofs

open Audit

private theorem safe : counter.toUpdate.Safe :=
  counter.safe (specT := counterSpec) (by simp [counter]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [counter, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rw [hf]
      dsimp only
      decide)

private theorem bounded : counter.toUpdate.Bounded :=
  counter.bounded
    (fun p hp => by
      simp only [counter, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      decide)
    (fun x _ hSat _ => by
      have own : counterSpec.Sat x 0 := hSat (0, counterSpec) (by simp [counter])
      exact ⟨own.fits (by decide) (by decide), fun _ _ =>
        ⟨own.fits (by decide) (by decide), fun _ _ => trivial⟩⟩)

/-- One accepted instruction leaves a closed counter as it was. -/
private theorem instruction_keeps {c : Chain} {key : Pubkey} {count deadline : Nat}
    (before : Counter c key count deadline) (closed : deadline ≤ c.slot.toNat) {metas : List TxAccMeta}
    {signers : List Pubkey} {data : ByteArray} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers data)
    (run : entry ACC_MEM_LO { serializeTxWithCpi c metas signers data programId cpi with
      linkedCalleeProgs := linked, cpiReturnDataHandler := returns } = .ok () post) :
    Counter (commitIx c metas signers post) key count deadline := by
  obtain ⟨a, get, own, size, lam, atCount, atDeadline⟩ := before
  obtain ⟨n, enabled, accts⟩ := VerifiedHandler.holds_of_entry counter safe bounded Err.invalidAccountData
    bounds run
  refine ⟨a, ?_, own, size, lam, atCount, atDeadline⟩
  rw [accts key]
  split
  case isFalse => exact get
  case isTrue =>
    refine congrArg some ?_
    have acct : c.acctOrEmpty key = a := by simp [Chain.acctOrEmpty, get]
    generalize fresh : Query.inputs c metas signers data programId (prefixIndex 1 n) = x at enabled ⊢
    have look : x.acct 0 = c.acctOrEmpty (x.key 0) := by
      subst fresh
      rfl
    change (Query.Update.contract (x.key 0) (counter.toUpdate.eval x c.slot)).Enabled _ _ _ at enabled
    change (Query.Update.contract (x.key 0) (counter.toUpdate.eval x c.slot)).apply c.acctOrEmpty key = a
    cases eq : counter.toUpdate.eval x c.slot with
    | error e =>
      rw [eq] at enabled
      simp [Query.Update.contract, HandlerContract.Contract.Enabled] at enabled
    | ok fields =>
      by_cases same : key = x.key 0
      · rw [Query.Update.eval_ok] at eq
        obtain ⟨_, v, read, new, compute, _⟩ := eq
        have read := ((VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ x v).mp read).2.2
        have value : v.2 = byteArrayReadU64 (x.acct 0).data 8 := by
          simp only [counter, Query.query_bind, Query.word] at read
          obtain ⟨_, _, _, atEight, pair⟩ := read
          cases atEight
          cases pair
          rfl
        rw [look, ← same, acct] at value
        have open_ : c.slot < v.2 := by
          by_cases h : c.slot < v.2
          · exact h
          · change ((if decide (c.slot < v.2) = true then Except.ok () else Except.error (1 : UInt64)) >>=
              fun _ => (Scalar.add v.1 1).eval) = .ok new at compute
            rw [decide_eq_false h] at compute
            cases compute
        rw [UInt64.lt_iff_toNat_lt, value] at open_
        omega
      · exact (Query.Update2.words_other _ _ _ _ same).trans acct

private theorem final : Audit.Final := by
  intro ⟨key, count, deadline, c, c', history⟩ ⟨before, closed, run⟩
  refine (Transactions.induct (d := deployment)
    (fun _ x => Counter x key count deadline ∧ deadline ≤ x.slot.toNat) ?_ ?_ ?_ run ⟨before, closed⟩).1
  · intro _ s _ s' inv step
    obtain ⟨inv, late⟩ := inv
    cases step with
    | ours _ _ bounds _ ok => exact ⟨instruction_keeps inv late bounds ok, late⟩
    | other notOurs rules _ =>
      obtain ⟨a, get, own, size, lam, atCount, atDeadline⟩ := inv
      obtain ⟨lam', more, get'⟩ := rules.ownerRule key a get (by
        rw [own]
        exact fun h => notOurs h.symm)
      refine ⟨⟨_, get', own, size, fun z => lam (UInt64.toNat_inj.mp ?_), atCount, atDeadline⟩,
        Nat.le_trans late rules.slotMono⟩
      change lam' = 0 at z
      rw [z] at more
      exact Nat.le_zero.mp more
  · intro _ _ ⟨⟨a, get, own, size, lam, facts⟩, late⟩
    exact ⟨⟨a, reapZeroLamportAccounts_accts_some.mpr ⟨get, lam⟩, own, size, lam, facts⟩, late⟩
  · intro _ _ _ slot accts ⟨⟨a, get, facts⟩, late⟩
    exact ⟨⟨a, accts ▸ get, facts⟩, Nat.le_trans late slot⟩

private def closedKey : Pubkey := ⟨2, 0, 0, 0⟩
private def openKey : Pubkey := ⟨3, 0, 0, 0⟩

/-- Count 0, and the given deadline byte. -/
private def account (key : Pubkey) (deadline : UInt8) : ChainAcct :=
  { key, owner := programId, lamports := 1,
    data := ByteArray.mk (Array.replicate 8 0 ++ #[deadline, 0, 0, 0, 0, 0, 0, 0]), executable := false }

private def start : Chain :=
  { accts := fun k => if k = closedKey then some (account closedKey 0)
      else if k = openKey then some (account openKey 10) else none
    keysConsistent := fun k a h => by
      split at h
      · cases h
        simp [account, *]
      · split at h
        · cases h
          simp [account, *]
        · cases h }

private def metas : List TxAccMeta := [{ key := openKey, isWritable := true }]

private def before : SvmState :=
  { serializeTxWithCpi start metas [] ByteArray.empty programId defaultCpiHandler with
    linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none }

private def after : Option (UInt64 × UInt64) :=
  match entry ACC_MEM_LO before with
  | .ok _ post => ((reapZeroLamportAccounts (commitIx start metas [] post)).accts openKey).map
      fun a => (byteArrayReadU64 a.data 0, byteArrayReadU64 a.data 8)
  | .err _ _ => none

private theorem open_rises :
    ∃ c' a', Transactions deployment start c' [[.ours metas [] ByteArray.empty]] ∧
      c'.accts openKey = some a' ∧ byteArrayReadU64 a'.data 0 = 1 := by
  have result : after = some (1, 10) := by decide +kernel
  unfold after at result
  split at result
  case h_2 => cases result
  case h_1 post run =>
    have bounds : AgaveTxBounds start metas [] ByteArray.empty := by
      refine ⟨by decide, fun m member => ?_, by decide +kernel⟩
      simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at member
      subst member
      decide +kernel
    have signed : ExtendedSignerOk deployment.isOffCurve deployment.userSigns deployment.pdaSigns [] :=
      fun _ member => absurd member List.not_mem_nil
    have step : EntryStep deployment start (.ours metas [] ByteArray.empty) (commitIx start metas [] post) :=
      .ours (linked := []) (returns := fun _ _ => none) (defaultCpiHandler_satisfies_cpiPolicyNested programId)
        signed bounds unlinked_nil run
    obtain ⟨a, get, facts⟩ := Option.map_eq_some_iff.mp result
    simp only [Prod.mk.injEq] at facts
    exact ⟨_, a, .cons (.transaction (.cons step (.nil _))) (.nil _), get, facts.1⟩

theorem audit_complete : Audit.AllPromises := by
  refine ⟨final, ?_⟩
  obtain ⟨c', a', run, get, one⟩ := open_rises
  have pre : Pre (closedKey, 0, 0, start, c', [[.ours metas [] ByteArray.empty]]) :=
    ⟨⟨account closedKey 0, by simp [start], rfl, rfl, by simp [account],
      show (byteArrayReadU64 (account closedKey 0).data 0).toNat = 0 by decide +kernel,
      show (byteArrayReadU64 (account closedKey 0).data 8).toNat = 0 by decide +kernel⟩,
      Nat.zero_le _, run⟩
  have ne : openKey ≠ closedKey := by decide
  refine ⟨_, pre, ⟨openKey, account openKey 10, a', ne, by simp [start, ne], get, ?_⟩, final _ pre⟩
  rw [one]
  decide +kernel

end Proofs

end DeadlineProg

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let deployed := [`LeanSVM.Svm.CheckerPosFixtures.DeployedDeadline]
  let rep ← LeanSVM.Svm.Checker.collectAuditReport `LeanSVM.Svm.CheckerDslTxTest.DeadlineProg true deployed true
  unless rep.errors.isEmpty && rep.deadImpl.isEmpty && rep.deadProofs.isEmpty &&
         rep.numPromises == 1 && rep.numWitnesses == 1 do
    throwError s!"DeadlineProg FAILED: errs={rep.errors} deadImpl={rep.deadImpl} summary={rep.summary}"

end LeanSVM.Svm.CheckerDslTxTest
