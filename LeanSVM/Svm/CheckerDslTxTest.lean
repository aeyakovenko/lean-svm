import LeanSVM.Svm.DeclExt
import LeanSVM.Svm.Checker
import LeanSVM.Svm.CheckerPosFixtures.DeployedDeadline
import LeanSVM.Verify.TransactionKept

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

/-- What a closed record keeps: the deadline has passed, and these are its two words. -/
private def Closed (count deadline : Nat) (slot : Nat) (data : ByteArray) : Prop :=
  deadline ≤ slot ∧ (byteArrayReadU64 data 0).toNat = count ∧ (byteArrayReadU64 data 8).toNat = deadline

private theorem safe (new : UInt64 → Scalar UInt64) : (counter new).toUpdate.Safe :=
  (counter new).safe (specT := counterSpec) (by simp [counter]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [counter, Writes.put, Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rw [hf]
      dsimp only
      decide)

private theorem bounded (new : UInt64 → Scalar UInt64) : (counter new).toUpdate.Bounded :=
  (counter new).bounded
    (fun p hp => by
      simp only [counter, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      decide)
    (fun x _ hSat _ => by
      have own : counterSpec.Sat x 0 := hSat (0, counterSpec) (by simp [counter])
      exact ⟨own.fits (by decide) (by decide), fun _ _ =>
        ⟨own.fits (by decide) (by decide), fun _ _ => trivial⟩⟩)

/-- The one step that is about this program: after the deadline both instructions refuse. -/
private theorem closed_keeps (new : UInt64 → Scalar UInt64) (key : Pubkey) (count deadline : Nat)
    (allowed : List TxAccMeta → List Pubkey → ByteArray → Prop) :
    EntryKeeps programId key 16 (Closed count deadline)
      ((counter new).entry getClockSlot Err.invalidAccountData) allowed := by
  refine VerifiedHandler.entryKeeps (counter new) (safe new) (bounded new) _ ?_
  intro _ _ x slot v result _ _ _ read compute _ _ ⟨late, _, atEight⟩
  simp only [counter, Query.query_bind, Query.word] at read compute
  obtain ⟨_, _, _, second, pair⟩ := read
  cases second
  cases pair
  rw [Scalar.eval_ok_bind] at compute
  obtain ⟨_, inTime, _⟩ := compute
  rw [Scalar.eval_ok_require, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at inTime
  rw [← atEight] at late
  exact absurd inTime (Nat.not_lt.mpr late)

private theorem final : Audit.Final := by
  intro ⟨key, count, deadline, c, c', history⟩ ⟨⟨a, get, own, size, lam, atCount, atDeadline⟩, closed, run⟩
  have keeps : EntryKeeps programId key 16 (Closed count deadline)
      (CheckedDispatch.dispatchRows rows Err.invalidInstructionData) := by
    refine dispatchRows_keeps rows _ fun row member => ?_
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact (funext fun _ => DslEvent.verifiedBody_eq _ _ : incrementEntry = increment.entry _ _) ▸
        closed_keeps (Scalar.add · 1) key count deadline _
    · exact (funext fun _ => DslEvent.verifiedBody_eq _ _ : resetEntry = reset.entry _ _) ▸
        closed_keeps (fun _ => Scalar.pure 0) key count deadline _
  obtain ⟨a', get', own', size', lam', _, atCount', atDeadline'⟩ :=
    Transactions.keeps_record (d := deployment) (fun _ _ _ later ⟨late, facts⟩ => ⟨Nat.le_trans late later, facts⟩)
      keeps run ⟨a, get, own, size, lam, closed, atCount, atDeadline⟩
  exact ⟨a', get', own', size', lam', atCount', atDeadline'⟩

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

private def oneByte : ByteArray := ByteArray.mk #[0]

private def metas : List TxAccMeta := [{ key := openKey, isWritable := true }]

private def before : SvmState :=
  { serializeTxWithCpi start metas [] oneByte programId defaultCpiHandler with
    linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none }

private def after : Option (UInt64 × UInt64) :=
  match entry ACC_MEM_LO before with
  | .ok _ post => ((reapZeroLamportAccounts (commitIx start metas [] post)).accts openKey).map
      fun a => (byteArrayReadU64 a.data 0, byteArrayReadU64 a.data 8)
  | .err _ _ => none

private theorem open_rises :
    ∃ c' calls a', Transactions deployment start c' [[.ours metas [] oneByte calls]] ∧
      c'.accts openKey = some a' ∧ byteArrayReadU64 a'.data 0 = 1 := by
  have result : after = some (1, 10) := by decide +kernel
  unfold after at result
  split at result
  case h_2 => cases result
  case h_1 post run =>
    have bounds : AgaveTxBounds start metas [] oneByte := by
      refine ⟨by decide, fun m member => ?_, by decide +kernel⟩
      simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at member
      subst member
      decide +kernel
    have signed : ExtendedSignerOk deployment.isOffCurve deployment.userSigns deployment.pdaSigns [] :=
      fun _ member => absurd member List.not_mem_nil
    have step : EntryStep deployment start (.ours metas [] oneByte post.cpiCalls) (commitIx start metas [] post) :=
      .ours (linked := []) (returns := fun _ _ => none) (defaultCpiHandler_satisfies_cpiPolicyNested programId)
        signed bounds unlinked_nil run rfl
    obtain ⟨a, get, facts⟩ := Option.map_eq_some_iff.mp result
    simp only [Prod.mk.injEq] at facts
    exact ⟨_, _, a, .cons (.transaction (.cons step (.nil _))) (.nil _), get, facts.1⟩

theorem audit_complete : Audit.AllPromises := by
  refine ⟨final, ?_⟩
  obtain ⟨c', calls, a', run, get, one⟩ := open_rises
  have pre : Pre (closedKey, 0, 0, start, c', [[.ours metas [] oneByte calls]]) :=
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
