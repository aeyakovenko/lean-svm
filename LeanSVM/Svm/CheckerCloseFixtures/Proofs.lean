import LeanSVM.Svm.CheckerCloseFixtures.Audit
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionDsl
import LeanSVM.Svm.WitnessKit

/-!
# LeanSVM.Svm.CheckerCloseFixtures.Proofs

Proof half of the fixture.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerCloseFixtures.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Svm.CheckerCloseFixtures LeanSVM.Svm.CheckerCloseFixtures.Impl

theorem safe : closeRecord.toClose.Safe := by dsl_safe closeRecord
theorem bounded : closeRecord.toClose.Bounded := by dsl_bounded closeRecord

theorem kept_or_gone : Audit.KeptOrGone := by
  intro programId isOffCurve isProgPda c c' entry key step owned there
  cases step with
  | other notOurs rules _ =>
    obtain ⟨old, held⟩ := Option.ne_none_iff_exists'.mp there
    simp only [Chain.acctOrEmpty, held] at owned ⊢
    obtain ⟨lamports, more, new⟩ := rules.ownerRule key old held (fun h => notOurs (h.symm.trans owned))
    rw [new]
    exact .inl ⟨owned, rfl, more⟩
  | @ours accounts _ _ _ _ _ _ _ _ _ bounds _ ok _ =>
    obtain ⟨count, eval, closed⟩ := closeRecord.closed_of_entryNoClock safe bounded _ bounds ok
    match accounts, count with
    | record :: payee :: rest, count =>
      change ClosedAfter c _ _ record.key payee.key at closed
      by_cases isRecord : key = record.key
      · subst isRecord
        obtain ⟨_, _, _, full, _, compute⟩ := (Query.Close.eval_ok ..).mp eval
        dsimp only [VerifiedCpiHandler.VerifiedCloseHandler.toClose] at compute
        have read := ((guardedRead_eval_ok_iff ..).mp full).2.2
        dsl_unpack closeRecord at read compute
        subst read
        refine .inr ⟨compute, ?_⟩
        simp only [Chain.acctOrEmpty, closed.closed, and_self]
      · by_cases isPayee : key = payee.key
        · subst isPayee
          refine .inl ?_
          rw [show (commitIx c _ _ _).acctOrEmpty payee.key = _ from by
            unfold Chain.acctOrEmpty
            rw [closed.paid]]
          refine ⟨owned, rfl, ?_⟩
          dsimp only
          rw [u64_add_toNat_noWrap closed.noOverflow]
          exact Nat.le_add_right _ _
        · rw [closed.others key isRecord isPayee]
          exact .inl ⟨owned, rfl, Nat.le_refl _⟩

def programKey : Pubkey := ⟨1, 0, 0, 0⟩
def recordKey : Pubkey := ⟨2, 0, 0, 0⟩
def payeeKey : Pubkey := ⟨3, 0, 0, 0⟩

def start : Chain := WitnessKit.mkChain
  [(recordKey, ⟨recordKey, programKey, 5, ⟨Array.replicate 16 0⟩, false⟩),
   (payeeKey, ⟨payeeKey, Pubkey.zero, 1, ByteArray.empty, false⟩)]

def metas : List TxAccMeta := [⟨recordKey, true⟩, ⟨payeeKey, true⟩]

theorem close_possible : Audit.KeptOrGoneNV := by
  have bounds : AgaveTxBounds start metas [payeeKey] ByteArray.empty :=
    TxBuilderAuto.agaveTxBounds_of_slot_sizes (by decide) (by decide) (by decide)
  cases run : closeRecord.entryNoClock Err.invalidAccountData ACC_MEM_LO
      { serializeTxWithCpi start metas [payeeKey] ByteArray.empty programKey defaultCpiHandler with
        linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none } with
  | ok _ post =>
    obtain ⟨_, _, closed⟩ := closeRecord.closed_of_entryNoClock safe bounded _ bounds run
    change ClosedAfter start _ _ recordKey payeeKey at closed
    refine ⟨programKey, start, _, _, recordKey,
      .ours (defaultCpiHandler_satisfies_cpiPolicyNested _)
        (fun _ _ => .inl ⟨trivial, id⟩) bounds unlinked_nil run rfl, rfl, rfl, by decide, ?_⟩
    simp only [Chain.acctOrEmpty, closed.closed]
  | err e post =>
    have good : (match closeRecord.entryNoClock Err.invalidAccountData ACC_MEM_LO
        { serializeTxWithCpi start metas [payeeKey] ByteArray.empty programKey defaultCpiHandler with
          linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none } with
      | .ok _ _ => true
      | .err _ _ => false) = true := by decide +kernel
    rw [run] at good
    cases good

theorem audit_complete : Audit.AllPromises := ⟨kept_or_gone, close_possible⟩

end LeanSVM.Svm.CheckerCloseFixtures.Proofs
