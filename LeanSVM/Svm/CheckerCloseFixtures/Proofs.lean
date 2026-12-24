import LeanSVM.Svm.CheckerCloseFixtures.Audit
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.HandlerCloses
import LeanSVM.Svm.WitnessKit

/-!
# LeanSVM.Svm.CheckerCloseFixtures.Proofs

Proof half of the fixture.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerCloseFixtures.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.CallRecord
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslMultiWrite
open LeanSVM.Svm.CheckerCloseFixtures LeanSVM.Svm.CheckerCloseFixtures.Program

theorem safe (now : UInt64) : (finish now).toUpdateN.Safe :=
  (finish now).toVerifiedHandlerN.safe (tSpecs := fun _ => { writable := true, owner := .program, minSize := 16 })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => fun _ listed => nomatch listed)

theorem bounded (now : UInt64) : (finish now).toUpdateN.Bounded := by
  refine (finish now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [finish, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals decide
  · exact (sat _ (List.Mem.head _)).fits (by decide) (by decide)

/-- What a successful close did: the balance of the record was 0, and nothing else changed. -/
theorem closed {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {calls : List CpiCall} (bounds : AgaveTxBounds c ms sg ix) (ran : RanCalling closeEntry c ms sg ix pid c' calls) :
    ∃ (c₁ : Chain) (count : 2 ≤ ms.length),
      let x := trailingInputs c ms sg ix pid (prefixIndex 2 count) 2
      (∀ q, c₁.acctOrEmpty q = c.acctOrEmpty q) ∧ byteArrayReadU64 (c.acctOrEmpty (x.key 0)).data 8 = 0 ∧
        Handler.ClosedInto c c₁ c' (x.key 0) (x.key 1) := by
  obtain ⟨c₁, count, before, shut⟩ := Handler.ran_closes finish 0 1 (safe _) (bounded _)
    ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩
    (by change (0 : Fin 2) ≠ 1
        decide) bounds ran
  obtain ⟨_, v, _, _, _, _, saw, sat, read, compute, _⟩ := Handler.ran finish (safe _) (bounded _) bounds before
  have held : (c.acctOrEmpty ((trailingInputs c ms sg ix pid (prefixIndex 2 count) 2).key 0)).lamports ≠ 0 := by
    rw [← saw.acct]
    exact (sat _ (List.Mem.head _)).lamports rfl
  refine ⟨c₁, count, Handler.ran_idle finish (safe _) (bounded _) (fun _ _ _ => rfl) (fun _ _ _ => rfl) bounds before
    (fun _ _ => held), ?_, shut⟩
  have is : byteArrayReadU64 ((trailingInputs c ms sg ix pid (prefixIndex 2 count) 2).acct 0).data 8 = v :=
    Except.ok.inj read
  rw [← saw.acct, is]
  exact beq_iff_eq.mp (Scalar.eval_ok_require.mp compute)

theorem kept_or_gone : Audit.KeptOrGone := by
  intro programId isOffCurve isProgPda c c' entry key step owned there
  cases entry with
  | other p =>
    cases step with
    | other notOurs rules _ =>
      obtain ⟨old, held⟩ := Option.ne_none_iff_exists'.mp there
      simp only [Chain.acctOrEmpty, held] at owned ⊢
      obtain ⟨lamports, more, new⟩ := rules.ownerRule key old held (fun h => notOurs (h.symm.trans owned))
      rw [new]
      exact .inl ⟨owned, rfl, more⟩
  | ours ms sg ix calls =>
    have ran : RanCalling closeEntry c ms sg ix programId c' calls := step.ranCalling.2
    obtain ⟨c₁, count, same, empty, shut⟩ := closed step.ranCalling.1 ran
    have limit : ∀ q, Handler.InLimit c c₁ q := fun q => by
      unfold Handler.InLimit
      rw [same]
      exact Nat.le_add_right _ _
    by_cases isRecord : key = (trailingInputs c ms sg ix programId (prefixIndex 2 count) 2).key 0
    · subst isRecord
      have gone := shut.gone
      refine .inr ⟨empty, ?_⟩
      unfold Chain.acctOrEmpty
      rw [gone]
      exact ⟨rfl, rfl, rfl⟩
    · refine .inl ?_
      by_cases isPayee : key = (trailingInputs c ms sg ix programId (prefixIndex 2 count) 2).key 1
      · subst isPayee
        have paid := shut.lamports
        have rest := shut.dest (limit _)
        rw [same] at rest
        rw [same] at paid
        exact ⟨(congrArg ChainAcct.owner rest).trans owned, (congrArg ChainAcct.data rest).trans rfl,
          paid ▸ Nat.le_add_right _ _⟩
      · have left : c'.acctOrEmpty key = c.acctOrEmpty key := by
          rw [← same key]
          unfold Chain.acctOrEmpty
          rw [shut.others key isRecord isPayee (limit _)]
        rw [left]
        exact ⟨owned, rfl, Nat.le_refl _⟩

def programKey : Pubkey := ⟨1, 0, 0, 0⟩
def recordKey : Pubkey := ⟨2, 0, 0, 0⟩
def payeeKey : Pubkey := ⟨3, 0, 0, 0⟩

def start : Chain := WitnessKit.mkChain
  [(recordKey, ⟨recordKey, programKey, 5, ⟨Array.replicate 16 0⟩, false⟩),
   (payeeKey, ⟨payeeKey, Pubkey.zero, 1, ByteArray.empty, false⟩)]

def ix : ByteArray := ⟨#[0]⟩

def metas : List TxAccMeta := [⟨recordKey, true⟩, ⟨payeeKey, true⟩]

theorem close_possible : Audit.KeptOrGoneNV := by
  have bounds : AgaveTxBounds start metas [payeeKey] ix :=
    TxBuilderAuto.agaveTxBounds_of_slot_sizes (by decide) (by decide) (by decide)
  cases run : closeEntry ACC_MEM_LO
      { serializeTxWithCpi start metas [payeeKey] ix programKey defaultCpiHandler with
        linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none } with
  | ok _ post =>
    have step : EntryStep (Audit.deployment programKey (fun _ => False) (fun _ => False)) start
        (.ours metas [payeeKey] ix post.cpiCalls) (commitIx start metas [payeeKey] post) :=
      .ours (defaultCpiHandler_satisfies_cpiPolicyNested _) (fun _ _ => .inl ⟨trivial, id⟩) bounds unlinked_nil run rfl
    obtain ⟨_, _, _, _, shut⟩ := closed step.ranCalling.1 step.ranCalling.2
    have gone : (commitIx start metas [payeeKey] post).accts recordKey = _ := shut.gone
    refine ⟨programKey, start, _, _, recordKey, step, rfl, rfl, by decide, ?_⟩
    unfold Chain.acctOrEmpty
    rw [gone]
  | err e post =>
    have good : (match closeEntry ACC_MEM_LO
        { serializeTxWithCpi start metas [payeeKey] ix programKey defaultCpiHandler with
          linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none } with
      | .ok _ _ => true
      | .err _ _ => false) = true := by decide +kernel
    rw [run] at good
    cases good

theorem audit_complete : Audit.AllPromises := ⟨kept_or_gone, close_possible⟩

end LeanSVM.Svm.CheckerCloseFixtures.Proofs
