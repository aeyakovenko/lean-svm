import LeanSVM.Svm.CheckerHandlerFixtures.Audit
import LeanSVM.Verify.CpiPolicyNested
import LeanSVM.Verify.TransactionHandler

/-!
# LeanSVM.Svm.CheckerHandlerFixtures.Proofs

Proof half of the fixture.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerHandlerFixtures.Proofs

open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Svm.CheckerHandlerFixtures.Program LeanSVM.Svm.CheckerHandlerFixtures.Audit

theorem stampEntry_eq : stampEntry = Handler.entry stamp getClockSlot Err.invalidAccountData := rfl

private theorem stamp_safe (now : UInt64) : (stamp now).toUpdateN.Safe := by
  refine (stamp now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => { writable := true, owner := .program, minSize := 8 })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.tail _ (List.Mem.head _))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  simp only [stamp, Writes.put, Writes.nil, Contract.Fits, List.mem_singleton]
  intro f hf
  subst hf
  change 0 + 8 ≤ 8
  decide

private theorem stamp_bounded (now : UInt64) : (stamp now).toUpdateN.Bounded := by
  refine (stamp now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ _ _ => ?_)
  · simp only [stamp, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals exact ⟨trivial, trivial⟩
  exact trivial

theorem someoneSigned : SomeoneSigned := by
  intro c c' ms sg ix calls step
  obtain ⟨bounds, ran⟩ := step.ranCalling
  change RanCalling stampEntry c ms sg ix programId c' calls at ran
  rw [stampEntry_eq] at ran
  obtain ⟨count, _, _, _, _, _, saw, sat, _⟩ := Handler.ran stamp (stamp_safe _) (stamp_bounded _) bounds ran
  have signed := saw.signed (sat _ (List.Mem.head _)) rfl
  have listed : (trailingInputs c ms sg ix programId (prefixIndex 2 count) 2).key 1 ∈
      List.ofFn (trailingInputs c ms sg ix programId (prefixIndex 2 count) 2).key := List.mem_ofFn.mpr ⟨1, rfl⟩
  rw [← saw.keys] at listed
  obtain ⟨m, member, same⟩ := List.mem_map.mp listed
  exact ⟨m, List.mem_of_mem_take member, same ▸ signed⟩

/-! ### One instruction that succeeds -/

private def record : Pubkey := ⟨13, 0, 0, 0⟩
private def owner : Pubkey := ⟨3, 0, 0, 0⟩

private def holdings : List ChainAcct :=
  [{ key := record, owner := programId, lamports := 1, data := ByteArray.mk (List.replicate 8 0).toArray },
   { key := owner, owner := ⟨0, 0, 0, 0⟩, lamports := 1, data := ByteArray.empty }]

private def chain : Chain :=
  { slot := 100
    accts := fun k => holdings.find? (·.key == k)
    keysConsistent := fun k a found => by
      have := List.find?_some found
      exact beq_iff_eq.mp this }

private def metas : List TxAccMeta := [⟨record, true⟩, ⟨owner, false⟩]
private def data : ByteArray := ⟨#[0]⟩

private def before : SvmState :=
  { serializeTxWithCpi chain metas [owner] data programId defaultCpiHandler with
    linkedCalleeProgs := [], cpiReturnDataHandler := fun _ _ => none }

private theorem succeeds : (match stampEntry ACC_MEM_LO before with | .ok _ _ => true | .err _ _ => false) = true := by
  decide +kernel

theorem someoneSignedNV : SomeoneSignedNV := by
  have run : ∃ post, stampEntry ACC_MEM_LO before = .ok () post := by
    have h := succeeds
    split at h
    · next post run => exact ⟨post, run⟩
    · cases h
  obtain ⟨post, run⟩ := run
  have bounds : AgaveTxBounds chain metas [owner] data := by
    refine ⟨by decide, fun m member => ?_, by decide +kernel⟩
    simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide +kernel
  have signed : ExtendedSignerOk deployment.isOffCurve deployment.userSigns deployment.pdaSigns [owner] :=
    fun _ _ => Or.inl ⟨trivial, id⟩
  have step : EntryStep deployment chain (.ours metas [owner] data post.cpiCalls)
      (commitIx chain metas [owner] post) :=
    .ours (linked := []) (returns := fun _ _ => none) (defaultCpiHandler_satisfies_cpiPolicyNested programId)
      signed bounds unlinked_nil run rfl (EndAccepted.of_step (by decide +kernel) run)
  exact ⟨_, _, _, _, _, _, step⟩

theorem audit_complete : AllPromises := ⟨someoneSigned, someoneSignedNV⟩

end LeanSVM.Svm.CheckerHandlerFixtures.Proofs
