import LeanSVM.Verify.DslPdaExtSpec
import LeanSVM.Verify.Pure
import LeanSVM.Verify.Hygiene

/-!
# LeanSVM.Verify.DslQuiet

INTERNAL. `Quiet m`: `m` makes no call and does not change what the runtime knows about the accounts of the transaction
(`lean-svm#137`). Every address check is quiet, see `PdaGate.quiet`.
-/
set_option autoImplicit false

namespace LeanSVM.Verify.DslPdaExt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaQuery

/-- `t` has the same record of calls as `s`, and the runtime knows the same about the accounts of the transaction. -/
structure SameRecord (s t : SvmState) : Prop where
  calls      : t.cpiCalls = s.cpiCalls
  privileges : t.callerSlotPrivileges = s.callerSlotPrivileges
  dataLens   : t.callerSlotOrigDataLens = s.callerSlotOrigDataLens
  linked     : t.linkedCalleeProgs = s.linkedCalleeProgs
  allocated  : t.txDataAllocated = s.txDataAllocated
  baseline   : t.cpiBaselineMem = s.cpiBaselineMem
  rent       : t.rent = s.rent

theorem SameRecord.refl (s : SvmState) : SameRecord s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameRecord.trans {s t u : SvmState} (h₁ : SameRecord s t) (h₂ : SameRecord t u) : SameRecord s u :=
  ⟨h₂.calls.trans h₁.calls, h₂.privileges.trans h₁.privileges, h₂.dataLens.trans h₁.dataLens,
    h₂.linked.trans h₁.linked, h₂.allocated.trans h₁.allocated, h₂.baseline.trans h₁.baseline,
    h₂.rent.trans h₁.rent⟩

/-- Every successful run of `m` keeps the record of calls. -/
def Quiet {α : Type} (m : SolanaM α) : Prop := ∀ s a t, m s = .ok a t → SameRecord s t

namespace Quiet

theorem of_pure {α : Type} {m : SolanaM α} (h : PureM m) : Quiet m := fun s a t hRun => by
  rw [h s a t hRun]
  exact .refl s

theorem step {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : Quiet m) (hf : ∀ a, Quiet (f a)) :
    Quiet (m >>= f) := fun _ _ _ hRun => by
  obtain ⟨a, s₁, hFst, hSnd⟩ := (bind_ok_iff ..).mp hRun
  exact (hm _ _ _ hFst).trans (hf a _ _ _ hSnd)

theorem pure {α : Type} (a : α) : Quiet (Pure.pure a : SolanaM α) := of_pure (PureM.pure a)
theorem require (c : Bool) (err : UInt64) : Quiet (SolanaM.require c err) := of_pure (PureM.require c err)
theorem pubkeyEq (a b : Ptr) : Quiet (LeanSVM.pubkeyEq a b) := of_pure (PureM.pubkeyEq a b)

theorem stackAlloc (n : UInt64) : Quiet (LeanSVM.stackAlloc n) := fun _ _ _ h => by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem storeU8 (p off : UInt64) (v : UInt8) : Quiet (LeanSVM.storeU8 p off v) := fun _ _ _ h => by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem storeU32 (p off : UInt64) (v : UInt32) : Quiet (LeanSVM.storeU32 p off v) := fun _ _ _ h => by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem storeU64 (p off v : UInt64) : Quiet (LeanSVM.storeU64 p off v) := fun _ _ _ h => by
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem writeTable {ι : Type} (seeds : PdaSeeds ι) (p : Query.Cursor ι) (bumpPtr : Ptr → Ptr) (bump : UInt8) :
    Quiet (seeds.writeTable p bumpPtr bump) :=
  step (stackAlloc _) fun _ => step (storeU64 _ _ _) fun _ => step (storeU64 _ _ _) fun _ =>
  step (storeU64 _ _ _) fun _ => step (storeU64 _ _ _) fun _ => step (storeU64 _ _ _) fun _ =>
  step (storeU64 _ _ _) fun _ => step (storeU64 _ _ _) fun _ => step (storeU64 _ _ _) fun _ =>
  step (storeU64 _ _ _) fun _ => step (storeU64 _ _ _) fun _ => step (storeU32 _ _ _) fun _ =>
  step (storeU8 _ _ _) fun _ => step (storeU64 _ _ _) fun _ => step (storeU64 _ _ _) fun _ =>
  step (storeU64 _ _ _) fun _ => pure _

private theorem writeBytes_same (s : SvmState) (p : Ptr) (bs : List UInt8) : SameRecord s (s.writeBytes p bs) := by
  induction bs generalizing s p with
  | nil => exact .refl s
  | cons v _ ih => exact SameRecord.trans (t := s.writeU8 p v) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (ih _ (p + 1))

theorem tryFind (a n b c d : UInt64) : Quiet (tryFindProgramAddress a n b c d) := by
  intro s rc t h
  unfold tryFindProgramAddress sysTryFindProgramAddress at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
        exact .refl s
      · rename_i bs _ _
        unfold tryFindPdaDecoded at h
        dsimp only at h
        generalize tryFindPda bs (s.readBytes b 32) = found at h
        cases found with
        | none =>
          cases h
          exact .refl s
        | some r =>
          obtain ⟨digest, bump⟩ := r
          dsimp only [applyPdaResult] at h
          split at h
          · cases h
          · cases h
            exact SameRecord.trans (t := s.writeU8 d bump) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (writeBytes_same _ c digest)

theorem requireKeyFits {ι : Type} (k : Query.Key ι) (p : Query.Cursor ι) (err : UInt64) :
    Quiet (DslPdaExt.requireKeyFits k p err) := by
  cases k with
  | field i off => exact step (of_pure (PureM.dataLen _)) fun _ => require _ _
  | program => exact pure ()
  | account i => exact pure ()
  | owner i => exact pure ()

private theorem itemFits {ι : Type} (item : PdaSeedItem ι) (p : Query.Cursor ι) (err : UInt64) :
    Quiet (item.requireFits p err) := by
  cases item with
  | none => exact pure ()
  | u64Const v => exact pure ()
  | key k => exact requireKeyFits k p err
  | u64Ix off => exact require _ _
  | u64Field i off => exact step (of_pure (PureM.dataLen _)) fun _ => require _ _

theorem seedsFit {ι : Type} (seeds : PdaSeeds ι) (p : Query.Cursor ι) (err : UInt64) :
    Quiet (seeds.requireFits p err) :=
  step (requireKeyFits _ _ _) fun _ => step (itemFits _ _ _) fun _ => step (itemFits _ _ _) fun _ => itemFits _ _ _

theorem bumpFits {ι : Type} (bump : PdaBump ι) (p : Query.Cursor ι) (err : UInt64) :
    Quiet (bump.requireFits p err) := by
  cases bump with
  | const _ => exact pure ()
  | field i off => exact step (of_pure (PureM.dataLen _)) fun _ => require _ _

theorem create (a n b c : UInt64) : Quiet (LeanSVM.createProgramAddress a n b c) := by
  intro s rc t h
  unfold LeanSVM.createProgramAddress sysCreateProgramAddress at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · dsimp only at h
        split at h
        · split at h
          · cases h
          · cases h
            exact writeBytes_same s c _
        · cases h
          exact .refl s

end Quiet

end LeanSVM.Verify.DslPdaExt

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DslPdaExt."
