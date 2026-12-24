import LeanSVM.Svm.CheckerLamportsFixtures.Audit

/-!
# LeanSVM.Svm.CheckerLamportsFixtures.Proofs

Proof half of the fixture.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerLamportsFixtures.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Svm.CheckerLamportsFixtures

def progId : Pubkey := ⟨9, 0, 0, 0⟩
def recordKey : Pubkey := ⟨1, 0, 0, 0⟩
def configKey : Pubkey := ⟨2, 0, 0, 0⟩

/-- A program-owned account that stores the number 3. -/
def account (key : Pubkey) (lamports : UInt64) : ChainAcct where
  key := key
  owner := progId
  lamports := lamports
  data := ⟨#[3, 0, 0, 0, 0, 0, 0, 0]⟩

def inputs (record config : UInt64) : Query.Inputs (Fin 2) where
  key := fun i => if i = 0 then recordKey else configKey
  acct := fun i => if i = 0 then account recordKey record else account configKey config
  writable := fun i => i == 0
  signer := fun _ => false
  ix := ByteArray.empty
  pid := progId

theorem needs_lamports : Audit.NeedsLamports := by
  intro x slot writes ok
  obtain ⟨_, _, read, _⟩ := (Impl.countHandler.toUpdateN.eval_ok x slot writes).mp ok
  have sat := ((VerifiedHandler.guardedRead_eval_ok_iff ..).mp read).1
  exact ⟨(sat (0, Impl.recordSpec) (by simp [Impl.countHandler])).lamports rfl,
    (sat (1, Impl.configSpec) (by simp [Impl.countHandler])).lamports rfl⟩

theorem audit_complete : Audit.AllPromises :=
  ⟨needs_lamports, inputs 1 1, fun _ => [(0, 6)], rfl, rfl, rfl⟩

end LeanSVM.Svm.CheckerLamportsFixtures.Proofs
