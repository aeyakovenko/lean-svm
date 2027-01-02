import LeanSVM.Verify.Arguments
import LeanSVM.Program

/-!
# LeanSVM.Svm.CheckerPdaFixtures.Impl

Implementation half of a small downstream program: a vote with one record for each proposal and voter, and a later
change of that vote on the hot path, with the stored bump. The entry points are in `Program`.
`LeanSVM.Svm.CheckerPdaTest` runs `#audit_check` on it.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPdaFixtures.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslMultiWrite

/-- The one vote record (account 1) of a proposal (account 0) and a voter (account 2). -/
def voteRecord : PdaCheck (Fin 3) where
  tag     := 0x45544f56
  seed1   := .account 0
  seed2   := .account 2
  account := 1

arguments VoteArgs where
  choice : u64 @ 0

/-- Store the choice, and the bump that the search found. -/
def castVote (bump : UInt8) : Handler 1 (Fin 3) 8 UInt64 Unit where
  targets := fun _ => 1
  specs   := [(1, { writable := true, owner := .program, minSize := 16 }), (2, { signer := true })]
  read    := VoteArgs.arg.choice
  compute := fun _ _ => Query.Scalar.pure ()
  fields  := fun _ choice _ _ => Writes.put 0 choice (Writes.put 8 bump.toUInt64 Writes.nil)
  event   := fun choice _ _ => ⟨1, choice, 0, 0, 0⟩

/-- Store the slot, and the bump that the check in front of the handler found. -/
def openVote (check : DslPdaExt.PdaSigner (Fin 3)) (_now : UInt64) :
    Handler 1 (Fin 3) 0 Unit Unit where
  targets := fun _ => 1
  specs   := [(1, { writable := true, owner := .program, minSize := 16 }), (2, { signer := true })]
  read    := Query.pure ()
  compute := fun _ _ => Query.Scalar.pure ()
  fields  := fun _ _ slot _ => Writes.put 0 slot (Writes.put 8 check.bump.toUInt64 Writes.nil)
  event   := fun _ slot _ => ⟨4, slot, 0, 0, 0⟩

/-- Store a new choice. The bump in the record stays. -/
def changeVote : Handler 1 (Fin 3) 8 UInt64 Unit where
  targets := fun _ => 1
  specs   := [(1, { writable := true, owner := .program, minSize := 16 }), (2, { signer := true })]
  read    := VoteArgs.arg.choice
  compute := fun _ _ => Query.Scalar.pure ()
  fields  := fun _ choice _ _ => Writes.put 0 choice Writes.nil
  event   := fun choice _ _ => ⟨2, choice, 0, 0, 0⟩

/-- The treasury (account 0) of the program. -/
def treasury : PdaCheck (Fin 4) where
  tag     := 0x53455254
  account := 0

/-- One token from account 1 to account 2, in the name of the treasury. -/
def giveOne : BoundCpiSpecExt (Fin 4) Unit Unit :=
  .unsigned (.const splTokenProgId) 3 256 16
    (fun _ _ _ => IxBytes.u8 3 (IxBytes.u64 1 IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons 1 true false (BoundEntries.cons 2 true false
      (BoundEntries.cons 0 false true BoundEntries.nil)))

/-- Anyone may ask. No account of the program changes. The treasury signs. -/
def give (signer : PdaSigner (Fin 4)) (_ : UInt64) : Handler 0 (Fin 4) 0 Unit Unit where
  targets := fun i => i.elim0
  specs   := []
  read    := Query.pure ()
  compute := fun _ _ => Query.Scalar.pure ()
  fields  := fun i => i.elim0
  event   := fun _ _ _ => ⟨3, 1, 0, 0, 0⟩
  after   := giveOne.toAfterSigned signer

/-- `treasury`, with a record (account 4) and the account that gets its lamports (account 5) after it. -/
def payer : PdaCheck (Fin 6) where
  tag     := 0x53455254
  account := 0

/-- `giveOne` on those accounts. -/
def payOne : BoundCpiSpecExt (Fin 6) Unit Unit :=
  .unsigned (.const splTokenProgId) 3 256 16
    (fun _ _ _ => IxBytes.u8 3 (IxBytes.u64 1 IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons 1 true false (BoundEntries.cons 2 true false
      (BoundEntries.cons 0 false true BoundEntries.nil)))

/-- Mark the record as paid, and pay. -/
def settle (signer : PdaSigner (Fin 6)) (_ : UInt64) : Handler 1 (Fin 6) 0 Unit Unit where
  targets := fun _ => 4
  specs   := [(4, { writable := true, owner := .program, minSize := 8 }), (5, { writable := true })]
  read    := Query.pure ()
  compute := fun _ _ => Query.Scalar.pure ()
  fields  := fun _ _ _ _ => Writes.put 0 1 Writes.nil
  event   := fun _ _ _ => ⟨4, 1, 0, 0, 0⟩
  after   := payOne.toAfterSigned signer

end LeanSVM.Svm.CheckerPdaFixtures.Impl
