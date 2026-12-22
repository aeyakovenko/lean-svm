import LeanSVM.Svm.DeclExt

/-!
# LeanSVM.Svm.CheckerPdaFixtures.Impl

Implementation half of a small downstream program: a vote with one record for each proposal and voter, a later change
of that vote on the hot path, with the stored bump, and a payment signed for the authority of a vault. The entry
points are in `Program`.
`LeanSVM.Svm.CheckerPdaTest` runs `#audit_check` on it.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPdaFixtures.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Svm.DeclExt

/-- The one vote record (account 1) of a proposal (account 0) and a voter (account 2). -/
def voteRecord : PdaCheck (Fin 3) where
  tag     := 0x45544f56
  seed1   := .account 0
  seed2   := .account 2
  account := 1

/-- Store the choice, and the bump that the search found. -/
def castVote (bump : UInt8) : VerifiedHandler (Fin 3) 8 UInt64 Unit where
  target  := 1
  specs   := [(1, { writable := true, owner := .program, minSize := 16 }), (2, { signer := true })]
  read    := Query.arg 0
  compute := fun _ _ => Query.Scalar.pure ()
  fields  := fun choice _ _ => Writes.put 0 choice (Writes.put 8 bump.toUInt64 Writes.nil)
  event   := fun choice _ _ => ⟨1, choice, 0, 0, 0⟩

/-- Store a new choice. The bump in the record stays. -/
def changeVote : VerifiedHandler (Fin 3) 8 UInt64 Unit where
  target  := 1
  specs   := [(1, { writable := true, owner := .program, minSize := 16 }), (2, { signer := true })]
  read    := Query.arg 0
  compute := fun _ _ => Query.Scalar.pure ()
  fields  := fun choice _ _ => Writes.put 0 choice Writes.nil
  event   := fun choice _ _ => ⟨2, choice, 0, 0, 0⟩

/-- The authority (account 2) of a vault (account 0). -/
def vaultAuthority : PdaCheck (Fin 4) where
  tag     := 0x54554156
  seed1   := .account 0
  account := 2

/-- Record the amount in the receipt (account 1), then pay it through the program in account 3. The program signs for
    the authority. -/
def pay : SignedCpiHandler (Fin 4) 8 UInt64 Unit where
  authority := vaultAuthority
  first     := 0
  second    := 1
  specs     := [(0, { writable := true, owner := .program, minSize := 64 }),
                (1, { writable := true, owner := .program, minSize := 16 })]
  distinct  := [(0, 1)]
  read      := Query.arg 0
  compute   := fun _ _ => Query.Scalar.pure ()
  fields₁   := fun _ _ _ => Writes.nil
  fields₂   := fun amount _ _ => Writes.put 0 amount Writes.nil
  target    := .field 0 32
  progSlot  := 3
  data      := fun amount _ _ => .u8 3 (.u64 amount .nil)
  entries   := fun _ _ _ => .cons 1 true false (.cons 2 false true .nil)
  reserve   := 184
  ixReserve := 16

end LeanSVM.Svm.CheckerPdaFixtures.Impl
