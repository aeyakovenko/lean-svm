import LeanSVM.Verify.VerifiedHandler
import LeanSVM.Verify.Transaction

/-!
# LeanSVM.Svm.CheckerPosFixtures.DeployedDeadline

A counter with a deadline, written with the DSL, for `CheckerDslTxTest`. Its account holds the count in bytes
0..8 and the last open slot bound in bytes 8..16. The one instruction adds 1 while the current slot is below it.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPosFixtures.DeployedDeadline

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

def programId : Pubkey := ⟨1, 0, 0, 0⟩

def counterSpec : AccountSpec (Fin 1) where
  writable := true
  owner    := .program
  minSize  := 16

def counter : VerifiedHandler (Fin 1) 0 (UInt64 × UInt64) UInt64 where
  target  := 0
  specs   := [(0, counterSpec)]
  read    := do
    let count ← Query.word 0 0
    let deadline ← Query.word 0 8
    return (count, deadline)
  compute := fun v slot => do
    Scalar.require (decide (slot < v.2)) 1
    Scalar.add v.1 1
  fields  := fun _ _ new => Writes.put 0 new Writes.nil
  event   := fun _ _ new => ⟨1, new, 0, 0, 0⟩

def entry (input : Ptr) : SolanaM Unit :=
  counter.entry getClockSlot Err.invalidAccountData input

def deployment : Deployment := Deployment.anyone programId entry (fun _ => False) (fun _ => False)

end LeanSVM.Svm.CheckerPosFixtures.DeployedDeadline
