import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.Transaction

/-!
# LeanSVM.Svm.CheckerPosFixtures.DeployedDeadline

A counter with a deadline, written with the DSL, for `CheckerDslTxTest`. Its account holds the count in bytes
0..8 and the last open slot bound in bytes 8..16. The first data byte chooses the instruction: 0 adds 1, 1 sets the
count to 0, both only while the current slot is below the bound.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPosFixtures.DeployedDeadline

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslGenericEntry

def programId : Pubkey := ⟨1, 0, 0, 0⟩

def counterSpec : AccountSpec (Fin 1) where
  writable := true
  owner    := .program
  minSize  := 16

/-- The handler that writes `new count` before the deadline. -/
def counter (new : UInt64 → Scalar UInt64) (_ : UInt64) : Handler 1 (Fin 1) 1 (UInt64 × UInt64) UInt64 where
  targets := fun _ => 0
  specs   := [(0, counterSpec)]
  read    := do
    let count ← Query.word 0 0
    let deadline ← Query.word 0 8
    return (count, deadline)
  compute := fun v slot => do
    Scalar.require (decide (slot < v.2)) 1
    new v.1
  fields  := fun _ _ _ result => Writes.put 0 result Writes.nil
  event   := fun _ _ result => ⟨1, result, 0, 0, 0⟩

def increment := counter fun count => Scalar.add count 1
def reset := counter fun _ => Scalar.pure 0

def incrementEntry (input : Ptr) : SolanaM Unit := dsl_entry increment getClockSlot Err.invalidAccountData input
def resetEntry (input : Ptr) : SolanaM Unit := dsl_entry reset getClockSlot Err.invalidAccountData input

def rows : CheckedDispatch.OpcodeRows := [(0, incrementEntry), (1, resetEntry)]

/-- The router, unrolled for the compiler. It is equal to `dispatchRows rows` by `rfl`. -/
def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry (CheckedDispatch.dispatchRows rows Err.invalidInstructionData input)

def deployment : Deployment := Deployment.anyone programId entry (fun _ => False) (fun _ => False)

end LeanSVM.Svm.CheckerPosFixtures.DeployedDeadline
