import LeanSVM.Verify.StepHandler
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.TransactionHandler

/-! Loops whose body computes an argument of its call (lean-svm#338). `scripts/check-certify-kernel.sh` certifies
them. -/

namespace LeanSVM.Verify.StepsArgumentTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.StepHandler

@[noinline] def mark (record base i : UInt64) : SolanaM Unit := do
  storeU64 record 48 i
  storeU64 record 56 (base + i)
  return ()

@[inline] def note (_now : UInt64) : Handler 1 (Fin 1) 8 UInt64 Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 64 })]
  errAlias := Err.invalidAccountData
  read := Query.arg 0
  compute := fun _ _ => return ()
  fields := fun _ value _ _ => Writes.nil |>.put 0 value
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

@[inline, dsl_unroll] def marked : Loop 1 UInt64 where
  table := 0
  count := fun _ => 4
  step := fun _ _ _ done => .ok done
  body := fun _ record base i => mark record base i

/-- A handler with a loop: the unrolled handler computes the instruction pointer in the loop body. -/
def handlerEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (withLoop note marked) (pure 0 : SolanaM UInt64) Err.invalidAccountData input

/-- A sum of a variable and a constant. -/
def sumEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  StepLoop.steps (fun i => mark input (n + 8) i) 0 4

/-- Differences and sums, with the counter among the terms. -/
def differenceEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  StepLoop.steps (fun i => mark input (i - n + 3) ((n - 5) + i)) 0 4

/-- A product: refused. -/
def productEntry (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  StepLoop.steps (fun i => mark input (n * 8) i) 0 4

end LeanSVM.Verify.StepsArgumentTest
