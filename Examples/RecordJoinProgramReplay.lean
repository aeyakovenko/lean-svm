import LeanSVM

/-!
Certification regression for lean-svm#231: a record returned by a `@[noinline]` function goes through a join point,
where the replay search has to give it one register for each field.
-/

set_option autoImplicit false

open LeanSVM

namespace Examples.RecordJoinProgramReplay

structure Pair where
  (a b : UInt64)

@[noinline] def read (p : Ptr) : SolanaM Pair := do
  return ⟨← loadU64 p 0, ← loadU64 p 8⟩

def entry (input : Ptr) : SolanaM Unit := do
  let t ← loadU64 input 32
  let x ← if t == 0 then read input else read (input + 16)
  let y ← read (input + 40)
  storeU64 input 0 (x.b + y.b)
  storeU64 input 8 (y.a + x.a)

end Examples.RecordJoinProgramReplay
