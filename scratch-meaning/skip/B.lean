import LeanSVM

set_option autoImplicit false

namespace SkipB
open LeanSVM LeanSVM.Input

@[noinline] def dataAt (input : Ptr) (k : UInt64) : SolanaM UInt64 := do
  let c ← skipAccounts (input + 8) k
  rawLoadU64 c

/-- Calls the walk from two places, with a constant and a computed count, and uses the result. -/
def entry (input : Ptr) : SolanaM Unit := do
  let a ← skipAccounts (input + 8) 2
  let x ← rawLoadU64 a
  let y ← dataAt input (x &&& 3)
  SolanaM.require (y != 7) 5
  rawStoreU64 (input + 24) y

end SkipB
