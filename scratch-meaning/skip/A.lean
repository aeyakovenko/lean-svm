import LeanSVM

set_option autoImplicit false

namespace SkipA
open LeanSVM LeanSVM.Input

def entry (input : Ptr) : SolanaM Unit := do
  let n ← numAccounts input
  let after ← skipAccounts (firstAccount input) n
  let len ← rawLoadU64 after
  rawStoreU64 (input + 24) len

end SkipA
