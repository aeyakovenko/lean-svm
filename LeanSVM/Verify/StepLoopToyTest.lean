import LeanSVM
import LeanSVM.Verify.StepLoop

/-! Toy for a `k`-step loop over items of the instruction data and a table of records in an account. -/
set_option autoImplicit false

namespace LeanSVM.Verify.StepLoopToyTest
open LeanSVM LeanSVM.Input LeanSVM.Verify.StepLoop

/-- Whether a record answers an item: the pure part of the find. -/
@[inline] def fits (active market remaining price wantMarket limit : UInt64) : Bool :=
  active != 0 && market == wantMarket && remaining != 0 && price <= limit

@[inline] def recPtr (d i : Ptr) : Ptr := d + i * 40

/-- One record: if it answers item `item`, take from it and from its partner, store the answer at `quote`. -/
@[noinline] def tryRec (d item quote i : UInt64) : SolanaM Bool := do
  let p := recPtr d i
  let active ← loadU64 p 0
  let market ← loadU64 p 8
  let remaining ← loadU64 p 16
  let price ← loadU64 p 24
  let wantMarket ← loadU64 item 0
  let limit ← loadU64 item 16
  if !(fits active market remaining price wantMarket limit) then return false
  let qty ← loadU64 item 8
  let fill := if qty < remaining then qty else remaining
  let partner ← loadU64 p 32
  storeU64 p 16 (remaining - fill)
  if partner < 8 && partner != i then
    let o := recPtr d partner
    let other ← loadU64 o 16
    storeU64 o 16 (other - (if fill < other then fill else other))
  storeU64 quote 0 price
  storeU64 quote 8 fill
  return true

def entry (input : Ptr) : SolanaM Unit := do
  let (acc, ix, pid) ← parseStrict1 input
  SolanaM.require (← AccountView.isWritable acc) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr acc) pid) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen acc) == 448) Err.invalidAccountData
  SolanaM.require (ix.len >= 8) Err.invalidInstructionData
  let k ← loadU64 ix.ptr 0
  SolanaM.require (k <= 8) Err.invalidInstructionData
  SolanaM.require (ix.len >= 8 + k * 24) Err.invalidInstructionData
  let d := AccountView.dataPtr acc
  steps (fun j => scan (tryRec d (ix.ptr + 8 + j * 24) (d + 320 + j * 16)) 8 0 7) 0 k

end LeanSVM.Verify.StepLoopToyTest
