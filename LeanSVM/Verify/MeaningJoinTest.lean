import LeanSVM.Compiler.CertifyDriver

/-!
Programs whose branches come together again while the source goes on with what differed (lean-svm#173): limits and
ages. The compiler tests a condition once and passes on what follows from it; the source
tests it again. `lean-svm certify ... --kernel-proof` reads these programs back from their lowered code.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.MeaningJoinTest
open LeanSVM

/-- The smaller of two words, twice under a condition, and a refusal that compares both results. -/
@[noinline] def capFor (order item : Ptr) : SolanaM UInt64 := do
  let remaining ← loadU64 order 32
  let kind ← loadU8 order 1
  let cap ← if kind == 1 then
      let slice ← loadU64 order 24
      pure (if slice <= remaining then slice else remaining)
    else pure remaining
  let flags ← loadU8 order 3
  let held ← loadU64 item 8
  let capped := if (flags &&& 2) != 0 then (if cap <= held then cap else held) else cap
  let asked ← loadU64 item
  if (flags &&& 4) != 0 && !(cap <= asked && capped == cap) then return 0
  if kind == 1 && asked < capped then return 0
  return capped

def capEntry (input : Ptr) : SolanaM Unit := do
  let cap ← capFor input (input + 64)
  log64 cap 0 0 0 0

/-- Whether a price is fresh by one of two clocks: one may be a little ahead of the price's time. -/
@[inline] def freshAt (byTime : Bool) (slot time published maxAge : UInt64) : Bool :=
  if byTime then
    let ahead := if published > time then published - time else 0
    let age := if published > time then 0 else time - published
    ahead <= 30 && age <= maxAge
  else slot >= published && slot - published <= maxAge

/-- The clock is chosen again after the check, for the age. -/
@[noinline] def ageOf (p : Ptr) (slot time : UInt64) : SolanaM UInt64 := do
  let published ← loadU64 p
  let maxAge ← loadU64 p 8
  let byTime := (← loadU64 p 16) != 0
  SolanaM.require (freshAt byTime slot time published maxAge) 9
  let now := if byTime then time else slot
  return if now > published then now - published else 0

def ageEntry (input : Ptr) : SolanaM Unit := do
  let slot ← loadU64 input
  let time ← loadU64 input 8
  let age ← ageOf (input + 16) slot time
  log64 age slot time 0 0

/-- Notes a fresh price: which clock was used goes into the record as a number. -/
def noteEntry (input : Ptr) : SolanaM Unit := do
  let slot ← loadU64 input
  let time ← loadU64 input 8
  let live ← loadU64 input 16
  let price ← loadU64 input 24
  SolanaM.require (live != 0 && 0 < price && price <= 1000000) 4
  let byTime := (← loadU8 input 32) == 1
  let published ← loadU64 input 40
  SolanaM.require (freshAt byTime slot time published (← loadU64 input 48)) 5
  let noted ← loadU64 input 56
  let before ← loadU64 input 64
  SolanaM.require (noted == 0 || before <= published) 5
  storeU64 input 56 price
  storeU64 input 64 published
  storeU64 input 72 (if byTime then 1 else 0)

end LeanSVM.Verify.MeaningJoinTest
