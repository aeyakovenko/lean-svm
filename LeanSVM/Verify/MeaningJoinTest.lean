import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Math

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

/-- `last` moved towards `price`, by no more than `band`. -/
@[inline] def towards (last price band : UInt64) : UInt64 :=
  if last <= price then last + (if price - last < band then price - last else band)
  else last - (if last - price < band then last - price else band)

/-- How far two words are apart. -/
@[inline] def distance (a b : UInt64) : UInt64 := (if b <= a then a - b else 0) + (if a <= b then b - a else 0)

/-- A price that moves in steps and stays within limits, and a refusal that compares it again. The compiler makes four
paths of the step, and each limit would double them. -/
def bandEntry (input : Ptr) : SolanaM Unit := do
  let price ← loadU64 input
  let last ← loadU64 input 8
  let band ← loadU64 input 16
  let low ← loadU64 input 24
  let high ← loadU64 input 32
  SolanaM.require (0 < price) 4
  let next := if last == 0 then price else towards last price band
  let next := max low (min next high)
  SolanaM.require (last == 0 || distance next price <= band) 5
  let least ← loadU64 input 40
  let most ← loadU64 input 48
  storeU64 input 8 next
  storeU64 input 40 (max (min least next) (min most (max least next)))
  storeU64 input 48 (distance next price)

/-- `a + b`, or a refusal. -/
@[inline] def plus (a b : UInt64) : SolanaM UInt64 := do
  SolanaM.require (a <= a + b) 24
  return a + b

/-- Pays one claim, and after the last one gives what is left in three pots to where it belongs. The source chooses
amounts that are zero while claims are open; the compiler makes paths of the choices. -/
def leftEntry (input : Ptr) : SolanaM Unit := do
  let claims ← loadU64 input
  let claim ← loadU64 input 8
  let pool ← loadU64 input 16
  let reserve ← loadU64 input 24
  let buffer ← loadU64 input 32
  let rewards ← loadU64 input 40
  let owned := (← loadU64 input 48) != 0
  let loose := (← loadU64 input 56) == 0
  let named := (← loadU64 input 64) != 0
  SolanaM.require (claim <= claims) 5
  SolanaM.require (claim <= pool) 6
  let claims := claims - claim
  let pool := pool - claim
  let done := claims == 0
  let fromPool := if done then pool else 0
  let fromBuffer := if done && loose then buffer else 0
  let fromReserve := if done && !owned then reserve else 0
  let poolIn := if owned then fromPool else 0
  let bufferIn := if owned && !named then fromBuffer else 0
  let reserve' ← plus (reserve - fromReserve) (← plus poolIn bufferIn)
  let poolOut := if owned then 0 else fromPool
  let rewards' ← plus rewards (← plus (← plus poolOut (fromBuffer - bufferIn)) fromReserve)
  storeU64 input 0 claims
  storeU64 input 16 (pool - fromPool)
  storeU64 input 24 reserve'
  storeU64 input 32 (buffer - fromBuffer)
  storeU64 input 40 rewards'

/-- A quotient that stops at the largest word. Below its test, `mulDiv64` has branches that end in one place with
one and the same source left, of which what each of them knows would make two different forms. -/
def quotientEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input
  let d ← loadU64 input 8
  let z ← loadU64 input 16
  let v ← if d ≤ a >>> 32 then pure 18446744073709551615 else LeanSVM.Math.mulDiv64 a 1000000 d
  let w := if v == 18446744073709551615 then v else if v * z == a * 10000 then v else v + 1
  log64 v w 0 0 0

end LeanSVM.Verify.MeaningJoinTest
