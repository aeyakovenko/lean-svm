import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Compiler.MeaningSame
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

/-- The next price: twice the last one if all was sold, half of it if little was, and within limits. Every path ends in
a choice between two words, each on a condition of its own, and the compiler goes on from all of them in one place. -/
@[inline] def nextPrice (price least sold offered pot : UInt64) : SolanaM UInt64 := do
  if sold >= offered && pot > 0 then
    if sold / pot >= 1000000 then return if price >= 500000000000 then 1000000000000 else price * 2
    else
      let cleared ← LeanSVM.Math.mulDiv64 sold 1000000 pot
      return if cleared < least then least else cleared
  else return if price / 2 < least then least else price / 2

/-- Sets the next price and counts the round. -/
def choiceEntry (input : Ptr) : SolanaM Unit := do
  let price ← loadU64 input
  let least ← loadU64 input 8
  let sold ← loadU64 input 16
  let offered ← loadU64 input 24
  let pot ← loadU64 input 32
  let next ← nextPrice price least sold offered pot
  let round ← loadU64 input 40
  SolanaM.require (round <= round + 1) 24
  storeU64 input 0 next
  storeU64 input 40 (round + 1)

/-- A quotient that stops at the largest word. Below its test, `mulDiv64` has branches that end in one place with
one and the same source left, of which what each of them knows would make two different forms. -/
def quotientEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input
  let d ← loadU64 input 8
  let z ← loadU64 input 16
  let v ← if d ≤ a >>> 32 then pure 18446744073709551615 else LeanSVM.Math.mulDiv64 a 1000000 d
  let w := if v == 18446744073709551615 then v else if v * z == a * 10000 then v else v + 1
  log64 v w 0 0 0

/-- A bound that multiplies by zero, as an index into records of no size does. The compiled code has lost the product,
and the branch that fails is reached on no input. -/
def zeroStrideEntry (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input
  let i ← loadU64 input 8
  if x + i * 0 ≤ 18446744073709551615 then
    let y ← loadU64 input 16
    log64 x y 0 0 0
  else
    SolanaM.fail 1

/-- Fails with a code that it is given, after two places where paths come together. -/
@[noinline] def limitFor (x y code : UInt64) : SolanaM UInt64 := do
  let a ← if x < 10 then pure y else pure (y + 1)
  let b ← if a < 100 then pure a else pure 100
  if b < x then SolanaM.fail code else
  return b

/-- A code that is passed on from call to call, as a number and as a value that both arms of a branch give. -/
def codeJoinEntry (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input
  let y ← loadU64 input 8
  let r ← limitFor x y 7
  let code ← if r < y then pure 9 else pure 11
  let s ← limitFor y r code
  log64 r s 0 0 0

/-! A word that is taken off and added again, with another one still off: code and source can differ in this alone,
in what they compute and in what two facts on a path that no input takes say. -/

example (x a b c : UInt64) :
    (pure (x - (a + b) + b + c) : SolanaM UInt64) = pure (x - a + c) := by
  svm_same [] [] []

example (x a b n : UInt64) (h1 : x - (a + b) + b ≤ n) (h2 : ¬x - a ≤ n) :
    (SolanaM.fail 130 : SolanaM UInt64) = pure 0 := by
  svm_same [] [] []

example (x a b n : UInt64) (h1 : x - (b + a) + b ≤ n) (h2 : ¬x - a ≤ n) :
    (SolanaM.fail 130 : SolanaM UInt64) = pure 0 := by
  svm_same [] [] []

/-! Two paths that no input takes, each because of two facts that `svm_same` has to read in full. -/

/-- A choice that stays a call. -/
@[noinline] def pickWord (b x y : UInt64) : UInt64 := if b != 0 then x else y

/-- One fact names the call and another one has what it does. -/
example (x a b : UInt64) (h0 : ¬a = 0) (h1 : a ≤ b) (h2 : b ≤ a)
    (h3 : (if b ≤ (if a = 0 then b else a) then (if a = 0 then b else a) - b else 0) +
      (if (if a = 0 then b else a) ≤ b then b - (if a = 0 then b else a) else 0) ≤ x)
    (h4 : ¬(if b ≤ pickWord a a b then pickWord a a b - b else 0) +
      (if pickWord a a b ≤ b then b - pickWord a a b else 0) ≤ x) :
    (SolanaM.fail 130 : SolanaM UInt64) = pure 0 := by
  svm_same [] [] []

/-- One fact names a word where the opposite one has the constant that it is there, under more conditions than are
split. The `+ t` keeps each of the two facts possible by itself: without it the left side is the smaller of a word
and the right side, which is at most it. -/
example (m p q r s a b c d e g t : UInt64)
    (h1 : (if (if m = 18446744073709551615 then 18446744073709551615 else if m * p = q * (if r ≤ s then s - r else
      0) then m else m + 1) ≤ ((if ((if ((if ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b)
      else c) + c) ≤ d then ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else
      d) + d) ≤ e then ((if ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d
      then ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d) else e) +
      e) ≤ g then ((if ((if ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d
      then ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d) ≤ e then
      ((if ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d then ((if (if a ≤
      b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d) else e) + e) else g) + g)
      then (if m = 18446744073709551615 then 18446744073709551615 else if m * p = q * (if r ≤ s then s - r
      else 0) then m else m + 1) else ((if ((if ((if ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a
      else b) else c) + c) ≤ d then ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) +
      c) else d) + d) ≤ e then ((if ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) +
      c) ≤ d then ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d)
      else e) + e) ≤ g then ((if ((if ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c)
      + c) ≤ d then ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d)
      ≤ e then ((if ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d then ((if
      (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d) else e) + e) else
      g) + g)) ≤ ((if ((if ((if ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤
      d then ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d) ≤ e
      then ((if ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d then ((if (if
      a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d) else e) + e) ≤ g then
      ((if ((if ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d then ((if (if
      a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d) ≤ e then ((if ((if (if
      a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d then ((if (if a ≤ b then a else
      b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d) else e) + e) else g) + g) + t)
    (h2 : ¬(if (if m = 18446744073709551615 then m else if m * p = q * (if r ≤ s then s - r else 0) then m else m +
      1) ≤ ((if ((if ((if ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d
      then ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d) ≤ e then
      ((if ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d then ((if (if a ≤
      b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d) else e) + e) ≤ g then ((if
      ((if ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d then ((if (if a ≤
      b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d) ≤ e then ((if ((if (if a ≤
      b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d then ((if (if a ≤ b then a else b) ≤
      c then (if a ≤ b then a else b) else c) + c) else d) + d) else e) + e) else g) + g) then (if m =
      18446744073709551615 then m else if m * p = q * (if r ≤ s then s - r else 0) then m else m + 1) else
      ((if ((if ((if ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d then
      ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d) ≤ e then ((if
      ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d then ((if (if a ≤ b
      then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d) else e) + e) ≤ g then ((if
      ((if ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d then ((if (if a ≤
      b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d) ≤ e then ((if ((if (if a ≤
      b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d then ((if (if a ≤ b then a else b) ≤
      c then (if a ≤ b then a else b) else c) + c) else d) + d) else e) + e) else g) + g)) ≤ ((if ((if ((if
      ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d then ((if (if a ≤ b
      then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d) ≤ e then ((if ((if (if a ≤ b
      then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d then ((if (if a ≤ b then a else b) ≤ c
      then (if a ≤ b then a else b) else c) + c) else d) + d) else e) + e) ≤ g then ((if ((if ((if (if a ≤ b
      then a else b) ≤ c then (if a ≤ b then a else b) else c) + c) ≤ d then ((if (if a ≤ b then a else b) ≤ c
      then (if a ≤ b then a else b) else c) + c) else d) + d) ≤ e then ((if ((if (if a ≤ b then a else b) ≤ c
      then (if a ≤ b then a else b) else c) + c) ≤ d then ((if (if a ≤ b then a else b) ≤ c then (if a ≤ b
      then a else b) else c) + c) else d) + d) else e) + e) else g) + g) + t) :
    (SolanaM.fail 130 : SolanaM UInt64) = pure 0 := by
  svm_same [] [] []

/-- Two paths into `both`. One passes a word that it knows to be 0, the other the word that it has loaded: the
common statement has to say that the word is 0 on the first one. -/
def both (y q : UInt64) : SolanaM Unit :=
  if y = q then pure () else SolanaM.fail 130

def zeroKnown (s y : UInt64) (p : Ptr) : SolanaM Unit :=
  if s = 0 then do
    let z ← loadU64 p 0
    if z = 0 then both y z else SolanaM.fail 130
  else do
    let w ← loadU64 p 0
    both y w

def zeroKnownSource (s y : UInt64) (p : Ptr) : SolanaM Unit := do
  let v ← loadU64 p 0
  if s = 0 then (if v = 0 then pure () else SolanaM.fail 130) else pure ()
  if y = (if s = 0 then 0 else v) then pure () else SolanaM.fail 130

example : zeroKnown = zeroKnownSource := by
  funext s y p
  svm_same [zeroKnown, both] [] []

/-- The join `afterWord` is passed `1` on one path and a loaded word on the other. It tests again what both paths have
tested, and that has a `1` of its own, the same on both: the two places have to be read apart. -/
def afterWord (x w : UInt64) (p : Ptr) : SolanaM Unit :=
  if x ≤ pickWord 1 (pickWord w 10 20) 0 then storeU64 p 8 (pickWord w 1 2) else SolanaM.fail 130

def oneTwice (s x : UInt64) (p : Ptr) : SolanaM Unit :=
  if s = 0 then do
    let _ ← loadU64 p 0
    if x ≤ pickWord 1 (pickWord 1 10 20) 0 then afterWord x 1 p else SolanaM.fail 131
  else do
    let v ← loadU64 p 0
    if x ≤ pickWord 1 (pickWord v 10 20) 0 then afterWord x v p else SolanaM.fail 131

def oneTwiceSource (s x : UInt64) (p : Ptr) : SolanaM Unit := do
  let v ← loadU64 p 0
  let w := if s = 0 then 1 else v
  if x ≤ pickWord 1 (pickWord w 10 20) 0 then storeU64 p 8 (pickWord w 1 2) else SolanaM.fail 131

example : oneTwice = oneTwiceSource := by
  funext s x p
  svm_same [oneTwice, afterWord] [] []

/-- A join that is passed a condition with an `if` that its paths have decided. The fact about the condition is
rewritten where the facts are settled, and the condition that was split on has to be found all the same. -/
def flagged (c : Prop) [Decidable c] (p : Ptr) : SolanaM Unit := if c then storeU64 p 8 1 else SolanaM.fail 130

def twoFlags (s a b x : UInt64) (p : Ptr) : SolanaM Unit :=
  if a < b then
    if s = 0 then do
      let _ ← loadU64 p 0
      flagged ((if a < b then a else b) < x) p
    else do
      let v ← loadU64 p 0
      flagged ((if a < b then a else b) < v) p
  else pure ()

def twoFlagsSource (s a b x : UInt64) (p : Ptr) : SolanaM Unit := do
  if a < b then
    let v ← loadU64 p 0
    let w := if s = 0 then x else v
    if (if a < b then a else b) < w then storeU64 p 8 1 else SolanaM.fail 130
  else pure ()

example : twoFlags = twoFlagsSource := by
  funext s a b x p
  svm_same [twoFlags, flagged] [] []

/-- A path that the facts rule out, where the two sides bind values of different types. -/
example (x : UInt64) (p : Ptr) :
    (if x ≤ 3 then (if 5 ≤ x then loadU64 p 0 >>= fun v => storeU64 p 0 v else pure ()) else pure ())
      = if x ≤ 3 then (if 5 ≤ x then storeU64 p 0 1 >>= fun _ => storeU64 p 0 2 else pure ()) else pure () := by
  svm_same [] [] []

/-! Paths that no input takes because a sum or a difference of words wraps. -/

/-- One fact is `a + y`, which wraps where `a` is not 0. -/
example (a y w z : UInt64) (h1 : 18446744073709551615 ≤ y) (h2 : ¬18446744073709551615 ≤ w + z)
    (h3 : 18446744073709551615 ≤ a + y)
    (h4 : (if 18446744073709551615 ≤ a + 18446744073709551615 then 18446744073709551615
      else a + 18446744073709551615) ≤ w + z) : (SolanaM.fail 130 : SolanaM UInt64) = pure 0 := by
  svm_same [] [] []

/-- Both sides of a comparison are sums. -/
example (a w z : UInt64) (h1 : ¬a + z ≤ w + z)
    (h2 : (if 18446744073709551615 ≤ a + 18446744073709551615 then 18446744073709551615
      else a + 18446744073709551615) ≤ w + z) (h3 : 18446744073709551615 ≤ a + 18446744073709551615) :
    (SolanaM.fail 130 : SolanaM UInt64) = pure 0 := by
  svm_same [] [] []

/-- The word in the sums is a choice behind a call. -/
example (s q r y w z : UInt64) (hs : s = 1) (hq : ¬q = 0) (h1 : 18446744073709551615 ≤ y)
    (h2 : ¬18446744073709551615 ≤ w + z)
    (h3 : 18446744073709551615 ≤ pickWord (if pickWord (s ^^^ 1) 0 q = 0 then 0 else 1) r w + y)
    (h4 : (if 18446744073709551615 ≤
        pickWord (if pickWord (s ^^^ 1) 0 q = 0 then 0 else 1) r w + 18446744073709551615
      then 18446744073709551615
      else pickWord (if pickWord (s ^^^ 1) 0 q = 0 then 0 else 1) r w + 18446744073709551615) ≤ w + z) :
    (SolanaM.fail 130 : SolanaM UInt64) = pure (w + z) := by
  svm_same [] [] []

/-- Differences of words. -/
example (q r room v4 : UInt64) (h0 : q ≤ r)
    (h1 : (if r ≤ room then if q ≤ r then q else r else if q ≤ room then q else room) < room)
    (h2 : (if r ≤ room then if q ≤ r then q else r else if q ≤ room then q else room) + v4 = room)
    (h3 : (q - if r ≤ room then if q ≤ r then q else r else if q ≤ room then q else room) - v4 = 0) :
    (SolanaM.fail 130 : SolanaM UInt64) = pure 0 := by
  svm_same [] [] []

/-! What follows a test that fails stays written once when `svm_same` brings a source into its form. -/

/-- Three tests that fail, one after another, and a long rest. -/
def threeTests (a b c d : UInt64) : SolanaM UInt64 := do
  let x ← if a = 0 then pure b else SolanaM.fail 1
  let y ← if x = 0 then pure c else SolanaM.fail 2
  let z ← if y = 0 then SolanaM.fail 3 else pure d
  pure (a + b + c + d + x + y + z + a + b + c + d + x + y + z)

private partial def written : Lean.Expr → Nat
  | .app f a => written f + written a + 1
  | .lam _ t b _ => written t + written b + 1
  | .letE _ t v b _ => written t + written v + written b + 1
  | .mdata _ e => written e
  | _ => 1

run_elab do
  let some body := (← Lean.getConstInfo ``threeTests).value? | throwError "no body"
  Lean.Meta.lambdaTelescope body fun _ e => do
    let r ← LeanSVM.Compiler.Meaning.Same.head (fun e => pure { expr := e }) e
    unless written r.expr ≤ written e do
      throwError "the rest is written again: {written e} nodes, {written r.expr} after"

def boundKept : SolanaM Unit := pure ()

/-- Ten words, each written as the least of itself and the largest one, as a saturating subtraction gives it. That no
word is above the largest one takes all these branches away; splitting them would take more than there are splits. -/
def boundSource (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt64) : SolanaM Unit := do
  let b0 := if (if 18446744073709551615 ≤ x0 then x0 - 18446744073709551615 else 0) ≤ 18446744073709551615
    then x0 else 18446744073709551615
  let b1 := if (if 18446744073709551615 ≤ x1 then x1 - 18446744073709551615 else 0) ≤ 18446744073709551615
    then x1 else 18446744073709551615
  let b2 := if (if 18446744073709551615 ≤ x2 then x2 - 18446744073709551615 else 0) ≤ 18446744073709551615
    then x2 else 18446744073709551615
  let b3 := if (if 18446744073709551615 ≤ x3 then x3 - 18446744073709551615 else 0) ≤ 18446744073709551615
    then x3 else 18446744073709551615
  let b4 := if (if 18446744073709551615 ≤ x4 then x4 - 18446744073709551615 else 0) ≤ 18446744073709551615
    then x4 else 18446744073709551615
  let b5 := if (if 18446744073709551615 ≤ x5 then x5 - 18446744073709551615 else 0) ≤ 18446744073709551615
    then x5 else 18446744073709551615
  let b6 := if (if 18446744073709551615 ≤ x6 then x6 - 18446744073709551615 else 0) ≤ 18446744073709551615
    then x6 else 18446744073709551615
  let b7 := if (if 18446744073709551615 ≤ x7 then x7 - 18446744073709551615 else 0) ≤ 18446744073709551615
    then x7 else 18446744073709551615
  let b8 := if (if 18446744073709551615 ≤ x8 then x8 - 18446744073709551615 else 0) ≤ 18446744073709551615
    then x8 else 18446744073709551615
  let b9 := if (if 18446744073709551615 ≤ x9 then x9 - 18446744073709551615 else 0) ≤ 18446744073709551615
    then x9 else 18446744073709551615
  if b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 = x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9
    then pure () else SolanaM.fail 103

example : (fun _ _ _ _ _ _ _ _ _ _ : UInt64 => boundKept) = boundSource := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  svm_same [boundKept] [] []

/-- Two words that are the same by their order. The types of the variables that `funext` introduces are
metavariables, which the facts about numbers have to see through. -/
def storeFirst (a b : UInt64) (p : Ptr) : SolanaM Unit :=
  if a ≤ b then (if b ≤ a then storeU64 p 8 a else pure ()) else pure ()

def storeSecond (a b : UInt64) (p : Ptr) : SolanaM Unit :=
  if a ≤ b then (if b ≤ a then storeU64 p 8 b else pure ()) else pure ()

example : storeFirst = storeSecond := by
  funext a b p
  svm_same [storeFirst] [] []

@[noinline] def pickFlag (c : Bool) (a b : UInt64) : UInt64 := if c then a else b

/-- The stores differ on a path that no input takes. An attempt on `false = true` fails there before the bounds are
read as contradictory, and must not leave its error behind. -/
def unreachedFalse (x u v : UInt64) (p : Ptr) : SolanaM Unit :=
  if x ≤ 3 then (if 5 ≤ x then storeU64 p 0 (pickFlag false u v) else pure ()) else pure ()

def unreachedTrue (x u v : UInt64) (p : Ptr) : SolanaM Unit :=
  if x ≤ 3 then (if 5 ≤ x then storeU64 p 0 (pickFlag true u v) else pure ()) else pure ()

example : unreachedFalse = unreachedTrue := by
  funext x u v p
  svm_same [unreachedFalse] [] []

/-- Two `if`s on equations with numbers. Comparing them by definition counts down the numbers until Lean has no
more depth. -/
def namedAndSum (x y : UInt64) : Prop :=
  (if x = 100000 then x else y) = y ∧ (if x + 100000 = 0 then x else y) = y

/-- `writeNamed` writes the number in the first `if` and does not compare it with the second one. -/
def namedAndSumWritten (x y : UInt64) : Prop :=
  (if x = 100000 then 100000 else y) = y ∧ (if x + 100000 = 0 then x else y) = y

run_elab do
  let body (n : Lean.Name) : Lean.MetaM Lean.Expr := do
    let some v := (← Lean.getConstInfo n).value? | throwError "no value: {n}"
    pure v
  Lean.Meta.lambdaTelescope (← body ``namedAndSum) fun xs c => do
    let (written, proof) ← LeanSVM.Compiler.Meaning.Same.writeNamed c (← Lean.Meta.mkEqRefl c)
    Lean.Meta.check proof
    let expected := (← body ``namedAndSumWritten).beta xs
    unless written == expected do throwError "not written: {written}"

/-- A saturating step as a definition reads, with the word where it is the largest one. -/
def stepNamed (x : UInt64) : UInt64 := if x = 18446744073709551615 then x else x + 1

/-- The same step as a source writes it, with the number. -/
def stepWritten (x : UInt64) : UInt64 := if x = 18446744073709551615 then 18446744073709551615 else x + 1

-- A value that is named is also found where the number is written for the word.
run_elab do
  let word := Lean.mkConst ``UInt64
  Lean.Meta.withLocalDeclD `x word fun x => do
  Lean.Meta.withLocalDeclD `y word fun y => do
    let body (n : Lean.Name) : Lean.MetaM Lean.Expr := do
      let some v := (← Lean.getConstInfo n).value? | throwError "no value: {n}"
      pure (v.beta #[x])
    let named ← Lean.Meta.mkEq (← body ``stepNamed) y
    Lean.Meta.withLocalDeclD LeanSVM.Compiler.Meaning.Same.valueName named fun _ => do
      let found ← LeanSVM.Compiler.Meaning.Same.foldValues (← body ``stepWritten)
      Lean.Meta.check (← found.getProof)
      unless found.expr == y do throwError "not found: {found.expr}"

/-- One side stores and the other fails where `x = 0 ∨ y = z` holds and neither of the two does: only the
disjunction says that no input gets there. -/
def neitherStores (x y z : UInt64) (p : Ptr) : SolanaM Unit :=
  if x = 0 ∨ y = z then (if x = 0 then pure () else if y = z then pure () else
    storeU64 p 0 1 >>= fun _ => storeU64 p 8 1) else pure ()

def neitherFails (x y z : UInt64) (_p : Ptr) : SolanaM Unit :=
  if x = 0 ∨ y = z then (if x = 0 then pure () else if y = z then pure () else SolanaM.fail 114) else pure ()

example : neitherStores = neitherFails := by
  funext x y z p
  svm_same [neitherStores] [] []

/-- Two branches that come together. One passes `p + q`, the other a loaded word, and both sources compute `p + q`
where no jump knows which way. Written as one `if`, the side that a jump does not take gets its arguments, but not in
the places where its own source computes. -/
def passedSum (s c p q w : UInt64) (o : Ptr) : SolanaM Unit := do
  storeU64 o 0 (if s ≤ 1 then 7 else p + q)
  storeU64 o 8 w
  if c ≤ 1 then storeU64 o 16 1 else pure ()

def passSum (s c p q : UInt64) (o : Ptr) : SolanaM Unit :=
  if c ≤ 1 then do
    let x ← loadU64 o 16
    passedSum s c p q x o
  else passedSum s c p q (p + q) o

def passSumSource (s c p q : UInt64) (o : Ptr) : SolanaM Unit :=
  if c ≤ 1 then do
    let x ← loadU64 o 16
    storeU64 o 0 (if s ≤ 1 then 7 else p + q)
    storeU64 o 8 x
    storeU64 o 16 1
  else do
    storeU64 o 0 (if s ≤ 1 then 7 else p + q)
    storeU64 o 8 (p + q)

example : passSum = passSumSource := by
  funext s c p q o
  svm_same [passSum, passedSum] [] []

/-- Two branches that come together. One is reached with `p + q` from a block that is proved once, so it knows that
this is the word it passes, and its source is written with that word. The other passes a loaded word. The block
computes `p + q` again, so the common statement has to say that the passed word is `p + q` on the first branch. -/
def linkedSum (s c p q w : UInt64) (o : Ptr) : SolanaM Unit := do
  storeU64 o 0 (if s ≤ 1 then 7 else p + q)
  storeU64 o 8 w
  if c ≤ 1 then storeU64 o 16 1 else pure ()

def linkedMiddle (s c d p q y : UInt64) (o : Ptr) : SolanaM Unit := do
  if d ≤ 1 then storeU64 o 24 1 else pure ()
  linkedSum s c p q y o

def linkSum (s c d p q : UInt64) (o : Ptr) : SolanaM Unit :=
  if c ≤ 1 then do
    let x ← loadU64 o 32
    linkedSum s c p q x o
  else if c ≤ 2 then do
    storeU64 o 40 2
    linkedMiddle s c d p q (p + q) o
  else linkedMiddle s c d p q (p + q) o

def linkSumSource (s c d p q : UInt64) (o : Ptr) : SolanaM Unit :=
  if c ≤ 1 then do
    let x ← loadU64 o 32
    storeU64 o 0 (if s ≤ 1 then 7 else p + q)
    storeU64 o 8 x
    storeU64 o 16 1
  else do
    if c ≤ 2 then storeU64 o 40 2 else pure ()
    if d ≤ 1 then storeU64 o 24 1 else pure ()
    storeU64 o 0 (if s ≤ 1 then 7 else p + q)
    storeU64 o 8 (p + q)

example : linkSum = linkSumSource := by
  funext s c d p q o
  svm_same [linkSum, linkedMiddle, linkedSum] [] []

/-! Paths that meet in one statement: what each passes is related to what the source computes. -/

/-- How many theorems about the block `b` the proof of `t` uses. -/
def statementsAbout (t b : Lean.Name) : Lean.MetaM Nat := do
  let mut seen : Lean.NameSet := {}
  let mut todo := #[t]
  let mut out := 0
  while true do
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n || !(n == t || t.isPrefixOf n) then continue
    seen := seen.insert n
    let some (.thmInfo d) := (← Lean.getEnv).find? n | continue
    if n != t && d.type.getUsedConstants.contains b then out := out + 1
    todo := todo ++ d.value.getUsedConstants
  return out

def oneStatement (t b : Lean.Name) : Lean.MetaM Unit := do
  let n ← statementsAbout t b
  unless n == 1 do throwError "{n} statements about {b}"

/-- A word that the source computes with what the jumps pass, where one of them passes 0 and its source has `v` for
`v + 0`: the statement has `v + x`. -/
def storeSum (v x : UInt64) (p : Ptr) : SolanaM Unit :=
  if v ≤ v + x then storeU64 p 0 (v + x) else SolanaM.fail 6

def sumPaths (a b x : UInt64) (p : Ptr) : SolanaM Unit :=
  if a ≤ b then loadU64 p 16 >>= fun v => storeSum v 0 p else loadU64 p 24 >>= fun v => storeSum v x p

theorem zerosOnce : sumPaths = fun a b x p => (do
    let v ← if a ≤ b then loadU64 p 16 else loadU64 p 24
    let s := v + if a ≤ b then 0 else x
    if v ≤ s then storeU64 p 0 s else SolanaM.fail 6) := by
  funext a b x p
  svm_same [sumPaths, storeSum] [] []

run_meta oneStatement ``zerosOnce ``storeSum

/-- The source side of the only statement about the block `b` in the proof of `t`, and how many conditions it tests. -/
def testsInStatement (t b : Lean.Name) (expected : Nat) : Lean.MetaM Unit := do
  oneStatement t b
  for (n, info) in (← Lean.getEnv).constants.map₂.toList do
    unless t.isPrefixOf n && n != t && info.type.getUsedConstants.contains b do continue
    let some (_, _, source) := info.type.getForallBody.eq? | throwError "no equation"
    let ref ← IO.mkRef ({} : Std.HashSet Lean.Expr)
    source.forEach fun e => do if e.isAppOfArity ``ite 5 then ref.modify (·.insert (e.getArg! 1))
    unless (← ref.get).size == expected do throwError "{(← ref.get).size} conditions: {(← ref.get).toList}"

def storeCut (y z a : UInt64) (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 y
  if a - y ≤ z then storeU64 p 8 (a - y) else storeU64 p 8 z

def cutPaths (a b : UInt64) (p : Ptr) : SolanaM Unit :=
  if a ≤ b then loadU64 p 16 >>= fun v => storeCut a v a p else loadU64 p 24 >>= fun v => storeCut b v a p

/-- What the source stores is 0 on one path and the smaller of `a - b` and `v` on the other, where `b` and `v` are both
passed: the statement has it with the block's words, and no longer asks which path it was. -/
theorem cutOnce : cutPaths = fun a b p => (do
    let v ← if a ≤ b then loadU64 p 16 else loadU64 p 24
    storeU64 p 0 (if a ≤ b then a else b)
    storeU64 p 8 (if a ≤ b then 0 else if a - b ≤ v then a - b else v)) := by
  funext a b p
  svm_same [cutPaths, storeCut] [] []

run_meta testsInStatement ``cutOnce ``storeCut 1

/-- Kept as it is on both sides. -/
@[irreducible] def eitherWord (c : Bool) (a b : UInt64) : UInt64 := if c then a else b

/-- Both paths pass `false`, one as `f ≤ m` does not hold there and the other as `r < o` does not: the source does not
go on asking for it. -/
def storePick (c : Bool) (f t : UInt64) (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 f
  if t = 0 then storeU64 p 8 (eitherWord c f 7) else storeU64 p 8 9

def pickPaths (a t m r o : UInt64) (p : Ptr) : SolanaM Unit := do
  if a = 0 then
    let f ← loadU64 p 16
    if t = 0 then (if f ≤ m then SolanaM.fail 5 else storePick false f t p) else SolanaM.fail 6
  else
    let f ← loadU64 p 24
    if r < o then SolanaM.fail 5 else storePick false f t p

theorem flagOnce : pickPaths = fun a t m r o p => (do
    let f ← if a = 0 then (do
        let f ← loadU64 p 16
        if t = 0 then (if f ≤ m then SolanaM.fail 5 else pure f) else SolanaM.fail 6)
      else (do
        let f ← loadU64 p 24
        if r < o then SolanaM.fail 5 else pure f)
    let wins := if t = 0 then (if f ≤ m then (if r < o then true else false) else false) else
      if r < o then true else false
    storeU64 p 0 f
    if t = 0 then storeU64 p 8 (eitherWord wins f 7) else storeU64 p 8 9) := by
  funext a t m r o p
  svm_same [pickPaths, storePick] [] []

run_meta oneStatement ``flagOnce ``storePick

def storeLeast (t x y : UInt64) (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 y
  if t = 0 then storeU64 p 8 x else storeU64 p 16 (x + y)

/-- Four paths to `storeLeast`, which pass the smallest of three words. -/
def fourPaths (n t a b c : UInt64) (p : Ptr) : SolanaM Unit := do
  storeU64 p 48 n
  if a ≤ b then
    storeU64 p 32 a
    if a ≤ c then storeU64 p 40 1 >>= fun _ => storeLeast t a c p else storeLeast t c c p
  else if b ≤ c then storeU64 p 40 1 >>= fun _ => storeLeast t b c p else storeLeast t c c p

def leastPaths (g h a b c : UInt64) (p : Ptr) : SolanaM Unit := do
  if g = 0 then
    let t ← loadU64 p 24
    if h = 1 then fourPaths 1 t a b c p else if h = 2 then fourPaths 2 t a b c p else
    if h = 3 then fourPaths 3 t a b c p else if h = 4 then fourPaths 4 t a b c p else
    if h = 5 then fourPaths 5 t a b c p else if h = 6 then fourPaths 6 t a b c p else fourPaths 7 t a b c p
  else if h = 0 then storeU64 p 56 0 >>= fun _ => storeLeast 0 h (h + 1) p else storeLeast 0 h (h + 1) p

/-- Twenty-eight paths pass the smallest of three words, and the source still computes it there. Two more are at another
place, where nothing asks for `t`. Each place has one statement: with so many jumps they are joined there first. -/
theorem leastOnce : leastPaths = fun g h a b c p => (do
    if g = 0 then
      let t ← loadU64 p 24
      let n := if h = 1 then 1 else if h = 2 then 2 else if h = 3 then 3 else if h = 4 then 4 else
        if h = 5 then 5 else if h = 6 then 6 else 7
      let x := if a ≤ b then a else b
      storeU64 p 48 n
      if a ≤ b then storeU64 p 32 a else pure ()
      if x ≤ c then storeU64 p 40 1 else pure ()
      storeU64 p 0 c
      if t = 0 then storeU64 p 8 (if x ≤ c then x else c) else storeU64 p 16 ((if x ≤ c then x else c) + c)
    else
      if h = 0 then storeU64 p 56 0 else pure ()
      storeU64 p 0 (h + 1)
      storeU64 p 8 h) := by
  funext g h a b c p
  svm_same [leastPaths, storeLeast] [] [fourPaths]

run_meta do
  let n ← statementsAbout ``leastOnce ``storeLeast
  unless n == 2 do throwError "{n} statements about storeLeast"

/-- Tests a word that is computed from another one that it gets, and that one, too. -/
def storeLeastOf (x m : UInt64) (p : Ptr) : SolanaM Unit := do
  storeU64 p 8 x
  if m ≤ 7 then storeU64 p 0 (if x ≤ 5 then 1 else 3) else storeU64 p 16 2

/-- Passes on what it gets, on two paths. -/
def passLeast (f : Bool) (x m : UInt64) (p : Ptr) : SolanaM Unit := do
  if f then storeU64 p 32 1 >>= fun _ => storeLeastOf x m p else storeU64 p 32 2 >>= fun _ => storeLeastOf x m p

def leastOfPaths (k a b : UInt64) (p : Ptr) : SolanaM Unit := do
  if k = 0 then do
    let x ← loadU64 p 24
    passLeast true x (if a ≤ b then (if a ≤ x then a else x) else if b ≤ x then b else x) p
  else do
    let x ← loadU64 p 40
    if x ≤ 5 then SolanaM.fail 3 else
      passLeast false x (if a ≤ b then (if a ≤ x then a else x) else if b ≤ x then b else x) p

/-- At the block both words have names, and the source has the smallest one written out in its own way. That each jump
has computed it alike from what it passes stands in the statement. One of them also knows that `x` is not small. -/
theorem leastOfOnce : leastOfPaths = fun k a b p => (do
    let x ← if k = 0 then loadU64 p 24 else (do
      let x ← loadU64 p 40
      if x ≤ 5 then SolanaM.fail 3 else pure x)
    storeU64 p 32 (if k = 0 then 1 else 2)
    storeU64 p 8 x
    let l := if a ≤ b then a else b
    if (if l ≤ x then l else x) ≤ 7 then storeU64 p 0 (if x ≤ 5 then 1 else 3) else storeU64 p 16 2) := by
  funext k a b p
  svm_same [leastOfPaths, storeLeastOf, passLeast] [] []

run_meta oneStatement ``leastOfOnce ``storeLeastOf

structure Kept where
  a : UInt64
  x : UInt64

def storeKept (a : UInt64) (p : Ptr) : SolanaM Unit := do
  let c ← loadU64 p 56
  if a ≤ c then storeU64 p 0 (if a ≤ 5 then 1 else 3) else storeU64 p 16 a

/-- Each path reads a word `x` that the block does not get. -/
def lostPaths (k : UInt64) (p : Ptr) : SolanaM Unit := do
  if k = 0 then do
    let x ← loadU64 p 24
    let a ← loadU64 p 32
    if x ≤ 5 then storeKept a p else SolanaM.fail 3
  else do
    let x ← loadU64 p 40
    let a ← loadU64 p 48
    if x ≤ 5 then (if a ≤ 5 then SolanaM.fail 4 else storeKept a p) else SolanaM.fail 3

/-- The source does not need `x` after its test either, but what decides its next condition is still about a record with
`x` in it. One of the paths also knows that `a` is not small. -/
theorem lostOnce : lostPaths = fun k p => (do
    let x ← if k = 0 then loadU64 p 24 else loadU64 p 40
    let a ← if k = 0 then loadU64 p 32 else loadU64 p 48
    if x ≤ 5 then
      if k ≠ 0 ∧ a ≤ 5 then SolanaM.fail 4
      let c ← loadU64 p 56
      @ite _ (a ≤ c) (inferInstanceAs (Decidable ((Kept.mk a x).a ≤ c)))
        (storeU64 p 0 (if a ≤ 5 then 1 else 3)) (storeU64 p 16 a)
    else SolanaM.fail 3) := by
  funext k p
  svm_same [lostPaths, storeKept] [] []

run_meta oneStatement ``lostOnce ``storeKept

/-- One side stores and the other fails where nothing is left and yet something was taken from it. That no input gets
there is only seen once `s - s` is computed and `0 - d = 0` is read as `d = 0`. -/
def restStores (s d : UInt64) (p : Ptr) : SolanaM Unit :=
  if d = 0 then pure () else
    if (s - if s ≤ s then s else 0) - d = 0 then storeU64 p 0 1 >>= fun _ => storeU64 p 8 1 else pure ()

def restFails (s d : UInt64) (_p : Ptr) : SolanaM Unit :=
  if d = 0 then pure () else if (s - if s ≤ s then s else 0) - d = 0 then SolanaM.fail 114 else pure ()

example : restStores = restFails := by
  funext s d p
  svm_same [restStores] [] []

/-- What is computed with `x`: a source that knows `x` can have the finished number. -/
def storeEighths (x m : UInt64) (p : Ptr) : SolanaM Unit := do
  storeU64 p 8 x
  if x >>> 3 * 7 ≤ m then storeU64 p 0 (x >>> 3 * 7) else SolanaM.fail 6

/-- After the join, `x` is 40 only where `k` is 0. -/
def eighthsAgain (k x m : UInt64) (p : Ptr) : SolanaM Unit := do
  storeU64 p 32 x
  if k = 0 then storeEighths x m p else loadU64 p 40 >>= fun w => storeEighths w m p

def eighthsPaths (k m : UInt64) (p : Ptr) : SolanaM Unit :=
  if k = 0 then loadU64 p 16 >>= fun v => if v = 40 then eighthsAgain k v m p else SolanaM.fail 5
  else loadU64 p 24 >>= fun v => eighthsAgain k v m p

theorem numberOnce : eighthsPaths = fun k m p => (do
    let v ← if k = 0 then (do
        let v ← loadU64 p 16
        if v = 40 then pure v else SolanaM.fail 5)
      else loadU64 p 24
    storeU64 p 32 v
    let (v, s) ← if k = 0 then pure (v, (35 : UInt64)) else (do
      let w ← loadU64 p 40
      pure (w, w >>> 3 * 7))
    storeU64 p 8 v
    if s ≤ m then storeU64 p 0 s else SolanaM.fail 6) := by
  funext k m p
  svm_same [eighthsPaths, eighthsAgain, storeEighths] [] []

-- Two statements: the first attempt of `svm_same` compares the plain form only, and with it both are proved. The second
-- attempt, which writes by what each jump knows, would make one of them. Core's `Takeover` is what checks that rule.

/-! One side goes on and the other has refused, and no input gets there. The compiled code passed the check as
`a ≠ x → s ≤ h - x`, the source refused it with 40 for `x`: only `u ≤ v → x = 40` brings the two together. -/

example (u v x a s h : UInt64) (p : Ptr) (_hc : u ≤ v) (implied : u ≤ v → x = 40)
    (implied : ¬a = x → s ≤ h - x) (_hc : ¬a = 40) (_hc : ¬s ≤ h - 40) :
    (storeU64 p 0 1 >>= fun _ => storeU64 p 8 1) = SolanaM.fail 103 := by
  svm_same [] [] []

example (u v x a s h : UInt64) (p : Ptr) (_hc : u ≤ v) (implied : u ≤ v → x = 40)
    (implied : ¬(if a ≤ x then a else x) = x → s ≤ h - (if a ≤ x then a else x))
    (_hc : ¬(if a ≤ 40 then a else 40) = 40) (_hc : ¬s ≤ h - (if a ≤ 40 then a else 40)) :
    (storeU64 p 0 1 >>= fun _ => storeU64 p 8 1) = SolanaM.fail 103 := by
  svm_same [] [] []

/-- The block tests the price that it is passed, and stores which path it came on. -/
def usePrice (x f : UInt64) (p : Ptr) : SolanaM Unit :=
  if x = 0 then SolanaM.fail 103 else do
    storeU64 p 0 x
    storeU64 p 8 f

/-- One path has tested the price before it passes it, so its source does not test it again. The statement about both
paths keeps what that path knows as a premise about the price that is passed. -/
def pricePaths (f : UInt64) (p : Ptr) : SolanaM Unit :=
  if f = 0 then loadU64 p 16 >>= fun x => usePrice x f p
  else loadU64 p 24 >>= fun y => if y = 0 then SolanaM.fail 7 else usePrice y f p

theorem priceKept : pricePaths = fun f p => (do
    if f = 0 then
      let x ← loadU64 p 16
      if x = 0 then SolanaM.fail 103 else do
        storeU64 p 0 x
        storeU64 p 8 f
    else
      let y ← loadU64 p 24
      if y = 0 then SolanaM.fail 7 else do
        storeU64 p 0 y
        storeU64 p 8 f) := by
  funext f p
  svm_same [pricePaths, usePrice] [] []

run_meta oneStatement ``priceKept ``usePrice

/-- Stores a rate, and the account it is for if there is one. -/
def storeRate (x k : UInt64) (p : Ptr) : SolanaM Unit := do
  storeU64 p 8 x
  if k = 0 then pure () else storeU64 p 16 k

/-- The rate `y` is checked. Then `a` is tested once more, and where the rate is `x` the block passes that. -/
def useRate (y a b x z m k : UInt64) (p : Ptr) : SolanaM Unit :=
  if y ≤ m then do
    storeU64 p 0 y
    if a = 0 then storeRate x k p else if a ≤ b then storeU64 p 8 z else storeRate x k p
  else SolanaM.fail 5

def ratePaths (a b x z m k : UInt64) (p : Ptr) : SolanaM Unit :=
  if a = 0 then storeU64 p 24 1 >>= fun _ => useRate x a b x z m k p
  else if a ≤ b then storeU64 p 24 2 >>= fun _ => useRate z a b x z m k p
  else storeU64 p 24 3 >>= fun _ => useRate x a b x z m k p

/-- The source has a name for the rate that was checked. Both jumps to `storeRate` pass `x`, and only what each of them
knows about `a` makes that the same: the statement about both has `x` in the source, too. -/
theorem rateNamed (a b x z m k : UInt64) (p : Ptr) : ratePaths a b x z m k p = (do
    storeU64 p 24 (if a = 0 then 1 else if a ≤ b then 2 else 3)
    let y ← pure (if a = 0 then x else if a ≤ b then z else x)
    if y ≤ m then do
      storeU64 p 0 y
      storeU64 p 8 y
      let k ← pure (if a = 0 then k else if a ≤ b then 0 else k)
      if k = 0 then pure () else storeU64 p 16 k
    else SolanaM.fail 5) := by
  svm_same [ratePaths, useRate, storeRate] [] []

run_meta oneStatement ``rateNamed ``storeRate

/-- The same without the second block, stated about functions. The types of `x` and `z` in the source's binders are
found after the binders are read, and still both are words between which the statement has an `if`. -/
def checkRate (y a b z m : UInt64) (p : Ptr) : SolanaM Unit :=
  if y ≤ m then do
    storeU64 p 0 y
    if a = 0 then storeU64 p 8 y else if a ≤ b then storeU64 p 8 z else storeU64 p 8 y
  else SolanaM.fail 5

def checkPaths (a b x z m : UInt64) (p : Ptr) : SolanaM Unit :=
  if a = 0 then storeU64 p 24 1 >>= fun _ => checkRate x a b z m p
  else if a ≤ b then storeU64 p 24 2 >>= fun _ => checkRate z a b z m p
  else storeU64 p 24 3 >>= fun _ => checkRate x a b z m p

example : checkPaths = fun a b x z m p => (do
    storeU64 p 24 (if a = 0 then 1 else if a ≤ b then 2 else 3)
    let y ← pure (if a = 0 then x else if a ≤ b then z else x)
    if y ≤ m then do
      storeU64 p 0 y
      storeU64 p 8 y
    else SolanaM.fail 5) := by
  funext a b x z m p
  svm_same [checkPaths, checkRate] [] []

/-- A value that the paths pass as 0 or 1 is a word that the source computes: the statement says which one, and the
tests that come again below agree with it. -/
def keepFlag (f a b : UInt64) (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 f
  if a = 0 then storeU64 p 8 1 else if b ≤ 5 then storeU64 p 8 0 else storeU64 p 8 1

def flagOne (a b : UInt64) (p : Ptr) : SolanaM Unit := keepFlag 1 a b p

def flagPaths (a b : UInt64) (p : Ptr) : SolanaM Unit :=
  if a = 0 then flagOne a b p else if b ≤ 5 then keepFlag 0 a b p else flagOne a b p

theorem linkOnce : flagPaths = fun a b p => (do
    let f : UInt64 := if a = 0 then 1 else if b ≤ 5 then 0 else 1
    storeU64 p 0 f
    storeU64 p 8 f) := by
  funext a b p
  svm_same [flagPaths, flagOne, keepFlag] [] []

run_meta oneStatement ``linkOnce ``keepFlag

/-- One path passes the number that it knows `v` to be, the other `v` itself: the statement is about `v`, and what is
known of `v` before the paths part decides the test below. -/
def storeSmall (y v : UInt64) (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 y
  if v ≤ 7 then storeU64 p 8 1 else storeU64 p 8 2

def smallPaths (a v : UInt64) (p : Ptr) : SolanaM Unit := do
  if v ≤ 7 then
    if a ≤ 7 then
      if v = 3 then loadU64 p 16 >>= fun y => storeSmall y 3 p else SolanaM.fail 5
    else loadU64 p 24 >>= fun y => storeSmall y v p
  else SolanaM.fail 6

theorem variableOnce : smallPaths = fun a v p => (do
    if v ≤ 7 then pure () else SolanaM.fail 6
    if a ≤ 7 then (if v = 3 then pure () else SolanaM.fail 5) else pure ()
    let y ← if a ≤ 7 then loadU64 p 16 else loadU64 p 24
    storeU64 p 0 y
    storeU64 p 8 1) := by
  funext a v p
  svm_same [smallPaths, storeSmall] [] []

run_meta oneStatement ``variableOnce ``storeSmall

/-- A path that the facts rule out only together, with a value that the source does not have: it is no part of the
statement about the others. -/
def storeHalf (h d : UInt64) (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 h
  if d = 9 then storeU64 p 8 1 else storeU64 p 8 2

def ruledOut (a b c d w : UInt64) (p : Ptr) : SolanaM Unit := do
  if a ≤ b then
    if b ≤ c then
      if c < a then storeHalf 7 d p else do
        let v ← loadU64 p 16
        if v = w then storeHalf v d p else do
          let u ← loadU64 p 24
          storeHalf u d p
    else SolanaM.fail 1
  else SolanaM.fail 1

-- The rule that closes such a jump is one of the second attempt; the plain joins prove two statements here.
set_option svm_same.skipPlain true in
theorem impossibleOnce : ruledOut = fun a b c d w p => (do
    if a ≤ b then (if b ≤ c then pure () else SolanaM.fail 1) else SolanaM.fail 1
    let v ← loadU64 p 16
    let h ← if v = w then pure v else loadU64 p 24
    storeU64 p 0 h
    if d = 9 then storeU64 p 8 1 else storeU64 p 8 2) := by
  funext a b c d w p
  svm_same [ruledOut, storeHalf] [] []

run_meta oneStatement ``impossibleOnce ``storeHalf

/-! A path that no input reaches is closed once: the second branch on `y` has the same two statements in it. -/

def boundCode (a y : UInt64) (p : Ptr) : SolanaM Unit :=
  if a ≤ 10 then storeU64 p 0 a >>= fun _ => if y = 0 then storeU64 p 8 1 else storeU64 p 8 2
  else SolanaM.fail 1

example : boundCode = fun a y p =>
    if y = 0 then
      if a ≤ 20 then if a ≤ 10 then storeU64 p 0 a >>= fun _ => storeU64 p 8 1 else SolanaM.fail 1
      else SolanaM.fail 1
    else
      if a ≤ 20 then if a ≤ 10 then storeU64 p 0 a >>= fun _ => storeU64 p 8 2 else SolanaM.fail 1
      else SolanaM.fail 1 := by
  funext a y p
  svm_same [boundCode] [] []

/-- The premise asks only that `a` is not 0, and what is known says that neither `a = 0` nor `b = c`. -/
example (a b c : UInt64) (p : Ptr) (implied : ¬a = 0 → b = c) (_h : ¬(a = 0 ∨ b = c)) :
    (storeU64 p 0 1 >>= fun _ => storeU64 p 8 1) = SolanaM.fail 114 := by
  svm_same [] [] []

/-- What `a` has more than `b`. -/
@[inline] def above (a b : UInt64) : UInt64 := if b ≤ a then a - b else 0

/-! Once `above` is unfolded in a condition, what decides the condition compares the unfolded words as well. A name for
`above x k` could otherwise be put into only one of the two. -/

open Lean Meta Compiler.Meaning in
run_meta do
  let e ← Elab.Term.TermElabM.run' <| Elab.Term.elabTermAndSynthesize (← `(fun x k m : UInt64 =>
    @decide ((if k ≤ x then x - k else 0) ≤ m) (UInt64.decLe (above x k) m))) none
  lambdaTelescope e fun _ e => do
    let some r ← Same.withUsualInstance? e | throwError "the instance is still about `above x k`"
    check (← r.getProof)
    if r.expr.getUsedConstants.contains ``above then throwError "{r.expr}"

/-- How often `c` stands in what the theorems about the block `b` in the proof of `t` say. -/
partial def timesIn (t b c : Lean.Name) : Lean.MetaM Nat := do
  let rec count : Lean.Expr → Nat
    | .const n _ => if n == c then 1 else 0
    | .app f a => count f + count a
    | .lam _ t e _ | .forallE _ t e _ => count t + count e
    | .letE _ t v e _ => count t + count v + count e
    | .mdata _ e | .proj _ _ e => count e
    | _ => 0
  return (← Lean.getEnv).constants.map₂.foldl (init := 0) fun out n i =>
    if n != t && t.isPrefixOf n && i.type.getUsedConstants.contains b then out + count i.type else out

/-- Kept as it is on both sides. -/
@[irreducible] def halfOf (a b : UInt64) : UInt64 := (a + b) / 2

/-- Checks what it costs with the fee `v`, and stores it with the size `t` and the sum. -/
def storeCost (t n v a b m : UInt64) (p : Ptr) : SolanaM Unit :=
  if n ≤ n + v then do
    storeU64 p 8 t
    if halfOf (n + v) (a + b) ≤ m then storeU64 p 0 (n + v) else SolanaM.fail 6
  else SolanaM.fail 5

def costPaths (a b y n m : UInt64) (p : Ptr) : SolanaM Unit :=
  if halfOf a b ≤ y then storeCost a n 6 a b m p
  else loadU64 p 32 >>= fun t => storeCost t n (6 + y / 10) a b m p

/-- Both jumps pass the fee as their source has it, 6 and `6 + y / 10`, and that is one word of the statement:
it has the two `if`s of the block and one in the premise about the fee. -/
theorem costOnce (a b y n m : UInt64) (p : Ptr) : costPaths a b y n m p = (do
    let t ← if halfOf a b ≤ y then pure a else loadU64 p 32
    let v ← pure (if halfOf a b ≤ y then 6 else 6 + y / 10)
    if n ≤ n + v then do
      storeU64 p 8 t
      if halfOf (n + v) (a + b) ≤ m then storeU64 p 0 (n + v) else SolanaM.fail 6
    else SolanaM.fail 5) := by
  svm_same [costPaths, storeCost] [] []

run_meta oneStatement ``costOnce ``storeCost

run_meta do
  let (ifs, stores) := (← timesIn ``costOnce ``storeCost ``ite, ← timesIn ``costOnce ``storeCost ``storeU64)
  unless ifs == 3 && stores == 2 do throwError "{ifs} tests and {stores} stores in the statement about storeCost"

/-- The size is the sum `s` itself. -/
def costOfAll (s a b n m : UInt64) (p : Ptr) : SolanaM Unit :=
  if 0 < s then storeCost s n 6 a b m p else SolanaM.fail 103

/-- The size is the sum, or a part of it. -/
def sumCosts (a b y n m : UInt64) (p : Ptr) : SolanaM Unit :=
  if halfOf a b ≤ y then costOfAll (a + b) a b n m p
  else loadU64 p 32 >>= fun t =>
    if 0 < t then storeCost t n (6 + y / 10) a b m p else SolanaM.fail 103

/-- Both jumps pass the fee as their source has it, 6 and `6 + y / 10`, and that is one word of the statement. The one
that passes the sum as the size has a name for it, where the other source has the sum. The statement has the source
once, with the fee that is passed: three `if`s, one of them in the premise about the fee. -/
theorem costOfSum (a b y n m : UInt64) (p : Ptr) : sumCosts a b y n m p = (do
    let t ← if halfOf a b ≤ y then pure (a + b) else loadU64 p 32
    if 0 < t then do
      let v ← pure (if halfOf a b ≤ y then 6 else 6 + y / 10)
      if n ≤ n + v then do
        storeU64 p 8 t
        if halfOf (n + v) (a + b) ≤ m then storeU64 p 0 (n + v) else SolanaM.fail 6
      else SolanaM.fail 5
    else SolanaM.fail 103) := by
  svm_same [sumCosts, costOfAll, storeCost] [] []

run_meta oneStatement ``costOfSum ``storeCost

run_meta do
  let (ifs, stores) := (← timesIn ``costOfSum ``storeCost ``ite, ← timesIn ``costOfSum ``storeCost ``storeU64)
  unless ifs == 3 && stores == 2 do throwError "{ifs} tests and {stores} stores in the statement about storeCost"

/-- The source asks what the program has already tested, in a longer form. Where `m` is not 0 it adds `0 - z`, and
that this is nothing is only seen once `z ≤ 0` is read as `z = 0`. -/
def testedOnce (m o a y _z : UInt64) (p : Ptr) : SolanaM Unit :=
  let x := if m = 0 then o else 0
  if x ≤ a then storeU64 p 0 y >>= fun _ => storeU64 p 8 x else pure ()

def askedAgain (m o a y z : UInt64) (p : Ptr) : SolanaM Unit :=
  let x := if m = 0 then o else 0
  if x ≤ a then
    if (if m = 0 then o else y) ≤ (if m = 0 then a else y + (0 - if z ≤ 0 then z else 0)) then
      storeU64 p 0 y >>= fun _ => storeU64 p 8 x
    else SolanaM.fail 114
  else pure ()

example : testedOnce = askedAgain := by
  funext m o a y z p
  svm_same [testedOnce, askedAgain] [] []

/-- Nothing has decided `m`: the two facts are the opposite of each other only once `m = 0` is taken in both, and
where `m` is not 0 the second one is wrong by itself. -/
example (m o a y z : UInt64) (p : Ptr) (_done : (if m = 0 then o else 0) ≤ a)
    (_asked : ¬(if m = 0 then o else y) ≤ if m = 0 then a else y + (0 - if z ≤ 0 then z else 0)) :
    (storeU64 p 0 1 >>= fun _ => storeU64 p 8 1) = SolanaM.fail 114 := by
  svm_same [] [] []

/-- The rest `r` is compared, and `s`, the same word made once more, is stored with `c`. -/
def storeRest (r s c n : UInt64) (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 n
  if n ≤ c + r then storeU64 p 8 n else storeU64 p 8 (c + s)

/-- What is left is made once more, from a word `v` that is `t`. -/
def restAgain (r t m c n : UInt64) (p : Ptr) : SolanaM Unit := do
  storeU64 p 40 c
  loadU64 p 48 >>= fun v => if v = t then storeRest r (m - v) c n p else SolanaM.fail 5

/-- The rest is `k` or what is left. -/
def restOf (t k m c n : UInt64) (p : Ptr) : SolanaM Unit :=
  if k ≤ m - t then storeU64 p 40 c >>= fun _ => storeRest k k c n p else restAgain (m - t) t m c n p

def restPaths (g k m c n : UInt64) (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p 16
  let b ← loadU64 p 24
  if g = 0 then restOf a k m c n p else restOf b k m c n p

/-- One jump passes `k` for both words, the other the rest by its name and `m - v` where it has found that `v` is `t`.
In both jumps the two words are one, and so they are one variable of the statement. -/
theorem restOnce (g k m c n : UInt64) (p : Ptr) : restPaths g k m c n p = (do
    let a ← loadU64 p 16
    let b ← loadU64 p 24
    let t := if g = 0 then a else b
    let r := if k ≤ m - t then k else m - t
    storeU64 p 40 c
    if k ≤ m - t then pure () else do
      let v ← loadU64 p 48
      if v = t then pure () else SolanaM.fail 5
    storeU64 p 0 n
    storeU64 p 8 (if n ≤ c + r then n else c + r)) := by
  svm_same [restPaths, restOf, restAgain, storeRest] [] []

run_meta oneStatement ``restOnce ``storeRest

/-- Six sums compared with each other contradict nothing. That has to be said soon: `omega` alone goes on without end
here and takes all memory. -/
example (a b c d e f : UInt64) (_h0 : b + e ≤ a + f) (_h1 : a + d ≤ e + b) (_h2 : f + d ≤ b + a) (_h3 : d + a ≤ f + b)
    (_h4 : e + a ≤ d + b) (_h5 : f + b ≤ a + e) (same : Unit → (SolanaM.fail 130 : SolanaM UInt64) = pure c) :
    (SolanaM.fail 130 : SolanaM UInt64) = pure c := by
  fail_if_success svm_same [] [] []
  exact same ()

/-! Two words that bound each other are the same, so their difference is 0, also inside a product. -/

example (a b x : UInt64) (_h1 : a ≤ b) (_h2 : b ≤ a) (_h3 : 10000000000 ≤ x * (b - a)) :
    (SolanaM.fail 130 : SolanaM UInt64) = pure 0 := by
  svm_same [] [] []

/-- One bound is a comparison that does not hold. -/
example (a b x : UInt64) (_h1 : a ≤ b) (_h2 : ¬a < b) (_h3 : 10000000000 ≤ (x * (b - a)) >>> (32 : UInt64)) :
    (SolanaM.fail 130 : SolanaM UInt64) = pure 0 := by
  svm_same [] [] []

/-- The difference is a choice. -/
example (a b x : UInt64) (_h1 : a ≤ b) (_h2 : b ≤ a) (_h3 : 10000000000 ≤ x * (if a ≤ b then b - a else 0)) :
    (SolanaM.fail 130 : SolanaM UInt64) = pure 0 := by
  svm_same [] [] []

/-- The code tests `v = 0`, then `a = b`, and reads only where both fail. -/
def keepApart (v a b : UInt64) (p : Ptr) : SolanaM Unit :=
  if v = 0 then storeU64 p 0 a else if a = b then storeU64 p 0 a else loadU64 p 8 >>= fun x => storeU64 p 0 x

example (v a b : UInt64) (p : Ptr) : keepApart v a b p = (do
    let x ← if v = 0 ∨ a = b then pure a else loadU64 p 8
    storeU64 p 0 x) := by
  svm_same [keepApart] [] []

theorem orFromSides (v a b : UInt64) (hv : ¬v = 0) (hab : ¬a = b) :
    (if v = 0 ∨ a = b then 1 else 2) = 2 := by
  simp [hv, hab]

-- The source may still have `a ≥ b` where `b ≤ a` is known.
theorem andFromSides (v a b : UInt64) (hv : v = 0) (hab : ¬b ≤ a) :
    (if v = 0 ∧ a ≥ b then 1 else 2) = 2 := by
  have hge : ¬a ≥ b := hab
  simp [hv, hge]

theorem nestedSides (v a b : UInt64) (hv : v = 0) (_hab : ¬b ≤ a) :
    (if a ≥ b ∨ v = 0 ∧ v = 0 then 1 else 2) = 1 := by
  simp [hv]

/-- The source's `if` is decided by what is known of the sides of its condition alone. -/
def takesKnown (n : Lean.Name) : Lean.MetaM Unit := do
  Lean.Meta.forallTelescope (← Lean.getConstInfo n).type fun _ type => do
    let some (_, l, r) := type.eq? | throwError "no equation"
    let out ← Compiler.Meaning.Same.takeBranches (← Compiler.Meaning.Same.conditions) l
    unless out.expr == r do throwError "not decided: {out.expr}"
    Lean.Meta.check (← out.getProof)

run_meta takesKnown ``orFromSides
run_meta takesKnown ``andFromSides
run_meta takesKnown ``nestedSides

/-! A test of one constant against the other stands where a constant has taken the place of a `Bool`. -/

theorem constantTest (x y a b : UInt64) :
    ((x + if true = false then y else 0) = 0 ∨ a = b) = (x = 0 ∨ a = b) := by
  simp

run_meta do
  Lean.Meta.forallTelescope (← Lean.getConstInfo ``constantTest).type fun _ type => do
    let some (_, l, r) := type.eq? | throwError "no equation"
    let out ← Compiler.Meaning.Same.computedTests l
    unless out.expr == r do throwError "not computed: {out.expr}"
    Lean.Meta.check (← out.getProof)

-- The names `value` are what says which word a name stands for.
set_option linter.unusedVariables false in
/-- The two differences of `p` and `q`: a test of a product says that one of them is not 0, so the other one is, and
the test of the product with it fails. It stands too deep in the other fact to be split on. -/
example (m p q c d b x y v1 v3 v0 v61 : UInt64) (ptr : Ptr)
    (value : (if q ≤ p then p - q else 0) = x)
    (value : (if p ≤ q then q - p else 0) = y)
    (_big : (100 : UInt64) ≤ m * x)
    (_no : ¬c ≤ if (if (if d ≤ v1 then v1 else v3) ≤ v0 then v1 else v3) ≤ v61 then v1 else v3)
    (_yes : c ≤ if (if (if (if (100 : UInt64) ≤ m * y then b else d) ≤ v1 then v1 else v3) ≤ v0 then v1 else v3) ≤ v61
      then v1 else v3) :
    (storeU64 ptr 0 1 >>= fun _ => storeU64 ptr 8 b) = SolanaM.fail 114 := by
  svm_same [] [] []

-- The names `value` are what says which word a name stands for.
set_option linter.unusedVariables false in
/-- The same with both differences written the other way round: the 0 is in the branch where the test holds. -/
example (m p q c d b x y v1 v3 v0 v61 : UInt64) (ptr : Ptr)
    (value : (if p < q then 0 else p - q) = x)
    (value : (if q ≤ p then 0 else q - p) = y)
    (_big : (100 : UInt64) ≤ m * x)
    (_no : ¬c ≤ if (if (if d ≤ v1 then v1 else v3) ≤ v0 then v1 else v3) ≤ v61 then v1 else v3)
    (_yes : c ≤ if (if (if (if (100 : UInt64) ≤ m * y then b else d) ≤ v1 then v1 else v3) ≤ v0 then v1 else v3) ≤ v61
      then v1 else v3) :
    (storeU64 ptr 0 1 >>= fun _ => storeU64 ptr 8 b) = SolanaM.fail 114 := by
  svm_same [] [] []

-- A word that a fact says is 0 is put into the products.
example (m b c d y : UInt64) (ptr : Ptr) (_zero : y = 0) (_no : ¬c ≤ d)
    (_yes : c ≤ if (100 : UInt64) ≤ m * y then b else d) :
    (storeU64 ptr 0 1 >>= fun _ => storeU64 ptr 8 b) = SolanaM.fail 114 := by
  svm_same [] [] []

/-! A condition that needs no fact is not split on. -/

def byItself (n : Lean.Name) (expected : Option Bool) : Lean.MetaM Unit := do
  Lean.Meta.forallTelescope (← Lean.getConstInfo n).type fun _ type => do
    let some (_, l, _) := type.eq? | throwError "no equation"
    let f ← Compiler.Meaning.Same.byItself? (l.getArg! 1)
    if let some f := f then Lean.Meta.check f.proof
    unless f.map (·.holds) == expected do throwError "{l}: {f.map (·.holds)}"

theorem numbersSide (a b : UInt64) : (if (0 : UInt64) + 0 = 0 ∨ a = b then 1 else 2) = 1 := by
  simp

theorem trueSide (a b : UInt64) : (if a = b ∨ True then 1 else 2) = 1 := by
  simp

theorem falseSides (_a _b : UInt64) : (if (1 : UInt64) = 0 ∨ False then 1 else 2) = 2 := by
  simp

theorem openSide (a b : UInt64) (hab : ¬a = b) : (if (1 : UInt64) = 0 ∨ a = b then 1 else 2) = 2 := by
  simp [hab]

run_meta byItself ``numbersSide true
run_meta byItself ``trueSide true
run_meta byItself ``falseSides false
run_meta byItself ``openSide none

/-! Where two tests of products show both differences not to be 0, the search for a 0 returns the contradiction. -/

-- The names `value` are what says which word a name stands for.
set_option linter.unusedVariables false in
theorem bothBounded (p q m x y : UInt64)
    (value : (if q ≤ p then p - q else 0) = x)
    (value : (if p ≤ q then q - p else 0) = y)
    (_a : (100 : UInt64) ≤ m * y)
    (_b : (100 : UInt64) ≤ m * x) : True := trivial

run_elab do
  Lean.Meta.forallTelescope (← Lean.getConstInfo ``bothBounded).type fun _ _ => do
    let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkConst ``False)
    discard <| Lean.Elab.Tactic.run g.mvarId! <| g.mvarId!.withContext do
      let rules ← Lean.Meta.Simp.mkContext (simpTheorems := #[← Lean.Meta.getSimpTheorems])
        (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
      let env : Compiler.Meaning.Same.Env := {
        blocks := {}, joins := {}, defs := {}, rules, simprocs := #[← Lean.Meta.Simp.getSimprocs]
        tests := ← IO.mkRef {}, allJoins := false, deadline := 0 }
      let some (_, _, some wrong) ← (Compiler.Meaning.Same.zeroWord? (stated := false) env).run' {}
        | throwError "no contradiction"
      unless (← Lean.Meta.inferType wrong).isConstOf ``False do throwError "not a proof of False"
      Lean.Meta.check wrong

/-! The sides differ in one place, inside a condition, where only one has an `if` and a join has kept what follows from
its condition. The condition has `if`s of its own, and there is much else in the context, as in a long block, so that
`simp_all` does not get through: a split on an `if` inside the condition leaves a condition that the kept hypothesis
does not speak of. -/

-- The name `implied` is what says that a join has kept the hypothesis.
set_option linter.unusedVariables false in
theorem standingTest (a m x y p q : UInt64)
    (implied : 10 ≤ (if p = 0 then x else y) + (if q = 0 then x else y) → m = 5) :
    (if 7 ≤ x + m then 1 else 2) =
      (if 7 ≤ (if 10 ≤ (if p = 0 then x else y) + (if q = 0 then x else y) then x + 5 else x + m) then 1 else 2) := by
  by_cases h : 10 ≤ (if p = 0 then x else y) + (if q = 0 then x else y)
  · simp only [h, implied h, ite_true]
  · simp only [h, ite_false]

/-- Proves the statement of `name` by `run`, with forty facts about other things in the context. Its first four
variables are `a m x y`. -/
def amongOthers (name : Lean.Name) (run : Lean.MVarId → Compiler.Meaning.Same.SameM Unit) : Lean.Elab.TermElabM Unit := do
  Lean.Meta.forallTelescope (← Lean.getConstInfo name).type fun xs goal => do
    let some a := xs[0]? | throwError "no variables"
    let some m := xs[1]? | throwError "no variables"
    let some x := xs[2]? | throwError "no variables"
    let some y := xs[3]? | throwError "no variables"
    let word := Lean.mkConst ``UInt64
    -- Forty facts about other things.
    let others ← (Array.range 40).mapM fun i => do
      let mut sum := x
      for j in [0:12] do
        let product ← Lean.Meta.mkMul x (← Lean.Meta.mkNumeral word j)
        let quotient ← Lean.Meta.mkAppM ``HDiv.hDiv #[y, ← Lean.Meta.mkNumeral word (i + 2)]
        sum ← Lean.Meta.mkAdd sum (← Lean.Meta.mkAdd product quotient)
      let fact ← Lean.Meta.mkLE sum (← Lean.Meta.mkMul m a)
      return ((`other).appendIndexAfter i, fun (_ : Array Lean.Expr) => (pure fact : Lean.Elab.TermElabM Lean.Expr))
    Lean.Meta.withLocalDeclsD others fun _ => do
      let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar goal
      discard <| Lean.Elab.Tactic.run g.mvarId! <| g.mvarId!.withContext do
        let rules ← Lean.Meta.Simp.mkContext (simpTheorems := #[← Lean.Meta.getSimpTheorems])
          (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
        let env : Compiler.Meaning.Same.Env := {
          blocks := {}, joins := {}, defs := {}, rules, simprocs := #[← Lean.Meta.Simp.getSimprocs]
          tests := ← IO.mkRef {}, allJoins := false, deadline := 0 }
        ((run g.mvarId!).run env).run' {}
        Lean.Meta.check (← Lean.instantiateMVars g)
        if (← Lean.instantiateMVars g).hasExprMVar then throwError "goals are left"

run_elab amongOthers ``standingTest fun g => Compiler.Meaning.Same.same g

/-! Two opposite facts, where one has a variable and the other its value written out: a minimum of three with its `if`s
at other places. No split is allowed, so only proving the two writings equal closes this. -/

set_option linter.unusedVariables false in
theorem twoMinimums (a m x y b c p q : UInt64)
    (value : (if a ≤ b then if a ≤ c then a else c else if b ≤ c then b else c) = m)
    (_one : y ≤ p + (q - if (if a ≤ b then a else b) ≤ c then (if a ≤ b then a else b) else c))
    (_two : ¬y ≤ p + (q - m)) : False := by
  subst value
  by_cases h : a ≤ b
  · simp only [h, ite_true] at _one _two
    exact _two _one
  · simp only [h, ite_false] at _one _two
    exact _two _one

run_elab amongOthers ``twoMinimums fun g => Compiler.Meaning.Same.withRoom (Compiler.Meaning.Same.closeOrFail g 0)

/-! A value that an `if` chose, and a fact that the word is not what one of its sides is with the other added: the
two are opposite only once the condition is split on and put in everywhere. -/

set_option linter.unusedVariables false in
theorem valueSplit (m x v _w : UInt64) (_chosen : (if x = 0 then m else m + x) = v) (_not : ¬m + x = v) : False := by
  by_cases h : x = 0
  · simp only [h, ite_true, UInt64.add_zero] at _chosen _not
    exact _not _chosen
  · simp only [h, ite_false] at _chosen
    exact _not _chosen

run_elab amongOthers ``valueSplit fun g => Compiler.Meaning.Same.withRoom (Compiler.Meaning.Same.closeOrFail g)

/-! The same where the fact with the `if` is the one that does not hold. -/

set_option linter.unusedVariables false in
theorem valueSplitDenied (m x v _w : UInt64) (_is : m + x = v) (_not : ¬(if x = 0 then m else m + x) = v) : False := by
  by_cases h : x = 0
  · simp only [h, ite_true, UInt64.add_zero] at _is _not
    exact _not _is
  · simp only [h, ite_false] at _not
    exact _not _is

run_elab amongOthers ``valueSplitDenied fun g => Compiler.Meaning.Same.withRoom (Compiler.Meaning.Same.closeOrFail g)

/-! A choice by a number is the side that the number picks: the other side can be anything. -/

@[noinline] def choose (b x y : UInt64) : UInt64 := if b != 0 then x else y

set_option linter.unusedVariables false in
theorem chosenByNumber (a m x y u v : UInt64) :
    UInt64.toNat (a + choose 0 u x) = UInt64.toNat (a + choose 0 (v - (v - y)) x) := rfl

run_elab amongOthers ``chosenByNumber fun g => Compiler.Meaning.Same.withRoom (Compiler.Meaning.Same.same g)

-- One jump has 7, the other 7 where its own word `w` is 0 and `eitherWord false w 5` otherwise. Both pass `false` for
-- the flag `f`, and 0 and `w` for `y`. The value has `y` for `w`, but not `f` for the constant `false`, which is there
-- for another reason.
run_meta do
  let word := Lean.mkConst ``UInt64
  let bool := Lean.mkConst ``Bool
  let rules ← Lean.Meta.Simp.mkContext (simpTheorems := #[← Lean.Meta.getSimpTheorems])
    (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
  let env : Compiler.Meaning.Same.Env := {
    blocks := {}, joins := {}, defs := {}, rules, simprocs := #[← Lean.Meta.Simp.getSimprocs]
    tests := ← IO.mkRef {}, allJoins := false, deadline := 0 }
  let zero := Lean.toExpr (0 : UInt64)
  let no := Lean.mkConst ``false
  let seven := Lean.toExpr (7 : UInt64)
  let f ← Lean.Meta.mkFreshExprMVar bool
  let y ← Lean.Meta.mkFreshExprMVar word
  let first ← Lean.Meta.mkFreshExprMVar (Lean.mkConst ``True)
  Lean.Meta.withLocalDeclD `w word fun w => do
    let second ← Lean.Meta.mkFreshExprMVar (Lean.mkConst ``True)
    let value (z : Lean.Expr) := do
      Lean.Meta.mkAppM ``ite #[← Lean.Meta.mkEq z zero, seven,
        Lean.mkApp3 (Lean.mkConst ``eitherWord) no z (Lean.toExpr (5 : UInt64))]
    let passed := #[(#[no, no], f), (#[zero, w], y)]
    let es := #[seven, ← value w]
    let written ms y :=
      Compiler.Meaning.Same.writtenWith? env #[first.mvarId!, second.mvarId!] (· != w.fvarId!) passed es ms y
    if (← written #[no, no] f).isSome then throwError "the flag stands for a constant"
    let some (e, _) ← written #[zero, w] y | throwError "the word is not used"
    unless e == (← value y) do throwError "{e}"

set_option linter.unusedVariables false in
/-- The instance has the pair where the condition has its field. -/
def fieldInInstance (a b c n : UInt64) (value : a + b = n) : UInt64 :=
  @ite _ (a + b ≤ c) (UInt64.decLe (a + (c, b).2) c) a b

-- The name for `a + b` is put into both, so the instance stays about the condition.
run_meta do
  let some v := (← Lean.getConstInfo ``fieldInInstance).value? | throwError "no definition"
  Lean.Meta.lambdaTelescope v fun xs e => do
    let r ← Compiler.Meaning.Same.foldValues e
    unless (r.expr.find? (· == xs[3]!)).isSome do throwError "the name is not used: {r.expr}"
    Lean.Meta.check r.expr
    Lean.Meta.check (← r.getProof)

/-- Stores a word with a number added. -/
def storeSumOf (x n : UInt64) (p : Ptr) : SolanaM Unit := storeU64 p 0 (x + n)

/-- Joins `families` families of three jumps and expects one statement of each. The sources of one family have three
shapes, and no two families have a shape in common. -/
def joinsFamilies (families : Nat) : Lean.Elab.TermElabM Unit := do
  let word := Lean.mkConst ``UInt64
  Lean.Meta.withLocalDeclD `a word fun a => Lean.Meta.withLocalDeclD `b word fun b =>
      Lean.Meta.withLocalDeclD `p (Lean.mkConst ``Ptr) fun p => do
    let mut jumps : Array Compiler.Meaning.Same.Jump := #[]
    for i in [1:families + 1] do
      let n ← Lean.Meta.mkNumeral word i
      let at0 ← Lean.Meta.mkNumeral word 0
      let store (x : Lean.Expr) := Lean.Meta.mkAppM ``storeU64 #[p, at0, x]
      let sum (x y : Lean.Expr) := Lean.Meta.mkAdd x y
      let zero ← Lean.Meta.mkNumeral word 0
      for (x, stored) in [(a, ← sum a n), (← sum b b, ← sum (← sum b b) n), (zero, n)] do
        let l := Lean.mkApp3 (Lean.mkConst ``storeSumOf) x n p
        let r ← store stored
        let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← Lean.Meta.mkEq l r)
        jumps := jumps.push { goal := g.mvarId!, known := #[], source := { expr := r }, family := i }
    let some first := jumps[0]? | throwError "no jumps"
    discard <| Lean.Elab.Tactic.run first.goal do
      let rules ← Lean.Meta.Simp.mkContext (simpTheorems := #[← Lean.Meta.getSimpTheorems])
        (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
      let env : Compiler.Meaning.Same.Env := {
        blocks := ({} : Lean.NameSet).insert ``storeSumOf, joins := {}, defs := {}, rules,
        simprocs := #[← Lean.Meta.Simp.getSimprocs], tests := ← IO.mkRef {}, allJoins := false, deadline := 0 }
      let goals ← ((Compiler.Meaning.Same.withRoom (Compiler.Meaning.Same.join jumps)).run env).run' {}
      unless goals.size == families do throwError "{goals.size} statements about {jumps.size} jumps"

/-! Two truth values that pass through blocks which do not test them, each with the number that counts it: the
statements that differ only in one of them become one, then the two that are left. -/

def twoFourth (b : Prop) [Decidable b] (c : Prop) [Decidable c] (n x : UInt64) (p : Ptr) : SolanaM Unit :=
  if x ≤ 3 then (if c then storeU64 p 0 (n + x) else storeU64 p 0 (n + x))
  else (if b then storeU64 p 8 (n + x) else storeU64 p 8 (n + x))

def twoThird (b : Prop) [Decidable b] (c : Prop) [Decidable c] (n m x : UInt64) (p : Ptr) : SolanaM Unit :=
  storeU64 p 16 x >>= fun _ => storeU64 p 40 (m + x) >>= fun _ => storeU64 p 48 (n + x) >>= fun _ =>
  twoFourth b c n x p

def twoSecond (c : Prop) [Decidable c] (n u y x : UInt64) (p : Ptr) : SolanaM Unit :=
  if u = 0 then
    (if y ≤ 3 then twoThird (u = 0) c n 0 x p else storeU64 p 24 y >>= fun _ => twoThird (u = 0) c n 0 x p)
  else
    (if y ≤ 3 then twoThird (u = 0) c n 1 x p else storeU64 p 24 y >>= fun _ => twoThird (u = 0) c n 1 x p)

def twoFirst (w z u y x : UInt64) (p : Ptr) : SolanaM Unit :=
  if w = 0 then
    (if z ≤ 3 then twoSecond (w = 0) 0 u y x p else storeU64 p 32 z >>= fun _ => twoSecond (w = 0) 0 u y x p)
  else
    (if z ≤ 3 then twoSecond (w = 0) 1 u y x p else storeU64 p 32 z >>= fun _ => twoSecond (w = 0) 1 u y x p)

theorem twoOnce : twoFirst = fun w z u y x p => (do
    let n : UInt64 := if w = 0 then 0 else 1
    let m : UInt64 := if u = 0 then 0 else 1
    if z ≤ 3 then pure () else storeU64 p 32 z
    if y ≤ 3 then pure () else storeU64 p 24 y
    storeU64 p 16 x
    storeU64 p 40 (m + x)
    storeU64 p 48 (n + x)
    if x ≤ 3 then storeU64 p 0 (n + x) else storeU64 p 8 (n + x)) := by
  funext w z u y x p
  svm_same [twoFirst, twoSecond, twoThird, twoFourth] [] []

run_meta do
  for b in [``twoFirst, ``twoSecond, ``twoThird, ``twoFourth] do
    oneStatement ``twoOnce b

-- A large join tries the families first.
run_elab joinsFamilies 8

/-! A jump passes 0 where the other passes a word that a checked addition has been made with. The source asks for that
addition later, and by then the condition between the two paths stands only in the value that it chose. What the second
path knows of the addition has to be in the statement. -/

def storeTwo (a s : UInt64) (p : Ptr) : SolanaM Unit := storeU64 p 0 a >>= fun _ => storeU64 p 8 s

run_elab do
  let word := Lean.mkConst ``UInt64
  Lean.Meta.withLocalDeclD `x word fun x => Lean.Meta.withLocalDeclD `y word fun y =>
      Lean.Meta.withLocalDeclD `p (Lean.mkConst ``Ptr) fun p => do
    let zero := Lean.toExpr (0 : UInt64)
    let c ← Lean.Meta.mkLE x (Lean.toExpr (5 : UInt64))
    let sum ← Lean.Meta.mkAdd y x
    let added ← Lean.Meta.mkLE y sum
    let jump (a s : Lean.Expr) (i : Nat) : Lean.MetaM Compiler.Meaning.Same.Jump := do
      let l := Lean.mkApp3 (Lean.mkConst ``storeTwo) a s p
      let some r ← Lean.Meta.unfoldDefinition? l | throwError "no body"
      let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← Lean.Meta.mkEq l r)
      return { goal := g.mvarId!, known := #[], source := { expr := r }, family := i }
    let first ← Lean.Meta.withLocalDeclD `hc c fun _ => jump zero x 1
    let second ← Lean.Meta.withLocalDeclD `hc (Lean.mkNot c) fun _ =>
      Lean.Meta.withLocalDeclD `h added fun _ => jump y sum 1
    let jumps := #[first, second]
    discard <| Lean.Elab.Tactic.run first.goal do
      let rules ← Lean.Meta.Simp.mkContext (simpTheorems := #[← Lean.Meta.getSimpTheorems])
        (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
      let env : Compiler.Meaning.Same.Env := {
        blocks := ({} : Lean.NameSet).insert ``storeTwo, joins := {}, defs := {}, rules,
        simprocs := #[← Lean.Meta.Simp.getSimprocs], tests := ← IO.mkRef {}, allJoins := false, deadline := 0 }
      let goals ← ((Compiler.Meaning.Same.withRoom (Compiler.Meaning.Same.join jumps)).run env).run' {}
      let #[g] := goals | throwError "{goals.size} statements about two jumps"
      let type ← Lean.instantiateMVars (← g.getType)
      unless (type.find? fun e => e.isForall && e.bindingDomain! == Lean.mkNot c).isSome do
        throwError "nothing is kept of the second path:\n{type}"
      unless (type.find? fun e => e.isAppOfArity ``LE.le 4 && e.appFn!.appArg! == y && e.appArg! == sum).isSome do
        throwError "the checked addition is not in the statement:\n{type}"

/-! The paths differ in a condition that the source asks in another form, here of `w`, and what one path knows besides is
a condition that the source asks as it stands. The statement keeps that the condition of the path does not hold only
where the other one does. Without it the
statement about the jumps can be false. -/

run_elab do
  let word := Lean.mkConst ``UInt64
  Lean.Meta.withLocalDeclD `w word fun w => Lean.Meta.withLocalDeclD `x word fun x =>
    Lean.Meta.withLocalDeclD `y word fun y => Lean.Meta.withLocalDeclD `z word fun z =>
      Lean.Meta.withLocalDeclD `p (Lean.mkConst ``Ptr) fun p => do
    let zero := Lean.toExpr (0 : UInt64)
    let five := Lean.toExpr (5 : UInt64)
    let c ← Lean.Meta.mkLE x five
    let asked ← Lean.Meta.mkLE y z
    let flag ← Lean.Meta.mkAppM ``ite #[← Lean.Meta.mkLE w five, zero,
      ← Lean.Meta.mkAppM ``ite #[asked, zero, Lean.toExpr (1 : UInt64)]]
    let jump (s : Lean.Expr) : Lean.MetaM Compiler.Meaning.Same.Jump := do
      let l := Lean.mkApp3 (Lean.mkConst ``storeTwo) zero s p
      let some r ← Lean.Meta.unfoldDefinition? (Lean.mkApp3 (Lean.mkConst ``storeTwo) flag s p)
        | throwError "no body"
      let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← Lean.Meta.mkEq l r)
      return { goal := g.mvarId!, known := #[], source := { expr := r }, family := 1 }
    let first ← Lean.Meta.withLocalDeclD `hc c fun _ => jump x
    let second ← Lean.Meta.withLocalDeclD `hc (Lean.mkNot c) fun _ =>
      Lean.Meta.withLocalDeclD `h asked fun _ => jump y
    let jumps := #[first, second]
    discard <| Lean.Elab.Tactic.run first.goal do
      let rules ← Lean.Meta.Simp.mkContext (simpTheorems := #[← Lean.Meta.getSimpTheorems])
        (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
      let env : Compiler.Meaning.Same.Env := {
        blocks := ({} : Lean.NameSet).insert ``storeTwo, joins := {}, defs := {}, rules,
        simprocs := #[← Lean.Meta.Simp.getSimprocs], tests := ← IO.mkRef {}, allJoins := false, deadline := 0 }
      let goals ← ((Compiler.Meaning.Same.withRoom (Compiler.Meaning.Same.join jumps)).run env).run' {}
      let #[g] := goals | throwError "{goals.size} statements about two jumps"
      let type ← Lean.instantiateMVars (← g.getType)
      unless (type.find? fun e => e.isForall && e.bindingDomain! == Lean.mkNot c && e.bindingBody! == asked).isSome do
        throwError "nothing is kept of the second path:\n{type}"

/-! Two opposite facts that differ in a word and a name for an `if` whose two sides are both that word in wrapping
arithmetic, once the other names are written out. `v3` is on both sides and stays a name. Beside other sums and
differences the arithmetic over all facts does not find this. -/

set_option linter.unusedVariables false in
theorem sameSides (v3 v66 v69 v130 v147 v131 p q a b c d e f : UInt64)
    (value : (if p ≤ q then p else q) = v3)
    (value : v3 - (v69 + v66) = v130)
    (value : (if v66 = 0 then v130 else v130 + v66) = v147)
    (_one : a + b ≤ c) (_two : d + (e - b) ≤ f) (_three : 18446744073709551615 - a - e = q)
    (_four : d + (e - b) + (q - p) = f) (_is : v131 ≤ v147) (_not : ¬v131 ≤ v3 - v69) : False := by
  have added (x y z : UInt64) : x - (y + z) + z = x - y := by grind
  subst_vars
  split at _is
  · next h => exact _not (by simpa [h] using _is)
  · exact _not (by rwa [added] at _is)

run_elab amongOthers ``sameSides fun g => Compiler.Meaning.Same.withRoom (Compiler.Meaning.Same.closeOrFail g)

/-! The same with the word written out, where it has `if`s of its own on both sides: they stay as they are, and only
the one that a single side has is split on. -/

set_option linter.unusedVariables false in
theorem sameSidesWritten (v66 v69 v131 p q r a b c d e f : UInt64)
    (_one : a + b ≤ c) (_two : d + (e - b) ≤ f) (_three : 18446744073709551615 - a - e = q)
    (_four : d + (e - b) + (q - p) = f)
    (_is : v131 ≤ if v66 = 0 then
        (if p ≤ q then p else q) - (if q ≤ r then q else r) - ((if r ≤ p then r else p) + v66)
      else (if p ≤ q then p else q) - (if q ≤ r then q else r) - ((if r ≤ p then r else p) + v66) + v66)
    (_not : ¬v131 ≤ (if p ≤ q then p else q) - (if q ≤ r then q else r) - (if r ≤ p then r else p)) : False := by
  have added (x y z : UInt64) : x - (y + z) + z = x - y := by grind
  split at _is
  · next h => exact _not (by simpa [h] using _is)
  · exact _not (by rwa [added] at _is)

run_elab amongOthers ``sameSidesWritten fun g => Compiler.Meaning.Same.withRoom (Compiler.Meaning.Same.closeOrFail g)

/-! A jump with two opposite facts is closed before the join, also where one says them of a name of a name and one as
`<` where the other has `≤`. -/

run_elab do
  let word := Lean.mkConst ``UInt64
  Lean.Meta.withLocalDeclD `x word fun x => Lean.Meta.withLocalDeclD `y word fun y =>
      Lean.Meta.withLocalDeclD `p (Lean.mkConst ``Ptr) fun p => do
    let five := Lean.toExpr (5 : UInt64)
    let sum ← Lean.Meta.mkAdd x y
    let jump : Lean.MetaM Compiler.Meaning.Same.Jump := do
      let l := Lean.mkApp3 (Lean.mkConst ``storeTwo) x y p
      let some r ← Lean.Meta.unfoldDefinition? l | throwError "no body"
      let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← Lean.Meta.mkEq l r)
      return { goal := g.mvarId!, known := ← Compiler.Meaning.Same.conditions, source := { expr := r }, family := 1 }
    for (first, second) in [(← Lean.Meta.mkLE sum five, Lean.mkNot (← Lean.Meta.mkLE sum five)),
        (← Lean.Meta.mkLT five sum, ← Lean.Meta.mkLE sum five)] do
      let possible ← Lean.Meta.withLocalDeclD `hc first fun _ => jump
      let impossible ← Lean.Meta.withLocalDeclD `z word fun z => do
        Lean.Meta.withLocalDeclD `value (← Lean.Meta.mkEq y z) fun _ => do
          Lean.Meta.withLocalDeclD `hc first fun _ =>
            Lean.Meta.withLocalDeclD `hc (second.replaceFVar y z) fun _ => jump
      discard <| Lean.Elab.Tactic.run possible.goal do
        let rules ← Lean.Meta.Simp.mkContext (simpTheorems := #[← Lean.Meta.getSimpTheorems])
          (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
        let env : Compiler.Meaning.Same.Env := {
          blocks := ({} : Lean.NameSet).insert ``storeTwo, joins := {}, defs := {}, rules,
          simprocs := #[← Lean.Meta.Simp.getSimprocs], tests := ← IO.mkRef {}, allJoins := false, deadline := 0 }
        discard <| ((Compiler.Meaning.Same.withRoom
          (Compiler.Meaning.Same.join #[possible, impossible])).run env).run' {}
        let proof ← Lean.instantiateMVars (Lean.mkMVar impossible.goal)
        unless proof.isAppOf ``False.elim do throwError "the jump is not closed: {proof}"
        impossible.goal.withContext (Lean.Meta.check proof)
      -- With no jump left there is no statement.
      let other ← Lean.Meta.withLocalDeclD `hc first fun _ =>
        Lean.Meta.withLocalDeclD `hc (Lean.mkNot first) fun _ => jump
      let another ← Lean.Meta.withLocalDeclD `hc (Lean.mkNot first) fun _ =>
        Lean.Meta.withLocalDeclD `hc first fun _ => jump
      discard <| Lean.Elab.Tactic.run other.goal do
        let rules ← Lean.Meta.Simp.mkContext (simpTheorems := #[← Lean.Meta.getSimpTheorems])
          (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
        let env : Compiler.Meaning.Same.Env := {
          blocks := ({} : Lean.NameSet).insert ``storeTwo, joins := {}, defs := {}, rules,
          simprocs := #[← Lean.Meta.Simp.getSimprocs], tests := ← IO.mkRef {}, allJoins := false, deadline := 0 }
        let goals ← ((Compiler.Meaning.Same.withRoom (Compiler.Meaning.Same.join #[other, another])).run env).run' {}
        unless goals.isEmpty do throwError "{goals.size} statements about no jumps"

/-! All jumps decide the condition `c` that the source tests, but their facts have another condition in front of it, so
the paths put `c` under that one. What the jumps where `c` holds know is kept under `c` alone (Percolator `calcF`,
where without it a statement about the jumps was false). -/

run_elab do
  let word := Lean.mkConst ``UInt64
  Lean.Meta.withLocalDeclD `x word fun x => Lean.Meta.withLocalDeclD `y word fun y =>
      Lean.Meta.withLocalDeclD `z word fun z => Lean.Meta.withLocalDeclD `p (Lean.mkConst ``Ptr) fun p => do
    let zero := Lean.toExpr (0 : UInt64)
    let five := Lean.toExpr (5 : UInt64)
    let other ← Lean.Meta.mkLE z five
    let c ← Lean.Meta.mkLE x five
    let asked ← Lean.Meta.mkLE y z
    let flag ← Lean.Meta.mkAppM ``ite #[c, zero, ← Lean.Meta.mkAppM ``ite #[asked, zero, Lean.toExpr (1 : UInt64)]]
    let jump (s : Lean.Expr) : Lean.MetaM Compiler.Meaning.Same.Jump := do
      let l := Lean.mkApp3 (Lean.mkConst ``storeTwo) zero s p
      let some r ← Lean.Meta.unfoldDefinition? (Lean.mkApp3 (Lean.mkConst ``storeTwo) flag s p)
        | throwError "no body"
      let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← Lean.Meta.mkEq l r)
      return { goal := g.mvarId!, known := ← Compiler.Meaning.Same.conditions, source := { expr := r }, family := 1 }
    let mut jumps := #[]
    for first in [other, Lean.mkNot other] do
      jumps := jumps.push (← Lean.Meta.withLocalDeclD `hc first fun _ =>
        Lean.Meta.withLocalDeclD `hc c fun _ => Lean.Meta.withLocalDeclD `h asked fun _ => jump x)
      jumps := jumps.push (← Lean.Meta.withLocalDeclD `hc first fun _ =>
        Lean.Meta.withLocalDeclD `hc (Lean.mkNot c) fun _ => jump y)
    let some start := jumps[0]? | throwError "no jumps"
    discard <| Lean.Elab.Tactic.run start.goal do
      let rules ← Lean.Meta.Simp.mkContext (simpTheorems := #[← Lean.Meta.getSimpTheorems])
        (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
      let env : Compiler.Meaning.Same.Env := {
        blocks := ({} : Lean.NameSet).insert ``storeTwo, joins := {}, defs := {}, rules,
        simprocs := #[← Lean.Meta.Simp.getSimprocs], tests := ← IO.mkRef {}, allJoins := false, deadline := 0 }
      let goals ← ((Compiler.Meaning.Same.withRoom (Compiler.Meaning.Same.join jumps)).run env).run' {}
      let #[g] := goals | throwError "{goals.size} statements about four jumps"
      let type ← Lean.instantiateMVars (← g.getType)
      let mut rest := type
      let mut kept := false
      while rest.isForall do
        if let .forallE _ a b _ := rest.bindingDomain! then
          if a == c && b == asked then kept := true
        rest := rest.bindingBody!
      unless kept do throwError "not kept under the condition alone:\n{type}"

/-! Two words are the same sum once one test decides both `if`s on its condition: here each side has one of its
own. -/

run_elab do
  let word := Lean.mkConst ``UInt64
  Lean.Meta.withLocalDeclD `p word fun p => Lean.Meta.withLocalDeclD `x word fun x =>
      Lean.Meta.withLocalDeclD `y word fun y => do
    let zero := Lean.toExpr (0 : UInt64)
    let c ← Lean.Meta.mkEq p zero
    let a ← Lean.Meta.mkAppM ``ite #[c, ← Lean.Meta.mkAdd x y, y]
    let b ← Lean.Meta.mkAdd (← Lean.Meta.mkAppM ``ite #[c, x, zero]) y
    let some h ← Compiler.Meaning.Same.sameWritten? {} a b 12 2 | throwError "not seen to be the same"
    Lean.Meta.check h
    unless ← Lean.Meta.isDefEq (← Lean.Meta.inferType h) (← Lean.Meta.mkEq a b) do throwError "another equation"

/-! One path knows of a sum under a name what the source asks of the two words written with `if`s. The statement says
it in the source's form, under the condition of the path (Percolator `calcF`, where without it the statement about the
jumps was false). -/

run_elab do
  let word := Lean.mkConst ``UInt64
  Lean.Meta.withLocalDeclD `w word fun w => Lean.Meta.withLocalDeclD `x word fun x =>
      Lean.Meta.withLocalDeclD `y word fun y => Lean.Meta.withLocalDeclD `z word fun z =>
        Lean.Meta.withLocalDeclD `p (Lean.mkConst ``Ptr) fun p => do
    let zero := Lean.toExpr (0 : UInt64)
    let five := Lean.toExpr (5 : UInt64)
    let c ← Lean.Meta.mkLE x five
    let high ← Lean.Meta.mkEq w zero
    let first ← Lean.Meta.mkAppM ``ite #[high, y, zero]
    let sum ← Lean.Meta.mkAdd first z
    let asked ← Lean.Meta.mkLE sum five
    let named ← Lean.Meta.mkAppM ``ite #[high, ← Lean.Meta.mkAdd y z, z]
    let flag ← Lean.Meta.mkAppM ``ite #[c, zero, ← Lean.Meta.mkAppM ``ite #[asked, zero, Lean.toExpr (1 : UInt64)]]
    let jump (s : Lean.Expr) : Lean.MetaM Compiler.Meaning.Same.Jump := do
      let l := Lean.mkApp3 (Lean.mkConst ``storeTwo) zero s p
      let some r ← Lean.Meta.unfoldDefinition? (Lean.mkApp3 (Lean.mkConst ``storeTwo) flag s p)
        | throwError "no body"
      let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← Lean.Meta.mkEq l r)
      return { goal := g.mvarId!, known := ← Compiler.Meaning.Same.conditions, source := { expr := r }, family := 1 }
    let one ← Lean.Meta.withLocalDeclD `hc c fun _ => jump x
    let other ← Lean.Meta.withLocalDeclD `t word fun t => do
      Lean.Meta.withLocalDeclD `value (← Lean.Meta.mkEq named t) fun _ =>
        Lean.Meta.withLocalDeclD `hc (Lean.mkNot c) fun _ =>
          do Lean.Meta.withLocalDeclD `h (← Lean.Meta.mkLE t five) fun _ => jump y
    discard <| Lean.Elab.Tactic.run one.goal do
      let rules ← Lean.Meta.Simp.mkContext (simpTheorems := #[← Lean.Meta.getSimpTheorems])
        (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
      let env : Compiler.Meaning.Same.Env := {
        blocks := ({} : Lean.NameSet).insert ``storeTwo, joins := {}, defs := {}, rules,
        simprocs := #[← Lean.Meta.Simp.getSimprocs], tests := ← IO.mkRef {}, allJoins := false, deadline := 0 }
      let goals ← ((Compiler.Meaning.Same.withRoom (Compiler.Meaning.Same.join #[one, other])).run env).run' {}
      let #[g] := goals | throwError "{goals.size} statements about two jumps"
      let type ← Lean.instantiateMVars (← g.getType)
      unless (type.find? fun e => e.isForall && e.bindingDomain! == Lean.mkNot c && e.bindingBody! == asked).isSome do
        throwError "the source's condition is not kept:\n{type}"

/-! `byWords?` asks whether two words are the same number only where the facts can link them. A word that is written out
for its name is linked through the equation that defines the name, which is one of the facts. -/

run_elab do
  let word := Lean.mkConst ``UInt64
  Lean.Meta.withLocalDeclD `u word fun u => do
  Lean.Meta.withLocalDeclD `n word fun n => do
  Lean.Meta.withLocalDeclD `y word fun y => do
    let fact (c : Lean.Expr) (k : LeanSVM.Compiler.Meaning.Same.Fact → Lean.MetaM Unit) : Lean.MetaM Unit :=
      Lean.Meta.withLocalDeclD `h c fun h => do k (← LeanSVM.Compiler.Meaning.Same.factOf c h true)
    let next ← Lean.Meta.mkAdd u (Lean.toExpr (1 : UInt64))
    let may := LeanSVM.Compiler.Meaning.Same.mayBeSame
    fact (← Lean.Meta.mkEq next n) fun named => do
    fact (← Lean.Meta.mkEq n y) fun same => do
    fact (← Lean.Meta.mkLE n y) fun below => do
    fact (← Lean.Meta.mkLE y n) fun above => do
      unless may #[named, same] next y do throwError "the link through the name was not seen"
      if may #[same] next y then throwError "linked without the equation of the name"
      unless may #[named, below, above] next y do throwError "two inequalities did not count as an equation"
      if may #[named, below] next y then throwError "one inequality counted as an equation"

/-- A word that a fact gives only through a condition that another fact decides: `x` is 0 here. A statement of a long
function has some hundred other names, and `simp_all` gets too little room there to find it. -/
theorem chosenByFacts (f : UInt64 → SolanaM Unit) (tag x y : UInt64)
    (h1 : (if tag >>> 8 &&& 255 = 1 then x else 0) = 0) (h2 : tag >>> 8 &&& 255 = 1) :
    f (x + (0 - y)) = f (0 - y) := by
  run_tac
    for _ in [0:100] do
      Lean.Elab.Tactic.evalTactic (← `(tactic| obtain ⟨_, _, _⟩ : ∃ u v : UInt64, u ≤ v := ⟨0, 0, by decide⟩))
  svm_same [] [] []

/-- An arm of an `if` that asks the same again, after a join: nothing is split on the condition, whose words are a
minimum of three. -/
theorem armAsksAgain (f : UInt64 → SolanaM Unit) (a b d x y m : UInt64) :
    (f 0 >>= fun _ => f m) =
      (f (if x ≤ y - (if a ≤ b then if d ≤ a then d else a else if d ≤ b then d else b) then 0
          else if x ≤ y - (if a ≤ b then if d ≤ a then d else a else if d ≤ b then d else b) then m else 0) >>= fun _ =>
        f (if x ≤ y - (if a ≤ b then if d ≤ a then d else a else if d ≤ b then d else b) then
            (if x ≤ y - (if a ≤ b then if d ≤ a then d else a else if d ≤ b then d else b) then m else 0)
          else m)) := by
  run_tac
    for _ in [0:100] do
      Lean.Elab.Tactic.evalTactic (← `(tactic| obtain ⟨_, _, _⟩ : ∃ u v : UInt64, u ≤ v := ⟨0, 0, by decide⟩))
  svm_same [] [] []

run_elab do
  let some proof := (← Lean.getConstInfo ``armAsksAgain).value? (allowOpaque := true) | throwError "no proof"
  if (proof.find? fun e => e.isConstOf ``LeanSVM.Compiler.Meaning.walk_cases || e.isConstOf ``Decidable.byCases).isSome then
    throwError "split on a condition that decides nothing"

/-! Two `if`s that ask the same are compared arm by arm, and each arm where it is taken. Without the condition the first
arms here are `x` and `if s = 0 then x else k`: that comparison failed, and only after it had tried everything below
(Percolator `closeBroken`, where this cost all there was). -/

theorem armWhereTaken (p : Ptr) (s : UInt8) (x k a b w : UInt64) (value : (if s = 0 then x else k) = a)
    (value : (if s = 0 then a else k) = b) (value : (if s = 0 then x else b) = w) :
    rawStoreU64 p w = rawStoreU64 p b := by
  svm_same [] [] []

open Lean in
run_elab do
  let env ← getEnv
  let uses (n : Name) := ((env.find? n).bind (·.value? (allowOpaque := true))).elim #[] (·.getUsedConstants)
  let lemmas := (uses ``armWhereTaken).flatMap fun c =>
    if (``armWhereTaken).isPrefixOf c then #[c] ++ uses c else #[c]
  unless lemmas.contains ``Compiler.Meaning.ite_same do
    throwError "the arms were not compared under their condition: {lemmas}"

/-! A join keeps its implications as they are written there. The leaf that needs one can know the premise only in the
form that it has settled: here the call is unfolded and its `if` is decided (Percolator `calcF`, where the closer then
searched at each such leaf until the time was up). -/

-- The word is the sum of two flags: it can be wrong by the first, by the second or by both.
theorem keptPremise (p : Ptr) (x y w a b c d : UInt64) (hc : ¬x = 0) (hc : ¬x ≤ w)
    (implied : ¬pickWord x x y ≤ w → pickWord x a y ≤ b) (implied : ¬pickWord x x y ≤ w → pickWord x c y ≤ d) :
    rawStoreU64 p ((if a ≤ b then 0 else 1) + (if c ≤ d then 0 else 65536)) = rawStoreU64 p 0 := by
  svm_same [] [] []

/-! A statement that fails is tried in two ways, part by part and then by splitting, and both come to the same facts.
They are searched for a contradiction once, here for `y ≠ z` of the second arm, in each attempt that is made at a
function. -/

open Lean Elab Term in
run_elab do
  let type ← elabType (← `(∀ (p : Ptr) (s : UInt8) (x y z : UInt64),
    (if s = 0 then rawStoreU64 p x else rawStoreU64 p y) = (if s = 0 then rawStoreU64 p x else rawStoreU64 p z)))
  let said ← withOptions (·.insert `trace.svm.same.refused (.ofBool true)) do
    let goal ← Meta.mkFreshExprSyntheticOpaqueMVar type
    let messages := (← getThe Core.State).messages
    discard <| Tactic.run goal.mvarId! do
      try Tactic.evalTactic (← `(tactic| (intros; svm_same [] [] [])))
      catch _ => pure ()
    modifyThe Core.State ({ · with messages })
    (← getTraceState).traces.toList.mapM fun t => t.msg.toString
  let searched := (said.filter (·.endsWith "searched")).length
  let again := (said.filter (·.endsWith "refused before")).length
  unless searched != 0 && searched == again do
    throwError "searched {searched} times, known again {again} times: {said}"

/-! The jumps know the word that they pass by an `if` on a condition that they know to hold. The statement about them
has the equation of that word with the arm that is taken. With the `if` it would need a value for the other arm, and
without an equation the statement would be false (Percolator `stepOne`). -/

run_elab do
  let word := Lean.mkConst ``UInt64
  Lean.Meta.withLocalDeclD `p (Lean.mkConst ``Ptr) fun p => do
    let jump : Lean.MetaM Compiler.Meaning.Same.Jump :=
      Lean.Meta.withLocalDeclD `a word fun a => Lean.Meta.withLocalDeclD `x word fun x =>
      Lean.Meta.withLocalDeclD `v word fun v => do
        let c ← Lean.Meta.mkLE a (Lean.toExpr (5 : UInt64))
        let sum ← Lean.Meta.mkAdd a (Lean.toExpr (1 : UInt64))
        let named ← Lean.Meta.mkEq (← Lean.Meta.mkAppM ``ite #[c, sum, v]) x
        Lean.Meta.withLocalDeclD `hc c fun _ => Lean.Meta.withLocalDeclD `value named fun _ => do
          let l := Lean.mkApp3 (Lean.mkConst ``storeTwo) a x p
          let some r ← Lean.Meta.unfoldDefinition? (Lean.mkApp3 (Lean.mkConst ``storeTwo) a sum p)
            | throwError "no body"
          let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← Lean.Meta.mkEq l r)
          return { goal := g.mvarId!, known := #[], source := { expr := r }, family := 1 }
    let jumps := #[← jump, ← jump]
    let some first := jumps[0]? | throwError "no jump"
    discard <| Lean.Elab.Tactic.run first.goal do
      let rules ← Lean.Meta.Simp.mkContext (simpTheorems := #[← Lean.Meta.getSimpTheorems])
        (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
      let env : Compiler.Meaning.Same.Env := {
        blocks := ({} : Lean.NameSet).insert ``storeTwo, joins := {}, defs := {}, rules,
        simprocs := #[← Lean.Meta.Simp.getSimprocs], tests := ← IO.mkRef {}, allJoins := false, deadline := 0 }
      let goals ← ((Compiler.Meaning.Same.withRoom (Compiler.Meaning.Same.join jumps)).run env).run' {}
      let #[g] := goals | throwError "{goals.size} statements about two jumps"
      let type ← Lean.instantiateMVars (← g.getType)
      unless (type.find? fun e => e.isForall && e.bindingDomain!.isAppOfArity ``Eq 3 &&
          e.bindingDomain!.appFn!.appArg!.isAppOfArity ``HAdd.hAdd 6).isSome do
        throwError "the word has no equation:\n{type}"

/-! One jump knows that the condition holds and another that it does not. No arm is taken by all of them, so the
statement keeps the equation with the `if`. -/

run_elab do
  let word := Lean.mkConst ``UInt64
  Lean.Meta.withLocalDeclD `p (Lean.mkConst ``Ptr) fun p => do
    let jump (holds : Bool) : Lean.MetaM Compiler.Meaning.Same.Jump :=
      Lean.Meta.withLocalDeclD `a word fun a => Lean.Meta.withLocalDeclD `x word fun x => do
        let c ← Lean.Meta.mkLE a (Lean.toExpr (5 : UInt64))
        let sum ← Lean.Meta.mkAdd a (Lean.toExpr (1 : UInt64))
        let other ← Lean.Meta.mkAdd a (Lean.toExpr (2 : UInt64))
        let chosen ← Lean.Meta.mkAppM ``ite #[c, sum, other]
        let named ← Lean.Meta.mkEq chosen x
        Lean.Meta.withLocalDeclD `hc (if holds then c else Lean.mkNot c) fun _ =>
        Lean.Meta.withLocalDeclD `value named fun _ => do
          let l := Lean.mkApp3 (Lean.mkConst ``storeTwo) a x p
          let some r ← Lean.Meta.unfoldDefinition? (Lean.mkApp3 (Lean.mkConst ``storeTwo) a chosen p)
            | throwError "no body"
          let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← Lean.Meta.mkEq l r)
          return { goal := g.mvarId!, known := #[], source := { expr := r }, family := 1 }
    let jumps := #[← jump true, ← jump false]
    let some first := jumps[0]? | throwError "no jump"
    discard <| Lean.Elab.Tactic.run first.goal do
      let rules ← Lean.Meta.Simp.mkContext (simpTheorems := #[← Lean.Meta.getSimpTheorems])
        (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
      let env : Compiler.Meaning.Same.Env := {
        blocks := ({} : Lean.NameSet).insert ``storeTwo, joins := {}, defs := {}, rules,
        simprocs := #[← Lean.Meta.Simp.getSimprocs], tests := ← IO.mkRef {}, allJoins := false, deadline := 0 }
      let goals ← ((Compiler.Meaning.Same.withRoom (Compiler.Meaning.Same.join jumps)).run env).run' {}
      let #[g] := goals | throwError "{goals.size} statements about two jumps"
      let type ← Lean.instantiateMVars (← g.getType)
      unless (type.find? fun e => e.isForall && e.bindingDomain!.isAppOfArity ``Eq 3 &&
          e.bindingDomain!.appFn!.appArg!.isAppOfArity ``ite 5).isSome do
        throwError "the word has no equation:\n{type}"

/-! A join keeps an implication that only one jump has where every jump answers to it: the second knows what follows
without the premise, the third that the premise does not hold. -/

run_elab do
  let word := Lean.mkConst ``UInt64
  Lean.Meta.withLocalDeclD `x word fun x => Lean.Meta.withLocalDeclD `y word fun y =>
      Lean.Meta.withLocalDeclD `z word fun z => Lean.Meta.withLocalDeclD `p (Lean.mkConst ``Ptr) fun p => do
    let zero := Lean.toExpr (0 : UInt64)
    let c ← Lean.Meta.mkLE x (Lean.toExpr (5 : UInt64))
    let q ← Lean.Meta.mkLE y z
    let l := Lean.mkApp3 (Lean.mkConst ``storeTwo) zero x p
    let some r ← Lean.Meta.unfoldDefinition? l | throwError "no body"
    let jump (i : Nat) : Lean.MetaM Compiler.Meaning.Same.Jump := do
      let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← Lean.Meta.mkEq l r)
      return { goal := g.mvarId!, known := #[], source := { expr := r }, family := i }
    let first ← Lean.Meta.withLocalDeclD Compiler.Meaning.Same.impliedName (← Lean.mkArrow c q) fun _ => jump 1
    let second ← Lean.Meta.withLocalDeclD `hq q fun _ => jump 2
    let third ← Lean.Meta.withLocalDeclD `hc (Lean.mkNot c) fun _ => jump 3
    let jumps := #[first, second, third]
    discard <| Lean.Elab.Tactic.run first.goal do
      let rules ← Lean.Meta.Simp.mkContext (simpTheorems := #[← Lean.Meta.getSimpTheorems])
        (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
      let env : Compiler.Meaning.Same.Env := {
        blocks := ({} : Lean.NameSet).insert ``storeTwo, joins := {}, defs := {}, rules,
        simprocs := #[← Lean.Meta.Simp.getSimprocs], tests := ← IO.mkRef {}, allJoins := false, deadline := 0 }
      let goals ← ((Compiler.Meaning.Same.withRoom (Compiler.Meaning.Same.join jumps)).run env).run' {}
      let #[g] := goals | throwError "{goals.size} statements about three jumps"
      let type ← Lean.instantiateMVars (← g.getType)
      let kept ← Lean.mkArrow c q
      unless (type.find? fun e => e.isForall && e.bindingDomain! == kept).isSome do
        throwError "the implication is not in the statement:\n{type}"

/-! The jumps pass 0 and 1 for a flag that the source computes with `if`s, and no condition tells them apart: one knows
both conditions, the other that the first excludes the second. The statement says that the variable is the source's
word. Without it the statement is false. -/

run_elab do
  let word := Lean.mkConst ``UInt64
  Lean.Meta.withLocalDeclD `x word fun x => Lean.Meta.withLocalDeclD `y word fun y =>
      Lean.Meta.withLocalDeclD `z word fun z => Lean.Meta.withLocalDeclD `p (Lean.mkConst ``Ptr) fun p => do
    let zero := Lean.toExpr (0 : UInt64)
    let one := Lean.toExpr (1 : UInt64)
    let c ← Lean.Meta.mkLE x (Lean.toExpr (5 : UInt64))
    let d ← Lean.Meta.mkLE y z
    let flag ← Lean.Meta.mkAppM ``ite #[c, ← Lean.Meta.mkAppM ``ite #[d, zero, one], one]
    let jump (a : Lean.Expr) (i : Nat) : Lean.MetaM Compiler.Meaning.Same.Jump := do
      let l := Lean.mkApp3 (Lean.mkConst ``storeTwo) a x p
      let some r ← Lean.Meta.unfoldDefinition? (Lean.mkApp3 (Lean.mkConst ``storeTwo) flag x p)
        | throwError "no body"
      let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← Lean.Meta.mkEq l r)
      return { goal := g.mvarId!, known := #[], source := { expr := r }, family := i }
    let first ← Lean.Meta.withLocalDeclD `hc c fun _ => Lean.Meta.withLocalDeclD `hd d fun _ => jump zero 1
    let excludes ← Lean.mkArrow c (Lean.mkNot d)
    let second ← Lean.Meta.withLocalDeclD Compiler.Meaning.Same.impliedName excludes fun _ => jump one 1
    let jumps := #[first, second]
    discard <| Lean.Elab.Tactic.run first.goal do
      let rules ← Lean.Meta.Simp.mkContext (simpTheorems := #[← Lean.Meta.getSimpTheorems])
        (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
      let env : Compiler.Meaning.Same.Env := {
        blocks := ({} : Lean.NameSet).insert ``storeTwo, joins := {}, defs := {}, rules,
        simprocs := #[← Lean.Meta.Simp.getSimprocs], tests := ← IO.mkRef {}, allJoins := false, deadline := 0 }
      let goals ← ((Compiler.Meaning.Same.withRoom (Compiler.Meaning.Same.join jumps)).run env).run' {}
      let #[g] := goals | throwError "{goals.size} statements about two jumps"
      let type ← Lean.instantiateMVars (← g.getType)
      unless (type.find? fun e => e.isForall && (e.bindingDomain!.eq?.any fun (_, w, _) => w == flag)).isSome do
        throwError "nothing says what the flag is:\n{type}"

/-! Two jumps that the two sides of one split of a statement have made are one statement where the block is passed
which way it went: the flag is the condition, a word that differs is an `if` on it, and a variable that one side has
after the split is a variable of the statement. Jumps that differ in words alone are left as they are: they can come
from a split of the source, and their one statement would be another one. -/

def storeFlag (f : Prop) [Decidable f] (a : UInt64) (p : Ptr) : SolanaM Unit := storeU64 p 0 (if f then a else 0)

run_elab do
  let word := Lean.mkConst ``UInt64
  Lean.Meta.withLocalDeclD `x word fun x => Lean.Meta.withLocalDeclD `p (Lean.mkConst ``Ptr) fun p => do
    let c ← Lean.Meta.mkLE x (Lean.toExpr (5 : UInt64))
    -- One side of the split: it has a variable of its own, which it passes.
    let jump (holds flagged : Bool) : Lean.MetaM Compiler.Meaning.Same.Jump :=
      Lean.Meta.withLocalDeclD `hc (if holds then c else Lean.mkNot c) fun _ =>
      Lean.Meta.withLocalDeclD `v word fun v => do
        let flag := Lean.mkConst (if holds || !flagged then ``True else ``False)
        let inst := Lean.mkConst (if holds || !flagged then ``instDecidableTrue else ``instDecidableFalse)
        let l := Lean.mkApp4 (Lean.mkConst ``storeFlag) flag inst v p
        let some r ← Lean.Meta.unfoldDefinition? l | throwError "no body"
        let g ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← Lean.Meta.mkEq l r)
        return { goal := g.mvarId!, known := #[], source := { expr := r }, family := 1 }
    let put (flagged : Bool) : Lean.Elab.TermElabM Unit := do
      let one ← jump true flagged
      let two ← jump false flagged
      discard <| Lean.Elab.Tactic.run one.goal do
        let rules ← Lean.Meta.Simp.mkContext (simpTheorems := #[← Lean.Meta.getSimpTheorems])
          (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
        let env : Compiler.Meaning.Same.Env := {
          blocks := ({} : Lean.NameSet).insert ``storeFlag, joins := {}, defs := {}, rules,
          simprocs := #[← Lean.Meta.Simp.getSimprocs], tests := ← IO.mkRef {}, allJoins := false, deadline := 0 }
        let together ← ((Compiler.Meaning.Same.putTogether? one two).run env).run' {}
        match together, flagged with
        | some j, true =>
          unless (← one.goal.isAssigned) && (← two.goal.isAssigned) do throwError "a jump is left open"
          for side in [one, two] do
            side.goal.withContext do Lean.Meta.check (← Lean.instantiateMVars (.mvar side.goal))
          let type ← Lean.instantiateMVars (← j.goal.getType)
          unless (type.find? fun e => e.isAppOfArity ``ite 5 && e.getArg! 1 == c).isSome do
            throwError "the word that differs is not an `if` on the condition:\n{type}"
        | none, false =>
          if (← one.goal.isAssigned) || (← two.goal.isAssigned) then throwError "a jump was closed"
        | some j, false => throwError "jumps that differ in words alone were put together:\n{← j.goal.getType}"
        | none, true => throwError "the two jumps were not put together"
    put true
    put false

end LeanSVM.Verify.MeaningJoinTest

/-! What a value is shortened to by what is known can be a part of the term of its own name. Replacing the one by the
other would make the term larger each time, without end. -/

-- The name `value` is what says which word a name stands for.
set_option linter.unusedVariables false in
theorem shortened (a b p q : UInt64) (h : p ≤ q) (value : (if p ≤ q then a + b else 0) = a + b + 1) : True :=
  trivial

run_elab do
  Lean.Meta.forallTelescope (← Lean.getConstInfo ``shortened).type fun _ _ => do
    for (v, x, _) in ← LeanSVM.Compiler.Meaning.Same.valueEquations do
      if (x.find? (· == v)).isSome then throwError "{v} is a part of {x}"

/-! `omega` walks a word as a tree, each time that it meets it, so the number search gives it a variable for the
number of the word. The word here has 24 nodes and, as a tree, some 16 million. -/

-- The two words are what the run below is about.
set_option linter.unusedVariables false in
theorem doubling (a b : UInt64) : True := trivial

run_elab do
  Lean.Meta.forallTelescope (← Lean.getConstInfo ``doubling).type fun xs _ => do
    let mut word := xs[0]!
    for _ in [:24] do word ← Lean.Meta.mkAdd word word
    let cond ← Lean.Meta.mkLE word xs[1]!
    Lean.Meta.withLocalDeclD `h cond fun h => do
      let fact ← LeanSVM.Compiler.Meaning.Same.factOf cond h true
      let start ← IO.getNumHeartbeats
      discard <| LeanSVM.Compiler.Meaning.Same.wrongNumbers? #[fact]
      let used := (← IO.getNumHeartbeats) - start
      if used > 10000000 then throwError "the number search walked the word: {used} heartbeats"

/-! The handler language unfolds the program's constants in conditions and leaves their instances as they were. A later
step that puts one term for another reaches the condition only, and the two no longer agree: the kernel refuses the
proof, or unfolds the arithmetic for minutes. So `svm_same` exchanges the instances when it unfolds a body. -/

def scale : UInt64 := 1000000

run_elab do
  let word := Lean.mkConst ``UInt64
  Lean.Meta.withLocalDeclD `a word fun a => do
  Lean.Meta.withLocalDeclD `x word fun x => do
  Lean.Meta.withLocalDeclD `z word fun z => do
    let product ← Lean.Meta.mkMul x (Lean.toExpr (1000000 : UInt64))
    let named ← Lean.Meta.mkMul x (Lean.mkConst ``scale)
    let condition ← Lean.Meta.mkEq a product
    let stale ← Lean.Meta.mkAppM ``instDecidableEqUInt64 #[a, named]
    let e ← Lean.Meta.mkAppOptM ``ite #[word, condition, stale, a, x]
    let exchanged := (← LeanSVM.Compiler.Meaning.Same.usualEverywhere e).expr
    let rewritten (t : Lean.Expr) := t.replace fun s => if s == product then some z else none
    if ← Lean.Meta.isTypeCorrect (rewritten e) then throwError "the fixture no longer shows the fault"
    unless ← Lean.Meta.isTypeCorrect (rewritten exchanged) do throwError "the instance was not exchanged"

/-! A check for overflow that a path denies and another fact states, each in other words. -/

set_option linter.unusedVariables false in
theorem deniedWritten (v44 v164 v165 v166 v167 : UInt64) (h : v165 ≤ v165 + (v164 + v167))
    (value : (if v44 + v166 = 0 then 0 else 1) = v164) (h' : v44 = 0)
    (no : ¬v165 ≤ v165 + ((if v166 = 0 then 0 else 1) + v167)) : True := trivial

-- The same with the denial written as the comparison that the program makes, and the check as a denial of it.
set_option linter.unusedVariables false in
theorem deniedAsLess (a b c d : UInt64) (h : ¬a + d < a) (value : c + 0 = d) (no : a + c < a) : True := trivial

-- The first word is chosen by an `if`: on one side it is 0, on the other the check is known by an implication.
set_option linter.unusedVariables false in
theorem deniedChosen (v15 v146 v149 v154 v155 : UInt64) (value : (if v15 ≤ v146 then 0 else v149 - 0) = v155)
    (implied : ¬v15 ≤ v146 → v149 - 0 ≤ v149 - 0 + v154) (no : ¬v155 ≤ v155 + v154) : True := trivial

-- Without the implication one side is open.
set_option linter.unusedVariables false in
theorem deniedOpen (v15 v146 v149 v154 v155 : UInt64) (value : (if v15 ≤ v146 then 0 else v149 - 0) = v155)
    (no : ¬v155 ≤ v155 + v154) : True := trivial

-- The `if` is in the check that is known, twice on one condition, and both sides come to the same word.
set_option linter.unusedVariables false in
theorem deniedBoth (c x2 x3 x4 x5 x33 x134 : UInt64)
    (h : x4 ≤ x4 + ((if (if c ≤ x2 then x134 else x3) + (if c ≤ x2 then x33 else 0) = 0 then 0 else 1) + x2))
    (value : x134 + x33 = x3) (value : (if x3 = 0 then 0 else 1) = x5) (no : ¬x4 ≤ x4 + (x5 + x2)) : True := trivial

-- The left side of the known check is chosen by an `if`, and the denied one by an `if` on the same condition.
set_option linter.unusedVariables false in
theorem deniedOtherArm (a w v v2 x y b : UInt64) (h : x ≤ x + y) (value : (if a ≤ w then 0 else w + 1) = y)
    (value : (if a ≤ w then a else w) = b) (value : (if a ≤ w then v2 else v) = x)
    (no : ¬v ≤ v + (if a ≤ w then 0 else w + 1)) : True := trivial

-- One side of the condition is closed by the check. On the other the condition is against what is known of the same
-- condition in other words: `d - (y + z) + z` is `d - y`.
set_option linter.unusedVariables false in
theorem deniedInArm (s v v2 w d y z e xh fee : UInt64) (h : xh ≤ xh + fee)
    (value : (if s = 0 then d - (y + z) + z else d - y) = e) (value : (if e ≤ w then v2 else v) = xh)
    (value : (if e ≤ w then 0 else w + 1) = fee) (implied : e ≤ w → ¬d - y ≤ w) (implied : ¬e ≤ w → ¬d - y ≤ w)
    (no : ¬v ≤ v + (if d - y ≤ w then 0 else w + 1)) : True := trivial

-- The word that both checks have is chosen by an `if` that has nothing to do with them.
set_option linter.unusedVariables false in
theorem deniedBesides (c x2 x3 x4 x5 x6 x7 x8 x33 x134 : UInt64)
    (value : (if x6 ≤ x7 then x7 else x6) - (if x8 ≤ x6 then x8 else 0) = x4)
    (h : x4 ≤ x4 + ((if (if c ≤ x2 then x134 else x3) + (if c ≤ x2 then x33 else 0) = 0 then 0 else 1) + x2))
    (value : x134 + x33 = x3) (value : (if x3 = 0 then 0 else 1) = x5) (no : ¬x4 ≤ x4 + (x5 + x2)) : True := trivial

-- The added word of the known check is 0 on both sides of a condition: on one directly, on the other by an implication
-- whose premise says the same comparison with other names.
set_option linter.unusedVariables false in
theorem deniedImplied (x6 x7 x8 x34 x68 x79 x160 x161 x162 x164 x174 x234 : UInt64)
    (value : (if x6 ≤ x7 then x7 else x6) - (if x8 ≤ x6 then x8 else 0) = x68)
    (h : x68 ≤ x68 + (1 + if x164 ≤ x79 then 0 else if x174 ≤ 0 then 0 else 65536))
    (value : (if x34 ≤ x161 then x161 - x34 else 0) = x160) (hc : ¬x34 ≤ x161) (value : x160 + x162 = x164)
    (value : x234 = x162) (implied : ¬x234 ≤ x79 → x174 ≤ 0) (no : ¬x68 ≤ x68 + 1) : True := trivial

-- One side of the condition is closed by the check. On the other an implication, whose premise says the condition with
-- another name, gives a comparison that is against a fact in other words.
set_option linter.unusedVariables false in
theorem deniedByConclusion (s v v2 w z q r t e e2 xh fee : UInt64) (h : xh ≤ xh + fee)
    (value : (if e ≤ w then v2 else v) = xh) (value : (if e ≤ w then 0 else w + 1) = fee) (value : e = e2)
    (implied : e2 ≤ w → q ≤ r) (value : (if s = 0 then r - z + z else r) = t) (other : ¬q ≤ t)
    (no : ¬v ≤ v + (w + 1)) : True := trivial

-- Another known check adds the same number and has `if`s under its words, which have nothing to do with it.
set_option linter.unusedVariables false in
theorem deniedByNumber (a b c d e z x x59 x69 x154 : UInt64)
    (value : (if a ≤ b then b else c) - (if d ≤ e then d else 0) = z) (beside : z ≤ z + 1)
    (h : x ≤ x + (1 + if x69 ≤ x154 then 0 else if x59 ≤ 0 then 0 else 65536))
    (implied : ¬x69 ≤ x154 → x59 ≤ 0) (no : ¬x ≤ x + 1) : True := trivial

run_elab do
  for (name, found) in [(``deniedWritten, true), (``deniedAsLess, true), (``deniedChosen, true),
      (``deniedOpen, false), (``deniedBoth, true), (``deniedOtherArm, true), (``deniedInArm, true),
      (``deniedBesides, true), (``deniedImplied, true), (``deniedByConclusion, true), (``deniedByNumber, true)] do
    Lean.Meta.forallTelescope (← Lean.getConstInfo name).type fun _ _ => do
      let goal ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkConst ``False)
      discard <| Lean.Elab.Tactic.run goal.mvarId! do
        let rules ← Lean.Meta.Simp.mkContext (simpTheorems := #[← Lean.Meta.getSimpTheorems])
          (congrTheorems := ← Lean.Meta.getSimpCongrTheorems)
        let env : LeanSVM.Compiler.Meaning.Same.Env := {
          blocks := {}, joins := {}, defs := {}, rules, simprocs := #[← Lean.Meta.Simp.getSimprocs],
          tests := ← IO.mkRef {}, allJoins := false, deadline := 0 }
        let proof ← (LeanSVM.Compiler.Meaning.Same.deniedSum?.run env).run' {}
        unless proof.isSome == found do throwError "{name}: {proof.isSome}"
        if let some proof := proof then
          Lean.Meta.check proof
          unless (← Lean.Meta.inferType proof).isConstOf ``False do throwError "{name}: not a proof of False"
