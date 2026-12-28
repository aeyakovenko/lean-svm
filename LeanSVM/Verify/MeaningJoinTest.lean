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
split. -/
example (m p q r s a b c d e g : UInt64)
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
      b) ≤ c then (if a ≤ b then a else b) else c) + c) else d) + d) else e) + e) else g) + g))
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
      then a else b) else c) + c) else d) + d) else e) + e) else g) + g)) :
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

/-- A path that the facts rule out, where the two sides bind values of different types. -/
example (x : UInt64) (p : Ptr) :
    (if x ≤ 3 then (if 5 ≤ x then loadU64 p 0 >>= fun v => storeU64 p 0 v else pure ()) else pure ())
      = if x ≤ 3 then (if 5 ≤ x then storeU64 p 0 1 >>= fun _ => storeU64 p 0 2 else pure ()) else pure () := by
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


/-! Two kept implications, the premise of the second a condition that does not hold and has an `if` of its own: it
holds by the word that the first one gives. The two facts then contradict each other (the leaf of lean-svm#173, with
most of its words replaced by variables). -/

example
    (bound : UInt64)
    (cap : UInt64)
    (fee : UInt64)
    (room : UInt64)
    (least : UInt64)
    (kept : UInt64)
    (other : ¬(if cap ≤ if (if 18446744073709551615 ≤ room then room - 18446744073709551615 else 0) ≤ least then
      room else 18446744073709551615 then cap else if (if 18446744073709551615 ≤ room then room -
      18446744073709551615 else 0) ≤ least then room else 18446744073709551615) = if (if 18446744073709551615 ≤
      room then room - 18446744073709551615 else 0) ≤ least then room else 18446744073709551615)
    (short : ¬least ≤ (room - if cap ≤ if (if 18446744073709551615 ≤ room then room - 18446744073709551615 else
      0) ≤ least then room else 18446744073709551615 then cap else if (if 18446744073709551615 ≤ room then room
      - 18446744073709551615 else 0) ≤ least then room else 18446744073709551615) >>> (1 : UInt64))
    (implied : fee ≤ bound → kept = 18446744073709551615)
    (low : fee ≤ bound)
    (implied : (¬(if cap ≤ if (if (if least ≤ (if kept = 18446744073709551615 then kept else kept + 1) then (if
      kept = 18446744073709551615 then kept else kept + 1) else least) ≤ room then room - if least ≤ (if kept =
      18446744073709551615 then kept else kept + 1) then (if kept = 18446744073709551615 then kept else kept +
      1) else least else 0) ≤ least then room else if least ≤ (if kept = 18446744073709551615 then kept else
      kept + 1) then (if kept = 18446744073709551615 then kept else kept + 1) else least then cap else if (if
      (if least ≤ (if kept = 18446744073709551615 then kept else kept + 1) then (if kept = 18446744073709551615
      then kept else kept + 1) else least) ≤ room then room - if least ≤ (if kept = 18446744073709551615 then
      kept else kept + 1) then (if kept = 18446744073709551615 then kept else kept + 1) else least else 0) ≤
      least then room else if least ≤ (if kept = 18446744073709551615 then kept else kept + 1) then (if kept =
      18446744073709551615 then kept else kept + 1) else least) = if (if (if least ≤ (if kept =
      18446744073709551615 then kept else kept + 1) then (if kept = 18446744073709551615 then kept else kept +
      1) else least) ≤ room then room - if least ≤ (if kept = 18446744073709551615 then kept else kept + 1) then
      (if kept = 18446744073709551615 then kept else kept + 1) else least else 0) ≤ least then room else if
      least ≤ (if kept = 18446744073709551615 then kept else kept + 1) then (if kept = 18446744073709551615 then
      kept else kept + 1) else least) → least ≤ (room - if cap ≤ if (if (if least ≤ (if kept =
      18446744073709551615 then kept else kept + 1) then (if kept = 18446744073709551615 then kept else kept +
      1) else least) ≤ room then room - if least ≤ (if kept = 18446744073709551615 then kept else kept + 1) then
      (if kept = 18446744073709551615 then kept else kept + 1) else least else 0) ≤ least then room else if
      least ≤ (if kept = 18446744073709551615 then kept else kept + 1) then (if kept = 18446744073709551615 then
      kept else kept + 1) else least then cap else if (if (if least ≤ (if kept = 18446744073709551615 then kept
      else kept + 1) then (if kept = 18446744073709551615 then kept else kept + 1) else least) ≤ room then room
      - if least ≤ (if kept = 18446744073709551615 then kept else kept + 1) then (if kept = 18446744073709551615
      then kept else kept + 1) else least else 0) ≤ least then room else if least ≤ (if kept =
      18446744073709551615 then kept else kept + 1) then (if kept = 18446744073709551615 then kept else kept +
      1) else least) >>> (1 : UInt64)) :
    (SolanaM.fail 103 : SolanaM UInt64) = pure 0 := by
  svm_same [] [] []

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

theorem impossibleOnce : ruledOut = fun a b c d w p => (do
    if a ≤ b then (if b ≤ c then pure () else SolanaM.fail 1) else SolanaM.fail 1
    let v ← loadU64 p 16
    let h ← if v = w then pure v else loadU64 p 24
    storeU64 p 0 h
    if d = 9 then storeU64 p 8 1 else storeU64 p 8 2) := by
  funext a b c d w p
  svm_same [ruledOut, storeHalf] [] []

run_meta oneStatement ``impossibleOnce ``storeHalf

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


/-- A word times the sum of two others, divided by that sum: the word itself, where the sum is not zero. -/
def takenWhole (x p q : UInt64) : SolanaM UInt64 := Math.mulDiv64 x (p + q) (p + q)

example (x p q w : UInt64) (hw : 0 < w) (h : 0 < p + q) : takenWhole x p q = Math.mulDiv64 x w w := by
  svm_same [takenWhole] [] []

/-- The same with the word on the right of the product. -/
def takenFirst (x w : UInt64) : SolanaM UInt64 := Math.mulDiv64 w x w

example (x w : UInt64) (hw : ¬w = 0) : takenFirst x w = pure x := by
  svm_same [takenFirst] [] []

/-- A quotient that is nothing, since the word is below the divisor, under conditions with an `if`: with it the two
bounds on `d` contradict each other. -/
example (x d b : UInt64) (below : x ≤ 999999) (other : ¬b = 0)
    (most : d ≤ if b = 0 then 5 else (x / 1000000) <<< (1 : UInt64))
    (more : ¬d ≤ if b = 0 then 7 else (x / 1000000) <<< (2 : UInt64)) :
    (SolanaM.fail 103 : SolanaM UInt64) = pure 0 := by
  svm_same [] [] []

end LeanSVM.Verify.MeaningJoinTest
