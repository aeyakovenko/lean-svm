import LeanSVM.Compiler.CertifyDriver

/-!
Programs with functions of their own that stay calls in compiled code (lean-svm#173).
-/

set_option autoImplicit false

namespace LeanSVM.Verify.MeaningHelperTest
open LeanSVM

@[noinline] def mix (x y : UInt64) : UInt64 := x + y + x

@[noinline] def note (x : UInt64) : SolanaM Unit := log64 x (mix x 1) 0 0 0

/-- One pure function and one infallible one. -/
def helpersEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  note (mix n 7)

@[noinline] def checked (x : UInt64) : SolanaM UInt64 := do
  if x = 0 then SolanaM.fail 7
  return x + 1

/-- A function that may fail, whose word the caller uses. -/
def fallibleEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let m ← checked n
  note m

/-- Narrow arguments. -/
@[noinline] def scaled (x : UInt64) (by_ : UInt8) (plus : UInt32) : UInt64 := x * by_.toUInt64 + plus.toUInt64

/-- A branch whose arms join, with a value of before the join used after it, and both kinds of call. -/
def joinEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let k := if n = 0 then 5 else n
  let k := mix k n
  let m ← loadU64 input
  let narrow ← loadU8 (input + 8)
  note (scaled (mix k m) narrow 7)

structure Pair where
  (low high : UInt64)
  deriving BEq

/-- A structure as an argument, and one built in the body. -/
@[noinline] def both (p q : Pair) : UInt64 :=
  let r : Pair := ⟨p.low + q.low, p.high + q.high⟩
  r.low ^^^ r.high

/-- A pair of structures as a result, taken apart by the caller. -/
@[noinline] def split (input x : UInt64) : SolanaM (Pair × Pair) := do
  let y ← loadU64 input
  return (⟨x, y⟩, ⟨y, 1⟩)

def pairEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input
  let b ← loadU64 (input + 8)
  let (p, q) ← split input 8
  note (both ⟨a, b⟩ ⟨b, 7⟩ + both p q)

/-- Matches that join on a `Bool`. -/
def boolJoinEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input
  let b ← loadU64 (input + 8)
  SolanaM.require ((a == 0 || !(b < 7)) && b != 1) 9
  note (mix a b)

/-- An abbreviation of an integer as an argument, and as the result of a pure function and of an action. -/
@[noinline] def dataOf (acc : AccountView) : Ptr := acc + 80

@[noinline] def lastKey (acc : AccountView) : SolanaM AccountView := do
  let n ← loadU64 acc
  return dataOf acc + n

def viewEntry (input : Ptr) : SolanaM Unit := do
  let key ← lastKey input
  note (mix key (dataOf key))

/-- Pure functions whose value is a structure or a narrow integer, one of them without arguments. -/
@[noinline] def fixedPair : Pair := ⟨3, 5⟩

@[noinline] def spread (x y : UInt64) : Pair := ⟨x + y, x ^^^ y⟩

@[noinline] def lowByte (x : UInt64) : UInt8 := if x < 256 then x.toUInt8 else 255

def valueEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input
  let p := spread a 9
  storeU8 input 96 (lowByte a)
  note (both p fixedPair + p.high)

/-- A `Bool` as an argument, from a comparison and from another function's result. -/
@[noinline] def choose (c : Bool) (a b : UInt64) : UInt64 := if c then a else b

@[noinline] def samePair (p q : Pair) : Bool := p == q

def boolEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input
  let k := choose (a < 7) a 3
  note (choose (samePair ⟨a, k⟩ ⟨k, 3⟩) k a)

/-- Two local functions that the compiler makes functions of the program: they have no definition in the
source. The second one ignores its last argument. -/
def lambdaEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input
  let check : Bool → SolanaM Unit := fun ok => if ok then pure () else SolanaM.fail 3
  let rest : Unit → SolanaM Unit := fun _ => SolanaM.require (a != 7) 4
  check (a < 100)
  if a = 1 then note a >>= rest else if a = 2 then note 3 >>= rest else rest ()
  check (3 < a)
  note 5

/-- The compiler drops the error arm of a call that cannot fail, and keeps an impossible block for it. -/
def doneEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input
  let b ← loadU64 (input + 8)
  let done : Unit → SolanaM Unit := fun _ => pure ()
  (if a = 1 then SolanaM.fail 1 else done ()) >>= done
  (if b = 1 then SolanaM.fail 1 else done ()) >>= done
  note 5

/-- A `Bool` that a join point takes, as a literal from some jumps and computed by others, and that the
join point passes on to the next one. -/
def flagEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input
  let b ← loadU64 (input + 8)
  let check : Bool → SolanaM Unit := fun ok => if ok then note a else SolanaM.fail 3
  check (a != 7)
  check ((a < 100 && b != 3) || b == 9)
  note 5

/-- Actions that end with a log on one path and with nothing on another: the compiled code holds `()` in
two ways. The second one passes on what the first one returns. -/
@[noinline] def tell (a : UInt64) : SolanaM Unit := do
  if a < 7 then note a

@[noinline] def tellBoth (a b : UInt64) : SolanaM Unit := do
  note (a + b)
  if a ≠ b then tell b

def tellEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input
  let b ← loadU64 (input + 8)
  tell a
  tellBoth a b
  note 5

/-- A function whose compiled code returns the whole result of the call before it. -/
@[noinline] def rounded (p : Ptr) (b : UInt64) : SolanaM UInt64 := do
  let q ← lastKey p
  if q * b == p then return q else return q + 1

/-- The result of a key comparison, passed through a join point. -/
def keyEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input
  let same ← pubkeyEq input (input + 32)
  let c := same || a < 5
  note a
  SolanaM.require (c && a != 7) 4
  note 5

def roundedEntry (input : Ptr) : SolanaM Unit := do
  let q ← rounded input 3
  note q

/-- A structure through a join point, with a `Bool` that is a literal from one jump and computed by the
other. -/
structure Quote where
  price : UInt64
  size : UInt64
  ok : Bool

def quoteEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input
  let b ← loadU64 (input + 8)
  let q : Quote ← if a < b then do
      note a
      pure ⟨a, b, true⟩
    else pure ⟨b, a + 1, b == 7⟩
  note q.price
  if q.ok then note q.size
  note (q.price + q.size)

@[noinline] def small (x : UInt64) : SolanaM Unit := do
  if x = 7 then SolanaM.fail 3
  note x

/-- The whole result of a call that may fail goes through a join point, which passes on the error. -/
def eitherEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input
  let b ← loadU64 (input + 8)
  if a < 100 then small b else small (a + 5)
  note a
  note (b + a)

/-- Functions whose last step is a load. -/
@[noinline] def wordAt (p : Ptr) : SolanaM UInt64 := rawLoadU64 (p + 16)

@[noinline] def byteAt (p : Ptr) : SolanaM UInt8 := rawLoadU8 (p + 3)

def loadLastEntry (input : Ptr) : SolanaM Unit := do
  let a ← wordAt input
  note a

/-- Only read back: `certify` has no rule yet for a call's byte that is widened. -/
def byteLastEntry (input : Ptr) : SolanaM Unit := do
  let b ← byteAt input
  note b.toUInt64

/-- The Rent sysvar, read into the stack. -/
@[noinline] def rentRate (k : UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc 24
  let rc ← getRent buf
  SolanaM.require (rc == 0) rc
  let rate ← loadU64 buf 0
  return rate * k

def rentEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input
  let r ← rentRate a
  note r

@[noinline] def put (input x : UInt64) : SolanaM Unit := storeU64 input 8 x

/-- Successes that the compiler returns in two ways, as each of the two functions does. -/
def twoWaysEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input
  if a = 1 then put input a
  else if a = 2 then
    let r ← rentRate a
    SolanaM.require (r != 0) 5
  else note a

end LeanSVM.Verify.MeaningHelperTest
