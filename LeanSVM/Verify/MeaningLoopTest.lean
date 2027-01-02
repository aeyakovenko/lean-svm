import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Verify.StepLoop

/-!
Recursive functions that `Compiler.Meaning` reads back (lean-svm#173): one shape of counter each.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.MeaningLoopTest
open LeanSVM

/-- A counter that goes down to zero. -/
@[noinline] def clear (base off n : UInt64) : SolanaM Unit := do
  if _h : n = 0 then return ()
  else
    storeU64 base off 0
    clear base (off + 8) (n - 1)
termination_by n.toNat
decreasing_by
  have h0 : n.toNat ≠ 0 := fun e => _h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega), UInt64.toNat_one]
  omega

/-- A counter that goes up below a bound. -/
@[noinline] def mark (base i n : UInt64) : SolanaM Unit := do
  if _h : i < n then
    storeU64 base 16 i
    mark base (i + 1) n
  else return ()
termination_by (n - i).toNat
decreasing_by
  rw [UInt64.lt_iff_toNat_lt] at _h
  have hn := n.toNat_lt
  have h1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, UInt64.toNat_one]; omega
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega),
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), h1]
  omega

/-- A counter that halves. -/
@[noinline] def bits (base bit : UInt64) : SolanaM Unit := do
  if _h : bit = 0 then return ()
  else
    storeU64 base 24 bit
    bits base (bit >>> 1)
termination_by bit.toNat
decreasing_by
  have h0 : bit.toNat ≠ 0 := fun e => _h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_shiftRight]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

/-- A pure function, halving by division. -/
@[noinline] def total (acc bit : UInt64) : UInt64 :=
  if _h : bit > 0 then total (acc + bit) (bit / 2) else acc
termination_by bit.toNat
decreasing_by
  have h0 : 0 < bit.toNat := UInt64.lt_iff_toNat_lt.mp _h
  rw [UInt64.toNat_div]
  exact Nat.div_lt_self h0 (by decide)

/-- The call of itself is in a join point, declared before the counter is checked. -/
@[noinline] def capped (acc cap bit : UInt64) : UInt64 :=
  if _h : bit > 0 then
    let next := if acc + bit <= cap then acc + bit else acc
    capped next cap (bit / 2)
  else acc
termination_by bit.toNat
decreasing_by
  have h0 : 0 < bit.toNat := UInt64.lt_iff_toNat_lt.mp _h
  rw [UInt64.toNat_div]
  exact Nat.div_lt_self h0 (by decide)

/-- The counter reaches the call of itself as a parameter of a join point. -/
@[noinline] def tally (input : Ptr) (i count acc : UInt64) : SolanaM UInt64 := do
  if _h : i < count then
    let x ← loadU64 input
    if x == 7 then
      let s := acc + x
      let c := if s < acc then (1 : UInt64) else 0
      tally input (i + 1) count (s + c)
    else
      let s := acc + (x ^^^ 5)
      let c := if s < acc then (3 : UInt64) else 0
      tally input (i + 1) count (s + c)
  else return acc
termination_by (count.toNat - i.toNat)
decreasing_by
  all_goals
    have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp _h
    have h1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
    omega

/-- A search: the call of itself is in a join point, and the counter is compared before the jumps to it. -/
@[noinline] def search (input : Ptr) (count id i : UInt64) : SolanaM UInt64 := do
  if h : i ≥ count then return count
  else
    if (← loadU64 input) != 0 then
      if (← loadU64 (input + 8)) == id then return i
    search input count id (i + 1)
termination_by (count.toNat - i.toNat)
decreasing_by
  all_goals
    have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h)
    have h1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
    omega

@[noinline] def stamp (base j off : UInt64) : SolanaM Unit := do
  storeU64 base 40 (j + off)
  storeU64 base 48 j
  return ()

/-- The library's loop of steps, with a body that is one call. -/
@[noinline] def stampEach (base off n : UInt64) : SolanaM Unit :=
  StepLoop.steps (fun j => stamp base j off) 0 n

/-- The next counter is stored in the body too, so the compiler computes it once, before the store (lean-svm#340). Here
it is read again after a join, which gets the `1` from one side only. -/
@[noinline] def climb (base i n : UInt64) : SolanaM Unit := do
  if _h : i < n then
    storeU64 base 16 (i + 1)
    let x ← loadU64 base
    let y := if x == 7 then 1 else x
    storeU64 base 24 y
    climb base (i + 1) n
  else return ()
termination_by (n - i).toNat
decreasing_by
  all_goals
    rw [UInt64.lt_iff_toNat_lt] at _h
    have hn := n.toNat_lt
    have h1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, UInt64.toNat_one]; omega
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega),
      UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), h1]
    omega

@[noinline] def sink (base n : UInt64) : SolanaM Unit := do
  if _h : n = 0 then return ()
  else
    storeU64 base 16 (n - 1)
    sink base (n - 1)
termination_by n.toNat
decreasing_by
  have h0 : n.toNat ≠ 0 := fun e => _h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega), UInt64.toNat_one]
  omega

@[noinline] def halve (base bit : UInt64) : SolanaM Unit := do
  if _h : bit = 0 then return ()
  else
    storeU64 base 24 (bit >>> 1)
    halve base (bit >>> 1)
termination_by bit.toNat
decreasing_by
  have h0 : bit.toNat ≠ 0 := fun e => _h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_shiftRight]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

def climbEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  climb input 0 n
  sink input n
  halve input n

/-- Two words, as a structure. -/
structure Pair where
  (low high : UInt64)

/-- A structure as an argument, beside the counter. -/
@[noinline] def fold (p : Pair) (bit : UInt64) : UInt64 :=
  if _h : bit > 0 then fold ⟨p.high + bit, p.low⟩ (bit / 2) else p.low ^^^ p.high
termination_by bit.toNat
decreasing_by
  have h0 : 0 < bit.toNat := UInt64.lt_iff_toNat_lt.mp _h
  rw [UInt64.toNat_div]
  exact Nat.div_lt_self h0 (by decide)

/-- A structure and a narrow integer beside the counter: the table's entry checks the range. -/
@[noinline] def pairs (base bit : UInt64) (tag : UInt8) (p : Pair) : SolanaM Pair := do
  if _h : bit = 0 then return p
  else
    let x ← loadU64 base
    pairs base (bit >>> 1) tag ⟨p.low + x, p.high ^^^ tag.toUInt64⟩
termination_by bit.toNat
decreasing_by
  have h0 : bit.toNat ≠ 0 := fun e => _h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_shiftRight]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

def pairsEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let tag ← loadU8 (input + 8)
  let p ← pairs input n tag ⟨n, 1⟩
  storeU64 input 16 (fold p n)

/-- Every shape: a bound read from the input, halving, down to zero, and a recursive call inside a join. -/
def loopsEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  mark input 0 n
  bits input 64
  storeU64 input 8 (total 0 n)
  storeU64 input 24 (capped 0 n 4096)
  let sum ← tally input 0 n 0
  storeU64 input 32 sum
  clear input 8 2
  stampEach input 40 n

def searchEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let at_ ← search input n 5 0
  storeU64 input 16 at_

/-- A search that fails with a code it takes as argument, so it promises no code `0` only for codes other
than `0`. -/
@[noinline] def seek (input : Ptr) (id missing i rem : UInt64) : SolanaM UInt64 := do
  if h : rem = 0 then SolanaM.fail missing
  else
    if (← loadU64 input) == id then return i
    seek input id missing (i + 1) (rem - 1)
termination_by rem.toNat
decreasing_by
  have h0 : rem.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega), UInt64.toNat_one]
  omega

/-- A caller that passes the code on. -/
@[noinline] def seekTwice (input : Ptr) (id missing n : UInt64) : SolanaM UInt64 := do
  let first ← seek input id missing 0 n
  seek input id missing first n

/-- Both codes are given here. -/
def seekEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let at_ ← seekTwice input 5 7 n
  let other ← seek input 6 9 at_ n
  storeU64 input 16 other

/-- Passes `0` as the code, which would be a success on Solana: no certificate. -/
def seekZeroEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let at_ ← seek input 5 0 0 n
  storeU64 input 16 at_

/-- Many branches in a row, then a failure with a code it takes. Each branch gives the next block another value, so
a statement about one block that kept the values would be made once for every way there. -/
@[noinline] def manyWays (input : Ptr) (missing x : UInt64) : SolanaM UInt64 := do
  let a := x
  let a := if a < 1 then a + 2 else a ^^^ 3
  let a := if a < 2 then a + 3 else a ^^^ 4
  let a := if a < 3 then a + 4 else a ^^^ 5
  let a := if a < 4 then a + 5 else a ^^^ 6
  let a := if a < 5 then a + 6 else a ^^^ 7
  let a := if a < 6 then a + 7 else a ^^^ 8
  let a := if a < 7 then a + 8 else a ^^^ 9
  let a := if a < 8 then a + 9 else a ^^^ 10
  let a := if a < 9 then a + 10 else a ^^^ 11
  let a := if a < 10 then a + 11 else a ^^^ 12
  let a := if a < 11 then a + 12 else a ^^^ 13
  let a := if a < 12 then a + 13 else a ^^^ 14
  let a := if a < 13 then a + 14 else a ^^^ 15
  let a := if a < 14 then a + 15 else a ^^^ 16
  if (← loadU64 input) == a then return a
  SolanaM.fail missing

def manyWaysEntry (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input
  let at_ ← manyWays input 7 n
  storeU64 input 16 at_

end LeanSVM.Verify.MeaningLoopTest
