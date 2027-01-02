import LeanSVM.Compiler.MeaningOrder

/-!
The order facts of `svm_same` (lean-svm#173) on small goals.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.MeaningOrderTest
open Lean Meta Elab Tactic LeanSVM.Compiler.Meaning

/-- Closes the goal where the order of words that the hypotheses state cannot be. -/
elab "order_close" : tactic => withMainContext do
  let some wrong ← orderWrong? | throwError "no contradiction"
  let g ← getMainGoal
  g.assign (← mkFalseElim (← g.getType) wrong)

-- the smaller of the smaller: v124 ≤ v114 ≤ v107, and not v124 < v107
example (a b c m n : UInt64) (hm : (if a ≤ b then a else b) = m) (hn : (if c ≤ m then c else m) = n)
    (h : ¬n < b) (ne : ¬n = b) : False := by order_close

-- the larger of two words
example (a b m : UInt64) (hm : (if a ≤ b then b else a) = m) (h : m < a) : False := by order_close

-- both picked by `<`
example (a b m : UInt64) (hm : (if a < b then a else b) = m) (h : b < m) : False := by order_close
example (a b m : UInt64) (hm : (if a < b then b else a) = m) (h : m < b) : False := by order_close

-- two numbers that differ
example (x y z : UInt64) (h0 : x = 0) (h1 : y = 1) (hx : z = x) (hy : z = y) : False := by order_close

-- two words that differ and are at most each other
example (x y z : UInt64) (h1 : x ≤ z) (h2 : z ≤ y) (h3 : y ≤ x) (ne : ¬x = y) : False := by order_close

-- not where the words can differ
example (a b m : UInt64) (_hm : (if a ≤ b then a else b) = m) (_h : ¬m < b) (_ne : ¬m = a) : True := by
  fail_if_success (exfalso; order_close)
  trivial

-- not where an `if` picks neither the smaller nor the larger
example (a b m : UInt64) (_hm : (if a ≤ b then 0 else b) = m) (_h : a < m) (_k : b ≤ a) : True := by
  fail_if_success (exfalso; order_close)
  trivial

/-- Closes the goal where one fact cannot be with its `if`s decided. -/
elab "arms_close" : tactic => withMainContext do
  let some wrong ← armsWrong? | throwError "no contradiction"
  let g ← getMainGoal
  g.assign (← mkFalseElim (← g.getType) wrong)

-- a fact with a sum with 0 in one arm, against another fact in the other
example (c d : Prop) [Decidable c] [Decidable d] (a b v : UInt64) (hv : (if c then 0 else b) = v)
    (h : a ≤ a + b) (k : ¬a ≤ a + (if d then 0 else v)) : False := by arms_close

-- not where an arm can be
example (c : Prop) [Decidable c] (a b v : UInt64) (_hv : (if c then 0 else b) = v) (_k : ¬a ≤ a + v) : True := by
  fail_if_success (exfalso; arms_close)
  trivial

end LeanSVM.Verify.MeaningOrderTest
