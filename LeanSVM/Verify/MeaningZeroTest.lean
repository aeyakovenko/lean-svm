import LeanSVM.Compiler.MeaningZero
import Lean.Elab.Tactic

/-!
`closeBySubst`: an equation that holds by a word that a fact gives, once the `if` in the fact is taken (lean-svm#173).
-/

set_option autoImplicit false

open Lean Elab Tactic Meta LeanSVM.Meaning

elab "by_zero" : tactic => do
  unless ← closeBySubst (← getMainGoal) do throwError "by_zero: open"

/-- Fails where `closeBySubst` closes the equation. -/
elab "by_zero_stays_open " t:term : tactic => withMainContext do
  let type ← Tactic.elabTerm t none
  let m ← mkFreshExprSyntheticOpaqueMVar type
  if ← closeBySubst m.mvarId! then throwError "closed: {type}"

-- `0 - a = 0`, as the stops of a long function had it.
example (F : UInt64 → UInt64) (v a b : UInt64) (h : (if v >>> 8 &&& 255 = 1 then b else 0) - a = 0)
    (no : ¬v >>> 8 &&& 255 = 1) : F (0 - a + b) = F b := by
  by_zero

-- The condition holds: `x - a = 0` gives `x = a`.
example (F : UInt64 → UInt64) (c a x y : UInt64) (h : (if c = 1 then x else y) - a = 0) (yes : c = 1) :
    F (a + y) = F (x + y) := by
  by_zero

-- One word is given by another one.
example (F : UInt64 → UInt64) (a b c : UInt64) (h : a - b = 0) (h' : b - c = 0) : F a = F c := by
  by_zero

-- Without the fact about the condition, and without the fact itself, the equation stays open.
set_option linter.unusedVariables false in
example (F : UInt64 → UInt64) (v a b : UInt64) (h : (if v >>> 8 &&& 255 = 1 then b else 0) - a = 0) : True := by
  by_zero_stays_open F (0 - a + b) = F b
  trivial

set_option linter.unusedVariables false in
example (F : UInt64 → UInt64) (v a b : UInt64) (no : ¬v >>> 8 &&& 255 = 1) : True := by
  by_zero_stays_open F (0 - a + b) = F b
  trivial
