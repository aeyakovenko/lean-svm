/-
  `calls_clear` (`lean-svm#173`): the one proof a certificate writes for a program that calls other programs. It
  takes its lemmas from the tag `@[calls_clear_lemma]`, so a new form of call adds a lemma and changes no generated text.
-/
import LeanSVM.Verify.CpiSafeAttr
import Lean.Elab.Tactic.SolveByElim

/-- Prove that an entry runs the same under the guarded call handler (`CpiSafe.RunsSameGuarded`), from the lemmas
tagged `@[calls_clear_lemma]`. -/
syntax "calls_clear" : tactic

macro_rules
  | `(tactic| calls_clear) => do
    -- The name of the attribute must not get a macro scope.
    let tag := Lean.mkIdent `calls_clear_lemma
    `(tactic| first
      -- Reducible: a lemma about another program's entry must fail to fit, not be unfolded until the time limit.
      | (solve_by_elim (transparency := .reducible) (maxDepth := 30) using $tag:ident)
      | fail "certify: a call to another program is not shown to read only memory the program may show. \
          Tag a lemma about this call with @[calls_clear_lemma]. The goal left:")
