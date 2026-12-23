import LeanSVM.Svm.CheckerPdaFixtures.Impl
import LeanSVM.Verify.DslPdaFind
import LeanSVM.Verify.DslPdaGivenBump

/-!
# LeanSVM.Svm.CheckerPdaNegFixtures.Audit

Negative fixture: what a program must not use. The modules `DslPdaFind`, `DslPdaExtSpec`, `DslPdaExtCore` and
`DslPdaGivenBump` are not on the audited declaration surface, so the audit check must reject each definition here.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerPdaNegFixtures.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Svm.CheckerPdaFixtures.Impl

/-- The address search without its bounds check. -/
def usesUncheckedSearch (p : Query.Cursor (Fin 3)) (s : SvmState) : Prop :=
  ∃ t, voteRecord.toPdaSeeds.findUnchecked p 0 s = .ok 0 t

/-- The seed table without its bounds check. -/
def usesUncheckedTable (p : Query.Cursor (Fin 3)) (s : SvmState) : Prop :=
  ∃ t, voteRecord.toPdaSeeds.writeTable p id 0 s = .ok 0 t

/-- A bump read without its bounds check. -/
def usesUncheckedBump (p : Query.Cursor (Fin 3)) (s : SvmState) : Prop :=
  ∃ t, (PdaBump.field 1 8).read p s = .ok 0 t

/-- A check with any bump, and no condition on the account that holds it. -/
def usesGivenBump (x : Query.Inputs (Fin 3)) : Prop :=
  (voteRecord.withBump (.field 1 8)).gate.matchesPda x = true

/-- `withBump` itself, without the gate. -/
def usesWithBump (x : Query.Inputs (Fin 3)) : Prop :=
  (voteRecord.withBump (.field 1 8)).expected.get x = x.key 1

end LeanSVM.Svm.CheckerPdaNegFixtures.Audit
