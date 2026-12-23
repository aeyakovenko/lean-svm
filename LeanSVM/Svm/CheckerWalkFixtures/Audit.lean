import LeanSVM.Svm.CheckerWalkFixtures.Program
import LeanSVM.Verify.PromiseSyntax

/-!
# LeanSVM.Svm.CheckerWalkFixtures.Audit

Promises about a list of accounts, in the words of `PromiseWords`.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerWalkFixtures.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Svm.CheckerWalkFixtures.Impl

svm_call Collect accounts Impl.Collect entry Program.entry opcode 0 records book : Book passed items : Item

/-- The items passed are exactly the ones in the book: the same keys, each as often. -/
def Collect.ExactlyTheBooks : Prop := ∀ d : Collect, d.ok → (d.items.map (·.key)).Perm d.book.before.items
/-- The amount of each passed item becomes 0; its id stays. -/
def Collect.Emptied : Prop := ∀ d : Collect, d.ok → ∀ item ∈ d.items, item.after = { item.before with amount := 0 }

/-! For each promise a call that succeeds. -/

def Collect.ExactlyTheBooksNV : Prop := ∃ d : Collect, d.ok ∧ d.book.before.items ≠ []
def Collect.EmptiedNV : Prop := ∃ d : Collect, d.ok ∧ ∃ item ∈ d.items, item.before.amount ≠ 0

def AllPromises : Prop :=
  Collect.ExactlyTheBooks ∧ Collect.ExactlyTheBooksNV ∧ Collect.Emptied ∧ Collect.EmptiedNV

end LeanSVM.Svm.CheckerWalkFixtures.Audit
