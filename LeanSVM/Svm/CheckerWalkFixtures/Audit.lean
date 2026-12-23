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

/-- The item of every record in use was passed, exactly once, and nothing else. -/
def Collect.OnceEach : Prop := ∀ d : Collect, d.ok →
  (d.items.map (·.key)).Nodup ∧ d.items.length = d.book.before.items.length ∧
  ∀ key ∈ d.book.before.items, key ∈ d.items.map (·.key)
/-- The amount of each passed item becomes 0; its id stays. -/
def Collect.Emptied : Prop := ∀ d : Collect, d.ok → ∀ item ∈ d.items, item.after = { item.before with amount := 0 }

/-! For each promise a call that succeeds. -/

def Collect.OnceEachNV : Prop := ∃ d : Collect, d.ok ∧ d.book.before.items ≠ []
def Collect.EmptiedNV : Prop := ∃ d : Collect, d.ok ∧ ∃ item ∈ d.items, item.before.amount ≠ 0

def AllPromises : Prop :=
  Collect.OnceEach ∧ Collect.OnceEachNV ∧ Collect.Emptied ∧ Collect.EmptiedNV

end LeanSVM.Svm.CheckerWalkFixtures.Audit
