import LeanSVM.Svm.CheckerPromiseFixtures.Program
import LeanSVM.Verify.PromiseSyntax

/-!
# LeanSVM.Svm.CheckerArgumentsNegFixtures.Audit

Refused: a promise that reads `d.ix` at a literal offset when its call declares `arguments`. The opcode and the field
by its name are allowed.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.CheckerArgumentsNegFixtures.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Svm.CheckerPromiseFixtures

arguments PayArgs where
  amount : u64
  price : u64[2] @ 10

svm_call Pay accounts Impl.Pay arguments PayArgs entry Program.entry opcode 1

def Start : Prop := ∀ d : Pay, byteArrayReadU64 d.ix 1 ≠ 0
def Element : Prop := ∀ d : Pay,
  let x := d.ix
  byteArrayReadU64 x 18 ≠ 0
def Inside : Prop := ∀ d : Pay, byteArrayRead d.ix 3 ≠ 0
def Outside : Prop := ∀ d : Pay, byteArrayRead d.ix 40 ≠ 0
def Allowed : Prop := ∀ d : Pay, d.amount ≠ 0 → d.price 1 ≠ 0 → d.DataComplete → byteArrayRead d.ix 0 = 1

def AllPromises : Prop := Start ∧ Element ∧ Inside ∧ Outside ∧ Allowed

end LeanSVM.Svm.CheckerArgumentsNegFixtures.Audit
