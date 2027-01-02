import LeanSVM.Compiler.LowerValue

/-! A jump into a step slot with a `()` success value (lean-svm#244): the tag and the error register of the slot
must agree with the value that is passed. -/

namespace LeanSVM.Compiler.LowerJoinUnitStepTest
open LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerValue
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerRegFacts

private def ok : VarMap := [(0, .ctorTag 0 [.ctorTag 0 [], .erased])]
private def error : VarMap := [(0, .ctorTag 1 [.reg 2, .erased])]
private def slot : VarRep := .joinedStruct 1 .unitAny 2

example : reuseAtom [.eqImm 1 0] ok (.var 0) slot = true := by decide
example : reuseAtom [.eqImm 1 1] error (.var 0) slot = true := by decide
-- `ok` with the error tag or an unknown tag, and `error` with the ok tag or an unknown tag
example : reuseAtom [.eqImm 1 1] ok (.var 0) slot = false := by decide
example : reuseAtom [] ok (.var 0) slot = false := by decide
example : reuseAtom [.eqImm 1 0] error (.var 0) slot = false := by decide
example : reuseAtom [] error (.var 0) slot = false := by decide
-- the error is in another register
example : reuseAtom [.eqImm 1 1] error (.var 0) (.joinedStruct 1 .unitAny 3) = false := by decide

end LeanSVM.Compiler.LowerJoinUnitStepTest
