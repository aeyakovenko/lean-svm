import LeanSVM.Compiler.LowerABIOrdinary

/-! A step join whose tag test the compiler dropped (lean-svm#244): only the ok arm is replayed, and only under the
fact that the tag is 0. -/

namespace LeanSVM.Compiler.LowerTagZeroStepTest
open LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerControl LeanSVM.Compiler.LowerRegFacts
open LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerABIEndToEnd.OrdinaryLift.Control (checkTagZeroStepCases)

private def okArm : MonoCode := .ret 1
private def code : MonoCode := .cases 0 [(0, [1, 2], okArm), (1, [3, 4], .ret 3)] none
private def blocks : Array Block :=
  #[{ id := 0, params := #[1, 2], term := .jmp 1 #[] }, { id := 1, term := .ret 2 }]
private def n0 : LowerNode := mkNode 0 code 0 0 [(0, .joinedStep 1 2)] [] [1] .control
private def ctx : LowerCtx :=
  mkCtx code #[n0, mkNode 1 okArm 1 0 [(1, .reg 2), (2, .erased)] [] [] .ret] blocks

example : checkTagZeroStepCases [.eqImm 1 0] ctx n0 = true := by decide
-- the tag unknown, not 0, or the fact about another register
example : checkTagZeroStepCases [] ctx n0 = false := by decide
example : checkTagZeroStepCases [.eqImm 1 1] ctx n0 = false := by decide
example : checkTagZeroStepCases [.neZero 1] ctx n0 = false := by decide
example : checkTagZeroStepCases [.eqImm 2 0] ctx n0 = false := by decide

end LeanSVM.Compiler.LowerTagZeroStepTest
