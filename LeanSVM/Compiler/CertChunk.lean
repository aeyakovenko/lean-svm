/-
  LeanSVM.Compiler.CertChunk (`lean-svm#173`): joins the per-chunk theorems of a generated
  certificate into the statements the whole-program soundness theorems ask for.
-/
import LeanSVM.Compiler.LowerProgramReplay
import Lean.Elab.Tactic.Basic

set_option autoImplicit false

deriving instance Repr for LeanSVM.Compiler.LowerHelperABI.Sig

namespace LeanSVM.Compiler.CertChunk

open LowerCertificate LowerProgramReplay

theorem all_append_true {α : Type} {p : α → Bool} {a b : List α}
    (ha : a.all p = true) (hb : b.all p = true) : (a ++ b).all p = true := by
  simp only [List.all_append, ha, hb, Bool.and_self]

/-- Byte arrays are equal when their lists are. The kernel compares the lists in one pass;
    its comparison of arrays indexes a list for each element. -/
theorem byteArray_eq_of_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨b⟩⟩ := b
  cases h
  rfl

/-- A predicate that holds on every node holds on the nodes of each function. -/
theorem funcNodes_all {cert : LowerCert} {p : LowerNode → Bool} {label? : Option String}
    (h : cert.nodes.toList.all p = true) : (funcNodes cert label?).all p = true := by
  rw [List.all_eq_true] at h ⊢
  intro n hn
  exact h n (List.mem_filter.mp hn).1

/-- Closes `a = b` by `Eq.refl a` and leaves the comparison to the kernel: the elaborator's
    own comparison of long computed values runs out of recursion depth first. -/
elab "kernel_rfl" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let some (_, lhs, _) := (← Lean.instantiateMVars (← goal.getType)).eq?
    | throwError "kernel_rfl: the goal is not an equation"
  goal.assign (← Lean.Meta.mkEqRefl lhs)

end LeanSVM.Compiler.CertChunk

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertChunk."
