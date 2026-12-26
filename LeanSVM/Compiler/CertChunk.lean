/-
  LeanSVM.Compiler.CertChunk (`lean-svm#173`): joins the per-chunk theorems of a generated
  certificate into the statements the whole-program soundness theorems ask for.
-/
import LeanSVM.Compiler.LowerProgramReplay
import LeanSVM.Compiler.MachineReplayWalk
import Lean.Elab.Tactic.Basic

set_option autoImplicit false

deriving instance Repr for LeanSVM.Compiler.LowerHelperABI.Sig

namespace LeanSVM.Compiler.CertChunk

open LowerCertificate LowerProgramReplay

theorem all_append_true {α : Type} {p : α → Bool} {a b : List α}
    (ha : a.all p = true) (hb : b.all p = true) : (a ++ b).all p = true := by
  simp only [List.all_append, ha, hb, Bool.and_self]

/-- Byte arrays are equal when their lists are. The kernel compares the lists in one pass.
    Its comparison of arrays indexes a list for each element. -/
theorem byteArray_eq_of_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b := by
  obtain ⟨⟨a⟩⟩ := a
  obtain ⟨⟨b⟩⟩ := b
  cases h
  rfl

/-- One step along a list written as a chain of definitions: no theorem walks the whole. -/
theorem all_of_split {α : Type} {p : α → Bool} {l a b : List α} (h : l = a ++ b)
    (ha : a.all p = true) (hb : b.all p = true) : l.all p = true :=
  h ▸ all_append_true ha hb

/-- A predicate that holds on every node holds on the nodes of each function. -/
theorem funcNodes_all {cert : LowerCert} {p : LowerNode → Bool} {label? : Option String}
    (h : cert.nodes.toList.all p = true) : (funcNodes cert label?).all p = true := by
  rw [List.all_eq_true] at h ⊢
  intro n hn
  exact h n (List.mem_filter.mp hn).1

open MachineReplayFast CertifiedEmission in
/-- The emitted program from the list-based code of each function, compared as lists. -/
theorem certifiedInsns_of_codeL {prog : Program} {whole : Array SBPF.Insn} (e : FuncCertSpec)
    (hs : List FuncCertSpec) (hE : e.func = prog.entry) (hH : hs.map (·.func) = prog.helpers.toList)
    (h : whole.toList = (hs.foldl (fun acc s => acc ++ s.codeL) e.codeL).toList) :
    whole = certifiedInsns prog e.toFuncCert (hs.map (·.toFuncCert)) := by
  unfold certifiedInsns
  rw [← hH, ← hE, List.zip_map', List.foldl_map]
  refine (Array.toList_inj.mp h).trans ?_
  congr 1
  · funext acc s
    exact congrArg (acc ++ ·) s.code_eq_codeL.symm
  · exact e.code_eq_codeL.symm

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
