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

theorem all_drop_step {α : Type} {p : α → Bool} {l : List α} (k n : Nat)
    (h : ((l.drop k).take n).all p = true) (t : (l.drop (k + n)).all p = true) : (l.drop k).all p = true := by
  rw [← List.take_append_drop n (l.drop k), List.drop_drop]
  exact all_append_true h t

theorem all_take_one {α : Type} [Inhabited α] {p : α → Bool} {l : List α} (i : Nat) (hi : i < l.length)
    (h : p l[i]! = true) : ((l.drop i).take 1).all p = true := by
  rw [List.drop_eq_getElem_cons hi]
  rw [getElem!_pos l i hi] at h
  simp only [List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil, h, Bool.and_self]

theorem filterMap_drop_step {α β : Type} {f : α → Option β} {l : List α} {a b : List β} (k n : Nat)
    (h : ((l.drop k).take n).filterMap f = a) (t : (l.drop (k + n)).filterMap f = b) :
    (l.drop k).filterMap f = a ++ b := by
  rw [← List.take_append_drop n (l.drop k), List.drop_drop, List.filterMap_append, h, t]

theorem filterMap_take_one {α β : Type} [Inhabited α] {f : α → Option β} {l : List α} (i : Nat)
    (hi : i < l.length) : ((l.drop i).take 1).filterMap f = (f l[i]!).toList := by
  rw [List.drop_eq_getElem_cons hi, getElem!_pos l i hi]
  rw [List.take_succ_cons, List.take_zero, List.filterMap_cons, List.filterMap_nil]
  cases f l[i]
  all_goals rfl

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

/-! ## The whole program from the slices the functions were checked against

`checkFrameCode` compares each function's code with its slice of `whole`. The slices are contiguous and end at the
end of `whole`, so nothing has to be generated or compared a second time. -/

open MachineReplayFast MachineReplayWalk in
theorem codeL_of_checkFrameCode {s : FuncCertSpec} {whole : Array SBPF.Insn} {offset size : Nat}
    (h : checkFrameCode s whole offset size = true) : s.codeL = codeAt whole offset size :=
  Array.toList_inj.mp (of_decide_eq_true h)

open MachineReplayFast MachineReplayWalk in
theorem drop_of_slice {s : FuncCertSpec} {whole : Array SBPF.Insn} {offset size : Nat} {rest : List SBPF.Insn}
    (h : s.codeL = codeAt whole offset size) (t : whole.toList.drop (offset + size) = rest) :
    whole.toList.drop offset = s.codeL.toList ++ rest := by
  subst t
  rw [h, ← List.drop_drop]
  exact (List.take_append_drop _ _).symm

open MachineReplayFast CertifiedEmission in
private theorem foldl_codeL_toList (hs : List FuncCertSpec) : ∀ a : Array SBPF.Insn,
    (hs.foldl (fun acc s => acc ++ s.codeL) a).toList = a.toList ++ (hs.map (·.codeL.toList)).flatten := by
  induction hs with
  | nil => intro a; simp
  | cons s rest ih => intro a; simp [ih, List.append_assoc]

open MachineReplayFast CertifiedEmission in
/-- The emitted program is the code of the entry, then of each helper, with nothing after. -/
theorem certifiedInsns_of_slices {prog : Program} {whole : Array SBPF.Insn} (e : FuncCertSpec)
    (hs : List FuncCertSpec) (hE : e.func = prog.entry) (hH : hs.map (·.func) = prog.helpers.toList)
    (h : whole.toList.drop 0 = e.codeL.toList ++ (hs.map (·.codeL.toList)).flatten) :
    whole = certifiedInsns prog e.toFuncCert (hs.map (·.toFuncCert)) :=
  certifiedInsns_of_codeL e hs hE hH ((List.drop_zero.symm.trans h).trans (foldl_codeL_toList hs _).symm)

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
