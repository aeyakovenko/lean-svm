/-
  LeanSVM.Compiler.FramePlaced (`lean-svm#173`): where a function's code and labels are, with nothing to
  compute.

  `checkFramePlaced` compares the code cut out of the whole program with the program itself, and searches the
  program for every label of that code. The first holds by the definition of the cut; the second holds when no
  label occurs twice, which the certificate proves once for the whole program.
-/
import LeanSVM.Compiler.MachineReplayWalk
import LeanSVM.SBPF.AssembleBridge
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.MachineReplayWalk

open LeanSVM.SBPF LeanSVM.SBPF.AssembleBridge LeanSVM.Compiler.Proofs LeanSVM.Compiler.ProgramEndToEnd

private theorem mem_labelNames_of_getElem {name : String} :
    ∀ (code : List Insn) (k : Nat), code[k]? = some (.label name) → name ∈ labelNames code
  | [], _, h => by simp at h
  | insn :: rest, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self
  | insn :: rest, k + 1, h => by
    have ih := mem_labelNames_of_getElem rest k (by simpa using h)
    cases insn
    case label other => exact List.mem_cons_of_mem _ ih
    all_goals exact ih

private theorem findLabelList_of_unique {name : String} :
    ∀ (code : List Insn) (k : Nat), uniqueLabels (labelNames code) = true →
      code[k]? = some (.label name) → findLabelList name code = some k
  | [], _, _, h => by simp at h
  | insn :: rest, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [findLabelList]
  | insn :: rest, k + 1, hu, h => by
    have hr : rest[k]? = some (.label name) := by simpa using h
    cases insn
    case label other =>
      simp only [labelNames, uniqueLabels, Bool.and_eq_true, Bool.not_eq_true'] at hu
      have hne : (other == name) = false := by
        cases he : other == name
        · rfl
        · have hm := mem_labelNames_of_getElem rest k hr
          rw [← beq_iff_eq.mp he] at hm
          have := List.contains_iff_mem.mpr hm
          rw [hu.1] at this
          exact absurd this Bool.false_ne_true
      simp [findLabelList, hne, findLabelList_of_unique rest k hu.2 hr]
    all_goals
      simp [findLabelList, findLabelList_of_unique rest k (by simpa only [labelNames] using hu) hr]

/-- The code cut out of a program is where it was cut, and with no label twice each of its labels resolves
    there. -/
theorem checkFramePlaced_of_unique (whole : Array Insn) (offset size : Nat)
    (h : uniqueLabels (labelNames whole.toList) = true) : checkFramePlaced whole offset size = true := by
  have hget : ∀ i < (codeAt whole offset size).size,
      (codeAt whole offset size)[i]? = whole[offset + i]? := by
    intro i hi
    have hs : i < size := by
      simp only [codeAt, List.size_toArray, List.length_take] at hi
      omega
    simp only [codeAt, List.getElem?_toArray, List.getElem?_take_of_lt hs, List.getElem?_drop,
      Array.getElem?_toList]
  unfold checkFramePlaced
  simp only [View.fast_eq, View.ofArray, Bool.and_eq_true, checkPlacedWith, checkLabelsWith,
    List.all_eq_true, List.mem_range]
  refine ⟨fun i hi => decide_eq_true (hget i hi).symm, fun i hi => ?_⟩
  split
  · next name hl =>
    refine decide_eq_true ?_
    rw [hget i hi] at hl
    exact findLabelList_of_unique _ _ h (by rwa [Array.getElem?_toList])
  · rfl

/-- With no label twice, a label is found where it stands. Running the search in the kernel nests once per
    instruction before it, which is too deep for a long program. -/
theorem findLabelIdx_of_unique (whole : Array Insn) (name : String) (offset : Nat)
    (h : uniqueLabels (labelNames whole.toList) = true) (at_ : whole[offset]? = some (.label name)) :
    findLabelIdx whole name = some offset :=
  findLabelList_of_unique _ _ h (by rwa [Array.getElem?_toList])

end LeanSVM.Compiler.MachineReplayWalk

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.MachineReplayWalk.checkFramePlaced_of_unique"
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.MachineReplayWalk.findLabelIdx_of_unique"
