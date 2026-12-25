import LeanSVM.Compiler.RuntimeFrameSafety
set_option autoImplicit false
open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.RuntimeFrameSafety LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.ExecutionContract

/-- Every state the certified program reaches is at a depth the layout allows, with `r10` to match. -/
theorem reach_frame_bound {cert p ec hs x f fc d saved loc ir env}
    (hLay : checkFrameLayout cert p = true) (hr : Reach p ec hs x f fc d saved loc ir env) :
    d ≤ cert.maxDepth ∧ ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d :=
  ⟨reach_depth_bound hLay hr, reach_stackPtr hr⟩
#print axioms reach_frame_bound
