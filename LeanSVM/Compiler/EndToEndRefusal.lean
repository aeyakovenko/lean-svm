/-
  LeanSVM.Compiler.EndToEndRefusal (#173):
  a source run that reaches a refused syscall (a failing CPI, a null slice, a failing
  address derivation) has no successful machine run. One theorem through the three layers,
  for every certified program.
-/
import LeanSVM.Compiler.StrictElfDischargeCursor
import LeanSVM.Compiler.OptimizeEndToEnd
import LeanSVM.Compiler.ProgramRefusal

set_option autoImplicit false

namespace LeanSVM.Compiler.EndToEndRefusal

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerReachEndToEnd LeanSVM.Compiler.LowerReachSafety LeanSVM.Compiler.LowerRefusal
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.OptimizeProofs
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.StrictElfDischargeCursor
open LeanSVM.Compiler.CertifiedEmission LeanSVM.Compiler.LowerCursorDisplaced LeanSVM.Compiler.LowerProgramReplay

/-- A refused IR run has no successful machine run, whatever the lowering check. -/
theorem noMachineHalts_of_irRefused (c : FullCursorReplayCertificate) {x : Input}
    (ha : RuntimeAdmissibility c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x)
    (hraw : ∃ fuel, ProgramRefinement.runIRProg c.lowerReplay.target solanaSyscallSem fuel x.ptr x.initMem
      x.initStackSp x.rodataBase x.hostState = .refused) :
    ∀ z, ¬ MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z := by
  obtain ⟨fuel, hraw⟩ := hraw
  have hopt := validateOptProgram_endings solanaSyscallSem solanaSyscallSem_memsetSpec
    _ _ _ (c.hOptLink ▸ c.optReplay.validate)
  obtain ⟨fuel', hrun⟩ := hopt.1 fuel _ _ _ _ _ .refused (by simp) hraw
  have hm := validateMachineProgram_refused c.optReplay.optProg c.machineReplay.entryReplay.fc
    (c.machineReplay.helperReplays.map (·.fc)) x
    (c.hMachLink ▸ c.machineReplay.validateMachineProgram) (machineAdmissible_of_runtime ha)
    ⟨fuel', hrun⟩
  intro z hz
  refine hm z ?_
  rwa [show certifiedInsns c.optReplay.optProg c.machineReplay.entryReplay.fc
    (c.machineReplay.helperReplays.map (·.fc)) = c.machineReplay.whole from
      (c.hMachLink ▸ c.machineReplay.hWhole).symm]

/-- **A refusing source run has no successful machine run.** The premises are those of
    `machineHalts_of_admissible`, with the source run replaced by one that reaches a refused
    syscall, and one decidable check of the certificate. -/
theorem noMachineHalts_of_sourceRefuses (c : FullCursorReplayCertificate) {x : Input}
    (ha : RuntimeAdmissibility c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x)
    (hObs : CursorObligationsCert c.lowerReplay.regFacts.cert
      (lowerPrivate c.lowerReplay.ctx) c.lowerReplay.ctx (abiObservationInput x))
    (hext : checkExternNodes c.lowerReplay.ctx = true)
    (href : SourceRefuses c.lowerReplay.monoProg c.lowerReplay.rodata (abiObservationInput x)) :
    ∀ z, ¬ MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z :=
  noMachineHalts_of_irRefused c ha (c.lowerReplay.cursor_refuses_checked (lowerPrivate c.lowerReplay.ctx)
    (abiObservationInput x) hObs.scratch hObs.access hObs.frontier hObs.clock hext href)

end LeanSVM.Compiler.EndToEndRefusal

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.EndToEndRefusal."
