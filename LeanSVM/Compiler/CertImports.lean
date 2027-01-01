/-
  LeanSVM.Compiler.CertImports: everything of this library that a generated certificate or read-back
  imports. The `lean-svm` executable needs this module (`lakefile.toml`), so `lake build lean-svm` builds
  them all, fresh. The check below fails when `CertKernel.everyImport` lists a module that is missing here,
  and `certify` refuses to write an import that `everyImport` does not list.
-/
import LeanSVM.Compiler.CertKernel
import LeanSVM.Compiler.MeaningTcb
import LeanSVM.Compiler.MeaningSegment
import LeanSVM.Compiler.ReturnDataDischarge
import LeanSVM.Svm.ElfStepBridge
import LeanSVM.Verify.CpiSafeTactic
import LeanSVM.Compiler.StrictElfDischargeCursor
import LeanSVM.Compiler.CertChunk
import LeanSVM.Compiler.MachineReplayFast
import LeanSVM.Compiler.DataLenBoundsCertify
import LeanSVM.Compiler.FramePlaced
import LeanSVM.SBPF.UniqueLabels
import LeanSVM.Compiler.CellCheck

open Lean Elab Command in
run_cmd do
  let built := (← getEnv).header.moduleNames.map toString
  for m in LeanSVM.Compiler.CertKernel.everyImport do
    unless built.contains m do
      throwError "a certificate imports {m}: add it to the imports of LeanSVM/Compiler/CertImports.lean"
