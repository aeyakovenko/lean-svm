import LeanSVM.Verify.DslIdTableTest
import LeanSVM.Compiler.CertifyDriver

/-!
# LeanSVM.Verify.DslPrimitivesCertTest

Dedicated strict 0-heap sBPF v3 certification leaf for `dslPrimitivesEntry`, exercising
`IdTable` (`idContains`, `idIndex`, `idSubset`, `idNoDup`, `idCopyFromIxExec`, `lean-svm#145`)
and `DslArithU128` (`Scalar.mulHi`, `Scalar.divU128`, `Scalar.scaleE6`, `lean-svm#146`).
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslPrimitivesCertTest

open LeanSVM.Verify.DslIdTableTest

private def checkStrict (nm : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let env ← Lean.getEnv
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
  | .ok res =>
    if !res.lowerValid then
      throwError "compileEntrypointCertifiedStrict lowerValid=false for {nm}"
    if res.heapBytes != 0 then
      throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for {nm}"
    IO.println s!"[STRICT-CERT OK] {nm}: heap={res.heapBytes}B lowerValid={res.lowerValid}"
  | .error err =>
    throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

#eval checkStrict ``dslPrimitivesEntry
#eval checkStrict ``scaleU128SatEntry
#eval checkStrict ``idCopyFromIxEntry

end LeanSVM.Verify.DslPrimitivesCertTest
