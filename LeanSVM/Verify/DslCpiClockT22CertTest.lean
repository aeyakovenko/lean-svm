import LeanSVM.Verify.DslCpiClockT22Test
import LeanSVM.Compiler.CertifyDriver

/-!
# LeanSVM.Verify.DslCpiClockT22CertTest

Dedicated strict 0-heap certification leaf for Issue #128 Items #3 & #15
(`withdrawClockT22Entry` and `withdrawPdaClockT22Entry`). Kept separate from
`DslCpiClockT22Test` so proof iteration never re-runs `compileEntrypointCertifiedStrict`.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.DslCpiClockT22CertTest

open LeanSVM.Verify.DslCpiClockT22Test

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for nm in [``withdrawClockT22Entry, ``withdrawPdaClockT22Entry] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict env nm with
    | .ok res =>
      if !res.lowerValid then
        throwError "compileEntrypointCertifiedStrict lowerValid=false for {nm}"
      if res.heapBytes != 0 then
        throwError "compileEntrypointCertifiedStrict allocated {res.heapBytes}B heap for {nm}"
      IO.println s!"[STRICT-CERT OK] {nm}: heap={res.heapBytes}B lowerValid={res.lowerValid}"
    | .error err =>
      throwError "compileEntrypointCertifiedStrict failed for {nm}: {err}"

end LeanSVM.Verify.DslCpiClockT22CertTest
