import Fix
import LeanSVM.Compiler.CertDump
open Lean
#eval show CoreM Unit from do
  match LeanSVM.Compiler.LowerExtract.extractForLower (← getEnv) `Spike.entry with
  | .error e => IO.println s!"err {e}"
  | .ok (m, _) => IO.println (reprStr (m.decls.map (·.name)))
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← getEnv) `Spike.entry with
  | .error e => IO.println s!"err {reprStr e}"
  | .ok res => IO.println s!"certified {res.elfBytes.size} bytes"
