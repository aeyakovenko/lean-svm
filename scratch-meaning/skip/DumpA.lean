import A
import LeanSVM.Compiler.CertDump
open Lean
#eval show CoreM Unit from do
  match LeanSVM.Compiler.LowerExtract.extractForLower (← getEnv) `SkipA.entry with
  | .error e => IO.println s!"err {e}"
  | .ok (m, _) =>
    IO.println (reprStr (m.decls.map (·.name)))
    for d in m.decls do
      if d.name == `SkipA.entry then IO.println (reprStr d)
