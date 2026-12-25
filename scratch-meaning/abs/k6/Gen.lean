import Fix
import LeanSVM.Compiler.CertDump
open Lean
#eval show CoreM Unit from do
  match LeanSVM.Compiler.LowerExtract.extractForLower (← getEnv) `Spike.entry with
  | .error e => IO.println s!"err {e}"
  | .ok (m, _) =>
    let dir := (← IO.currentDir) / "scratch-meaning" / "abs" / "k6"
    let names := m.decls.mapIdx (fun i _ => s!"d{i}")
    let defs := m.decls.mapIdx (fun i d => s!"def d{i} : MonoDecl :=\n{reprStr d}\n\n")
    IO.FS.writeFile (dir / "Prog.lean") <|
      "import LeanSVM.Compiler.Meaning\nset_option autoImplicit false\n\
       open LeanSVM.Compiler.LowerSource\n\n" ++ String.join defs ++
      s!"def prog : MonoProgram := ⟨`{m.entry}, [{", ".intercalate names}]⟩\n"
