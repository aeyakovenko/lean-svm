/-
  LeanSVM.Compiler.CertKernel (`lean-svm#173`): driver of `lean-svm certify .. --kernel-proof`.

  Generates the `CertDump` certificate plus a front-end discharge section into a per-invocation
  directory `.lake/build/cert-cache/<sha256 of the .so>/<entry>_<pid>/`, compiles it with `lake env
  lean`, and accepts it only if the premise-free theorem `chainRefines_so` elaborates with the three
  standard axioms. `chainRefines_so` is stated about a literal of the supplied `.so` bytes, so the
  kernel (not this driver) rejects a `.so` that differs from the certified image.

  Supported class (anything else fails closed): no stack allocation, and source code that
  `svm_safe_exec` and `svm_never_err0` close without loop lemmas. Syscalls are limited to what
  `checkReturnDataArgs` (only `sol_set_return_data`) or `checkSha256Args` (only `sol_sha256`)
  accepts, so one program cannot use both.
-/
import LeanSVM.Compiler.CertDump
import LeanSVM.Compiler.ReturnDataDischarge

set_option autoImplicit false

namespace LeanSVM.Compiler.CertKernel

open Lean LeanSVM LeanSVM.Compiler LowerSource

/-- Printed by the generated module only after its axiom check succeeds. -/
def okMarker : String := "LSVM_KERNEL_PROOF_OK"

/-- `okMarker` bound to the requested entrypoint and image, so no other run's output matches. -/
def boundMarker (entry sha : String) : String :=
  s!"{okMarker} entry={entry} sha256={sha} axioms="

/-- Directory name of one invocation: the sanitized entrypoint and the process id. -/
private def runDirName (entry : String) (pid : UInt32) : String :=
  let safe := entry.toList.map fun c => if c.isAlphanum || c == '_' || c == '.' then c else '_'
  s!"{String.ofList (safe.take 80)}_{pid}"

private def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.mainModule

/-- Definitions the tactics may unfold: `entry` and, transitively, the definitions it uses that
    live in its own module or outside the toolchain and `LeanSVM`. -/
partial def userDefs (env : Environment) (entry : Name) : List Name :=
  let home := moduleOf env entry
  let wanted (n : Name) : Bool :=
    let m := moduleOf env n
    !n.isInternalDetail && (m == home || !([`Init, `Std, `Lean, `LeanSVM].contains m.getRoot))
  let rec go (todo : List Name) (seen : List Name) : List Name :=
    match todo with
    | [] => seen.reverse
    | n :: rest =>
      match env.find? n with
      | some (.defnInfo d) =>
        let next := d.value.getUsedConstants.toList.filter fun u =>
          wanted u && !seen.contains u && !todo.contains u && u != n &&
            (match env.find? u with | some (.defnInfo _) => true | _ => false)
        go (next ++ rest) (n :: seen)
      | _ => go rest seen
  go [entry] []

private def renderBytes (ba : ByteArray) : String :=
  let rec chunks (fuel : Nat) (l : List String) (acc : List String) : List String :=
    match fuel, l with
    | 0, _ | _, [] => acc.reverse
    | f + 1, _ => chunks f (l.drop 20) (("  " ++ ", ".intercalate (l.take 20)) :: acc)
  let items := ba.data.toList.map fun b => toString b.toNat
  "ByteArray.mk #[\n" ++ ",\n".intercalate (chunks (items.length + 1) items []) ++ "]"

/-- The section appended inside the generated namespace. -/
private def dischargeSection (entry : String) (defs : List Name) (param : Nat)
    (so : ByteArray) : String :=
  let sha := CertificateSHA256.toHex (CertificateSHA256.sha256 so)
  let ds := ",\n    ".intercalate (defs.map toString)
  "\n/-! ## Front-end discharge: no premise about the program -/\n" ++
  "open LeanSVM.Compiler.SourceSimExec LeanSVM.Compiler.FrontendDischarge\n\n" ++
  "theorem frontendSafe : SafeEntry monoProg monoRodata " ++ toString param ++ "\n" ++
  "    (monoProg.decls.head (by decide)).body (fun _ => True)\n" ++
  s!"    {entry} := by\n  svm_safe_exec [{ds}]\n\n" ++
  s!"theorem neverErr0 : NeverErr0 ({entry} LeanSVM.ACC_MEM_LO) := by\n" ++
  s!"  svm_never_err0 [{ds}]\n\n" ++
  s!"theorem frontendTcb : NamedFrontendTcb fullCert {entry} :=\n" ++
  "  LeanSVM.Compiler.ReturnDataDischarge.namedFrontendTcb_of_safeEntry_syscalls (c := fullCert)\n" ++
  "    frontendSafe rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) neverErr0\n\n" ++
  "/-- The bytes of the `.so` under certification, as read from disk. -/\n" ++
  s!"def suppliedElf : ByteArray := {renderBytes so}\n\n" ++
  "theorem supplied_eq : fullCert.elfBytes = suppliedElf := by decide +kernel\n\n" ++
  "theorem chainRefines_so :\n" ++
  "    LeanSVM.Svm.ChainRefines suppliedElf fullCert.elfReplay.textChunk.bytes\n" ++
  "      fullCert.optReplay.optProg.rodata\n" ++
  "      (if fullCert.optReplay.optProg.rodata.size > 0 then 8 else 0)\n" ++
  "      (fun cpi => cpi = defaultCpiHandler)\n" ++
  s!"      {entry} :=\n" ++
  "  supplied_eq ▸ chainRefines_of_tcb frontendTcb\n\n" ++
  "/-- Ties the printed hash to the bytes `chainRefines_so` speaks about. -/\n" ++
  s!"theorem so_sha256 : sha256Hex suppliedElf = \"{sha}\" :=\n" ++
  "  supplied_eq ▸ sha256Hex_eq_of_trace fullCert.shaTrace fullCert.hHex\n\n" ++
  "#check @chainRefines_so\n" ++
  "#check @so_sha256\n\n" ++
  "open Lean Elab Command in\n" ++
  "#eval show CommandElabM Unit from do\n" ++
  "  let axs := (← liftCoreM (collectAxioms ``chainRefines_so)) ++\n" ++
  "    (← liftCoreM (collectAxioms ``so_sha256))\n" ++
  "  unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do\n" ++
  "    throwError \"unexpected axioms: {axs}\"\n" ++
  s!"  let tag : String := {reprStr (boundMarker entry sha)}\n" ++
  "  logInfo m!\"{tag}{axs.toList.eraseDups}\"\n\n"

/-- Full source of the certificate module, or why the program is outside the supported class. -/
def renderKernelModule (env : Environment) (modName targetMod : String) (entry : Name)
    (res : CertifiedCompileResult) (so : ByteArray) : Except String String := do
  let some ev := res.lowerEvidence? | .error "missing lowering evidence"
  let entryStr := toString entry
  unless ReturnDataDischarge.checkExternSupported
      ⟨ev.monoProg, ev.rodata, res.rawProg, ev.lowerCert⟩ do
    throw "unsupported syscall: the front-end discharge covers set_return_data and sha256 only"
  if res.optProg.entry.blocks.any (fun b => b.stmts.any fun s => s matches .syscall ..) then
    unless ReturnDataWitness.checkReturnDataArgs res.optProg ||
        Sha256Witness.checkSha256Args res.optProg do
      throw "syscall pointer arguments are not ones the witness scans can prove"
  unless LeanSVM.Compiler.StrictElfDischargeCursor.monoProgHasNoStackAlloc ev.monoProg do
    throw "program allocates on the stack: the front-end discharge covers allocation-free only"
  let some d := ev.monoProg.decls.head? | .error "lowered program has no declarations"
  unless d.name == ev.monoProg.entry do
    throw "lowered entry declaration is not first"
  let [param] := d.params | .error "lowered entry does not take a single pointer"
  let src ← CertDump.renderCursorCertModule modName targetMod entryStr res
  let footer := s!"end {modName}\n"
  unless src.endsWith footer do
    throw "unexpected generated module footer"
  let body := (src.take (src.length - footer.length)).toString
  return "import LeanSVM.Compiler.ReturnDataDischarge\n" ++ body ++
    dischargeSection entryStr (userDefs env entry) param so ++ footer

/-- Generate, compile and check. `so?` is the deployed image (default: the compiler output).
    Returns the process exit code. -/
def certify (env : Environment) (targetMod : String) (entry : Name)
    (res : CertifiedCompileResult) (so? : Option System.FilePath) : IO UInt32 := do
  let so ← match so? with
    | some p => IO.FS.readBinFile p
    | none => pure res.elfBytes
  let sha := CertificateSHA256.toHex (CertificateSHA256.sha256 so)
  IO.println s!".so SHA-256 : {sha} ({so.size} bytes)"
  let modName := "LsvmKernelCert"
  let src ← match renderKernelModule env modName targetMod entry res so with
    | .ok s => pure s
    | .error e =>
      IO.eprintln s!"kernel-proof FAIL ({entry}): {e}"
      return 1
  let dir : System.FilePath :=
    ".lake" / "build" / "cert-cache" / sha / runDirName (toString entry) (← IO.Process.getPID)
  -- Process ids are reused, so drop anything an earlier run left here.
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  let file := dir / s!"{modName}.lean"
  let olean := dir / s!"{modName}.olean"
  IO.FS.writeFile file src
  IO.println s!"certificate : {file}"
  let out ← IO.Process.output
    { cmd := "lake",
      args := #["env", "lean", "-R", dir.toString, "-o", olean.toString, file.toString] }
  IO.FS.writeFile (dir / "lean.log") (out.stdout ++ out.stderr)
  let occursOnce (m : String) := (out.stdout.splitOn m).length == 2
  if out.exitCode == 0 && occursOnce okMarker &&
      occursOnce (boundMarker (toString entry) sha) then
    IO.println out.stdout
    IO.println s!"kernel-proof PASS: {modName}.chainRefines_so for .so SHA-256 {sha}"
    return 0
  else
    if ← olean.pathExists then IO.FS.removeFile olean
    IO.eprintln ((out.stdout ++ out.stderr).take 4000).toString
    IO.eprintln s!"kernel-proof FAIL ({entry}): Lean rejected {file} (log: {dir / "lean.log"})"
    return 1

end LeanSVM.Compiler.CertKernel
