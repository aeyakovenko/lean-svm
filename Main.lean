/-
  Main.lean — `lean-svm` Native Lean 4 → Solana sBPF v3 Compiler CLI

  Usage:
    lake exe lean-svm build <Module> <DeclName> -o <out.so> [--dump-ir] [--dump-asm]
-/
import Lean
import LeanSVM.Compiler.CertifyBase
import LeanSVM.Compiler.SpillCertSynth
import LeanSVM.Compiler.CertDump
import LeanSVM.Compiler.CertKernel
import LeanSVM.Compiler.DataLenBoundsCertify
import LeanSVM.Compiler.StackReport
import LeanSVM.Verify.DiffOracleVectors

open Lean
open LeanSVM.Compiler
open LeanSVM.SBPF

private def usage : String :=
  "lean-svm: Native Lean 4 → Solana sBPF v3 Optimizing Compiler\n\n" ++
  "Usage:\n" ++
  "  lean-svm build <ModuleName> <EntrypointDecl> -o <output.so> [options]\n" ++
  "  lean-svm certify <ModuleName> <EntrypointDecl>\n" ++
  "    [--check-frame-layout <ELF> | --check-spill <ELF> |\n" ++
  "     --dump-cert <out.lean> [CertModuleName]]\n" ++
  "  lean-svm certify <ModuleName> <EntrypointDecl> [--so <ELF>] --kernel-proof [--jobs <n>]\n" ++
  "    [--threads <n>] [--segment <n>] [--native] [--write-only <folder> | --written <folder> [--resume]]\n" ++
  "  lean-svm read-back <ModuleName> <EntrypointDecl> <out.lean>\n" ++
  "  lean-svm --oracle [--self-test]\n\n" ++
  "Options:\n" ++
  "  -o <path>         Output Solana sBPF v3 ELF64 .so file path (required for build)\n" ++
  "  --certify         Emit certified pre-peephole ELF (spill-safety, source-bound lowering, .text). Refuses\n" ++
  "                    unsafe stores and does not check loads\n" ++
  "  --check-spill     Check that loads and stores stay off the stack cells and saved registers, as\n" ++
  "                    --kernel-proof does, without the proof; names the first place that is refused\n" ++
  "  --certify-strict  Alias for --certify (full strict certification)\n" ++
  "  --require-read-bounds  Fail unless the read-bounds VC passes (implies --certify)\n" ++
  "  --oracle          Run deterministic JSONL differential oracle over stdin/stdout\n" ++
  "  --self-test       With --oracle, execute all built-in differential oracle vectors\n" ++
  "  --jobs <n>        With --kernel-proof, the modules compiled at a time. Memory: about 7 GB a job\n" ++
  "                    for a 43 KB program\n" ++
  "  --threads <n>     With --kernel-proof, the statements that are proved at a time in each module; 1 by\n" ++
  "                    default. Up to <jobs> times <n> threads are busy. The proof is the same. A very long\n" ++
  "                    function takes less time and more memory: about 19 GB at 8 threads for the longest\n" ++
  "                    measured\n" ++
  "  --native          With --kernel-proof, run the tactics as native code, which lake builds first; if\n" ++
  "                    that build fails, certify stops and does not run them interpreted.\n" ++
  "                    Off by default: our own native code then runs in the process that checks the proofs.\n" ++
  "  --write-only <folder>  With --kernel-proof, write the modules of the certificate to a new folder and stop.\n" ++
  "                    Nothing is proved; the exit code is 3\n" ++
  "  --segment <n>     With --kernel-proof, a comparison with the source of more than <n> statements goes on\n" ++
  "                    in segments, each a module and a process of its own, so that none holds all of it.\n" ++
  "                    While the module of one segment is checked and written, the next one is proved, as\n" ++
  "                    far as --jobs allows: it bounds all processes together\n" ++
  "  --resume          With --written and --segment, after a run that was interrupted: a finished segment of that\n" ++
  "                    run is not proved again where its text is the same, its files are there and no library has\n" ++
  "                    been built since. It is taken on trust from the folder: nobody else may have written there\n" ++
  "  --written <folder>  With --kernel-proof, prove the modules that --write-only wrote there. The program, the\n" ++
  "                    .so and --jobs must be the same; a changed module is refused\n" ++
  "  --dump-ir         Print raw and optimized SbfIR to stdout\n" ++
  "  --dump-asm        Print generated sBPF v3 assembly to stdout\n" ++
  "  -h, --help        Show this help message\n\n" ++
  "Example:\n" ++
  "  lake exe lean-svm build Examples.Counter Examples.Counter.entrypoint -o build/counter.so --certify\n"

private def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl (fun acc part => Name.str acc part) Name.anonymous

private partial def runOracleStdinLoop (stdin : IO.FS.Stream) : IO UInt32 := do
  let line ← stdin.getLine
  if line.isEmpty then return 0
  let trimmed := line.trimAscii.toString
  if !trimmed.isEmpty then
    IO.println (LeanSVM.Verify.DiffOracle.runOracleJsonLine trimmed)
    (← IO.getStdout).flush
  runOracleStdinLoop stdin

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["-h"] | ["--help"] =>
    IO.println usage
    return 0
  | ["--oracle", "--self-test"] | ["oracle", "--self-test"] =>
    let (allOk, res) := LeanSVM.Verify.DiffOracle.runSelfTestReport
    for (name, ok) in res do
      IO.println s!"{if ok then "PASS" else "FAIL"} {name}"
    IO.println s!"oracle self-test: {res.length} vectors, allOk={allOk}"
    return if allOk then 0 else 1
  | ["--oracle"] | ["oracle"] =>
    runOracleStdinLoop (← IO.getStdin)
  | ["read-back", modStr, declStr, out] =>
    initSearchPath (← findSysroot)
    searchPathRef.modify ((".lake" : System.FilePath) / "build" / "lib" / "lean" :: ·)
    let env ← importModules #[{ module := parseName modStr }] {}
    CertKernel.writeReadBack env modStr (parseName declStr) out
  | "certify" :: modStr :: declStr :: rawFlags =>
    let requireBounds := rawFlags.contains "--require-read-bounds"
    let native := rawFlags.contains "--native"
    let flags := rawFlags.filter fun f => f != "--require-read-bounds" && f != "--native"
    -- `--jobs <n>`: how many modules of a `--kernel-proof` certificate are compiled at a time.
    let (jobs, flags) := match flags.span (· != "--jobs") with
      | (before, _ :: n :: after) => (n.toNat?.getD 8, before ++ after)
      | _ => (8, flags)
    -- `--threads <n>`: how many statements `svm_same` proves at a time, in each of those modules.
    let (threads, flags) := match flags.span (· != "--threads") with
      | (before, _ :: n :: after) => (n.toNat?.getD 1, before ++ after)
      | _ => (1, flags)
    -- `--segment <n>`: a comparison with the source of more statements goes on in one module and process after another.
    let (segment, flags) := match flags.span (· != "--segment") with
      | (before, _ :: n :: after) => (n.toNat?.getD 0, before ++ after)
      | _ => (0, flags)
    let resume := flags.contains "--resume"
    let flags := flags.filter (· != "--resume")
    -- `--write-only <folder>` and `--written <folder>`: write the certificate without a proof, and prove it later.
    let (place, flags) := match flags.span fun f => f != "--write-only" && f != "--written" with
      | (before, "--write-only" :: dir :: after) => (CertKernel.Place.writeOnly dir, before ++ after)
      | (before, "--written" :: dir :: after) => (.written dir, before ++ after)
      | _ => (.cache, flags)
    let kernelSo? : Option (Option System.FilePath) := match flags with
      | ["--kernel-proof"] => some none
      | ["--so", so, "--kernel-proof"] | ["--kernel-proof", "--so", so] => some (some ⟨so⟩)
      | _ => none
    if (native || !place matches .cache) && kernelSo?.isNone then
      IO.eprintln usage
      return 1
    let flags := if kernelSo?.isSome then [] else flags
    let (dumpCert?, checkElf?) ← match flags with
      | [] | ["--certify-strict"] => pure (none, none)
      | ["--dump-cert", outPath] => pure (some (outPath, "GeneratedCert"), none)
      | ["--dump-cert", outPath, certMod] => pure (some (outPath, certMod), none)
      | ["--check-frame-layout", path] | ["--check-spill", path] => pure (none, some path)
      | _ =>
        IO.eprintln usage
        return 1
    initSearchPath (← findSysroot)
    let lakeLib : System.FilePath := ".lake/build/lib/lean"
    let sp ← searchPathRef.get
    searchPathRef.set (lakeLib :: sp)
    let modName := parseName modStr
    let declName := parseName declStr
    let env ← try
      importModules #[{ module := modName }] {}
    catch e =>
      IO.eprintln s!"error: failed to import Lean module '{modStr}': {e}"
      IO.eprintln "hint: run `lake build` first so the module .olean is up to date"
      return 1
    let useStrict := checkElf?.isSome || dumpCert?.isSome || kernelSo?.isSome
    let result := if useStrict then compileEntrypointCertifiedStrict env declName
                  else (diagnoseStrict env declName {}).mapError reprStr
    match result with
    | .error err =>
      IO.eprintln s!"certify error ({declStr}): {err}"
      return 1
    | .ok res =>
      if requireBounds && (DataLenBounds.certifyReadBounds res.optProg).isNone then
        IO.eprintln s!"certify error ({declStr}): read-bounds VC not certified"
        return 1
      IO.println (DataLenBounds.readBoundsStatus res.optProg)
      if let some so? := kernelSo? then
        return ← CertKernel.certify env modStr declName res so? jobs native threads place segment resume
      if let some (outPath, certMod) := dumpCert? then
        match ← CertDump.writeCursorCertModule ⟨outPath⟩ certMod modStr declStr res with
        | .error e =>
          IO.eprintln s!"dump-cert error ({declStr}): {e}"
          return 1
        | .ok () =>
          IO.println s!"Wrote facts-as-data FullCursorReplayCertificate to {outPath} (module {certMod})."
          IO.println res.formatCertStats
          return 0
      if let some path := checkElf? then
        let elf ← IO.FS.readBinFile path
        unless elf.data == res.elfBytes.data do
          IO.eprintln s!"frame check failed: {path} differs from strict compiler output"
          return 1
        let layout := ReplayLayout.inferFrame res.rawProg
        unless ReplayLayout.check res.rawProg res.optProg res.entryCert res.helperCerts layout do
          IO.eprintln s!"frame check failed: {declStr} rejected the inferred layout"
          return 1
        IO.println s!"Frame layout passed (depth {layout.maxDepth}, {path})."
        if flags.head? == some "--check-spill" then
          if let some place := StackReport.refusal res then
            IO.eprintln s!"spill check failed: {declStr}: loads and stores are not shown to stay off the stack cells \
              and saved registers, first refused in {place}"
            return 1
          let nh := res.optProg.helpers.size
          IO.println s!"Whole-program spill frame check passed (depth {layout.maxDepth}, helpers {nh})."
        IO.println s!"Syscall-free IR = {SpillReachability.hasNoSyscalls res.optProg}. Full replay was not checked."
      IO.println res.formatCertStats
      return 0
  | "build" :: modStr :: declStr :: rest =>
    let mut outPath? : Option System.FilePath := none
    let mut dumpIR := false
    let mut dumpAsm := false
    let mut certify := false
    let mut requireBounds := false
    let mut certificationMode := CertificationMode.strict
    let mut cur := rest
    while !cur.isEmpty do
      match cur with
      | "-o" :: p :: tail =>
        outPath? := some ⟨p⟩
        cur := tail
      | "--certify" :: tail =>
        certify := true
        cur := tail
      | "--certify-strict" :: tail =>
        certify := true
        certificationMode := .strict
        cur := tail
      | "--require-read-bounds" :: tail =>
        certify := true
        requireBounds := true
        cur := tail
      | "--dump-ir" :: tail =>
        dumpIR := true
        cur := tail
      | "--dump-asm" :: tail =>
        dumpAsm := true
        cur := tail
      | [] => break
      | flag :: _ =>
        IO.eprintln s!"error: unknown argument '{flag}'"
        return 1

    let some outPath := outPath?
      | do
          IO.eprintln "error: missing required -o <output.so> argument"
          return 1

    -- Initialize Lean search path including `.lake/build/lib/lean`
    initSearchPath (← findSysroot)
    let lakeLib : System.FilePath := ".lake/build/lib/lean"
    let sp ← searchPathRef.get
    searchPathRef.set (lakeLib :: sp)

    let modName := parseName modStr
    let declName := parseName declStr

    let env ← try
      importModules #[{ module := modName }] {}
    catch e =>
      IO.eprintln s!"error: failed to import Lean module '{modStr}': {e}"
      IO.eprintln "hint: run `lake build` first so the module .olean is up to date"
      return 1

    let opts : CompileOptions := { dumpIR, dumpAsm }
    if certify then
      match compileEntrypointCertifiedWith certificationMode env declName opts with
      | .error err =>
        IO.eprintln s!"compile error ({declStr}): {err}"
        return 1
      | .ok res =>
        if requireBounds && (DataLenBounds.certifyReadBounds res.optProg).isNone then
          IO.eprintln s!"compile error ({declStr}): read-bounds VC not certified"
          return 1
        if let some parent := outPath.parent then
          IO.FS.createDirAll parent
        IO.FS.writeBinFile outPath res.elfBytes
        if dumpIR then
          IO.println "=== RAW SbfIR ==="
          IO.println res.rawIrDump
          IO.println "\n=== OPTIMIZED SbfIR ==="
          IO.println res.optIrDump
          IO.println ""
        if dumpAsm then
          IO.println "=== sBPF ASSEMBLY ==="
          IO.println res.asmDump
          IO.println ""
        IO.println res.formatCertStats
        IO.println "  loads        : NOT CHECKED here (`certify --check-spill` and `certify --kernel-proof` check them)"
        IO.println (DataLenBounds.readBoundsStatus res.optProg)
        IO.println s!"  output       : {outPath}"
        return 0
    else
      match compileEntrypoint env declName opts with
      | .error err =>
        IO.eprintln s!"compile error ({declStr}): {err}"
        return 1
      | .ok res =>
        if let some parent := outPath.parent then
          IO.FS.createDirAll parent
        IO.FS.writeBinFile outPath res.elfBytes
        if dumpIR then
          IO.println "=== RAW SbfIR ==="
          IO.println res.rawIrDump
          IO.println "\n=== OPTIMIZED SbfIR ==="
          IO.println res.optIrDump
          IO.println ""
        if dumpAsm then
          IO.println "=== sBPF ASSEMBLY ==="
          IO.println res.asmDump
          IO.println ""
        IO.println res.formatStats
        IO.println s!"  output       : {outPath}"
        return 0
  | _ =>
    IO.eprintln "error: invalid arguments\n"
    IO.eprintln usage
    return 1
