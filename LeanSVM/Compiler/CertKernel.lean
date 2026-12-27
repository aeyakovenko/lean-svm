/-
  LeanSVM.Compiler.CertKernel (`lean-svm#173`): driver of `lean-svm certify .. --kernel-proof`.

  Generates the `CertDump` certificate plus a front-end discharge section into a per-invocation
  directory `.lake/build/cert-cache/<sha256 of the .so>/<entry>_<pid>/` and compiles it with
  `lake env lean`.

  The statement is `Svm.CertifiedElf <.so bytes> <entry>` for a program without stack buffers and
  `.rodata`, and `Svm.ChainRefines` for the other supported programs.

  The generated file imports the module under certification, so its names, macros and elaborators
  can change what that file says (`lean-svm#175`). It is therefore not trusted to judge itself:
  this driver loads the compiled `.olean`, builds the statement about the `.so` bytes and `<entry>` as a
  kernel term, has the kernel check the theorem of the module against it, and collects its axioms. As a second
  layer the generated file has no `open`, writes trusted names with `_root_.` and declares into a
  namespace with a random suffix.

  Not covered: a source module whose metaprograms add declarations to the environment without
  kernel checking, or tamper with files during elaboration.

  Supported class (anything else fails closed): source code that `svm_safe_exec` and
  `svm_never_err0` close without loop lemmas, with no stack allocation, and with syscalls limited to what
  `checkReturnDataArgs` (only `sol_set_return_data`) or `checkSha256Args` (only `sol_sha256`) accepts, so one
  program cannot use both, nor either with `sol_log_64_`, which is accepted alone.
-/
import LeanSVM.Compiler.MeaningGen
import LeanSVM.Compiler.CertDump
import LeanSVM.Compiler.CpiPriv
import LeanSVM.Compiler.ReturnDataDischarge
import LeanSVM.Svm.ElfStepBridge

set_option autoImplicit false

namespace LeanSVM.Compiler.CertKernel

open Lean LeanSVM LeanSVM.Compiler LowerSource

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

/-- `frontendSafe` for programs whose loads all read account memory. -/
private def accountSafety (entry ds : String) (param : Nat) : String :=
  let c := "_root_.LeanSVM.Compiler."
  s!"theorem frontendSafe : {c}SourceSimExec.SafeEntry monoProg monoRodata {param}\n" ++
  "    (monoProg.decls.head (by decide)).body (fun _ => _root_.True)\n" ++
  s!"    _root_.{entry} := by\n  svm_safe_exec [{ds}]\n\n"

/-- The theorem that `certify` states about the `.so`. -/
def targetName (certified : Bool) : String :=
  if certified then "certifiedElf_so" else "chainRefines_so"

/-- Whether `certify` states `CertifiedElf`: no `.rodata`, so that the program's result does not depend on whether
`.rodata` is in memory. -/
def statesCertifiedElf (res : CertifiedCompileResult) : Bool :=
  match res.lowerEvidence? with
  | some _ => res.optProg.rodata.size == 0
  | none => false

/-- The section appended inside the generated namespace. -/
private def dischargeSection (entry : String) (defs : List Name) (param : Nat)
    (so : ByteArray) (certified calls : Bool) (meaning : Option String) : String :=
  let sha := CertificateSHA256.toHex (CertificateSHA256.sha256 so)
  let ds := ",\n    ".intercalate (defs.map fun d => s!"_root_.{d}")
  let c := "_root_.LeanSVM.Compiler."
  -- A program with a syscall that can be refused has only the weaker correspondence.
  let refusing := match meaning with
    | some text => (text.splitOn "theorem meaningCorrespondence (").length == 1
    | none => false
  "\n/-! ## Front-end discharge: no premise about the program -/\n" ++
  -- With the read-back of the lowered code there is no symbolic run of the source.
  (match meaning with
  | some text => text ++
    let (statement, proof) := if refusing then ("SourceCorrespondenceOrRefusesOn", "meaningCorrespondenceOrRefuses")
      else ("SourceCorrespondenceOn", "meaningCorrespondence")
    s!"theorem frontendCorr : {c}ExecutionContract.{statement}\n" ++
    s!"    {c}ExecutionContract.RuntimeInputContract _root_.{entry} monoProg monoRodata :=\n" ++
    s!"  {proof} _ (fun _ _ h => h.ptrEq)\n\n"
  | none =>
    accountSafety entry ds param ++
    s!"theorem neverErr0 : {c}FrontendDischarge.NeverErr0\n" ++
    s!"    (_root_.{entry} _root_.LeanSVM.ACC_MEM_LO) := by\n" ++
    s!"  svm_never_err0 [{ds}]\n\n" ++
    s!"theorem frontendCorr : {c}ExecutionContract.SourceCorrespondenceOn\n" ++
      s!"    {c}ExecutionContract.RuntimeInputContract _root_.{entry} monoProg monoRodata :=\n" ++
      s!"  {c}SourceSimExec.SafeEntry.sourceCorrespondence frontendSafe _root_.rfl\n" ++
      "    (fun _ _ h => h.ptrEq) (fun _ _ _ _ => _root_.True.intro)\n\n") ++
  s!"theorem frontendTcb : {c}StrictElfDischargeCursor.NamedFrontendTcb fullCert\n" ++
  s!"    _root_.{entry} :=\n" ++
  (if meaning.isSome then
    s!"  {c}Meaning.namedFrontendTcb_of_correspondence (c := fullCert)\n" ++
    "    (meaningCorrespondenceOrRefuses _ (fun _ _ h => h.1.ptrEq))\n" ++
    "    neverErr0\n\n"
  else
    s!"  {c}FrontendDischarge.namedFrontendTcb_of_safeEntry (c := fullCert)\n" ++
    "    frontendSafe _root_.rfl neverErr0\n\n") ++
  "/-- The bytes of the `.so` under certification, as read from disk. -/\n" ++
  CertDump.renderByteDefs "suppliedElf" so ++
  "theorem supplied_eq : fullCert.elfBytes = suppliedElf :=\n" ++
  s!"  {c}CertChunk.byteArray_eq_of_toList (by decide +kernel)\n\n" ++
  (if certified then
    -- Each premise is a declaration of its own: Lean's time limit is per declaration.
    s!"theorem certExtern : {c}LowerRefusal.checkExternNodes fullCert.lowerReplay.ctx = true := by\n" ++
    "  decide +kernel\n" ++
    "theorem certNoRodata : fullCert.optReplay.optProg.rodata.data.size = 0 := by decide +kernel\n\n" ++
    "theorem certCalls : " ++
    s!"{c}StrictElfDischargeCursor.NoInvoke fullCert ∨\n" ++
    s!"    {c}CpiSafe.Calls fullCert _root_.{entry} :=\n" ++
    (if calls then
      "  .inr {\n" ++
      "    depth := by decide +kernel\n" ++
      "    allocates := by decide +kernel\n" ++
      "    arity := by decide +kernel\n" ++
      "    arityOpt := by decide +kernel\n" ++
      "    correspondence := meaningCorrespondenceWithCode _ (fun _ _ h => h.1.ptrEq)\n" ++
      "    runsSame := by calls_clear }\n\n"
    else "  .inl (by decide +kernel)\n\n") ++
    "theorem certifiedElf_so :\n" ++
    s!"    _root_.LeanSVM.Svm.CertifiedElf suppliedElf _root_.{entry} :=\n" ++
    "  supplied_eq ▸ _root_.LeanSVM.Svm.certifiedElf_of_noRodata fullCert\n" ++
    s!"    _root_.{entry} certAsm certExtern certNoRodata frontendTcb certCalls\n\n"
  else
  "theorem chainRefines_so :\n" ++
  "    _root_.LeanSVM.Svm.ChainRefines suppliedElf fullCert.elfReplay.textChunk.bytes\n" ++
  "      fullCert.optReplay.optProg.rodata\n" ++
  "      (if fullCert.optReplay.optProg.rodata.size > 0 then 8 else 0)\n" ++
  "      (fun cpi => cpi = _root_.LeanSVM.defaultCpiHandler)\n" ++
  s!"      _root_.{entry} :=\n" ++
  "  supplied_eq ▸ chainRefines_of_tcb frontendTcb fun x s h hs =>\n" ++
  "    frontendCorr.never_refuses x s h.inputRep h\n\n") ++
  "/-- Ties the printed hash to the bytes of the statement above. -/\n" ++
  s!"theorem so_sha256 : {c}CertificateSHA256Chunks.sha256Hex suppliedElf = \"{sha}\" :=\n" ++
  s!"  supplied_eq ▸ {c}CertificateSHA256Chunks.sha256Hex_eq_of_trace fullCert.shaTrace\n" ++
  "    fullCert.hHex\n\n" ++
  s!"#check @{targetName certified}\n" ++
  "#check @so_sha256\n\n"

/-- The type of an argument for the read-back: an integer, a `Bool`, a structure of at least two such
fields, none dependent, or an abbreviation of these. A structure of one field is lowered to the field. -/
private def meaningShape (env : Environment) : Nat → Expr → Option MeaningGen.Shape
  | 0, _ => none
  | fuel + 1, e => do
    if e.isAppOfArity ``Prod 2 then
      let a ← meaningShape env fuel e.appFn!.appArg!
      let b ← meaningShape env fuel e.appArg!
      return .record s!"(_root_.Prod {a.type} {b.type})" "Prod.mk" pairTag [("fst", a), ("snd", b)]
    let .const type _ := e | none
    if type == ``UInt64 then return .word 64
    if type == ``UInt8 then return .word 8
    if type == ``UInt16 then return .word 16
    if type == ``UInt32 then return .word 32
    if type == ``Bool then return .bool
    let some constant := env.find? type | none
    -- An abbreviation, such as `Ptr`, is what it stands for.
    if let .defnInfo d := constant then
      if d.hints.isAbbrev then return ← meaningShape env fuel d.value
    let .inductInfo info := constant | none
    let [ctor] := info.ctors | none
    let .ctorInfo c ← env.find? ctor | none
    unless info.numParams == 0 && info.numIndices == 0 && isStructure env type && 2 ≤ c.numFields do none
    let rec fields : Expr → Option (List (String × MeaningGen.Shape))
      | .forallE name t b _ => do
        let s ← meaningShape env fuel t
        let rest ← fields b
        return (name.toString, s) :: rest
      | _ => some []
    return .record s!"_root_.{type}" ctor.toString (ordinaryCtorTag c.cidx) (← fields c.type)

/-- What a function that the compiler made is: its types are those of its compiled code. -/
private def liftedSig (env : Environment) (n : Name) : Option MeaningGen.Sig := do
  let decl ← LowerExtract.lookupMonoDecl? env n
  let result := decl.params.foldl (fun t _ => t.bindingBody!) decl.type
  let params := decl.params.toList.map fun p => (meaningShape env 4 p.type).getD .ignored
  if result.isAppOfArity ``SvmStep 1 then
    let value := result.appArg!
    let shape ← if value.isConstOf ``PUnit then some none else (meaningShape env 4 value).map some
    -- The last parameter is the state.
    return ⟨params.dropLast, true, shape, true⟩
  return ⟨params, false, some (← meaningShape env 4 result), true⟩

/-- What a function that stays a call is in the source, if the read-back covers its type. -/
private def meaningSig (env : Environment) (n : Name) : Option MeaningGen.Sig := do
  let some info := env.find? n | liftedSig env n
  let rec go : Expr → List MeaningGen.Shape → Option MeaningGen.Sig
    | .forallE _ t b _, k => match meaningShape env 4 t with
      | some s => go b (k ++ [s])
      | none => none
    | e, k =>
      if let some s := meaningShape env 4 e then some ⟨k, false, some s, false⟩
      else if !e.isAppOfArity ``SolanaM 1 then none
      else if e.appArg!.isConstOf ``Unit then some ⟨k, true, none, false⟩
      else (meaningShape env 4 e.appArg!).map fun s => ⟨k, true, some s, false⟩
  go info.type []

/-- The modules of one certificate, in the order they can be compiled: `base` (if any), then
    `chunks`, which only need `base` and can be compiled at the same time, then `final`, which
    holds the statement. -/
structure KernelModules where
  base : Option (String × String)
  chunks : List (String × String)
  final : String

/-- What the proof about the source needs, before the imports of the certificate itself. -/
private def proofImports (readBack : Bool) : String :=
  (if readBack then "import LeanSVM.Compiler.MeaningTcb\n" else "") ++
  "import LeanSVM.Compiler.ReturnDataDischarge\n" ++
  "import LeanSVM.Svm.ElfStepBridge\n"

/-- What the certificate of a program that calls others imports besides. -/
private def callImports : String := "import LeanSVM.Verify.CpiSafeTactic\n"

/-- The library's modules that `text` imports. -/
private def libraryImports (text : String) : List String :=
  (text.splitOn "\n").filterMap fun line =>
    if line.startsWith "import LeanSVM." then some (line.drop "import ".length).toString else none

/-- Every module of the library that a certificate or a read-back can import. `CertImports` imports them
    all, so that `lake build lean-svm` builds them. -/
def everyImport : List String :=
  libraryImports (proofImports true ++ callImports ++ CertDump.importLines "" true)

/-- The most modules that the theorems beside the lowering chunks are spread over. There are more of them
    than are compiled at a time, so that one dear module does not hold back the rest. -/
private def sideModules : Nat := 32

/-- Compiles `names`, `jobs` at a time, in the order given as far as the workers are free. -/
private def compileAll (compile : String → IO IO.Process.Output) (jobs : Nat) (names : List String) :
    IO (List IO.Process.Output) := do
  let queue ← IO.mkRef names
  let outs ← IO.mkRef ([] : List IO.Process.Output)
  let worker : IO Unit := do
    repeat
      let next ← queue.modifyGet fun
        | [] => (none, [])
        | name :: rest => (some name, rest)
      let some name := next | break
      let out ← compile name
      outs.modify (· ++ [out])
  let tasks ← (List.range (min jobs names.length)).mapM fun _ => IO.asTask worker .dedicated
  for t in tasks do
    IO.ofExcept t.get
  outs.get

/-- The certificate's modules and, if they do not read the lowered code back, why not. Or why the
    program is outside the supported class. With `jobs ≥ 2` and enough lowering chunks, these go
    into `jobs` modules of their own, and the other theorems that need the base only into up to `sideModules`
    more. -/
def renderKernelModules (env : Environment) (modName targetMod : String) (entry : Name)
    (res : CertifiedCompileResult) (so : ByteArray) (jobs : Nat) :
    Except String (KernelModules × Option String) := do
  -- The frames of this many calls end where the buffers of `stackAlloc` start (`AllocBound.floorTop`).
  unless (ReplayLayout.inferFrame res.rawProg).maxDepth ≤ callDepthCpi do
    throw s!"the program nests more than {callDepthCpi} calls, the certifier supports {callDepthCpi}"
  let some ev := res.lowerEvidence? | .error "missing lowering evidence"
  let entryStr := toString entry
  let ctx : LowerCertificate.LowerCtx := ⟨ev.monoProg, ev.rodata, res.rawProg, ev.lowerCert⟩
  unless ReturnDataDischarge.checkExternSupported ctx do
    throw ("unsupported syscall: the certificate covers set_return_data, sha256, the program-address calls, " ++
      "log_64, clock, rent and calls to other programs only")
  let calls := HostSafeCert.programUsesSyscall res.optProg "sol_invoke_signed_c"
  if calls then
    unless statesCertifiedElf res do
      throw "a program with read-only data that calls other programs is not supported yet"
    unless res.optProg.allocates do
      throw "a program that calls others without a stack buffer of its own (`stackAlloc`) is not supported yet"
  -- `sol_log_64_` takes no pointer. With a stack allocation, `renderCursorCertParts` checks the calls.
  if !res.rawProg.allocates && res.optProg.entry.blocks.any (fun b => b.stmts.any fun s => match s with
      | .syscall _ sym _ => sym != "sol_log_64_"
      | _ => false) then
    unless ReturnDataWitness.checkReturnDataArgs res.optProg ||
        Sha256Witness.checkSha256Args res.optProg do
      throw "syscall pointer arguments are not ones the witness scans can prove"
  let some d := ev.monoProg.decls.head? | .error "lowered program has no declarations"
  unless d.name == ev.monoProg.entry do
    throw "lowered entry declaration is not first"
  let [param] := d.params | .error "lowered entry does not take a single pointer"
  let parts ← CertDump.renderCursorCertParts modName targetMod entryStr res
  let footer := s!"end {modName}\n"
  unless parts.rest.endsWith footer do
    throw "unexpected generated module footer"
  let rest := (parts.rest.take (parts.rest.length - footer.length)).toString
  let defs := userDefs env entry
  -- Read the lowered code back where that is supported. The rest keeps the symbolic run.
  let readBack : Except String String := MeaningGen.render ev.monoProg entryStr (meaningSig env)
  let meaning := readBack.toOption
  let whyNot := match readBack with
    | .ok _ => none
    | .error why => some why
  if let some why := whyNot then
    if why.startsWith MeaningGen.noCertificate then throw why
  if calls && meaning.isNone then
    throw s!"a program that calls others has to be read back: {whyNot.getD ""}"
  let imports := proofImports meaning.isSome ++
    (if calls then callImports else "")
  let tail := rest ++
    dischargeSection entryStr defs param so (statesCertifiedElf res) calls meaning ++ footer
  let count := min jobs parts.chunks.length
  if jobs < 2 || parts.chunks.length < 16 then
    let whole := { parts with rest := tail }
    return ({ base := none, chunks := [], final := imports ++ whole.whole }, whyNot)
  -- Round robin: the later chunks are the dearer ones.
  let numbered := parts.chunks.zipIdx
  let chunkMods := (List.range count).map fun k =>
    let thms := numbered.filterMap fun (t, i) => if i % count == k then some t else none
    (s!"{modName}_chunks{k}",
      imports ++ s!"import {modName}_base\n" ++ parts.header ++ "\n".intercalate thms ++ "\n\n" ++
        footer)
  let sides := min sideModules parts.side.length
  let numberedSide := parts.side.zipIdx
  let sideMods := (List.range sides).map fun k =>
    -- The first theorem block has a module to itself, and the others share the rest round robin.
    let home (i : Nat) := if i == 0 then 0 else 1 + (i - 1) % (sides - 1)
    let thms := numberedSide.filterMap fun (t, i) => if home i == k then some t else none
    (s!"{modName}_side{k}",
      imports ++ s!"import {modName}_base\n" ++ parts.header ++ "\n".intercalate thms ++ "\n\n" ++
        footer)
  -- The theorems about the whole program are the dearest, so their modules are compiled first.
  let beside := sideMods ++ chunkMods
  let final := imports ++ "".intercalate (beside.map fun (m, _) => s!"import {m}\n") ++
    s!"import {modName}_base\n" ++ parts.header ++ tail
  return ({ base := some (s!"{modName}_base", imports ++ parts.header ++ parts.base ++ footer),
            chunks := beside, final }, whyNot)

/-- The `ByteArray` literal of `so`, built here rather than by the generated module. -/
private def bytesExpr (so : ByteArray) : Expr :=
  let u8 := mkConst ``UInt8
  let list := so.data.foldr (init := mkApp (mkConst ``List.nil [.zero]) u8) fun b acc =>
    mkApp3 (mkConst ``List.cons [.zero]) u8 (mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit b.toNat)) acc
  mkApp (mkConst ``ByteArray.mk) (mkApp2 (mkConst ``List.toArray [.zero]) u8 list)

/-- `ChainRefines so text rodata (if rodata.size > 0 then 8 else 0) (· = defaultCpiHandler) entry`.
    `text` and `rodata` are free: `ChainRefines.elfValid` ties them to the bytes of `so`. -/
private def expectedType (so : ByteArray) (text rodata : Expr) (entry : Name) : Expr :=
  let nat := mkConst ``Nat
  let u64 := mkConst ``UInt64
  let size := mkApp (mkConst ``ByteArray.size) rodata
  let lit64 (n : Nat) := mkApp (mkConst ``UInt64.ofNat) (mkRawNatLit n)
  let pos := mkApp4 (mkConst ``GT.gt [.zero]) nat (mkConst ``instLTNat) size (mkRawNatLit 0)
  let base := mkApp5 (mkConst ``ite [.succ .zero]) u64 pos
    (mkApp2 (mkConst ``Nat.decLt) (mkRawNatLit 0) size) (lit64 8) (lit64 0)
  let handlerType := mkConst ``LeanSVM.Verify.VerifyCpiHandler
  let cpiTcb := mkLambda `cpi .default handlerType
    (mkApp3 (mkConst ``Eq [.succ .zero]) handlerType (mkBVar 0) (mkConst ``LeanSVM.defaultCpiHandler))
  mkAppN (mkConst ``LeanSVM.Svm.ChainRefines)
    #[bytesExpr so, text, rodata, base, cpiTcb, mkConst entry]

/-- Every axiom that `root` depends on, read off the constants of `env`. -/
private partial def axiomsOf (env : Environment) (root : Name) : Except String (List Name) :=
  let rec go (todo : List Name) (seen : NameSet) (axs : List Name) : Except String (List Name) :=
    match todo with
    | [] => .ok axs
    | n :: rest =>
      if seen.contains n then go rest seen axs
      else match env.find? n with
        | none => .error s!"unknown constant {n}"
        | some info =>
          let value := match info with
            | .thmInfo v => v.value.getUsedConstants
            | .defnInfo v => v.value.getUsedConstants
            | .opaqueInfo v => v.value.getUsedConstants
            | .inductInfo v => v.ctors.toArray
            | _ => #[]
          let next := (info.type.getUsedConstants ++ value).toList
          let axs := if info matches .axiomInfo _ then n :: axs else axs
          go (next ++ rest) (seen.insert n) axs
  go [root] {} []

/-- Decides acceptance: `thm` of `env` must have the type this driver states about `so` and
    `entry`, as checked by the kernel, and depend on the standard axioms only. -/
def checkStatement (env : Environment) (thm : Name) (so : ByteArray) (entry : Name) :
    Except String (List Name) := do
  let some (.thmInfo info) := env.find? thm | .error s!"{thm} is not a theorem"
  let args := info.type.getAppArgs
  let certified := match thm with
    | .str _ s => s == targetName true
    | _ => false
  let type ← if certified then
    unless info.levelParams.isEmpty do .error s!"{thm} is universe polymorphic"
    pure (mkApp2 (mkConst ``LeanSVM.Svm.CertifiedElf) (bytesExpr so) (mkConst entry))
  else
    unless info.type.getAppFn.isConstOf ``LeanSVM.Svm.ChainRefines && args.size == 6 &&
        info.levelParams.isEmpty do
      .error s!"{thm} does not state ChainRefines"
    pure (expectedType so args[1]! args[2]! entry)
  let checkedName := thm ++ `checkedByDriver
  let decl := Declaration.thmDecl
    { name := checkedName, levelParams := [],
      type, value := mkConst thm }
  let env' ← match env.addDeclCore 0 100000 decl none with
    | .ok env' => pure env'
    | .error e =>
      let why := match e with
        | .declTypeMismatch .. => "declaration type mismatch"
        | .other msg => msg
        | _ => "kernel error"
      .error s!"the kernel rejects {thm} as a theorem about this .so and {entry}: {why}"
  let axs ← axiomsOf env' checkedName
  unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    .error s!"unexpected axioms: {axs}"
  return axs

/-- Generate, compile and check. `so?` is the deployed image (default: the compiler output).
    Returns the process exit code. -/
def certify (env : Environment) (targetMod : String) (entry : Name)
    (res : CertifiedCompileResult) (so? : Option System.FilePath) (jobs : Nat := 8) :
    IO UInt32 := do
  let so ← match so? with
    | some p => IO.FS.readBinFile p
    | none => pure res.elfBytes
  let sha := CertificateSHA256.toHex (CertificateSHA256.sha256 so)
  IO.println s!".so SHA-256 : {sha} ({so.size} bytes)"
  -- Unpredictable, so that no source module can declare names in this namespace in advance.
  let nonce ← IO.getRandomBytes 8
  let modName := "LsvmKernelCert_" ++ CertificateSHA256.toHex nonce
  let mods ← match renderKernelModules env modName targetMod entry res so jobs with
    | .ok (s, whyNot) =>
      if let some why := whyNot then
        IO.println s!"read-back not available: {why}, falling back"
      pure s
    | .error e =>
      IO.eprintln s!"kernel-proof FAIL ({entry}): {e}"
      return 1
  -- An import that `CertImports` does not list could be missing or out of date on the user's machine.
  let written := mods.base.toList ++ mods.chunks
  let unlisted := (mods.final :: written.map (·.2)).flatMap libraryImports |>.filter fun m =>
    m != targetMod && !everyImport.contains m
  unless unlisted.isEmpty do
    IO.eprintln s!"kernel-proof FAIL ({entry}): the certificate imports {unlisted.eraseDups}, not in `everyImport`"
    return 1
  let dir : System.FilePath :=
    ".lake" / "build" / "cert-cache" / sha / runDirName (toString entry) (← IO.Process.getPID)
  -- Process ids are reused, so drop anything an earlier run left here.
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  let file := dir / s!"{modName}.lean"
  let olean := dir / s!"{modName}.olean"
  let parts := mods.base.toList ++ mods.chunks
  for (name, src) in parts do
    IO.FS.writeFile (dir / s!"{name}.lean") src
  IO.FS.writeFile file mods.final
  IO.println s!"certificate : {file}"
  unless mods.chunks.isEmpty do
    IO.println s!"              and {parts.length} modules beside it, up to {jobs} at a time"
  -- The other modules of this certificate are found beside `file`.
  let leanPath := dir.toString ++ (← IO.getEnv "LEAN_PATH").elim "" (":" ++ ·)
  let compile (name : String) : IO IO.Process.Output :=
    IO.Process.output
      { cmd := "lake",
        args := #["env", "lean", "-R", dir.toString, "-o", (dir / s!"{name}.olean").toString,
          (dir / s!"{name}.lean").toString],
        env := #[("LEAN_PATH", some leanPath)] }
  let mut outs : List IO.Process.Output := []
  if let some (name, _) := mods.base then
    outs := [← compile name]
  if outs.all (·.exitCode == 0) then
    outs := outs ++ (← compileAll compile jobs (mods.chunks.map (·.1)))
  if outs.all (·.exitCode == 0) then
    outs := outs ++ [← compile modName]
  let text := "".intercalate (outs.map fun o => o.stdout ++ o.stderr)
  IO.FS.writeFile (dir / "lean.log") text
  let fail (why : String) : IO UInt32 := do
    if ← olean.pathExists then IO.FS.removeFile olean
    IO.eprintln why
    IO.eprintln s!"kernel-proof FAIL ({entry}): Lean rejected {file} (log: {dir / "lean.log"})"
    return 1
  unless outs.all (·.exitCode == 0) do
    return ← fail (text.take 4000).toString
  searchPathRef.modify (dir :: ·)
  let certEnv ← importModules #[{ module := Name.mkSimple modName }] {}
  let thm := Name.str (Name.mkSimple modName) (targetName (statesCertifiedElf res))
  let shaThm := Name.str (Name.mkSimple modName) "so_sha256"
  let checkAll : Except String (List Name) := do
    let axs ← checkStatement certEnv thm so entry
    let shaAxs ← axiomsOf certEnv shaThm
    unless shaAxs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      .error s!"unexpected axioms in {shaThm}: {shaAxs}"
    return axs
  match checkAll with
  | .error e => fail e
  | .ok axs =>
    IO.println ((outs.getLast?.map (·.stdout)).getD "")
    IO.println s!"axioms: {axs}"
    IO.println s!"kernel-proof PASS: {thm} for .so SHA-256 {sha}"
    return 0

/-- Writes the read-back of each function of a program to `out`, for `scripts/check-read-back.sh`, which
    lets Lean check it, then what the certificate concludes from it. The lines `-- function <name>` and
    `-- calls <names>` start the text of a function. The functions that are not read are printed with the
    reason. This also covers programs that `certify` refuses. -/
def writeReadBack (env : Environment) (targetMod : String) (entry : Name) (out : System.FilePath) :
    IO UInt32 := do
  let read : Except String (MonoProgram × List MeaningGen.FunctionText × String) := do
    let (m, _) ← LowerExtract.extractForLower env entry
    return (m, ← MeaningGen.renderEach m (toString entry) (meaningSig env))
  match read with
  | .error e =>
    IO.eprintln s!"read-back FAIL ({entry}): {e}"
    return 1
  | .ok (m, functions, rest) =>
    for f in functions do
      if let .error why := f.text then IO.println s!"not read {f.name}: {why}"
    IO.FS.writeFile out <|
      proofImports true ++ CertDump.importLines targetMod true ++
      "set_option autoImplicit false\nnoncomputable section\nnamespace ReadBack\n\n" ++
      (CertDump.renderMonoProg m).1 ++ "\n\n" ++
      "def monoRodata : _root_.LeanSVM.Compiler.LowerSemantics.MonoRodata := []\n\n" ++
      String.join (functions.map (·.marked)) ++ rest ++ "end ReadBack\n"
    return 0

end LeanSVM.Compiler.CertKernel
