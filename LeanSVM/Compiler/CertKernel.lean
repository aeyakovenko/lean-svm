/-
  LeanSVM.Compiler.CertKernel (`lean-svm#173`): driver of `lean-svm certify .. --kernel-proof`.

  Generates the `CertDump` certificate plus a front-end discharge section into a per-invocation
  directory `.lake/build/cert-cache/<sha256 of the .so>/<entry>_<pid>/` and compiles it with
  `lake env lean`. `--write-only <dir>` writes them to a new folder instead and stops. `--written <dir>` compares the
  modules there with the ones it would write, and then goes on as if it had written them.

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

  Supported class (anything else fails closed): source code whose lowered code `MeaningGen` reads back, with
  syscalls that the certificate covers and pointer arguments that the witness scans prove.
-/
import LeanSVM.Compiler.MeaningGen
import LeanSVM.Compiler.CertSegments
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
private def dischargeSection (entry : String) (so : ByteArray) (certified calls : Bool) (meaning : String) : String :=
  let sha := CertificateSHA256.toHex (CertificateSHA256.sha256 so)
  let c := "_root_.LeanSVM.Compiler."
  -- A program with a syscall that can be refused has only the weaker correspondence.
  let refusing := (meaning.splitOn "theorem meaningCorrespondence (").length == 1
  let (statement, proof) := if refusing then ("SourceCorrespondenceOrRefusesOn", "meaningCorrespondenceOrRefuses")
    else ("SourceCorrespondenceOn", "meaningCorrespondence")
  "\n/-! ## Front-end discharge: no premise about the program -/\n" ++ meaning ++
  s!"theorem frontendCorr : {c}ExecutionContract.{statement}\n" ++
  s!"    {c}ExecutionContract.RuntimeInputContract _root_.{entry} monoProg monoRodata :=\n" ++
  s!"  {proof} _ (fun _ _ h => h.ptrEq)\n\n" ++
  s!"theorem frontendTcb : {c}StrictElfDischargeCursor.NamedFrontendTcb fullCert\n" ++
  s!"    _root_.{entry} :=\n" ++
  s!"  {c}Meaning.namedFrontendTcb_of_correspondence (c := fullCert)\n" ++
  "    (meaningCorrespondenceOrRefuses _ (fun _ _ h => h.1.ptrEq))\n" ++
  "    neverErr0\n\n" ++
  "theorem supplied_eq : fullCert.elfBytes = suppliedElf := suppliedBytes\n\n" ++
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
    `chunks`, each with the other chunks that it imports, then `final`, which holds the statement. -/
structure KernelModules where
  /-- The modules beside `final`: name, the modules among them that it imports, text. -/
  beside : List (String × List String × String)
  final : String
  /-- What every module of the certificate has between its imports and its theorems. -/
  header : String

/-- What the proof about the source needs, before the imports of the certificate itself. -/
private def proofImports : String :=
  "import LeanSVM.Compiler.MeaningTcb\n" ++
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
  libraryImports (proofImports ++ callImports ++ "import LeanSVM.Compiler.MeaningSegment\n" ++
    CertDump.importLines "" true)

/-- The most modules that the theorems beside the lowering chunks are spread over. There are more of them
    than are compiled at a time, so that one dear module does not hold back the rest. -/
private def sideModules : Nat := 32

/-- The most lowering chunks in one module, whatever the number of jobs: the kernel's memory grows much faster
than the number of theorems that one process checks. -/
private def chunksPerModule : Nat := 100

/-- Texts joined into modules: each takes those that follow it until it is `size` bytes long. -/
private def pack (size : Nat) (texts : List String) : List String :=
  let (done, last) := texts.foldl (init := (([] : List String), "")) fun (done, last) t =>
    if last.isEmpty then (done, t)
    else if size < last.utf8ByteSize + t.utf8ByteSize then (last :: done, t)
    else (done, last ++ t)
  (if last.isEmpty then done else last :: done).reverse

/-- The names of the theorems of `text`. -/
private def theoremNames (text : String) : List String :=
  (text.splitOn "\n").filterMap fun line =>
    if line.startsWith "theorem " then
      some ((line.drop 8).takeWhile fun c => c.isAlphanum || c == '_').toString
    else none

private def words (text : String) : Std.HashSet String :=
  Std.HashSet.ofList <| (text.split fun c => !(c.isAlphanum || c == '_')).toList.map (·.toString)

/-- The modules of the read-back, by name, imports and body: the definitions, then the comparisons with the source,
which import those of the callees, then what the blocks' code computes, which imports nothing of each other. -/
private def readBackModules (modName : String) (m : MeaningGen.Rendered) : List (String × List String × String) :=
  let defs := s!"{modName}_defs"
  let named (kind : String) (texts : List String) :=
    texts.zipIdx.map fun (t, i) => (s!"{modName}_{kind}{i}", t)
  -- A source module holds little text and dear proofs.
  let sources := named "source" (pack 8000 m.sources)
  let lowered := named "lowered" (pack 200000 m.lowered)
  let homes : Std.HashMap String String := sources.foldl (init := {}) fun homes (name, t) =>
    (theoremNames t).foldl (·.insert · name) homes
  let module (name text : String) :=
    let used := words text
    let needs := sources.filterMap fun (other, _) =>
      if other != name && used.any (fun w => homes[w]? == some other) then some other else none
    (name, defs :: needs, text)
  (defs, [], m.defs) :: (sources ++ lowered).map fun (name, t) => module name t

/-- Compiles the modules, `jobs` at a time: each after those that it imports, and otherwise in the order given. -/
private def compileAll (compile : String → IO IO.Process.Output) (jobs : Nat)
    (modules : List (String × List String)) : IO (List IO.Process.Output) := do
  -- What waits, and what is compiled.
  let state ← IO.mkRef (modules, (Std.HashSet.emptyWithCapacity : Std.HashSet String))
  let outs ← IO.mkRef ([] : List IO.Process.Output)
  let worker : IO Unit := do
    repeat
      let (next, waiting) ← state.modifyGet fun (queue, done) =>
        match queue.find? fun (_, needs) => needs.all done.contains with
        | some (name, _) => ((some name, true), queue.filter (·.1 != name), done)
        | none => ((none, !queue.isEmpty), queue, done)
      let some name := next
        | if waiting then IO.sleep 200; continue else break
      let out ← compile name
      outs.modify (· ++ [out])
      -- After a failure the ones that import it fail too, and say so.
      state.modify fun (queue, done) => (queue, done.insert name)
  let tasks ← (List.range (min jobs modules.length)).mapM fun _ => IO.asTask worker .dedicated
  for t in tasks do
    IO.ofExcept t.get
  outs.get

/-- A certificate with less data than this keeps it in one base module: each more module costs an import. -/
private def splitDataAbove : Nat := 40000000

/-- The certificate's modules, or why the program is outside the supported class. With `jobs ≥ 2` and enough
    lowering chunks, these go into `jobs` modules of their own (more for a large program,
    `chunksPerModule`), and the other theorems that need the base only into
    up to `sideModules` more. -/
def renderKernelModules (env : Environment) (modName targetMod : String) (entry : Name)
    (res : CertifiedCompileResult) (so : ByteArray) (jobs : Nat) :
    Except String KernelModules := do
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
      throw <| "syscall pointer arguments are not ones the witness scans can prove" ++
        if HostSafeCert.programUsesSyscall res.optProg "sol_sha256" then
          s!"; a `sol_sha256` call needs a constant count of at most {Sha256Witness.maxSlices} slices, each with " ++
            "a pointer into the input and a constant length, written earlier in the same block"
        else ""
  let some d := ev.monoProg.decls.head? | .error "lowered program has no declarations"
  unless d.name == ev.monoProg.entry do
    throw "lowered entry declaration is not first"
  unless d.params.length == 1 do throw "lowered entry does not take a single pointer"
  let parts ← CertDump.renderCursorCertParts modName targetMod entryStr res
  -- The comparison with the file needs the bytes only, so it is a part of its own.
  let parts := { parts with late := parts.late ++ [("supplied", [],
    "/-- The bytes of the `.so` under certification, as read from disk. -/\n" ++
    CertDump.renderByteDefs "suppliedElf" so ++
    "theorem suppliedBytes : elfBytes = suppliedElf :=\n" ++
    "  _root_.LeanSVM.Compiler.CertChunk.byteArray_eq_of_toList (by decide +kernel)\n\n")] }
  let footer := s!"end {modName}\n"
  unless parts.rest.endsWith footer do
    throw "unexpected generated module footer"
  let rest := (parts.rest.take (parts.rest.length - footer.length)).toString
  let meaning ← MeaningGen.render ev.monoProg entryStr (meaningSig env)
  let imports := proofImports ++ (if calls then callImports else "")
  let tail (text : String) := rest ++
    dischargeSection entryStr so (statesCertifiedElf res) calls text ++ footer
  let count := max (min jobs parts.chunks.length) ((parts.chunks.length + chunksPerModule - 1) / chunksPerModule)
  if jobs < 2 || parts.chunks.length < 16 then
    let whole := { parts with rest := tail meaning.whole }
    return { beside := [], final := imports ++ whole.whole, header := parts.header }
  let baseName := s!"{modName}_base"
  let size := (parts.data.map (·.2.2.utf8ByteSize)).sum
  let split := splitDataAbove < size
  let dataName (name : String) := s!"{modName}_data_{name}"
  let present := parts.data.map (·.1)
  let dataMods := if !split then [] else parts.data.map fun (name, needs, text) =>
    let needs := (needs.filter present.contains).map dataName
    (dataName name, needs,
      imports ++ "".intercalate (needs.map fun n => s!"import {n}\n") ++ parts.header ++ text ++ "\n" ++ footer)
  -- `base` names all the data, and whoever imports it has it.
  let baseMod :=
    (baseName, dataMods.map (·.1),
      imports ++ "".intercalate (dataMods.map fun (n, _, _) => s!"import {n}\n") ++ parts.header ++
        (if split then "" else "".intercalate (parts.data.map (·.2.2))) ++ parts.base ++ "\n" ++ footer)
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
  -- A large step has a module to itself; the others share one module per job. The theorems of one module are
  -- checked in turn: one of a large step takes many GB, and side by side they would add up.
  let (large, small) := parts.steps.partition (·.large)
  let shared := min jobs small.length
  let groups := (large.map fun u => [u]) ++ (List.range shared).map fun k =>
    small.zipIdx.filterMap fun (u, i) => if i % shared == k then some u else none
  let stepMods := groups.zipIdx.map fun (units, k) =>
    (s!"{modName}_steps{k}",
      imports ++ s!"import {modName}_base\n" ++ parts.header ++ "set_option Elab.async false\n\n" ++
        "".intercalate (units.map fun u => u.data ++ "\n".intercalate u.theorems ++ "\n\n") ++ footer)
  -- The step and chunk modules are the longest, so they are started first and the others fill in behind them.
  let own (needs : List String) (name body : String) :=
    let others := "".intercalate (needs.map fun n => s!"import {n}\n")
    (name, needs, imports ++ s!"import {modName}_base\n" ++ others ++ body)
  let apartMods := parts.apart.map fun (name, text) =>
    (s!"{modName}_apart_{name}",
      imports ++ s!"import {modName}_base\n" ++ parts.header ++ text ++ "\n" ++ footer)
  -- What uses the chunks and the sides.
  let lateName (name : String) := s!"{modName}_late_{name}"
  let needed := (chunkMods ++ sideMods).map (·.1)
  let lateMods := parts.late.map fun (name, needs, text) =>
    own (needed ++ needs.map lateName) (lateName name) (parts.header ++ text ++ "\n" ++ footer)
  let beside := (stepMods ++ chunkMods ++ sideMods ++ apartMods).map (fun (name, text) => (name, [], text)) ++
    lateMods ++
    (readBackModules modName meaning).map fun (name, needs, body) =>
      own needs name (parts.header ++ body ++ "\n" ++ footer)
  let final := imports ++ "".intercalate (beside.map fun (m, _, _) => s!"import {m}\n") ++
    s!"import {modName}_base\n" ++ parts.header ++ tail meaning.closing
  let beside := beside.map fun (name, needs, text) => (name, baseName :: needs, text)
  return { beside := dataMods ++ baseMod :: beside, final, header := parts.header }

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

/-- The library with `LeanSVM` as native code, for `lean --load-dynlib`.

    lake builds it here from the current sources, so it is not older than the `.olean` files. `lean` takes the native
    code of a module without a look at its `.olean`, so the `.olean` files that it finds on `leanPath` must be the ones
    of the same build. -/
private def nativeLibrary (leanPath : String) : IO (Except String String) := do
  let query ← IO.Process.output { cmd := "lake", args := #["-q", "query", "LeanSVM:shared"] }
  unless query.exitCode == 0 do
    return .error s!"lake could not build the native library:\n{query.stdout}{query.stderr}"
  let library : System.FilePath := query.stdout.trimAscii.toString
  let env ← IO.Process.output
    { cmd := "lake", args := #["env", "printenv", "LEAN_PATH"], env := #[("LEAN_PATH", some leanPath)] }
  -- `lean` takes the first directory of the path that has the package.
  let found ← (env.stdout.trimAscii.toString.splitOn ":").findM? fun d => do
    return (← (System.FilePath.mk d / "LeanSVM").pathExists) || (← (System.FilePath.mk d / "LeanSVM.olean").pathExists)
  let some found := found | return .error "no `LeanSVM` on `LEAN_PATH`"
  let built := (library.parent.getD ".") / "lean"
  unless (← IO.FS.realPath found) == (← IO.FS.realPath built) do
    return .error s!"`lean` would take `LeanSVM` from {found}, the native library is built from {built}"
  return .ok library.toString

/-- Where the modules of a certificate are. -/
inductive Place where
  /-- In a folder of this run in the cache. They are written and proved. -/
  | cache
  /-- In a new folder `dir`. They are written and not proved. -/
  | writeOnly (dir : System.FilePath)
  /-- In the folder `dir` of an earlier `writeOnly`. They are proved. -/
  | written (dir : System.FilePath)

/-- The exit code of `Place.writeOnly`: nothing was proved, so it is not 0, and nothing failed, so it is not 1. -/
def notProvedExitCode : UInt32 := 3

private def modPrefix : String := "LsvmKernelCert_"

/-- The name of the last module of the certificate in `dir`: the only one with nothing behind its 16 hex digits. -/
private def writtenName (dir : System.FilePath) : IO (Except String String) := do
  unless ← dir.isDir do return .error s!"there is no folder {dir}"
  let names := (← dir.readDir).toList.filterMap fun f => f.fileName.dropSuffix? ".lean" |>.map (·.toString)
  let last := names.filter fun n => match n.dropPrefix? modPrefix with
    | some number => number.utf8ByteSize == 16 && number.toString.toList.all "0123456789abcdef".toList.contains
    | none => false
  match last with
  | [name] => return .ok name
  | _ => return .error s!"{dir} does not hold one certificate"

/-- Checks that `dir` holds the modules `written` with these texts, and else only what an earlier proof of them left.
    `lean` looks for imports in `dir` first, so another file there could stand in for a module of the library. -/
private def checkWritten (dir : System.FilePath) (written : List (String × String)) (resume : Bool) :
    IO (Except String Unit) := do
  for (name, text) in written do
    let file := dir / s!"{name}.lean"
    -- A module that an interrupted run has split holds its composition now.
    if resume && (← (dir / s!"{name}_segment_over0").pathExists) then IO.FS.writeFile file text
    unless ← file.pathExists do return .error s!"{file} is missing"
    unless (← IO.FS.readFile file) == text do
      return .error s!"{file} is not what this compiler writes for this program, this .so and this number of --jobs"
  let known := "lean.log" :: written.flatMap fun (name, _) => [s!"{name}.lean", s!"{name}.olean"]
  -- The segments of an earlier proof. Each is written again before it is compiled or imported.
  let segment (file : String) := written.any fun (name, _) => file.startsWith s!"{name}_segment"
  for f in ← dir.readDir do
    unless known.contains f.fileName || segment f.fileName do return .error s!"{f.path} does not belong to the certificate"
  return .ok ()

/-- When the newest library on `LEAN_PATH` was built: a segment that is older than that is not used again. -/
private def newestLibrary (dir : System.FilePath) : IO (Option IO.FS.SystemTime) := do
  let some path ← IO.getEnv "LEAN_PATH" | return none
  let mut newest : IO.FS.SystemTime := ⟨0, 0⟩
  for root in (path.splitOn ":").map (System.FilePath.mk ·) do
    if root == dir || !(← root.isDir) then continue
    for f in ← root.walkDir do
      if f.extension == some "olean" then
        let built := (← f.metadata).modified
        if compare newest built == .lt then newest := built
  return some newest

/-- Whether a process that failed has not ended by itself with an error: it was killed, or it crashed. `lean` ends with
1 where a proof or the kernel fails, and also after an internal panic, such as running out of memory. -/
private def crashed (out : IO.Process.Output) : Bool :=
  out.exitCode != 1 || 1 < ((out.stdout ++ out.stderr).splitOn "INTERNAL PANIC").length

/-- Compiles the module `name`. Where one of its comparisons with the source reaches the limit of `segment`
statements, that theorem is proved by a chain of modules, one process each, and the module then composes them. A
segment starts when the one before has written the goals that it leaves open, so the two run side by side; no third
one starts before the first of them is done. Each segment of a proof is made with the same attempt; if one fails with an
error, all of them are made again with the next. If one is killed or crashes, no other attempt is made, which could
not cure that: `--resume` goes on from there.

A segment that fails is seen when the next one has written its goals or ended. The one at work is then waited for, not
killed: `lake` has `lean` as a child of its own, and killing both would take a process group of their own, which an
interrupt at the terminal would then not reach. -/
private partial def compileSegmented (dir : System.FilePath) (header : String)
    (compile : String → Array String → IO IO.Process.Output) (segment : Nat) (reusable : Option IO.FS.SystemTime)
    (reused : IO.Ref Nat) (name : String) (depth : Nat := 0) : IO IO.Process.Output := do
  let file (name : String) := dir / s!"{name}.lean"
  let olean (name : String) := dir / s!"{name}.olean"
  let limit := #[s!"-Dweak.svm_same.segment={segment}"]
  let stopped (why : String) : IO.Process.Output := { exitCode := 1, stdout := why ++ "\n", stderr := "" }
  -- What an interrupted run found about the module is not found again.
  let record := dir / s!"{name}_segment_over{depth}"
  let out ← if reusable.isSome && (← record.pathExists)
    then pure (stopped (← IO.FS.readFile record))
    else compile name limit
  if out.exitCode == 0 then return out
  let some (theorem', first) := CertSegments.overLimit? (out.stdout ++ out.stderr) | return out
  let found (attempt : Nat) :=
    IO.FS.writeFile record s!"svm_same: over the limit of svm_same.segment in {theorem'}, attempt {attempt}"
  found first
  let short := (theorem'.splitOn ".").getLast!
  let text ← IO.FS.readFile (file name)
  let parts ← match CertSegments.split text short with
    | .ok parts => pure parts
    | .error why => return stopped s!"{theorem'} is over the limit of {segment} statements, but {why}"
  let prefix' := s!"{name}_segment_{short}"
  -- Whether the module `m` is what an interrupted run has compiled from `source`.
  let finished (reuse : Option IO.FS.SystemTime) (m source : String) : IO Bool := do
    let some library := reuse | return false
    unless (← (olean m).pathExists) && (← (file m).pathExists) do return false
    unless (← IO.FS.readFile (file m)) == source do return false
    return compare library (← (olean m).metadata).modified == .lt
  let pre := s!"{prefix'}_pre"
  unless ← finished reusable pre (CertSegments.pre parts) do
    if ← (olean pre).pathExists then IO.FS.removeFile (olean pre)
    IO.FS.writeFile (file pre) (CertSegments.pre parts)
    let out ← compile pre limit
    if out.exitCode != 0 then return out
  let mut failed := out
  for attempt in [first:3] do
    -- A resumed run starts with the attempt that was reached.
    found attempt
    let state := dir / s!"{prefix'}_{attempt}"
    let options := limit ++ #[s!"-Dweak.svm_same.segmentState={state}", "-Dweak.svm_same.segmentSplit=true",
      s!"-Dweak.svm_same.attempt={attempt}"]
    let mut segments : Array String := #[]
    -- The segment before the one that is started, if it is still at work.
    let mut before : Option (Task (Except IO.Error IO.Process.Output)) := none
    let mut opened : Option String := none
    let mut k := 1
    -- Once one segment is made again, so are all after it.
    let mut reuse := reusable
    -- The first segment that failed, or the first that was killed or crashed, if one was.
    let mut refused : Option (Nat × IO.Process.Output) := none
    let worse (old : Option (Nat × IO.Process.Output)) (i : Nat) (out : IO.Process.Output) :=
      if out.exitCode == 0 || old.any (fun (_, o) => crashed o || !crashed out) then old else some (i, out)
    repeat
      let module := s!"{prefix'}_{attempt}_{k}"
      -- The segment writes these two if it stops.
      let rest : System.FilePath := s!"{state}.{k}"
      let goals := s!"{prefix'}_{attempt}_open{k}"
      let next := CertSegments.segment parts header short k pre opened
      let mut this : Option (Task (Except IO.Error IO.Process.Output)) := none
      if (← finished reuse module next) && (!(← rest.pathExists) || (← (olean goals).pathExists)) then
        reused.modify (· + 1)
        IO.println s!"{theorem'}: segment {k}, attempt {attempt}, proved by the interrupted run"
      else
        reuse := none
        for old in [rest, olean module, olean goals] do
          if ← old.pathExists then IO.FS.removeFile old
        IO.FS.writeFile (file module) next
        IO.println s!"{theorem'}: segment {k}, attempt {attempt}"
        let k' := k
        this := some (← IO.asTask (prio := Task.Priority.dedicated) do
          let out ← compile module options
          -- The same clock as the segment's own lines: after its last one the module is written.
          (← IO.FS.Handle.mk s!"{state}.log" .append).putStrLn s!"{← IO.monoMsNow} segment {k'}: process has ended"
          -- The next attempt goes on after a failure: what this one said is kept.
          if out.exitCode != 0 then IO.FS.writeFile (dir / s!"{module}.log") (out.stdout ++ out.stderr)
          return out)
      -- Until the goals for the next segment are there, or this one is done.
      if let some task := this then
        while !(← IO.hasFinished task) && !(← (olean goals).pathExists) do IO.sleep 200
      -- At most two at work: the one before has to end first.
      if let some task := before then
        refused := worse refused (k - 1) (← IO.ofExcept task.get)
      before := this
      segments := segments.push module
      -- A segment that is done without goals left has proved the rest.
      let ended ← match this with
        | some task => IO.hasFinished task
        | none => pure true
      if ended then
        if let some task := this then
          refused := worse refused k (← IO.ofExcept task.get)
          before := none
      if refused.isSome || (ended && !(← (olean goals).pathExists)) then break
      opened := some goals
      k := k + 1
    -- No segment is left at work, and every one that was started must have passed.
    if let some task := before then
      refused := worse refused (segments.size) (← IO.ofExcept task.get)
    match refused with
    | some (i, out) =>
      if crashed out then
        IO.println s!"{theorem'}: segment {i}, attempt {attempt}, was killed or crashed (exit code {out.exitCode}), \
          so no other attempt is made. Run again with `--written {dir} --resume` to go on from there"
        return out
      failed := out
    | none =>
      IO.FS.writeFile (file name) (CertSegments.composed parts header short pre segments.toList)
      return ← compileSegmented dir header compile segment reusable reused name (depth + 1)
  return failed

/-- Compile the modules in `dir` and check what the last one, `modName`, proves. -/
private def prove (entry : Name) (so : ByteArray) (dir : System.FilePath) (modName : String) (thmName : String)
    (beside : List (String × List String)) (jobs : Nat) (native : Bool) (threads : Nat) (header : String)
    (segment : Nat) (resume : Bool) : IO UInt32 := do
  -- The other modules of this certificate are found beside `file`.
  let leanPath := dir.toString ++ (← IO.getEnv "LEAN_PATH").elim "" (":" ++ ·)
  let mut load : Array String := #[]
  if native then
    match ← nativeLibrary leanPath with
    | .ok library => load := #[s!"--load-dynlib={library}"]
    | .error why =>
      IO.eprintln s!"kernel-proof FAIL ({entry}): {why}"
      return 1
  let file := dir / s!"{modName}.lean"
  let olean := dir / s!"{modName}.olean"
  -- `jobs` bounds the processes, and a proof in segments runs two of them at a time.
  let free ← IO.mkRef (max jobs 1)
  let spawn (name : String) (options : Array String) : IO IO.Process.Output :=
    IO.Process.output
      { cmd := "lake",
        -- The text of the certificate is the same for every number of threads, and so is the proof. `weak.`: not every
        -- module imports `svm_same`.
        args := #["env", "lean"] ++ load ++ options ++ #[s!"-Dweak.svm_same.threads={threads}", "-R", dir.toString, "-o",
          (dir / s!"{name}.olean").toString,
          (dir / s!"{name}.lean").toString],
        env := #[("LEAN_PATH", some leanPath)] }
  let run (name : String) (options : Array String) : IO IO.Process.Output := do
    while !(← free.modifyGet fun n => (n != 0, n - 1)) do IO.sleep 200
    try spawn name options finally free.modify (· + 1)
  let reusable ← if resume then newestLibrary dir else pure none
  let reused ← IO.mkRef 0
  let compile (name : String) : IO IO.Process.Output :=
    if segment == 0 then run name #[] else compileSegmented dir header run segment reusable reused name
  let mut outs ← compileAll compile jobs beside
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
  let thm := Name.str (Name.mkSimple modName) thmName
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
    IO.println s!"kernel-proof PASS: {thm} for .so SHA-256 {CertificateSHA256.toHex (CertificateSHA256.sha256 so)}"
    -- The last line of a run that has used segments of an earlier one says so.
    let count ← reused.get
    if 0 < count then IO.println s!"{count} segments reused from {dir}"
    return 0

/-- Generate, compile and check. `so?` is the deployed image (default: the compiler output).
    With `native` the tactics run as native code. `place` says whether the modules are written, proved or both.
    Returns the process exit code. -/
def certify (env : Environment) (targetMod : String) (entry : Name)
    (res : CertifiedCompileResult) (so? : Option System.FilePath) (jobs : Nat := 8) (native := false)
    (threads : Nat := 1) (place : Place := .cache) (segment : Nat := 0) (resume := false) :
    IO UInt32 := do
  let so ← match so? with
    | some p => IO.FS.readBinFile p
    | none => pure res.elfBytes
  let sha := CertificateSHA256.toHex (CertificateSHA256.sha256 so)
  IO.println s!".so SHA-256 : {sha} ({so.size} bytes)"
  let fail (why : String) : IO UInt32 := do
    IO.eprintln s!"kernel-proof FAIL ({entry}): {why}"
    return 1
  if let .writeOnly dir := place then
    if ← dir.pathExists then return ← fail s!"{dir} exists, --write-only takes a new folder"
  let modName ← match place with
    | .written dir =>
      match ← writtenName dir with
      | .ok name => pure name
      | .error why => return ← fail why
    -- Unpredictable, so that no source module can declare names in this namespace in advance.
    | _ => pure (modPrefix ++ CertificateSHA256.toHex (← IO.getRandomBytes 8))
  let mods ← match renderKernelModules env modName targetMod entry res so jobs with
    | .ok s =>
      pure s
    | .error e => return ← fail e
  -- An import that `CertImports` does not list could be missing or out of date on the user's machine.
  let written := (mods.beside.map fun (name, _, text) => (name, text)) ++ [(modName, mods.final)]
  let unlisted := written.flatMap (libraryImports ·.2) |>.filter fun m =>
    m != targetMod && !everyImport.contains m
  unless unlisted.isEmpty do
    return ← fail s!"the certificate imports {unlisted.eraseDups}, not in `everyImport`"
  let dir ← match place with
    | .writeOnly dir | .written dir => pure dir
    | .cache =>
      let dir : System.FilePath :=
        ".lake" / "build" / "cert-cache" / sha / runDirName (toString entry) (← IO.Process.getPID)
      -- Process ids are reused, so drop anything an earlier run left here.
      if ← dir.pathExists then IO.FS.removeDirAll dir
      pure dir
  if let .written _ := place then
    if let .error why ← checkWritten dir written resume then return ← fail why
  else
    IO.FS.createDirAll dir
    for (name, text) in written do
      IO.FS.writeFile (dir / s!"{name}.lean") text
  IO.println s!"certificate : {dir / s!"{modName}.lean"}"
  unless mods.beside.isEmpty do
    IO.println s!"              and {mods.beside.length} modules beside it, up to {jobs} at a time"
  if let .writeOnly _ := place then
    IO.println s!"To prove them: the same command with --written {dir} for --write-only {dir}"
    IO.println s!"written, NOT proved: {entry} for .so SHA-256 {sha}"
    return notProvedExitCode
  prove entry so dir modName (targetName (statesCertifiedElf res))
    (mods.beside.map fun (name, needs, _) => (name, needs)) jobs native threads mods.header segment resume

/-- The lowered program and the read-back of its functions. -/
private def readBackParts (env : Environment) (entry : Name) :
    Except String (MonoProgram × List MeaningGen.FunctionText × String) := do
  let (m, _) ← LowerExtract.extractForLower env entry
  return (m, ← MeaningGen.renderEach m (toString entry) (meaningSig env))

private def readBackDecls (m : MonoProgram) (functions : List MeaningGen.FunctionText) (rest : String) : String :=
  CertDump.renderMonoProg m ++ "\n\n" ++
  "def monoRodata : _root_.LeanSVM.Compiler.LowerSemantics.MonoRodata := []\n\n" ++
  String.join (functions.map (·.marked)) ++ rest

/-- `svm_read_back f` declares here what a certificate says about the source of `f`: its lowered code `monoProg`,
the theorem `meaningCorrespondenceOrRefuses` that this code does what `f` does, and `neverErr0`. -/
elab "svm_read_back " entry:ident : command => do
  let name ← Elab.Command.liftCoreM (realizeGlobalConstNoOverload entry)
  let text ← match readBackParts (← getEnv) name with
    | .ok (m, functions, rest) => pure (readBackDecls m functions rest)
    | .error why => throwError "svm_read_back: {why}"
  let input := Parser.mkInputContext text "<read-back>"
  let mut state : Parser.ModuleParserState := {}
  repeat
    let scope ← Elab.Command.getScope
    let context := { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace }
    let (command, next, messages) := Parser.parseCommand input context state {}
    if messages.hasErrors then throwError "svm_read_back: the generated text does not parse"
    if Parser.isTerminalCommand command then break
    state := next
    Elab.Command.elabCommand command

/-- Writes the read-back of each function of a program to `out`, for `scripts/check-read-back.sh`, which
    lets Lean check it, then what the certificate concludes from it. The lines `-- function <name>` and
    `-- calls <names>` start the text of a function. The functions that are not read are printed with the
    reason. This also covers programs that `certify` refuses. -/
def writeReadBack (env : Environment) (targetMod : String) (entry : Name) (out : System.FilePath) :
    IO UInt32 := do
  match readBackParts env entry with
  | .error e =>
    IO.eprintln s!"read-back FAIL ({entry}): {e}"
    return 1
  | .ok (m, functions, rest) =>
    for f in functions do
      if let .error why := f.text then IO.println s!"not read {f.name}: {why}"
    IO.FS.writeFile out <|
      proofImports ++ CertDump.importLines targetMod true ++
      "set_option autoImplicit false\nnoncomputable section\nnamespace ReadBack\n\n" ++
      readBackDecls m functions rest ++ "end ReadBack\n"
    return 0

end LeanSVM.Compiler.CertKernel
