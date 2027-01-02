/-
  LeanSVM.Compiler.CertDump (`lean-svm#127` R4/R5/CLI):
  Emits a ready-to-compile, facts-as-data Lean 4 `FullCursorReplayCertificate` module for
  strictly certified `lean-svm` entrypoints whose syscalls fall within the automatically
  discharged Tier 1 (`checkHostSafePure`: 0-syscall / `sol_log_64_` / `sol_log_compute_units_`)
  or Tier 2 (`checkHostSafeStatic`: adding frame-local `sol_get_clock_sysvar` /
  `sol_get_rent_sysvar`) subsets. Tier 3 dynamic-pointer syscalls (`sol_sha256`,
  `sol_set_return_data`, `sol_invoke_signed_c`) state their run-time facts as `SyscallWitness`.
  The generated module proves it when `checkReturnDataArgs` or `checkSha256Args` accepts the
  program, and otherwise it is an
  UNPROVED premise on `chainRefines_of_tcb`.

  All dataflow facts (`RegFactsCert`, `NarrowFactsCert`) are computed OFFLINE during dump and
  validated (along with frame layout, cert frames, spill frame, assembler bridge,
  and host-safety checks) BEFORE writing any Lean file. Emitted code checks facts via
  `CheckedRegFacts.ofParts` / `CheckedNarrowFacts.ofParts` (ZERO `computeRegFacts` or
  `computeNarrowFacts` in the kernel), host safety via `HostSafeCert`, machine replay via
  `MachineReplayFast.FuncCertSpec`, ELF readback via `ElfReplay.readback_universal`, and
  `ChainRefines` via `toChainRefines_defaultCpi`.
-/
import LeanSVM.Compiler.LowerFactsReplay
import LeanSVM.Compiler.DataLenBoundsCertify
import LeanSVM.Compiler.ReturnDataWitness
import LeanSVM.Compiler.Sha256Witness
import LeanSVM.Compiler.CertifyBase
import LeanSVM.Compiler.ReplayLayout
import LeanSVM.Compiler.SpillCertSynth
import LeanSVM.Compiler.SpillCertPrune
import LeanSVM.Compiler.MachineReplayFast
import LeanSVM.Compiler.HostSafeCert
import LeanSVM.Compiler.StrictElfDischargeCursor
import LeanSVM.Compiler.CertChunk
import LeanSVM.Compiler.CellCheck
import LeanSVM.Compiler.StackReport
import LeanSVM.Compiler.FramePlaced
import LeanSVM.SBPF.UniqueLabels
import LeanSVM.Compiler.LabelTree

set_option autoImplicit false

namespace LeanSVM.Compiler.CertDump

open LeanSVM SBPF Verify Compiler LowerSource LowerCertificate
open MachineReplayFast HostSafeCert StrictElfDischargeCursor
open LeanSVM.Compiler.OptimizeProofs (NatTrie)

deriving instance Repr for LeanSVM.Compiler.CellNormal.Facts

private def shortenPrefixes (s : String) : String :=
  let reps : List String := [
    "Compiler.LowerSource.MonoCode.",
    "Compiler.LowerSource.MonoRhs.",
    "Compiler.LowerSource.MonoAtom.",
    "Compiler.LowerSource.MonoLit.",
    "Compiler.Stmt.",
    "Compiler.Term.",
    "Compiler.BinOp.",
    "Compiler.CmpOp.",
    "Compiler.Loc.",
    "Compiler.LowerCertificate.LowerRule.",
    "Compiler.OptStep.",
    "Compiler.OptStepCert.",
    "Compiler.WalkDir.",
    "Compiler.SpillVal.",
    "Compiler.SpillAddr.",
    "Compiler.LowerRegFacts.RegFact.",
    "Compiler.LowerNarrowMask.NarrowFact.",
    "SBPF.Insn.",
    "SBPF.AluOp.",
    "SBPF.JmpCond.",
    "SBPF.MemSize."
  ]
  -- One pass over the text: every prefix starts with `LeanSVM.`, none is a prefix of another, and each
  -- becomes `.`.
  match s.splitOn "LeanSVM." with
  | [] => s
  | head :: parts =>
    let short (part : String) : String :=
      match reps.find? (part.startsWith ·) with
      | some pre => "." ++ (part.drop pre.length).toString
      | none => "LeanSVM." ++ part
    String.join (head :: parts.map short)

private def collapseSpaces (s : String) : String :=
  let parts := s.splitOn "\n" |>.map (fun l => l.trimAscii.toString) |>.filter (!·.isEmpty)
  String.intercalate " " parts

private def spaces (n : Nat) : String :=
  String.ofList (List.replicate n ' ')

private def breakLongToken (ind : String) (maxCol : Nat) (tok : String) : List String :=
  if ind.length + tok.length ≤ maxCol || tok.contains '"' then [ind ++ tok]
  else
    let parts := tok.splitOn " "
    let rec go (cur : String) (acc : List String) : List String → List String
      | [] => if cur.isEmpty then acc else acc ++ [cur]
      | w :: ws =>
        if cur.isEmpty then go (ind ++ w) acc ws
        else if cur.length + 1 + w.length ≤ maxCol then go (cur ++ " " ++ w) acc ws
        else go (ind ++ w) (acc ++ [cur]) ws
    go "" [] parts

/-- Indentation-safe compact line wrapper (`<= maxCol`) that puts every `{` field block at
    its own consistent column so arbitrary nested Lean 4 struct literals always parse cleanly. -/
private def wrapLines (baseCol maxCol : Nat) (s : String) : String :=
  let s1 := s.replace "{ " "{\n"
  let rawLines := s1.splitOn "\n"
  -- Lines are pushed to an `Array`: appending to a `List` once per line is quadratic in the text.
  let rec goLines (depth : Nat) (out : Array String) : List String → Array String
    | [] => out
    | seg :: rest =>
      let ind := spaces (baseCol + 2 * depth)
      let tokens := seg.splitOn ", "
      let long (acc : Array String) (tok : String) : Array String :=
        (breakLongToken ind maxCol tok).foldl Array.push acc
      let rec goTok (cur : String) (acc : Array String) : List String → Array String
        | [] => if cur.isEmpty then acc else acc.push cur
        | t :: ts =>
          let piece := if ts.isEmpty then t else t ++ ","
          if cur.isEmpty then
            if ind.length + piece.length ≤ maxCol then goTok (ind ++ piece) acc ts
            else goTok "" (long acc piece) ts
          else if cur.length + 1 + piece.length ≤ maxCol then
            goTok (cur ++ " " ++ piece) acc ts
          else if ind.length + piece.length ≤ maxCol then
            goTok (ind ++ piece) (acc.push cur) ts
          else
            goTok "" (long (acc.push cur) piece) ts
      let opens := seg.toList.count '{'
      let closes := seg.toList.count '}'
      let nextDepth := (depth + opens) - closes
      goLines nextDepth (goTok "" out tokens) rest
  String.intercalate "\n" (goLines 0 #[] rawLines).toList

private def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def isIdentPart (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

private def reservedLeanKeywords : List String :=
  ["def", "theorem", "lemma", "structure", "inductive", "class", "instance", "where",
   "let", "in", "do", "fun", "match", "with", "if", "then", "else", "by", "import",
   "open", "namespace", "end", "section", "variable", "private", "protected",
   "noncomputable", "partial", "un" ++ "safe", "ax" ++ "iom", "sor" ++ "ry", "ad" ++ "mit", "return", "for",
   "while", "mut", "try", "catch", "finally", "have", "show", "from", "set_option",
   "universe", "example", "abbrev", "opaque", "deriving", "macro", "syntax", "elab",
   "mutual", "extends", "export", "initialize", "true", "false", "Prop", "Type", "Sort"]

/-- Validate a dotted Lean identifier (`Foo.Bar.baz`) before interpolating into emitted source,
    rejecting empty segments, invalid characters, and reserved Lean keywords. -/
def isValidLeanIdent (s : String) : Bool :=
  if s.isEmpty then false
  else
    let segs := s.splitOn "."
    segs.all fun seg =>
      !reservedLeanKeywords.contains seg &&
      match seg.toList with
      | [] => false
      | c :: cs => isIdentStart c && cs.all isIdentPart

private def fmtCompact (baseCol : Nat) (s : String) : String :=
  wrapLines baseCol 116 (collapseSpaces (shortenPrefixes s))

/-- A fact certificate with a definition per few block entries: one literal of the whole program does not fit
    a declaration's time limit. -/
private def renderFactsCert {α : Type} [Repr α] (name type : String) (entries : List α) : String :=
  let size := 16
  let n := (entries.length + size - 1) / size
  let groups := (List.range n).map fun k =>
    s!"def {name}_{k} : {type} :=\n  data_term% " ++ fmtCompact 2 (reprStr ((entries.drop (k * size)).take size)) ++ "\n\n"
  "".intercalate groups ++ s!"def {name} : {type} :=\n  " ++
    wrapLines 2 116 ("_root_.List.flatten [" ++ ", ".intercalate ((List.range n).map (s!"{name}_{·}")) ++ "]") ++
    "\n\n"

/-- The blocks of one declaration of a fact check: Lean's time limit and the kernel's memory are per declaration. -/
private def factGroupSize : Nat := 16

/-- The groups of a function's blocks, a theorem each by `group k offset blocks`, and the term that puts them
    together with `join` over the blocks left after the last one. -/
private def renderBlockGroups (name blocks : String) (count : Nat) (join : String)
    (group : Nat → String → String → String) : List String × String :=
  let n := (count + factGroupSize - 1) / factGroupSize
  let after (k : Nat) := "".intercalate (List.replicate k "(") ++ blocks ++
    "".intercalate (List.replicate k s!".drop {factGroupSize})")
  let thms := (List.range n).map fun k =>
    group k s!"{name}_{k}" s!"({after k}.take {factGroupSize})"
  let term := (List.range n).foldr (init := "(by kernel_rfl)") fun k rest =>
    s!"({join} {name}_{k}\n    {rest})"
  (thms, term)

/-- A part of a fact check: `data` goes into the base module, each of `units` can be checked beside the others
    from the data alone, and `glue` puts them together after them. -/
private structure FactText where
  /-- Per function, apart from the others. -/
  data : List String
  /-- Names all of `data`. -/
  whole : String
  units : List String
  /-- Per function, what puts its units together. -/
  joins : List String
  /-- The call sites of all functions. It uses all of `joins`. -/
  sites : String
  /-- Per helper, the check of the facts at its entry. They use `sites`. -/
  entries : List String
  /-- Puts all together. -/
  glue : String

/-- Texts in at most `n` parts of about as many each, in their order. -/
private def inGroups (n : Nat) (texts : List String) : List String :=
  let size := max 1 ((texts.length + n - 1) / n)
  (List.range ((texts.length + size - 1) / size)).map fun k => "".intercalate ((texts.drop (k * size)).take size)

/-- The parts of one fact certificate's checks that are modules of their own. -/
private def factParts (tag : String) (f : FactText) : List (String × List String × String) :=
  -- So many modules for the functions, and as many for the helpers' entries.
  let count := 4
  let joins := (inGroups count f.joins).zipIdx.map fun (t, k) => (s!"{tag}Joins{k}", ([] : List String), t)
  let sites := s!"{tag}Sites"
  joins ++ (sites, joins.map (·.1), f.sites) ::
    (inGroups count f.entries).zipIdx.map fun (t, k) => (s!"{tag}Entries{k}", [sites], t)

/-- One fact certificate (`reg` or `narrow`) and its two checks. The certificate is one part per function, so
    that a function is checked against its own entries; the call sites are stated per function and read
    once. -/
private def renderFactPart {α : Type} [Repr α] {σ : Type} [Repr σ] (tag : String) (p : Program)
    (entries : List ((String × BlockId) × α))
    (certType useReach checkFunc checkEntry sites : String) (useReachOf : Func → Bool)
    (sitesOf : Func → Array Bool → Bool → Block → List σ) (siteType : String) : FactText :=
  let fr := "_root_.LeanSVM.Compiler.LowerFactsReplay."
  let rr := "_root_.LeanSVM.Compiler.LowerRegFacts."
  let kind := if tag == "reg" then "Reg" else "Narrow"
  let lookup := if tag == "reg" then s!"{rr}entryFacts"
    else "_root_.LeanSVM.Compiler.LowerNarrowMask.entryNarrowFacts"
  let blockOk := if tag == "reg" then "regBlockOk" else "narrowBlockOk"
  let checkOfParts := if tag == "reg" then "checkFunc_of_parts" else "checkNarrowFunc_of_parts"
  let cert := s!"{tag}FactsCert"
  let funcs := (p.entry, "rawProg.entry") ::
    (List.range p.helpers.size).map fun i => (p.helpers[i]!, s!"rawProg.helpers[{i}]!")
  let indexed := funcs.zipIdx
  let parts := indexed.map fun ((f, _), j) =>
    renderFactsCert s!"{cert}_fn_{j}" certType (entries.filter (·.1.1 == f.name))
  let keyed := indexed.map fun ((f, _), j) => s!"({reprStr f.name}, {cert}_fn_{j})"
  let whole :=
    s!"def {cert}Parts : _root_.List (_root_.String × {certType}) :=\n  " ++
      wrapLines 2 116 ("[" ++ ", ".intercalate keyed ++ "]") ++ "\n\n" ++
    s!"def {cert} : {certType} :=\n  {cert}Parts.flatMap (·.2)\n\n" ++
    s!"theorem {cert}Keyed : {cert}Parts.all (fun q => q.2.all fun e => e.1.1 == q.1) = true := " ++
      "by decide +kernel\n\n"
  let perFunc := indexed.map fun ((f, term), j) =>
    let F := s!"({term})"
    let blocks := s!"{F}.blocks.toList"
    let reach := Compiler.LowerRegFacts.reachableSet f
    let ur := useReachOf f
    let reachData := if tag != "reg" then "" else
      s!"def reach_{j} : _root_.Array _root_.Bool :=\n  " ++ fmtCompact 2 (reprStr reach) ++ "\n\n" ++
      s!"theorem reachEq_{j} : {rr}reachableSet {F} = reach_{j} := _root_.Array.ext' (by decide +kernel)\n\n"
    let useUnit :=
      s!"theorem {tag}UseReach_{j} : {useReach} {cert} {F} = {ur} :=\n" ++
      s!"  {fr}useReachFor_of_reach reachEq_{j} (by decide +kernel)\n\n"
    let lookupThm :=
      s!"theorem {tag}Lookup_{j} (bid : _root_.LeanSVM.Compiler.BlockId) :\n" ++
      s!"    {lookup} {cert} {F} bid = {lookup} {cert}_fn_{j} {F} bid :=\n" ++
      s!"  _root_.congrArg (·.getD []) ({fr}lookupBlock_of_parts {cert}Parts {cert}Keyed " ++
      "(by kernel_rfl) bid)\n\n"
    let args := s!"{cert}_fn_{j} {F} reach_{j} {ur}"
    let (checks, checkTerm) := renderBlockGroups s!"{tag}Checks_{j}" blocks f.blocks.size
      s!"{fr}all_of_group" fun _ name group =>
        s!"theorem {name} : {group}.all\n    ({fr}{blockOk} {args}) = true := by decide +kernel\n\n"
    let funcThm :=
      s!"theorem {tag}PartFunc_{j} : {checkFunc} {cert} {F} = true :=\n" ++
      s!"  {fr}{checkOfParts} reachEq_{j} {tag}UseReach_{j} {tag}Lookup_{j}\n    {checkTerm}\n\n"
    let groups := (List.range ((f.blocks.size + factGroupSize - 1) / factGroupSize)).map fun k =>
      ((f.blocks.toList.drop (k * factGroupSize)).take factGroupSize).flatMap (sitesOf f reach ur)
    let (siteThms, siteTerm) := renderBlockGroups s!"{tag}SitesEq_{j}" blocks f.blocks.size
      s!"{fr}flatMap_of_group" fun k name group =>
        s!"def {tag}Sites_{j}_{k} : _root_.List {siteType} :=\n  " ++
          fmtCompact 2 (reprStr (groups.getD k [])) ++ "\n" ++
        s!"theorem {name} : {group}.flatMap\n    ({fr}{if tag == "reg" then "blockSites" else "narrowBlockSites"} {args}) = {tag}Sites_{j}_{k} := " ++
          "by kernel_rfl\n\n"
    let list := (List.range groups.length).foldr (init := "[]") fun k rest => s!"({tag}Sites_{j}_{k} ++ {rest})"
    let sitePart :=
      s!"def {tag}SitesPart_{j} : {fr}{kind}SitesPart {cert} :=\n" ++
      s!"  ⟨{F}, {list},\n    {fr}{sites}SitesPart_of_parts reachEq_{j} {tag}UseReach_{j} " ++
      s!"{tag}Lookup_{j}\n    {siteTerm}⟩\n\n"
    (reachData, useUnit :: checks ++ siteThms, lookupThm ++ funcThm ++ sitePart)
  let sitesAll :=
    s!"def {tag}Sites : _root_.List {siteType} :=\n  (" ++
      wrapLines 2 116 ("[" ++ ", ".intercalate (indexed.map fun (_, j) => s!"{tag}SitesPart_{j}") ++ "]") ++
      ").flatMap (·.list)\n\n" ++
    s!"theorem {tag}SitesEq : {sites}Sites rawProg {cert} = {tag}Sites :=\n"
  let sitesFull := if tag == "reg" then s!"{rr}sites" else
    "_root_.LeanSVM.Compiler.LowerNarrowMask.narrowSites"
  let sitesAll := sitesAll.replace s!"{sites}Sites rawProg" s!"{sitesFull} rawProg" ++
    s!"  {fr}{if tag == "reg" then "sites" else "narrowSites"}_of_parts _ (by kernel_rfl)\n\n"
  let helperKind := s!"Checked{kind}Helper"
  let helpers := (List.range p.helpers.size).map fun i =>
    let F := s!"(rawProg.helpers[{i}]!)"
    s!"theorem {tag}PartEntry_{i + 1} : {checkEntry} ({sitesFull} rawProg {cert}) {cert} {F} = true := by\n" ++
    s!"  rw [{tag}SitesEq]; decide +kernel\n" ++
    s!"def {tag}Part_{i + 1} : {fr}{helperKind} rawProg {cert} :=\n" ++
    s!"  ⟨{F}, {tag}PartFunc_{i + 1}, {tag}PartEntry_{i + 1}⟩\n\n"
  let names := wrapLines 4 116
    ("[" ++ ", ".intercalate ((List.range p.helpers.size).map fun i => s!"{tag}Part_{i + 1}") ++ "]")
  { data := parts.zipWith (· ++ ·) (perFunc.map (·.1)),
    whole,
    units := perFunc.flatMap (·.2.1),
    joins := perFunc.map (·.2.2),
    sites := sitesAll,
    entries := helpers,
    glue :=
  s!"def checked{kind}Facts : {fr}Checked{kind}Facts rawProg :=\n" ++
  s!"  {fr}Checked{kind}Facts.ofParts rawProg {cert} (by decide +kernel) {tag}PartFunc_0\n" ++
  s!"    {names} (by kernel_rfl)\n\n" }

/-- The cell facts with a definition per function and a large function's block entries in groups: one literal
    of the whole program does not fit a declaration's time limit. -/
private def renderCellFacts (facts : List CellNormal.FuncFacts) : String :=
  let t := "_root_.LeanSVM.Compiler.CellNormal.FuncFacts"
  let size := 16
  let func (f : CellNormal.FuncFacts) (i : Nat) : String :=
    let n := (f.length + size - 1) / size
    let groups := (List.range n).map fun k =>
      s!"def cellFacts_{i}_{k} : {t} :=\n  data_term% " ++ fmtCompact 2 (reprStr ((f.drop (k * size)).take size)) ++ "\n\n"
    let whole := if n == 0 then "[]" else " ++ ".intercalate ((List.range n).map (s!"cellFacts_{i}_{·}"))
    "".intercalate groups ++ s!"def cellFacts_{i} : {t} :=\n  " ++ wrapLines 2 116 whole ++ "\n\n"
  let names := (List.range facts.length).map (s!"cellFacts_{·}")
  "".intercalate (facts.zipIdx.map fun (f, i) => func f i) ++
  s!"def cellFacts : _root_.List {t} :=\n  " ++ wrapLines 2 116 ("[" ++ ", ".intercalate names ++ "]") ++ "\n"

/-- A `forwardOpt` step that is too large for one kernel check: the names of its parts and the block
    ranges `(first, count)` of its theorems. -/
private structure MaskPieces where
  num : Nat
  before : String
  after : String
  cert : String
  blocks : Nat
  ranges : List (Nat × Nat)

/-- The entry facts of one block theorem: the kernel needs about 10 GB for this many. -/
private def maskPieceFacts : Nat := 20000

/-- The block ranges of a step, or `none` when one theorem is enough for it. -/
private def maskRanges (f : Func) (c : OptimizeProofs.ForwardMaskCert) : Option (List (Nat × Nat)) := Id.run do
  let sizes := f.blocks.toList.map fun b => ((c.blocks.get b.id).map (·.ids.length)).getD 0
  if sizes.sum ≤ maskPieceFacts then return none
  let mut ranges : Array (Nat × Nat) := #[]
  let mut first := 0
  let mut count := 0
  let mut facts := 0
  for n in sizes do
    if count > 0 && facts + n > maskPieceFacts then
      ranges := ranges.push (first, count)
      first := first + count
      count := 0
      facts := 0
    count := count + 1
    facts := facts + n
  return some (ranges.push (first, count)).toList

/-- A step of the optimizer as text: its name, its definitions, and the pieces if it is proved in pieces. -/
private structure RenderedStep where
  name : String
  data : String
  pieces : Option MaskPieces

/-- What one step of the optimizer is checked from: `data` are its definitions, which nothing but
    `theorems` and the final module read. -/
structure StepUnit where
  data : String
  theorems : List String
  /-- Proved in pieces, so large: the step has a module to itself. -/
  large : Bool

/-- `optCert` with every function body and every step under a name of its own: Lean's time limit is per
    declaration, and one literal of the whole trace passes it. A body that several steps share is written once.
    The bodies are for the base module. The steps are not: each goes with its theorems (`StepUnit`), and
    `optCert` after them. Also, per trace and step, the step's name, text and pieces. -/
private def renderOptCert (c : OptimizeProofs.OptProgramCert) : String × String × List (List RenderedStep) := Id.run do
  let mut defs : Array String := #[]
  let mut funcs : Std.HashMap String String := ∅
  let mut steps := 0
  let func (f : Func) (defs : Array String) (funcs : Std.HashMap String String) :
      String × Array String × Std.HashMap String String :=
    let text := fmtCompact 2 (reprStr f)
    match funcs[text]? with
    | some name => (name, defs, funcs)
    | none =>
      let name := s!"optFn_{funcs.size}"
      (name, defs.push s!"def {name} : _root_.LeanSVM.Compiler.Func :=\ndata_term% {text}\n\n", funcs.insert text name)
  let mut traces : Array String := #[]
  let mut rendered : Array (List RenderedStep) := #[]
  for trace in c.entryTrace :: c.helperTraces do
    let mut names : Array String := #[]
    let mut traceSteps : Array RenderedStep := #[]
    for (st, cert) in trace do
      let (before, d, fs) := func st.before defs funcs
      let (after, d, fs) := func st.after d fs
      defs := d
      funcs := fs
      let name := s!"optStep_{steps}"
      let num := steps
      steps := steps + 1
      let mut certText := fmtCompact 4 (reprStr cert)
      let mut piece : Option MaskPieces := none
      let mut data := ""
      if let .forwardMask m := cert then
        let mask := s!"optMask_{num}"
        data := s!"def {mask} : _root_.LeanSVM.Compiler.OptimizeProofs.ForwardMaskCert :=\n" ++
          s!"data_term% {fmtCompact 2 (reprStr m)}\n\n"
        certText := s!"_root_.LeanSVM.Compiler.OptimizeProofs.OptStepCert.forwardMask {mask}"
        piece := (maskRanges st.before m).map fun ranges =>
          { num, before, after, cert := mask, blocks := st.before.blocks.size, ranges }
      data := data ++ s!"def {name} : _root_.LeanSVM.Compiler.OptStep × " ++
        "_root_.LeanSVM.Compiler.OptimizeProofs.OptStepCert := data_term%\n" ++
        s!"  ⟨⟨{fmtCompact 4 (reprStr st.kind)}, {before}, {after}⟩,\n  {certText}⟩\n\n"
      traceSteps := traceSteps.push { name, data, pieces := piece }
      names := names.push name
    traces := traces.push (wrapLines 4 116 ("[" ++ ", ".intercalate names.toList ++ "]"))
    rendered := rendered.push traceSteps.toList
  let mut helpers : Array String := #[]
  for f in c.optHelpers do
    let (name, d, fs) := func f defs funcs
    defs := d
    funcs := fs
    helpers := helpers.push name
  return ("".intercalate defs.toList,
    "def optCert : _root_.LeanSVM.Compiler.OptimizeProofs.OptProgramCert where\n" ++
    s!"  entryTrace :=\n    {traces[0]!}\n" ++
    "  optHelpers :=\n    " ++ wrapLines 4 116 ("#[" ++ ", ".intercalate helpers.toList ++ "]") ++ "\n" ++
    "  helperTraces :=\n    " ++ wrapLines 4 116 ("[" ++ ", ".intercalate (traces.toList.drop 1) ++ "]") ++ "\n\n", rendered.toList)

/-- Instructions in one definition of `wholeInsns`. -/
private def insnPiece : Nat := 256

/-- `wholeInsns` as a chain of definitions, each some instructions and then the next: one literal of a large
    program is too deep for the kernel. -/
private def renderWholeInsns (insns : Array SBPF.Insn) : String :=
  let all := insns.toList
  let count := (all.length + insnPiece - 1) / insnPiece
  let ty := "_root_.List _root_.LeanSVM.SBPF.Insn"
  "".intercalate ((List.range count).reverse.map fun k =>
    let next := if k + 1 == count then "[]" else s!"wholeInsnsFrom_{k + 1}"
    let piece := (all.drop (k * insnPiece)).take insnPiece
    s!"def wholeInsnsFrom_{k} : {ty} := data_term%\n" ++
    "".intercalate (piece.map fun i => s!"  .cons ({fmtCompact 4 (reprStr i)}) (\n") ++
    s!"  {next}" ++ "".intercalate (List.replicate piece.length ")") ++ "\n\n") ++
  "def wholeInsns : _root_.Array _root_.LeanSVM.SBPF.Insn := _root_.List.toArray " ++
    (if count == 0 then "[]" else "wholeInsnsFrom_0") ++ "\n\n"

/-- Block entries that one definition of a spill certificate holds. -/
private def spillGroupBlocks : Nat := 16

/-- A spill certificate with every function under a name of its own, and a large function's block entries in
    groups: one literal of the whole program does not fit a declaration's time limit. -/
private def renderSpillCert (name : String) (c : SpillReachability.SpillProgCert) : String :=
  let r := "_root_.LeanSVM.Compiler.SpillReachability."
  let func (fname : String) (f : SpillReachability.SpillFuncCert) : String :=
    let n := (f.blocks.length + spillGroupBlocks - 1) / spillGroupBlocks
    let groups := (List.range n).map fun k =>
      s!"def {fname}Blocks_{k} : _root_.List (_root_.LeanSVM.Compiler.BlockId × _root_.LeanSVM.Compiler.SpillTransfer.SpillEnv) :=\n  data_term% " ++
      fmtCompact 2 (reprStr ((f.blocks.drop (k * spillGroupBlocks)).take spillGroupBlocks)) ++ "\n\n"
    let blocks := if n == 0 then "[]" else " ++ ".intercalate ((List.range n).map (s!"{fname}Blocks_{·}"))
    let field (label : String) (text : String) := s!"  {label} :=\n    " ++ fmtCompact 4 text ++ "\n"
    "".intercalate groups ++
    s!"def {fname} : {r}SpillFuncCert where\n  blocks :=\n    " ++ wrapLines 4 116 blocks ++ "\n" ++
    field "summary" (reprStr f.summary) ++ field "writtenBlocks" (reprStr f.writtenBlocks) ++
    field "calleeWritesEq0" (reprStr f.calleeWritesEq0) ++ field "calleeWritesNe0" (reprStr f.calleeWritesNe0) ++
    field "nonDupParamsEq0" (reprStr f.nonDupParamsEq0) ++ field "acc0NonDupEq0" (reprStr f.acc0NonDupEq0) ++
    field "boxWrittenBlocks" (reprStr f.boxWrittenBlocks) ++ field "calleeBoxWrites" (reprStr f.calleeBoxWrites) ++
    field "calleeBoxWritesEq0" (reprStr f.calleeBoxWritesEq0) ++
    field "calleeBoxWritesNe0" (reprStr f.calleeBoxWritesNe0) ++ "\n"
  let helpers := c.helpers.zipIdx
  func s!"{name}Fn_0" c.entry ++
  "".intercalate (helpers.map fun (h, i) => func s!"{name}Fn_{i + 1}" h.2) ++
  s!"def {name}Need : _root_.LeanSVM.Compiler.AllocBound.AllocCert :=\n  " ++
  fmtCompact 2 s!"⟨{reprStr c.need.entry}, {reprStr c.need.helpers}⟩" ++ "\n\n" ++
  s!"def {name} : {r}SpillProgCert where\n" ++
  s!"  frameLo := {reprStr c.frameLo}\n  entry := {name}Fn_0\n  helpers :=\n    " ++
  wrapLines 4 116 ("[" ++ ", ".intercalate (helpers.map fun (h, i) => s!"({reprStr h.1}, {name}Fn_{i + 1})") ++ "]") ++
  s!"\n  useAccWalk := {reprStr c.useAccWalk}\n  allocLo := {reprStr c.allocLo}\n  need := {name}Need\n\n"

/-- The text of a spill check in three places. `data` are definitions that go with the certificate's data,
    each of `units` needs that data only and may be compiled apart, and `compose` puts them together. -/
private structure SpillText where
  data : String
  units : List String
  compose : String

/-- A function with more blocks than this has its check in several declarations, this many blocks in each. -/
private def spillChunkBlocks : Nat := 4
/-- A block with more statements than this runs in pieces of `spillPieceStmts`, each a declaration. -/
private def spillLongBlock : Nat := 48
private def spillPieceStmts : Nat := 16

/-- The blocks in groups: a long block alone, the others `spillChunkBlocks` together. `(first, count, long)`. -/
private def spillGroups (blocks : List Block) : List (Nat × Nat × Bool) := Id.run do
  let mut out : Array (Nat × Nat × Bool) := #[]
  let mut first := 0
  let mut count := 0
  let mut i := 0
  for b in blocks do
    if spillLongBlock < b.stmts.size then
      if count != 0 then out := out.push (first, count, false)
      out := out.push (i, 1, true)
      first := i + 1
      count := 0
    else
      count := count + 1
      if count == spillChunkBlocks then
        out := out.push (first, count, false)
        first := i + 1
        count := 0
    i := i + 1
  if count != 0 then out := out.push (first, count, false)
  return out.toList

/-- A long block's run in pieces, ending in `{tag}Run_0` from the state `start`. Returns the text and the last
    state's name. -/
private def renderSpillRun (tag args blk : String) (cert : SpillReachability.SpillProgCert) (p : Program) (u : Nat)
    (data : SpillReachability.SpillNodeData) (f : Func) (b : Block)
    (start : SpillReachability.SpillState) : String × Bool := Id.run do
  let r := "_root_.LeanSVM.Compiler.SpillReachability."
  let stmts := b.stmts.toList
  let pieces := (stmts.length + spillPieceStmts - 1) / spillPieceStmts
  let mut states : Array SpillReachability.SpillState := #[start]
  let mut st := start
  for k in List.range pieces do
    match SpillReachability.spillNodeRun cert p u data f st ((stmts.drop (k * spillPieceStmts)).take spillPieceStmts) with
    | some next =>
      st := next
      states := states.push next
    | none => return ("-- the run of this block fails\n", false)
  let stmtsText := s!"{blk}.stmts.toList"
  let mut out := ""
  for k in List.range (pieces + 1) do
    out := out ++ s!"def {tag}St_{k} : {r}SpillState :=\n  " ++ fmtCompact 2 (reprStr states[k]!) ++ "\n"
  for k in List.range pieces do
    out := out ++ s!"theorem {tag}Piece_{k} : {r}spillNodeRun {args} {tag}St_{k}\n" ++
      s!"    (({stmtsText}.drop {k * spillPieceStmts}).take {spillPieceStmts}) = _root_.Option.some {tag}St_{k + 1} := by kernel_rfl\n"
  out := out ++ s!"theorem {tag}Run_{pieces} : {r}spillNodeRun {args} {tag}St_{pieces}\n" ++
    s!"    ({stmtsText}.drop {pieces * spillPieceStmts}) = _root_.Option.some {tag}St_{pieces} := by kernel_rfl\n"
  for k in (List.range pieces).reverse do
    out := out ++ s!"theorem {tag}Run_{k} : {r}spillNodeRun {args} {tag}St_{k}\n" ++
      s!"    ({stmtsText}.drop {k * spillPieceStmts}) = _root_.Option.some {tag}St_{pieces} :=\n" ++
      s!"  {r}spillNodeRun_step (n := {spillPieceStmts}) {tag}Piece_{k} {tag}Run_{k + 1}\n"
  return (out, states[pieces]!.2.2)

/-- The theorems `name 0 … name (parts.size - 1)`, one per range `(start, length)` of neighbouring ranges, joined
in pairs by `lemmaName`: the text of the proof, its start and its length. -/
private partial def joinRanges (lemmaName : String) (name : Nat → String) (parts : Array (Nat × Nat))
    (lo hi : Nat) : String × Nat × Nat :=
  if hi ≤ lo + 1 then
    let (start, len) := parts[lo]!
    (name lo, start, len)
  else
    let mid := (lo + hi) / 2
    let (a, start, m) := joinRanges lemmaName name parts lo mid
    let (b, _, n) := joinRanges lemmaName name parts mid hi
    (s!"({lemmaName} {start} {m} {n}\n    {a}\n    {b})", start, m + n)

/-- The proofs of a list check over `ranges` and over the rest of the list, as one, by the `add` and `step`
lemmas of `CertChunk`. -/
def renderJoined (add step : String) (ranges : Array (Nat × Nat)) (part : Nat → String) (rest : String) :
    String :=
  let ch := "_root_.LeanSVM.Compiler.CertChunk."
  if ranges.isEmpty then rest else
    let (proof, start, len) := joinRanges (ch ++ add) part ranges 0 ranges.size
    s!"({ch}{step} {start} {len}\n    {proof}\n    {rest})"

/-- The theorem that writes out `list.filterMap self`, from its parts. The kernel compares the parts with the
written list: the elaborator would recurse once per element (`scripts/cert-join-test.lean`). -/
def renderFilterMapAll (theoremName list self : String) (value : List Nat) (ranges : Array (Nat × Nat))
    (part : Nat → String) (rest : String) : String :=
  s!"theorem {theoremName} : {list}.filterMap {self} = {reprStr value} :=\n  " ++
  "_root_.Eq.trans " ++
  renderJoined "filterMap_take_add" "filterMap_drop_step" ranges part rest ++ " (by kernel_rfl)\n"

/-- `spillNodeCheck` of a large function in parts (`SpillReachability.spillNodeCheck_of_parts`). -/
private def renderSpillParts (name frame ec hs cert prog : String) (u : Nat) (data : SpillReachability.SpillNodeData)
    (certV : SpillReachability.SpillProgCert) (p : Program) (fc : SpillReachability.SpillFuncCert) (f : Func) :
    SpillText :=
  let r := "_root_.LeanSVM.Compiler.SpillReachability."
  let ch := "_root_.LeanSVM.Compiler.CertChunk."
  let sp := "(_root_.LeanSVM.Compiler.ExecutionContract.sbpfInitStackSp.toNat : _root_.Int)"
  let all := s!"{frame} {ec} {hs}\n    {sp} {cert} {prog}"
  let d := s!"{name}Data_{u}"
  let fcName := s!"{name}Fc_{u}.1"
  let fName := s!"{name}Fc_{u}.2"
  let node := s!"{fcName} {fName}"
  let blocks := f.blocks.toList
  let groups := spillGroups blocks
  let anyLong := groups.any (·.2.2)
  let runArgs := s!"{cert} {prog} {u} {d} {fName}"
  let blkName (i : Nat) := s!"({fName}.blocks.toList[{i}]!)"
  let range (g : Nat × Nat × Bool) := s!"(({fName}.blocks.toList.drop {g.1}).take {g.2.1})"
  -- A long block: its two runs, then what the block check and the clean blocks need of them.
  let longText (i : Nat) : String :=
    match blocks[i]? with
    | none => ""
    | some b =>
      match SpillReachability.lookupKey fc.blocks b.id with
      | none => "-- block without an entry state\n"
      | some e =>
        let w := SpillReachability.blockWritten fc b.id
        let c := !certV.useAccWalk || decide (b.id ∈ data.clean)
        let tag := s!"{name}Check_{u}_{i}_"
        let (checkRun, _) := renderSpillRun tag runArgs (blkName i) certV p u data f b (e, w, c)
        let pieces := (b.stmts.size + spillPieceStmts - 1) / spillPieceStmts
        let common := s!"(e := {tag}St_0.1) (w := {tag}St_0.2.1)"
        checkRun ++
        s!"theorem {tag}Exit : {r}spillNodeExit {cert} {d} {node} {blkName i}\n" ++
        s!"    {tag}St_{pieces} = true := by decide +kernel\n" ++
        s!"theorem {tag}Block : {r}spillNodeBlock {cert} {prog} {u}\n    {d} {node} {blkName i} = true :=\n" ++
        s!"  {r}spillNodeBlock_of_run {common} (c := {tag}St_0.2.2) (by kernel_rfl) (by kernel_rfl)\n" ++
        s!"    (by kernel_rfl) {tag}Run_0 {tag}Exit\n" ++
        (let tag2 := s!"{name}Clean_{u}_{i}_"
         let (cleanRun, flag) := renderSpillRun tag2 runArgs (blkName i) certV p u data f b (e, w, true)
         let value := if flag then s!"_root_.Option.some {blkName i}.id" else "_root_.Option.none"
         cleanRun ++
         s!"theorem {tag2}Self : {r}spillNodeSelf {cert} {prog} {u}\n    {d} {node} {blkName i} = {value} :=\n" ++
         s!"  {r}spillNodeSelf_of_run (e := {tag2}St_0.1) (w := {tag2}St_0.2.1) (by kernel_rfl) (by kernel_rfl)\n" ++
         s!"    {tag2}Run_0\n")
  let blockThm (g : Nat × Nat × Bool) (k : Nat) : String :=
    s!"theorem {name}Blocks_{u}_{k} : {range g}.all\n" ++
    s!"    ({r}spillNodeBlock {cert} {prog} {u}\n    {d} {node}) = true :=\n" ++
    (if g.2.2 then s!"  {ch}all_take_one {g.1} (by decide +kernel) {name}Check_{u}_{g.1}_Block\n"
     else "  by decide +kernel\n")
  let longs := "".intercalate (groups.filterMap fun g => if g.2.2 then some (longText g.1) else none)
  let ranges := (groups.map fun g => (g.1, g.2.1)).toArray
  -- The clean blocks: one decision, or with a long block a group at a time.
  let cleanThm : String :=
    if !anyLong then
      s!"theorem {name}DataClean_{u} : {r}spillNodeClean {cert} {prog} {u} {d}\n    {node} = {d}.clean := by decide +kernel\n"
    else
      let self := s!"({r}spillNodeSelf {cert} {prog} {u} {d} {node})"
      let value (g : Nat × Nat × Bool) : List BlockId :=
        ((blocks.drop g.1).take g.2.1).filterMap (SpillReachability.spillNodeSelf certV p u data fc f)
      let parts := "".intercalate (groups.zipIdx.map fun (g, k) =>
        s!"theorem {name}Selves_{u}_{k} : {range g}.filterMap {self}\n    = {reprStr (value g)} := " ++
        (if g.2.2 then
          s!"by\n  rw [{ch}filterMap_take_one {g.1} (by decide +kernel), {name}Clean_{u}_{g.1}_Self]\n  kernel_rfl\n"
        else "by decide +kernel\n"))
      let last := blocks.length
      let selfAll := (blocks.filterMap (SpillReachability.spillNodeSelf certV p u data fc f))
      parts ++
      s!"theorem {name}SelfRest_{u} : ({fName}.blocks.toList.drop {last}).filterMap {self} = [] := by decide +kernel\n" ++
      renderFilterMapAll s!"{name}SelfAll_{u}" s!"{fName}.blocks.toList" self selfAll ranges
        (s!"{name}Selves_{u}_" ++ toString ·) s!"{name}SelfRest_{u}" ++
      s!"theorem {name}DataClean_{u} : {r}spillNodeClean {cert} {prog} {u} {d}\n    {node} = {d}.clean :=\n" ++
      s!"  {r}spillNodeClean_of_self {name}SelfAll_{u} (by decide +kernel)\n"
  let allText := renderJoined "all_take_add" "all_drop_step" ranges (s!"{name}Blocks_{u}_" ++ toString ·)
    s!"{name}Rest_{u}"
  -- The data's checks and the long blocks are one unit, and every other group of blocks is one of its own.
  { data :=
  s!"theorem {name}Some_{u} : ({r}spillNode {cert} {prog} {u}).isSome = true := by decide +kernel\n" ++
  s!"def {name}Fc_{u} := ({r}spillNode {cert} {prog} {u}).get {name}Some_{u}\n" ++
  s!"def {d} : {r}SpillNodeData :=\n  data_term% " ++ fmtCompact 2 (reprStr data) ++ "\n",
    units :=
  (s!"theorem {name}DataBounds_{u} : {r}nodeSpBounds " ++ sp ++ s!" ({r}depthsOfNode {prog} {frame}.maxDepth {u})\n" ++
  s!"    = ({d}.lo, {d}.hi) := by decide +kernel\n" ++
  s!"theorem {name}DataAnc_{u} : {r}ancSpillIntervals {prog} {frame} {ec}\n    {hs} {u} = {d}.anc := by decide +kernel\n" ++
  s!"theorem {name}DataReach_{u} : {r}allReachSpillIntervalsFor {prog} {frame} {ec}\n" ++
  s!"    {hs} {u} = {d}.reach := by decide +kernel\n" ++
  longs ++ cleanThm ++
  s!"theorem {name}DataEq_{u} : {r}spillNodeData {all} {u}\n    {node} = {d} :=\n" ++
  s!"  {r}spillNodeData_of_parts {name}DataBounds_{u} {name}DataAnc_{u} {name}DataReach_{u} {name}DataClean_{u}\n" ++
  s!"theorem {name}Func_{u} : {r}spillNodeHead {cert} {prog} {u}\n    {d} {node} = true := by decide +kernel\n" ++
  "".intercalate (groups.zipIdx.filterMap fun (g, k) => if g.2.2 then some (blockThm g k) else none)) ::
    groups.zipIdx.filterMap (fun (g, k) => if g.2.2 then none else some (blockThm g k)),
    compose :=
  s!"theorem {name}Rest_{u} : ({fName}.blocks.toList.drop {blocks.length}).all\n" ++
  s!"    ({r}spillNodeBlock {cert} {prog} {u}\n    {d} {node}) = true := by decide +kernel\n" ++
  s!"theorem {name}Node_{u} : {r}spillNodeCheck {all} {u} = true :=\n" ++
  s!"  {r}spillNodeCheck_of_parts (_root_.Option.some_get {name}Some_{u}).symm {name}DataEq_{u}\n" ++
  s!"    {name}Func_{u}\n    {allText}\n" }

/-- `rawCellCheck` with each of its facts a theorem of its own: the structure's checks together pass one
    declaration's time limit. -/
private def renderCellFields (param : VReg) (helpers : Nat) : List String × String :=
  let c := "_root_.LeanSVM.Compiler."
  let hs := "(normProg.helpers.toList.map " ++ c ++ "CellCheck.noSpill)"
  let ec := "(" ++ c ++ "CellCheck.noSpill normProg.entry)"
  -- A theorem for each function: the check of all of them together passes the memory of one declaration.
  let n := c ++ "CellNormal."
  let parts := s!"(List.range rawProg.helpers.toList.length).all\n    ({n}checkAt cellFacts.tail rawProg.helpers.toList normProg.helpers.toList)"
  let normTheorems :=
    s!"theorem cellNorm_entry : {n}checkFirst cellFacts rawProg.entry normProg.entry = true := by decide +kernel\n" ::
    ((List.range helpers).map fun i =>
      s!"theorem cellNorm_{i} : {n}checkAt cellFacts.tail rawProg.helpers.toList normProg.helpers.toList {i} = true := by\n" ++
      "  decide +kernel\n")
  let chain := (List.range helpers).foldl (fun t i => s!"({n}all_range_succ {t} cellNorm_{i})")
    s!"({n}all_range_zero _)"
  let normProof :=
    s!"\n  {n}checkNormal_of_parts cellNorm_entry (by decide +kernel) (by decide +kernel)\n" ++
    s!"    (show {parts} = true from\n    {chain}) (by decide +kernel)"
  let fields : List (String × String × String) := [
    ("hNorm", s!"{c}CellNormal.checkNormal cellFacts rawProg normProg = true", normProof),
    ("hAllocates", "normProg.allocates = true", "by decide +kernel"),
    ("hLayout", s!"{c}RuntimeFrameSafety.checkFrameLayout cellFrame normProg = true", "by decide +kernel"),
    ("hFrames", s!"{c}RuntimeFrameSafety.checkCertFrames cellFrame {ec}\n    {hs} = true", "by decide +kernel"),
    ("hParams", s!"normProg.entry.params = #[{param}]", "by kernel_rfl"),
    ("hEnv", "cellSpill.entry.summary.calleeEntry =\n    { entries := [(" ++ s!"{param}" ++
      s!", {c}SpillVal.inputPtr 0 0)] }", "by kernel_rfl"),
    ("hHost", s!"{c}HostSafeCert.checkHostSafeAlloc cellFrame {ec}\n    {hs}\n    " ++
      s!"({c}ExecutionContract.sbpfInitStackSp.toNat : Int) cellSpill normProg = true", "by decide +kernel"),
    ("hArity", s!"{c}CellCheck.checkArity normProg = true", "by decide +kernel"),
    ("hCerts", s!"{c}HostSafeCert.checkCertAllocMatch normProg {ec}\n    {hs} = true", "by decide +kernel")]
  let checks (ofNorm : Bool) := (fields.filter fun (n, _, _) => (n == "hNorm") == ofNorm).map
    fun (n, type, proof) => s!"theorem cellCheck_{n} : {type} := {proof}\n"
  -- `hNorm` alone uses the theorems about the functions.
  (normTheorems ++ checks false,
  "".intercalate (checks true) ++
  "def rawCellCheck : " ++ c ++ "CellCheck.RawCellCheck rawProg where\n" ++
  "  norm := normProg\n  facts := cellFacts\n  frame := cellFrame\n  spill := cellSpill\n" ++
  s!"  entryParam := {param}\n  hSpill := cellSpillCheck\n" ++
  "".intercalate (fields.map fun (n, _, _) => s!"  {n} := cellCheck_{n}\n") ++ "\n")

/-- `checkSpillProgFrame` for one program, a function per declaration
    (`SpillReachability.checkSpillProgFrame_of_nodes`), composed in theorem `name`. The units state the program
    and its certificates by `ec`, `hs` and `prog`, which the data must define. Theorem `name` states them by
    `goalEc`, `goalHs` and `goalProg`, the same values. -/
private def renderSpillChecks (name frame ec hs cert prog goalEc goalHs goalProg : String) (maxDepth : Nat)
    (data : Nat → Option (SpillReachability.SpillNodeData × SpillReachability.SpillFuncCert × Func))
    (certV : SpillReachability.SpillProgCert) (p : Program) : SpillText :=
  let r := "_root_.LeanSVM.Compiler.SpillReachability."
  let sp := "(_root_.LeanSVM.Compiler.ExecutionContract.sbpfInitStackSp.toNat : _root_.Int)"
  let all := s!"{frame} {ec} {hs}\n    {sp} {cert} {prog}"
  let goal := s!"{frame} {goalEc} {goalHs}\n    {sp} {cert} {goalProg}"
  let n := p.helpers.size
  let called (i : Nat) : Bool := !(SpillReachability.depthsOfNode p maxDepth (i + 1)).isEmpty
  let whole (u : Nat) : SpillText :=
    ⟨"", [s!"theorem {name}Node_{u} : {r}spillNodeCheck {all} {u} = true := by\n  decide +kernel\n"], ""⟩
  let node (u : Nat) : SpillText :=
    match data u with
    | some (d, fc, f) =>
      if spillChunkBlocks * 2 < f.blocks.size || f.blocks.any (spillLongBlock < ·.stmts.size) then
        renderSpillParts name frame ec hs cert prog u d certV p fc f
      else whole u
    | none => whole u
  let head :=
    s!"theorem {name}Head : {r}spillProgHead {frame}\n" ++
    s!"    {sp} {cert} {prog} = true := by decide +kernel\n\n"
  let nodes := (0 :: ((List.range n).filter called).map (· + 1)).map node
  let helper (i : Nat) : String :=
    if called i then s!"  | {i}, _ => Or.inr {name}Node_{i + 1}\n"
    else s!"  | {i}, _ => Or.inl (by decide +kernel)\n"
  { data := "".intercalate (nodes.map (·.data)),
    units := head :: nodes.flatMap (·.units),
    compose :=
      "".intercalate (nodes.map (·.compose)) ++
      s!"theorem {name}Size : {prog}.helpers.size = {n} := by decide +kernel\n" ++
      s!"theorem {name}All : {r}checkSpillProgFrame {all} = true :=\n" ++
      s!"  {r}checkSpillProgFrame_of_nodes {name}Head {name}Node_0 fun i hi => match i, hi with\n" ++
      "".intercalate ((List.range n).map helper) ++
      s!"  | _ + {n}, h => absurd h (by rw [{name}Size]; omega)\n" ++
      -- The kernel alone compares the two spellings: the elaborator recurses through every helper.
      s!"theorem {name} : {r}checkSpillProgFrame {goal} = true :=\n" ++
      s!"  (show {r}checkSpillProgFrame {goal}\n    = {r}checkSpillProgFrame {all} by kernel_rfl).trans {name}All\n\n" }

private partial def findMonoPath (target : MonoCode) : MonoCode → Option (List Nat)
  | c =>
    if c == target then some []
    else match c with
    | .letBind _ _ body => (findMonoPath target body).map (0 :: ·)
    | .jp _ _ jb body =>
      match findMonoPath target jb with
      | some p => some (0 :: p)
      | none => (findMonoPath target body).map (1 :: ·)
    | .cases _ alts dflt =>
      let rec goAlts (idx : Nat) : List (Nat × List MonoVar × MonoCode) → Option (List Nat)
        | [] => match dflt with
          | some d => (findMonoPath target d).map (0 :: ·)
          | none => none
        | (_, _, b) :: rest =>
          match findMonoPath target b with
          | some p => some ((idx + 1) :: p)
          | none => goAlts (idx + 1) rest
      goAlts 0 alts
    | _ => none

private def renderByteArray (baseCol : Nat) (ba : ByteArray) : String :=
  let bytes := ba.data.toList.map fun b => toString b.toNat
  wrapLines baseCol 116 ("_root_.ByteArray.mk #[" ++ String.intercalate ", " bytes ++ "]")

/-- Bytes in one definition of `renderByteDefs`. -/
private def bytePiece : Nat := 4096

/-- `def name : ByteArray` with the bytes `ba`, in pieces `{name}_{i}` with their lengths `{name}Len_{i}`,
    appended as a balanced tree so that nothing is deep. -/
def renderByteDefs (name : String) (ba : ByteArray) : String :=
  let bytes := ba.data.toList
  let count := max 1 ((ba.size + bytePiece - 1) / bytePiece)
  let hex (b : UInt8) : String :=
    String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)]
  let pieces := (List.range count).map fun i =>
    let xs := (bytes.drop (i * bytePiece)).take bytePiece
    s!"def {name}_{i} : _root_.List _root_.UInt8 := byte_list% \"{String.join (xs.map hex)}\"\n" ++
    s!"theorem {name}Len_{i} : {name}_{i}.length = {xs.length} := by decide +kernel\n"
  let rec tree (fuel lo hi : Nat) : String :=
    match fuel with
    | 0 => s!"{name}_{lo}"
    | f + 1 =>
      if hi - lo ≤ 1 then s!"{name}_{lo}"
      else
        let mid := (lo + hi) / 2
        s!"({tree f lo mid} ++ {tree f mid hi})"
  "".intercalate pieces ++
  s!"def {name} : _root_.ByteArray := _root_.ByteArray.mk {tree count 0 count}.toArray\n\n"

/-- The proof that `name`, written by `renderByteDefs`, has `size` bytes: the lengths of the pieces are
    added, and no byte is visited. -/
private def renderByteSize (name : String) (ba : ByteArray) : String :=
  let count := max 1 ((ba.size + bytePiece - 1) / bytePiece)
  s!"  show (_root_.List.toArray _).size = {ba.size}\n" ++
  if count == 1 then s!"  rw [_root_.List.size_toArray]\n  exact {name}Len_0\n"
  else
    let lens := ", ".intercalate ((List.range count).map fun i => s!"{name}Len_{i}")
    s!"  simp only [_root_.List.size_toArray, _root_.List.length_append, {lens}]\n"

/-- SHA-256 of `ba`, which `renderByteDefs` wrote as `name`: one kernel check for each piece and a chain over
    them, so that the kernel never holds the run over the whole file. The states between the pieces are computed
    here and only checked there. -/
def renderShaPieces (name : String) (ba : ByteArray) : String :=
  let count := max 1 ((ba.size + bytePiece - 1) / bytePiece)
  let last := count - 1
  let bytes := ba.data.toList
  let ns := "_root_.LeanSVM.Compiler.CertificateSHA256Chunks."
  let v := "_root_.LeanSVM.Verify."
  let state (st : Verify.Sha256State) : String :=
    s!"⟨{st.a}, {st.b}, {st.c}, {st.d}, {st.e}, {st.f}, {st.g}, {st.h}⟩"
  let (before, atTail) := (List.range last).foldl (init := (([] : List Verify.Sha256State), Verify.sha256InitState))
    fun (seen, st) k =>
      (seen ++ [st], Verify.sha256CompressBlocks (bytePiece / 64) ((bytes.drop (k * bytePiece)).take bytePiece) st)
  let tail := bytes.drop (last * bytePiece) ++ CertificateSHA256Chunks.sha256PadSuffix ba.size
  let final := Verify.sha256CompressBlocks (tail.length / 64) tail atTail
  let stateDefs := "".intercalate ((before ++ [atTail, final]).zipIdx.map fun (st, k) =>
    s!"def shaState_{k} : {v}Sha256State :=\n  {state st}\n")
  let pieces := "".intercalate ((List.range last).map fun k =>
    s!"def shaPiece_{k} : {ns}SHA256Chunk :=\n" ++
    s!"  ⟨{name}_{k}, {bytePiece / 64}, shaState_{k}, shaState_{k + 1}, {name}Len_{k}, (by kernel_rfl)⟩\n" ++
    s!"theorem shaPieceBytes_{k} : shaPiece_{k}.bytes = {name}_{k} := _root_.rfl\n")
  let rec tree (fuel lo hi : Nat) : String :=
    match fuel with
    | 0 => s!"shaPiece_{lo}"
    | f + 1 =>
      if hi - lo ≤ 1 then s!"shaPiece_{lo}"
      else
        let mid := (lo + hi) / 2
        s!"({ns}SHA256Chunk.compose {tree f lo mid}\n    {tree f mid hi} (by kernel_rfl))"
  let body := if last == 0 then s!"{ns}SHA256Chunk.empty {v}sha256InitState" else tree last 0 last
  let simps := ", ".intercalate (["shaBody", s!"{ns}SHA256Chunk.compose", s!"{ns}SHA256Chunk.empty",
    name, "_root_.List.nil_append", "_root_.List.append_assoc"] ++
    (List.range last).map fun k => s!"shaPieceBytes_{k}")
  stateDefs ++ pieces ++
  s!"def shaTail : {ns}SHA256Chunk :=\n" ++
  s!"  ⟨{name}_{last} ++ {ns}sha256PadSuffix {ba.size}, {tail.length / 64}, shaState_{last}, shaState_{count},\n" ++
  "   (by decide +kernel), (by kernel_rfl)⟩\n" ++
  s!"def shaBody : {ns}SHA256Chunk :=\n  {body}\n" ++
  "set_option linter.unusedSimpArgs false in\n" ++
  s!"theorem shaForm : _root_.ByteArray.mk (shaBody.bytes ++ {name}_{last}).toArray = {name} := by\n" ++
  s!"  simp only [{simps}]\n" ++
  s!"def shaTrace : {ns}SHA256Trace {name}\n" ++
  s!"    (_root_.ByteArray.mk ({v}sha256StateToBytes shaTail.finalState).toArray) :=\n" ++
  s!"  shaForm ▸ {ns}SHA256Trace.ofBodyAndTail shaBody shaTail {name}_{last} _\n" ++
  "    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) _root_.rfl\n\n"

private def renderMonoRodata (ro : LowerSemantics.MonoRodata) : String :=
  let items := ro.map fun (addr, ba) =>
    let bytes := ba.data.toList.map fun b => toString b.toNat
    s!"({addr.toNat}, _root_.ByteArray.mk #[" ++ String.intercalate ", " bytes ++ "])"
  wrapLines 2 116 ("[" ++ String.intercalate ", " items ++ "]")

private def renderProgram (p : Program) : String :=
  "data_term% {\n" ++
  "  entry :=\n" ++ fmtCompact 4 (reprStr p.entry) ++ ",\n" ++
  "  helpers :=\n" ++ fmtCompact 4 (reprStr p.helpers) ++ ",\n" ++
  "  rodata :=\n" ++ renderByteArray 4 p.rodata ++ ",\n" ++
  "  rodataTables :=\n" ++ fmtCompact 4 (reprStr p.rodataTables) ++ "\n}"

private def renderIRLoc (l : IRLoc) : String :=
  s!"⟨{reprStr l.helperLabel?}, {l.blockId}, {l.stmtIdx}⟩"

private partial def renderVarRep : VarRep → String
  | .reg r => s!".reg {r}"
  | .boolReg r => s!".boolReg {r}"
  | .joinedStep t p => s!".joinedStep {t} {p}"
  | .joinedPair t v1 v2 => s!".joinedPair {t} {v1} {v2}"
  | .joinedStruct t okR errR => s!".joinedStruct {t} ({renderVarRep okR}) {errR}"
  | .constScalar v => s!".constScalar {v.toNat}"
  | .constNat n => s!".constNat {n}"
  | .erased => ".erased"
  | .unitAny => ".unitAny"
  | .ctorTag t fs => s!".ctorTag {t} [" ++ String.intercalate ", " (fs.map renderVarRep) ++ "]"

private def renderVarMap (m : VarMap) : String :=
  "[" ++ String.intercalate ", " (m.map fun (v, r) => s!"({v}, {renderVarRep r})") ++ "]"

private def renderKontMode : KontMode → String
  | .direct s => s!".direct ({reprStr s})"
  | .loop s ds => s!".loop ({reprStr s}) {reprStr ds}"

private def renderHelperBinding (h : HelperBinding) : String :=
  s!"⟨{reprStr h.declName}, {reprStr h.helperLabel}, {h.entryNode}⟩"

/-! ### Certificate data as small shared definitions (`lean-svm#173`)

Each node writes out its whole `varMap` and the path to its code, so one literal for the
certificate grows with the square of the program and elaborates worse than that. Here equal
tails of `varMap`s and instructions of the source are written once. One used twice or more
is a definition; one used once is written where it is used, so that Lean does not hold a
constant for it. -/

/-- Nodes in one chunk theorem. -/
private def chunkSize : Nat := 8
/-- Instructions in one piece of the text's encoding. -/
private def textPieceInsns : Nat := 64

private structure Share where
  maps : Std.HashMap (String × String) String := {}
  defs : Array String := #[]
  nodes : Array String := #[]

/-- A use of shared text `i`, in text that is not yet resolved; `kind` is `s` (source) or `v` (variables). -/
private def useMark (kind : String) (i : Nat) : String := s!"\x01{kind}{i}\x01"

private def resolveUses (at_ : String → Nat → String) (text : String) : String := Id.run do
  let mut out := ""
  let mut mark := false
  for part in text.splitOn "\x01" do
    out := out ++ if mark then at_ (part.take 1).toString (part.drop 1).toNat! else part
    mark := !mark
  return out

private def countUses (size : String → Nat) (texts : List (Array String)) : Array Nat × Array Nat := Id.run do
  let mut src := Array.replicate (size "s") 0
  let mut vars := Array.replicate (size "v") 0
  for group in texts do
    for text in group do
      let mut mark := false
      for part in text.splitOn "\x01" do
        if mark then
          let i := (part.drop 1).toNat!
          if (part.take 1).toString == "s" then src := src.modify i (· + 1) else vars := vars.modify i (· + 1)
        mark := !mark
  return (src, vars)

/-- Names of the source code definitions, by declaration index and path (`findMonoPath`). -/
abbrev CodeNames := Std.HashMap (Nat × List Nat) String

private def renderArg {α : Type} [Repr α] (a : α) : String :=
  "(" ++ collapseSpaces (shortenPrefixes (reprStr a)) ++ ")"

/-- One definition for each instruction of `c`, the code after it first: one literal for a
    whole function is too deep to elaborate. Returns the mark of `c`; the text of `c` marks
    the code after it. -/
private partial def shareSource (idx : Nat) (path : List Nat) (c : MonoCode) :
    StateM (CodeNames × Array String) String := do
  let child (step : Nat) (d : MonoCode) := shareSource idx (path ++ [step]) d
  let text ← match c with
    | .letBind v rhs body => pure s!".letBind {v} {renderArg rhs} {← child 0 body}"
    | .jp j ps jb body => do
      let jbName ← child 0 jb
      pure s!".jp {j} {renderArg ps} {jbName} {← child 1 body}"
    | .jmp j args => pure s!".jmp {j} {renderArg args}"
    | .cases scrut alts dflt => do
      let mut items : Array String := #[]
      let mut k := 1
      for (tag, vars, b) in alts do
        items := items.push s!"({tag}, {renderArg vars}, {← child k b})"
        k := k + 1
      let d ← match dflt with
        | some d => pure s!"(_root_.Option.some {← child 0 d})"
        | none => pure "_root_.Option.none"
      pure s!".cases {scrut} [{", ".intercalate items.toList}] {d}"
    | .ret v => pure s!".ret {v}"
    | .unreach => pure ".unreach"
  let name := useMark "s" (← get).2.size
  modify fun (names, defs) => (names.insert (idx, path) name, defs.push text)
  return name

/-- The text of `p` with the marks of its source code, and the texts that the marks stand for. -/
private def shareMono (p : MonoProgram) : String × CodeNames × Array String :=
  let one (x : MonoDecl × Nat) : StateM (CodeNames × Array String) String := do
    let body ← shareSource x.2 [] x.1.body
    pure s!"⟨{reprStr x.1.name}, {reprStr x.1.params}, {body}⟩"
  let (decls, names, src) := (p.decls.zipIdx.mapM one).run ({}, #[])
  ("def monoProg : _root_.LeanSVM.Compiler.LowerSource.MonoProgram :=\n  " ++
    s!"⟨{reprStr p.entry}, [{", ".intercalate decls}]⟩", names, src)

private def srcDef (i : Nat) (body : String) : String :=
  s!"def src_{i} : _root_.LeanSVM.Compiler.LowerSource.MonoCode := {body}"

/-- `monoProg` with one definition for each instruction. -/
def renderMonoProg (p : MonoProgram) : String :=
  let (mono, _, src) := shareMono p
  let named := resolveUses (fun _ i => s!"src_{i}")
  "\n".intercalate (src.mapIdx fun i t => srcDef i (named t)).toList ++ "\n\n" ++ named mono

private def shareEntry (tail entry : String) : StateM Share String := do
  if let some name := (← get).maps[(entry, tail)]? then return name
  let name := useMark "v" (← get).defs.size
  modify fun st => { st with
    maps := st.maps.insert (entry, tail) name,
    defs := st.defs.push s!".cons {entry} {tail}" }
  return name

private def codeName (names : CodeNames) (decls : List MonoDecl) (c : MonoCode) : String :=
  let rec go (idx : Nat) : List MonoDecl → String
    | [] => renderArg c
    | d :: rest =>
      match findMonoPath c d.body with
      | some p => (names[(idx, p)]?).getD (renderArg c)
      | none => go (idx + 1) rest
  go 0 decls

private def shareNode (names : CodeNames) (decls : List MonoDecl) (n : LowerNode) :
    StateM Share Unit := do
  let code := codeName names decls n.srcCode
  let vars ← n.varMap.foldrM
    (fun (v, r) tail => shareEntry tail s!"({v}, {renderVarRep r})") "[]"
  let body :=
    s!"⟨{n.id}, {code}, {renderIRLoc n.irLoc}, {vars}, " ++
    s!"{reprStr n.jpMap}, {reprStr n.callDepth?}, {shortenPrefixes (reprStr n.rule)}, " ++
    s!"{reprStr n.succs}, {renderKontMode n.kont}⟩"
  modify fun st => { st with nodes := st.nodes.push body }

private def blocksOf (c : LowerCert) : Nat := (c.nodes.size + 63) / 64

private def chunkCount (c : LowerCert) : Nat := (c.nodes.size + chunkSize - 1) / chunkSize

/-- Text of node blocks in one module. -/
private def nodeModuleBytes : Nat := 3000000

/-- Text of facts in one module. -/
private def factModuleBytes : Nat := 32000000

/-- `texts`, in order, joined into modules of at most `limit` bytes, or one text if it is larger. -/
private def packData (limit : Nat) (texts : List String) : List String :=
  let (done, last) := texts.foldl (init := (([] : List String), "")) fun (done, last) t =>
    if last.isEmpty then (done, t)
    else if limit < last.utf8ByteSize + t.utf8ByteSize then (last :: done, t)
    else (done, last ++ t)
  (if last.isEmpty then done else last :: done).reverse

/-- A certificate writes the table of join point registers when some node captures more join points
than this, counting those that these capture. Without the table the kernel computes that closure at
every node that writes a register. -/
private def jpTableAbove : Nat := 32

private def regBits (m : Nat) (rs : List Nat) : Nat := rs.foldl (fun m r => m ||| (1 <<< r)) m

/-- The registers that `avoids` inspects, as bits. -/
private partial def repRegs : VarRep → Nat
  | .joinedStep tag payload => regBits 0 [tag, payload]
  | .joinedPair tag v1 v2 => regBits 0 [tag, v1, v2]
  | .joinedStruct tag okRep errReg => regBits (repRegs okRep) [tag, errReg]
  | .reg s | .boolReg s => regBits 0 [s]
  | .ctorTag _ fs => fs.foldl (fun m f => m ||| repRegs f) 0
  | _ => 0

/-- The number of join points in `seen` and those that the ones in `work` capture. -/
private partial def closureSize (kids : Nat → List Nat) : List Nat → Std.HashSet Nat → Nat
  | [], seen => seen.size
  | j :: work, seen =>
    let new := ((kids j).filter (!seen.contains ·)).eraseDups
    closureSize kids (new ++ work) (seen.insertMany new)

private def capturedBy (c : LowerCert) (i : Nat) : List Nat :=
  (c.nodes[i]?).map (fun n => n.jpMap.map Prod.snd) |>.getD []

/-- The entries of the table of `c`: for each join node the registers of its closure. -/
private def jpMaskEntries (c : LowerCert) : List (Nat × Nat) := Id.run do
  let nodes := c.nodes.toList
  let joins := (nodes.foldl (init := (∅ : Std.HashSet Nat)) fun s n =>
    n.jpMap.foldl (fun s q => s.insert q.2) s).toList.toArray.qsort (· > ·) |>.toList
  let mut masks : Std.HashMap Nat Nat := Std.HashMap.ofList <| joins.map fun j =>
    (j, ((c.nodes[j]?).map fun n => n.varMap.foldl (fun m p => m ||| repRegs p.2) 0).getD 0)
  let mut changed := true
  while changed do
    changed := false
    for j in joins do
      let old := masks.getD j 0
      let new := (capturedBy c j).foldl (fun m k => m ||| masks.getD k 0) old
      if new != old then
        masks := masks.insert j new
        changed := true
  return joins.map fun j => (j, masks.getD j 0)

private def renderTrie : NatTrie Nat → String
  | .leaf => ".leaf"
  | .node h e o =>
    let here := match h with
      | none => ".none"
      | some m => s!"(.some 0x{String.ofList (Nat.toDigits 16 m)})"
    s!"(.node {here}\n {renderTrie e}\n {renderTrie o})"

/-- The table in parts of `depth` levels, each checked by a theorem of its own: the definitions, then
the theorems. `key` and `scale` say which numbers the part holds (`NatTrie.all`). -/
private def renderJpPart (check : String) : Nat → String → Nat → Nat → NatTrie Nat →
    List String × List String
  | depth, name, key, scale, t =>
    let trie := "_root_.LeanSVM.Compiler.OptimizeProofs.NatTrie"
    let stmt := s!"theorem jpOk{name} : {trie}.all {check} jpT{name} {key} {scale} = true :="
    match depth, t with
    | d + 1, .node h e o =>
      let (ed, et) := renderJpPart check d (name ++ "0") key (2 * scale) e
      let (od, ot) := renderJpPart check d (name ++ "1") (key + scale) (2 * scale) o
      let here := match h with
        | none => ".none"
        | some m => s!"(.some 0x{String.ofList (Nat.toDigits 16 m)})"
      (ed ++ od ++ [s!"def jpT{name} : {trie} _root_.Nat :=\n  .node {here} jpT{name}0 jpT{name}1\n"],
       et ++ ot ++ [stmt ++ s!"\n  {trie}.all_node (by decide +kernel) jpOk{name}0 jpOk{name}1\n"])
    | _, _ =>
      ([s!"def jpT{name} : {trie} _root_.Nat := data_term%\n  {renderTrie t}\n"],
       [stmt ++ " by\n  decide +kernel\n"])

/-- The table of join point registers of `c` and its checks, or `none` if all closures are small. -/
private def renderJpMasks (c : LowerCert) : Option String :=
  let big := c.nodes.toList.any fun n =>
    let ids := (n.jpMap.map Prod.snd).eraseDups
    closureSize (capturedBy c) ids (Std.HashSet.ofList ids) > jpTableAbove
  if !big then none
  else
    let table := (jpMaskEntries c).foldl (fun t (j, m) => NatTrie.insert m 64 j t) NatTrie.leaf
    let nodes := "⟨nodeBlocks, nodeBlocks_full⟩"
    let pre := "_root_.LeanSVM.Compiler.LowerCertificate."
    let (defs, thms) := renderJpPart s!"({pre}maskNodeOk {nodes} jpT)" 3 "" 0 1 table
    some <| "-- The registers of each join point with those it captures (`checkJpMasks`).\n" ++
      "\n".intercalate defs ++ "\n" ++ "\n".intercalate thms ++ "\n" ++
      s!"def jpMasks : {pre}JpMasks {nodes} :=\n  ⟨jpT, jpOk⟩\n\n"

/-- The data of the lowering certificate: `src` and `vars` are the shared definitions, `blocks` one text
    per block of nodes, which needs both, `mono` is `monoProg` and `cert` is `lowerCert` from its blocks. -/
private structure LowerText where
  src : String
  mono : String
  vars : String
  blocks : List String
  /-- With a table of join point registers, `nodeBlocks` and the table, which need the blocks. -/
  masks : String
  cert : String

/-- `monoProg` and `lowerCert`. A node is written in its block; `named` are the nodes that something
    else refers to, and those are definitions. -/
private def renderLowerData (mono : MonoProgram) (c : LowerCert) (named : List Nat) : LowerText :=
  let (monoText, names, src) := shareMono mono
  let st := ((List.range c.nodes.size).forM fun i => do
    if let some n := c.nodes[i]? then shareNode names mono.decls n).run {} |>.2
  let (srcUses, varUses) := countUses (fun k => if k == "s" then src.size else st.defs.size)
    [#[monoText], src, st.defs, st.nodes]
  -- A mark is the name if the text is a definition, else the text itself. Marks point to smaller indices.
  let inline (srcText varText : Array String) := resolveUses fun k i =>
    if k == "s" then srcText[i]! else varText[i]!
  let (srcText, srcDefs) := src.zipIdx.foldl (init := (Array.mkEmpty src.size, #[])) fun (texts, defs) (t, i) =>
    let body := inline texts #[] t
    if srcUses[i]! < 2 then (texts.push s!"({body})", defs)
    else (texts.push s!"src_{i}", defs.push (srcDef i (wrapLines 2 116 body).trimAsciiStart.toString))
  let (varText, varDefs) := st.defs.zipIdx.foldl (init := (Array.mkEmpty st.defs.size, #[]))
    fun (texts, defs) (t, i) =>
      let body := inline #[] texts t
      if varUses[i]! < 2 then (texts.push s!"({body})", defs)
      else (texts.push s!"vars_{i}", defs.push
        (s!"def vars_{i} : _root_.LeanSVM.Compiler.LowerCertificate.VarMap := data_term%\n" ++ wrapLines 2 116 body))
  let nodeTexts := st.nodes.map fun t => wrapLines 2 116 (inline srcText varText t)
  let namedSet : Std.HashSet Nat := Std.HashSet.ofList named
  let nodeTy := "_root_.LeanSVM.Compiler.LowerCertificate.LowerNode"
  let ty := s!"_root_.List {nodeTy}"
  -- The nodes in blocks of 64, which is what the checks look a node up in (`NodeTable`).
  let blockCount := blocksOf c
  let blocks := (List.range blockCount).map fun b =>
    let ids := (List.range' (b * 64) 64).filter (· < c.nodes.size)
    "".intercalate (ids.map fun i =>
      if namedSet.contains i then s!"def node_{i} : {nodeTy} := data_term%\n{nodeTexts[i]!}\n" else "") ++
    s!"def block_{b} : {ty} := data_term%\n  [\n" ++
      ",\n".intercalate (ids.map fun i => if namedSet.contains i then s!"  node_{i}" else nodeTexts[i]!) ++ "]\n"
  let blockList :=
    s!"def nodeBlocks : _root_.List ({ty}) := data_term%\n" ++
      wrapLines 2 116 ("[" ++ ", ".intercalate ((List.range blockCount).map (s!"block_{·}")) ++ "]") ++ "\n" ++
    "theorem nodeBlocks_full : _root_.LeanSVM.Compiler.fullBlocks nodeBlocks = true := by kernel_rfl"
  -- `rest_b` is the nodes from block `b` on: the walk over all of them.
  let rests := (List.range blockCount).reverse.map fun b =>
    s!"def rest_{b} : {ty} :=\n  block_{b} ++ rest_{b + 1}"
  let masked := renderJpMasks c
  let hs := c.helpers.toList.map renderHelperBinding
  let hsStr :=
    if hs.isEmpty then "#[]"
    else "\n" ++ wrapLines 4 116 ("#[" ++ String.intercalate ", " hs ++ "]")
  { src := "\n".intercalate srcDefs.toList ++ "\n\n",
    mono := inline srcText #[] monoText,
    vars := "\n".intercalate varDefs.toList ++ "\n\n",
    blocks,
    masks := (masked.map (s!"{blockList}\n\n" ++ ·)).getD "",
    cert := (if masked.isSome then "" else s!"{blockList}\n\n") ++
      s!"def rest_{blockCount} : {ty} := []\n" ++ "\n".intercalate rests ++ "\n\n" ++
      "def lowerCert : _root_.LeanSVM.Compiler.LowerCertificate.LowerCert :=\n  " ++
        s!"\{ nodes := ⟨nodeBlocks, nodeBlocks_full⟩, entry := {c.entry},\n    helpers := {hsStr}" ++
        (if masked.isSome then ",\n    jpMasks := jpMasks }" else " }") }

/-- The per-node lowering check, one theorem per chunk of nodes, against tables that are
    computed once and written out. The last list proves those tables, one field each. -/
private def renderLowerChecks (ctx : LowerCtx) (tbl : LowerABIEndToEnd.ABITables) :
    String × List String × String × List String :=
  let c := "_root_.LeanSVM.Compiler."
  let perBlock := 64 / chunkSize
  let slice (b j : Nat) := s!"((block_{b}.drop {j * chunkSize}).take {chunkSize})"
  let ctxText := "⟨monoProg, monoRodata, rawProg, lowerCert⟩"
  let pred :=
    s!"{c}LowerStackCell.checkCellNode\n" ++
    s!"    checkedRegFacts.cert checkedNarrowFacts.cert {ctxText}"
  -- The checks that scan all nodes read `tbl` instead.
  let fields : List (String × String) :=
    [("modes", reprStr tbl.modes), ("scalarOk", reprStr tbl.scalarOk),
     ("scalarOkBool", reprStr tbl.scalarOkBool), ("scalarOkErased", reprStr tbl.scalarOkErased),
     ("scalarOkUnit", reprStr tbl.scalarOkUnit), ("scalarOkUnitAny", reprStr tbl.scalarOkUnitAny),
     ("suspended", reprStr tbl.suspended),
     ("badBodyNodes", wrapLines 6 116
        ("[" ++ ", ".intercalate (tbl.badBodyNodes.map fun n => s!"node_{n.id}") ++ "]"))]
  let tables :=
    s!"def abiTables : {c}LowerABIEndToEnd.ABITables := data_term%" ++ "\n  { " ++
    ",\n    ".intercalate (fields.map fun (f, v) => s!"{f} := {v}") ++ " }\n\n"
  let tableThms := fields.map fun (f, _) =>
    s!"theorem abiTables_{f} :\n" ++
    s!"    ({c}LowerABIEndToEnd.buildABITables {ctxText}).{f} = abiTables.{f} := by kernel_rfl"
  -- The links of the nodes, a theorem per block: one over all nodes does not finish on a large program.
  let linkPred := s!"({c}LowerCertificate.checkNodeLink {ctxText})"
  let blockCount := blocksOf ctx.cert
  let linkThms := (List.range blockCount).map fun b =>
    s!"theorem linkOk_{b} : block_{b}.all {linkPred} = true := by decide +kernel"
  let linkJoin :=
    s!"theorem linksRest_{blockCount} : rest_{blockCount}.all {linkPred} = true := _root_.rfl\n" ++
    "\n".intercalate ((List.range blockCount).reverse.map fun b =>
      s!"theorem linksRest_{b} : rest_{b}.all {linkPred} = true :=\n" ++
      s!"  {c}CertChunk.all_of_split (a := block_{b}) (b := rest_{b + 1}) (by kernel_rfl) " ++
        s!"linkOk_{b} linksRest_{b + 1}") ++ "\n\n"
  (tables ++ s!"def nodePred : {c}LowerCertificate.LowerNode → _root_.Bool :=\n" ++
    s!"  {c}LowerStackCell.checkCellNodeWith abiTables\n" ++
    s!"    regFactsCert narrowFactsCert {ctxText}\n\n",
  -- Chunk `k` is `chunkSize` nodes of block `k / (64 / chunkSize)`.
  ((List.range (chunkCount ctx.cert)).map fun k =>
    s!"theorem chunkOk_{k} : {slice (k / perBlock) (k % perBlock)}.all nodePred = true := by decide +kernel") ++
    linkThms,
  s!"theorem restOk_{blocksOf ctx.cert} : rest_{blocksOf ctx.cert}.all nodePred = true := _root_.rfl\n" ++
  "\n".intercalate ((List.range (blocksOf ctx.cert)).reverse.map fun b =>
    let first := b * perBlock
    let count := min perBlock (chunkCount ctx.cert - first)
    let join := (List.range count).foldr (init := "_root_.rfl") fun j rest =>
      let after := if j + 1 == count then "[]" else s!"(block_{b}.drop {(j + 1) * chunkSize})"
      s!"({c}CertChunk.all_of_split (a := {slice b j}) (b := {after}) (by kernel_rfl)\n    " ++
        s!"chunkOk_{first + j}\n    {rest})"
    s!"theorem blockOk_{b} : block_{b}.all nodePred = true :=\n  {join}\n" ++
    s!"theorem restOk_{b} : rest_{b}.all nodePred = true :=\n" ++
    s!"  {c}CertChunk.all_of_split (a := block_{b}) (b := rest_{b + 1}) (by kernel_rfl) " ++
      s!"blockOk_{b} restOk_{b + 1}") ++ "\n\n" ++
  "theorem nodes_eq_rest : lowerCert.nodes.toList = rest_0 := by kernel_rfl\n\n" ++
  "theorem nodesOk : lowerCert.nodes.toList.all nodePred = true := by\n  rw [nodes_eq_rest]\n  exact restOk_0\n\n" ++
  "theorem lowerNodesOk : lowerCert.nodes.toList.all\n" ++
  s!"    ({pred}) = true :=\n" ++
  s!"  {c}LowerStackCell.all_checkCellNode_of_tables\n" ++
  s!"    ({c}LowerStackCell.ABITables.eq_of_fields\n      " ++
    " ".intercalate (fields.map fun (f, _) => s!"abiTables_{f}") ++ ") nodesOk\n\n" ++ linkJoin, tableThms)

private def renderFuncCertSpec (s : FuncCertSpec) : String :=
  "{\n" ++
  "  func :=\n" ++ fmtCompact 4 (reprStr s.func) ++ ",\n" ++
  "  locs :=\n" ++ fmtCompact 4 (reprStr s.locs) ++ ",\n" ++
  "  orderedBlocks :=\n" ++ fmtCompact 4 (reprStr s.orderedBlocks) ++ ",\n" ++
  "  totalStackBytes := " ++ toString s.totalStackBytes ++ ",\n" ++
  "  spillCount := " ++ toString s.spillCount ++ ",\n" ++
  "  usesScratch := " ++ reprStr s.usesScratch ++ ",\n" ++
  "  inCert :=\n" ++ fmtCompact 4 (reprStr s.inCert) ++ ",\n" ++
  "  outCert :=\n" ++ fmtCompact 4 (reprStr s.outCert) ++ "\n}"

private def helperOffsets (entrySpec : FuncCertSpec) (helperSpecs : List FuncCertSpec) : List Nat :=
  let rec go (off : Nat) : List FuncCertSpec → List Nat
    | [] => []
    | s :: rest => off :: go (off + s.codeL.size) rest
  go entrySpec.codeL.size helperSpecs

/-- About how many instructions one piece of the machine walk covers. -/
private def pieceInsns : Nat := 128

/-- The pieces of a function's blocks, as `(first, count)`, each of about `pieceInsns`
    instructions. `sizes` are the code positions reached after each block. -/
private def walkPieces (sizes : List Nat) : List (Nat × Nat) :=
  let step := fun (acc : List (Nat × Nat) × Nat × Nat × Nat) (size : Nat) =>
    let (done, first, count, start) := acc
    if size - start < pieceInsns then (done, first, count + 1, start)
    else ((first, count + 1) :: done, first + count + 1, 0, size)
  let (done, first, count, _) := sizes.foldl step ([], 0, 0, 0)
  (if count == 0 then done else (first, count) :: done).reverse

/-- The machine replay of one function: the theorems about its pieces, which may be compiled apart,
    and the text that joins them into `name : spec.checkFast optProg wholeInsns func offset`. -/
private def renderMachineChecks (name spec func : String) (s : FuncCertSpec) (offset : Nat) :
    List String × String :=
  let w := "_root_.LeanSVM.Compiler.MachineReplayWalk."
  let ls := s.locs.reverse
  let ob := s.orderedBlocks.toList
  let find := MachineReplayWalk.findIn ob
  let size := (MachineReplayFast.generateFuncCodeL s.func s.orderedBlocks ls).size
  let state (first count : Nat) (st : MachineReplayWalk.St) : MachineReplayWalk.St :=
    MachineReplayWalk.walkTo s.func ls find ((ob.drop (first + count)).head?.map (·.id))
      ((ob.drop first).take count) st
  let reached := (List.range ob.length).foldl (init := (((#[], 0) : MachineReplayWalk.St), []))
    fun (st, sizes) i =>
      let next := state i 1 st
      (next, next.1.size :: sizes)
  let pieces := walkPieces reached.2.reverse
  let text (st : MachineReplayWalk.St) := s!"({st.1.size}, {st.2})"
  let states := pieces.foldl (init := [((#[], 0) : MachineReplayWalk.St)]) fun acc (first, count) =>
    state first count acc.head! :: acc
  let states := states.reverse.toArray
  let args := s!"{spec} optProg wholeInsns {offset} {size}"
  -- the blocks from `first` on pass from any code of the length reached before them
  let fromStmt (first : Nat) (st : MachineReplayWalk.St) :=
    s!"∀ code : _root_.Array _root_.LeanSVM.SBPF.Insn, code.size = {st.1.size} →\n" ++
    s!"    {w}blocksFrom {args} {first} (code, {st.2}) = true"
  let indexed := pieces.zipIdx
  let thms := indexed.map fun ((first, count), k) =>
    s!"theorem {name}Piece_{k} : {w}pieceOk2 {args}\n" ++
    s!"    {first} {count} {text states[k]!}\n    {text states[k + 1]!} = true := by decide +kernel"
  let last := pieces.length
  let join :=
    s!"theorem {name}From_{last} : {fromStmt ob.length states[last]!} :=\n" ++
    s!"  fun _ _ => {w}blocksFrom_end _ _ _ _ _ _ _ (by decide +kernel)\n" ++
    "".intercalate (indexed.reverse.map fun ((first, _), k) =>
      s!"theorem {name}From_{k} : {fromStmt first states[k]!} :=\n" ++
      s!"  {w}blocksFrom_piece2 ({w}labelsFound_of_unique _ asmLabels) {name}Piece_{k} {name}From_{k + 1}\n") ++
    s!"theorem {name} : {spec}.checkFast optProg wholeInsns {func} {offset} = true :=\n" ++
    s!"  {w}checkFast_of_pieces _ _ _ _ _ _ {name}Code {name}Refine {name}Placed {name}Shape " ++
    s!"({name}From_0 #[] _root_.rfl)\n"
  let part (suffix stmt : String) :=
    s!"theorem {name}{suffix} : {w}{stmt} = true := by decide +kernel"
  let parts := [part "Code" s!"checkFrameCode {spec} wholeInsns {offset} {size}",
    part "Refine" s!"checkFrameRefine {spec} optProg {func}",
    s!"theorem {name}Placed : {w}checkFramePlaced wholeInsns {offset} {size} = true :=\n" ++
      s!"  {w}checkFramePlaced_of_unique _ _ _ asmLabels",
    part "Shape" s!"checkFrameShape {spec} wholeInsns {func} {offset} {size}"]
  (thms ++ parts, join)

/-- The optimizer replay of one function, a step at a time: the theorems about the steps, which may
    be compiled apart, and the text that joins them into `name : FunctionOptReplay`. -/
private def renderOptChain (name raw opt : String) (rendered : List RenderedStep) :
    List StepUnit × String :=
  let p := "_root_.LeanSVM.Compiler.OptimizeProofs."
  let r := "_root_.LeanSVM.Compiler.OptimizeReplay.FunctionOptReplay"
  let steps := rendered.length
  let step (k : Nat) := (rendered.map (·.name)).getD k ""
  let before (k : Nat) := if k == 0 then raw else s!"{step (k - 1)}.1.after"
  let stepType (k : Nat) :=
    s!"theorem {name}Step_{k} : {p}validateOptStepWithCert\n    {step k}.1 {step k}.2 = true"
  let parts : List (List String × String) := (List.range steps).map fun (k : Nat) =>
    match ((rendered.map (·.pieces)).getD k none : Option MaskPieces) with
    | none => ([s!"{stepType k} := by decide +kernel"], "")
    | some m =>
      let args := s!"{m.before} {m.after} {m.cert}"
      let part (label statement : String) := s!"theorem optStep{label} : {p}{statement} = true := by decide +kernel\n"
      let blocks := m.ranges.zipIdx.map fun ((first, count), j) =>
        part s!"Blocks_{m.num}_{j}" s!"checkForwardMaskBlocks {args} {first} {count}"
      -- The ranges follow one another, so their theorems add up from the first.
      let all : String × Nat := m.ranges.tail.zipIdx.foldl
        (init := (s!"optStepBlocks_{m.num}_0", (m.ranges.headD (0, 0)).2)) fun acc (range, j) =>
          (s!"({p}checkForwardMaskBlocks_add {args} 0 {acc.2} {range.2}\n      {acc.1} optStepBlocks_{m.num}_{j + 1})",
            acc.2 + range.2)
      ([part s!"Head_{m.num}" s!"checkForwardMaskHead {args}",
          part s!"Table_{m.num}" s!"checkForwardMaskTable {m.cert}"] ++ blocks,
        s!"{stepType k} :=\n  {p}validateOptStepWithCert_of_mask _ {args} (by kernel_rfl)\n" ++
        s!"    ({p}checkForwardMaskStep_of_pieces {args} {m.blocks} (by kernel_rfl)\n" ++
        s!"      optStepHead_{m.num} optStepTable_{m.num}\n      {all.1})\n\n")
  let units := rendered.zipWith (fun s part => ⟨s.data, part.1, s.pieces.isSome⟩) parts
  let last := if steps == 0 then name else s!"{name}_{steps}"
  let join :=
    "".intercalate (parts.map (·.2)) ++
    s!"def {last} : {r} :=\n" ++
    s!"  {r}.nil {before steps} {opt}\n" ++
    "    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)\n" ++
    "".intercalate ((List.range steps).reverse.map fun k =>
      let this := if k == 0 then name else s!"{name}_{k}"
      let next := s!"{name}_{k + 1}"
      s!"def {this} : {r} :=\n" ++
      s!"  {r}.cons {before k} {step k}.1 {step k}.2 {next}\n" ++
      "    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)\n" ++
      s!"    (by kernel_rfl) {name}Step_{k}\n")
  (units, join)

private def renderLabelTree : ElfReplay.LabelTree → String
  | .leaf => ".leaf"
  | .node h key pc l r => s!"(.node {h} {key} {pc} {renderLabelTree l} {renderLabelTree r})"

/-- A certificate module in the pieces that may be compiled apart: `base` holds what the
    theorems of the others need, `chunks` and `side` are theorems that need nothing but `base`, `rest` uses
    them. The first of `side` is far dearer than any other. -/
structure CertParts where
  header : String
  /-- Data that `base` needs, in parts that may be modules of their own: name, the parts it needs, text.
      A part comes after those it needs. -/
  data : List (String × List String × String)
  base : String
  chunks : List String
  side : List String
  /-- Theorems that need `base` only and are too dear to share the modules of `side`: name and text, each a module
      of its own. -/
  apart : List (String × String)
  /-- Declarations that may use `chunks` and `side`, and that `rest` uses, in parts that may be modules of their
      own: name, the parts it needs, text. A part comes after those it needs. -/
  late : List (String × List String × String)
  /-- The optimizer's steps, apart from `base`; `rest` needs all of them. -/
  steps : List StepUnit
  rest : String

/-- All pieces as one module. -/
def CertParts.whole (p : CertParts) : String :=
  p.header ++ "".intercalate (p.data.map (·.2.2)) ++ p.base ++
    "\n".intercalate (p.chunks ++ p.side ++ p.apart.map (·.2)) ++ "\n\n" ++
    "".intercalate (p.steps.map fun u => u.data ++ "\n".intercalate u.theorems ++ "\n\n") ++
    "".intercalate (p.late.map (·.2.2)) ++ p.rest

/-- What a certificate for a program of `targetMod` imports, and its read-back too (`CertKernel.writeReadBack`). -/
def importLines (targetMod : String) (allocates : Bool) : String :=
  s!"import {targetMod}\n" ++
  "import LeanSVM.Compiler.StrictElfDischargeCursor\n" ++
  "import LeanSVM.Compiler.CertChunk\n" ++
  "import LeanSVM.Compiler.MachineReplayFast\n" ++
  "import LeanSVM.Compiler.DataLenBoundsCertify\n" ++
  "import LeanSVM.Compiler.FramePlaced\n" ++
  "import LeanSVM.SBPF.UniqueLabels\n" ++
  "import LeanSVM.Compiler.LabelTree\n" ++
  (if allocates then "import LeanSVM.Compiler.CellCheck\n" else "")

/-- Emit a self-contained, facts-as-data Lean 4 `FullCursorReplayCertificate` module for `res`.
    Validates Lean identifiers and every synthesized cursor/layout/spill/facts/host/assembler
    certificate BEFORE returning `.ok` (fail-closed). -/
def renderCursorCertParts (modName targetMod entryDecl : String) (res : CertifiedCompileResult) :
    Except String CertParts := do
  unless isValidLeanIdent modName do
    throw s!"renderCursorCertModule: invalid module identifier '{modName}'"
  unless isValidLeanIdent targetMod do
    throw s!"renderCursorCertModule: invalid target module identifier '{targetMod}'"
  unless isValidLeanIdent entryDecl do
    throw s!"renderCursorCertModule: invalid entrypoint identifier '{entryDecl}'"
  let some ev := res.lowerEvidence?
    | .error "renderCursorCertModule: missing lowering evidence"
  let ctx : LowerCtx := ⟨ev.monoProg, ev.rodata, res.rawProg, ev.lowerCert⟩
  let layout := ReplayLayout.inferFrame res.rawProg
  let rf := LowerRegFacts.computeRegFacts res.rawProg
  let nf := LowerNarrowMask.computeNarrowFacts res.rawProg
  let sp : Int := (ExecutionContract.sbpfInitStackSp.toNat : Int)
  let spillCert := SpillCertPrune.pruneSpillCert res.optProg
    (fun c => SpillReachability.checkSpillProgFrame layout res.entryCert res.helperCerts sp c res.optProg)
    (SpillCertSynth.synthSpillProgCert res.optProg sp layout.maxDepth true)
  let entrySpec := FuncCertSpec.ofFuncCert res.entryCert
  let helperSpecs := res.helperCerts.map FuncCertSpec.ofFuncCert
  let hOffs := helperOffsets entrySpec helperSpecs
  let elfSha := CertificateSHA256.sha256 res.elfBytes
  let shaHex := CertificateSHA256.toHex elfSha
  let usePure := checkHostSafePure res.optProg
  let useStatic := checkHostSafeStatic res.optProg
  let entryParam : VReg := res.optProg.entry.params[0]?.getD 0
  -- Fail-closed pre-write certificate validation
  unless res.lowerValid && res.optValid && res.refinementValid && res.translationValid do
    throw "renderCursorCertModule: CertifiedCompileResult failed strict lower/opt/refinement/translation checks"
  unless LowerRegFacts.checkRegFacts res.rawProg rf do
    throw "renderCursorCertModule: synthesized RegFactsCert failed checkRegFacts"
  unless LowerNarrowMask.checkNarrowFacts res.rawProg nf do
    throw "renderCursorCertModule: synthesized NarrowFactsCert failed checkNarrowFacts"
  -- A program with stack buffers: the check that keeps it off the stack cell runs on the rewrite of the raw program.
  let allocates := res.rawProg.allocates
  let (norm, facts) := CellNormal.normalize res.rawProg
  let cellFrame := ReplayLayout.inferFrame norm
  let cellSpill := SpillCertPrune.pruneSpillCert norm
    (fun c => SpillReachability.checkSpillProgFrame cellFrame (CellCheck.noSpill norm.entry)
      (norm.helpers.toList.map CellCheck.noSpill) sp c norm)
    (SpillCertSynth.synthSpillProgCert norm sp cellFrame.maxDepth true)
  let cellParam : VReg := norm.entry.params[0]?.getD 0
  if allocates then
    unless CellNormal.checkNormal facts res.rawProg norm && norm.allocates do
      throw "renderCursorCertModule: the rewrite of a program with a stack allocation failed its check"
    let cellEntry := CellCheck.noSpill norm.entry
    let cellHelpers := norm.helpers.toList.map CellCheck.noSpill
    unless RuntimeFrameSafety.checkFrameLayout cellFrame norm do
      throw ("renderCursorCertModule: a program with a stack allocation: a stack frame above 4096 bytes, or calls " ++
        "nested too deeply (checkFrameLayout)")
    unless RuntimeFrameSafety.checkCertFrames cellFrame cellEntry cellHelpers do
      throw "renderCursorCertModule: a program with a stack allocation: a stack frame is too large (checkCertFrames)"
    unless SpillReachability.checkSpillProgFrame cellFrame cellEntry cellHelpers sp cellSpill norm do
      throw ("renderCursorCertModule: a load or store is not shown to stay off the stack cell and the saved " ++
        "registers, or the pointers or the count of a syscall are not bounded (checkSpillProgFrame of the rewrite): " ++
        StackReport.spillRefusal cellFrame cellEntry cellHelpers sp cellSpill norm)
    unless CellCheck.checkArity norm do
      throw "renderCursorCertModule: a call passes another number of arguments than its function takes (checkArity)"
    unless HostSafeCert.checkCertAllocMatch norm cellEntry cellHelpers do
      throw "renderCursorCertModule: a frame certificate has another frame size than its function (checkCertAllocMatch)"
    unless HostSafeCert.checkHostSafeAlloc layout res.entryCert res.helperCerts sp spillCert res.optProg &&
        HostSafeCert.checkHostSafeAlloc cellFrame (CellCheck.noSpill norm.entry)
          (norm.helpers.toList.map CellCheck.noSpill) sp cellSpill norm do
      throw ("renderCursorCertModule: a program with a stack allocation may call log, clock, rent, memset, " ++
        "memcpy, memcmp and the program-address " ++
        "calls only, and the last with seeds and results in one block's buffer or the input")
  unless RuntimeFrameSafety.checkFrameLayout layout res.optProg do
    throw "renderCursorCertModule: synthesized FrameLayoutCert failed checkFrameLayout"
  unless RuntimeFrameSafety.checkCertFrames layout res.entryCert res.helperCerts do
    throw "renderCursorCertModule: synthesized cert frames failed checkCertFrames"
  unless SpillReachability.checkSpillProgFrame layout res.entryCert res.helperCerts sp
      spillCert res.optProg do
    throw ("renderCursorCertModule: synthesized SpillProgCert failed checkSpillProgFrame: " ++
      StackReport.spillRefusal layout res.entryCert res.helperCerts sp spillCert res.optProg)
  unless res.optProg.entry.params == #[entryParam] do
    throw "renderCursorCertModule: entry function does not have single pointer parameter"
  let allocMatch := checkCertAllocMatch res.optProg res.entryCert res.helperCerts
  -- The memory calls: the spill check above has checked what they read and write.
  let useMem := !allocates && !usePure && !useStatic && HostSafeCert.checkHostSafeMem res.optProg && allocMatch
  -- Tier 3: dynamic-pointer syscalls. Their run-time facts are stated as `SyscallWitness`.
  let useWitness := !allocates && !usePure && !useStatic && !useMem && checkHostSafe res.optProg && allocMatch
  unless usePure || (useStatic && allocMatch) || useMem || useWitness || allocates do
    throw "renderCursorCertModule: unsupported syscall or failed checkCertAllocMatch"
  -- The witness is proved in the generated module when the scan succeeds, and is a premise otherwise.
  let witnessRule : Option String :=
    if ReturnDataWitness.checkReturnDataArgs res.optProg then some "syscallWitness_of_check"
    else if Sha256Witness.checkSha256Args res.optProg then some "syscallWitness_of_sha256Check"
    else none
  let proveWitness := useWitness && witnessRule.isSome
  let premise := useWitness && !proveWitness
  let certRef := if premise then "(fullCert hSys)" else "fullCert"
  let labelRes := SBPF.AssembleBridge.collectLabelsFrom res.insns.toList [] 0
  let roBase : UInt64 := if res.optProg.rodata.size > 0 then 8 else 0
  let asmOk :=
    SBPF.AssembleBridge.uniqueLabels (SBPF.AssembleBridge.labelNames res.insns.toList) &&
    res.insns.toList.all SBPF.RawDecoder.insnRegsFit4 &&
    SBPF.AssembleBridge.callOffsetsFitInt32 labelRes.1 res.insns.toList 0 &&
    SBPF.AssembleBridge.noSyscallCollision res.insns &&
    decide (roBase.toNat + res.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
  unless asmOk do
    throw "renderCursorCertModule: assembled instructions failed checkAsmBridge"
  let helperLowerDefs := (List.range res.rawProg.helpers.size).map fun i =>
    let lbl := res.rawProg.helpers[i]!.labelPrefix
    s!"  ⟨_root_.Option.some {reprStr lbl}, _root_.LeanSVM.Compiler.CertChunk.funcNodes_all lowerNodesOk⟩"
  -- One helper per declaration, and each of its two checks a theorem of its own: for a large function they do
  -- not fit one declaration's time limit together.
  let rc := "_root_.LeanSVM.Compiler.LowerRegFacts."
  let nc := "_root_.LeanSVM.Compiler.LowerNarrowMask."
  let (optFnText, optCertText, optSteps) := renderOptCert res.optCert
  let entryOpt := renderOptChain "optEntry" "rawProg.entry" "optProg.entry" (optSteps.headD [])
  let helperOpt := (List.range res.optCert.helperTraces.length).map fun i =>
    renderOptChain s!"optHelper_{i}" s!"rawProg.helpers[{i}]!" s!"optCert.optHelpers[{i}]!"
      (optSteps.getD (i + 1) [])
  let stepUnits := entryOpt.1 ++ helperOpt.flatMap (·.1)
  let helperSpecDefs := (List.range helperSpecs.length).map fun i =>
    s!"def helperCertSpec_{i} : _root_.LeanSVM.Compiler.MachineReplayFast.FuncCertSpec " ++
    s!":=\ndata_term% {renderFuncCertSpec helperSpecs[i]!}\n"
  -- One lemma per function about its code size, and one per helper about the chain from there on.
  let codeSize (sp : FuncCertSpec) : Nat :=
    (MachineReplayFast.generateFuncCodeL sp.func sp.orderedBlocks sp.locs.reverse).size
  let sizeThm (name replay spec check : String) (offset size : Nat) : String :=
    let gen := "_root_.LeanSVM.Compiler.generateFuncCodeWithAlloc"
    s!"theorem {name} :\n    ({gen} {replay}.fc.func {replay}.fc.alloc).size = {size} :=\n" ++
    s!"  _root_.LeanSVM.Compiler.MachineReplayWalk.size_of_checkFrameCode {spec} wholeInsns {offset} {size}\n" ++
    s!"    {check}Code (by decide +kernel)\n\n"
  let chainThm (i : Nat) : String :=
    let rest := List.range' i (helperSpecs.length - i)
    let replays := ", ".intercalate (rest.map (s!"machHelper_{·}"))
    let next := if i + 1 < helperSpecs.length then s!"machChain_{i + 1}" else "_root_.trivial"
    s!"theorem machChain_{i} : _root_.LeanSVM.Compiler.MachineReplay.HelperReplayChain optProg wholeInsns\n" ++
    s!"    [{replays}] {hOffs[i]!} :=\n" ++
    "  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl),\n" ++
    "   _root_.LeanSVM.Compiler.MachineReplayWalk.findLabelIdx_of_unique _ _ _ asmLabels\n" ++
    s!"     (_root_.LeanSVM.Compiler.MachineReplayWalk.label_of_checkFrameCode helperCertSpec_{i} wholeInsns\n" ++
    s!"       {hOffs[i]!} {codeSize helperSpecs[i]!} _ machHelperFast_{i}Code (by decide +kernel)),\n" ++
    s!"   by rw [machSize_{i}]; exact {next}⟩\n\n"
  let machSizes :=
    sizeThm "machSizeEntry" "machEntry" "entryCertSpec" "machEntryFast" 0 (codeSize entrySpec) ++
    "".intercalate ((List.range helperSpecs.length).map fun i =>
      sizeThm s!"machSize_{i}" s!"machHelper_{i}" s!"helperCertSpec_{i}" s!"machHelperFast_{i}" hOffs[i]!
        (codeSize helperSpecs[i]!))
  let machChains :=
    "".intercalate ((List.range helperSpecs.length).reverse.map chainThm)
  let hChainProof :=
    if helperSpecs.isEmpty then "_root_.trivial"
    else "by rw [machSizeEntry]; exact machChain_0"
  let entryMach := renderMachineChecks "machEntryFast" "entryCertSpec" "optProg.entry" entrySpec 0
  let helperMach := (List.range helperSpecs.length).map fun i =>
    renderMachineChecks s!"machHelperFast_{i}" s!"helperCertSpec_{i}" s!"optProg.helpers[{i}]!"
      helperSpecs[i]! hOffs[i]!
  let machThms := entryMach.1 ++ helperMach.flatMap (·.1)
  let helperMachList := (List.range helperSpecs.length).map fun i =>
    ((helperMach[i]?.map (·.2)).getD "") ++
    s!"def machHelper_{i} : _root_.LeanSVM.Compiler.MachineReplay.FunctionReplay :=\n" ++
    s!"  helperCertSpec_{i}.toFunctionReplay optProg wholeInsns optProg.helpers[{i}]!\n" ++
    s!"    {hOffs[i]!} machHelperFast_{i}\n\n"
  -- The slices `checkFrameCode` compared, one after the other, up to the end of the program.
  let chunk := "_root_.LeanSVM.Compiler.CertChunk."
  let slices := ("machEntryFast", entrySpec.codeL.size) ::
    (List.range helperSpecs.length).map fun i => (s!"machHelperFast_{i}", helperSpecs[i]!.codeL.size)
  let wholeSlices := slices.foldr (init := "(_root_.List.drop_eq_nil_of_le (by decide +kernel))")
    fun (name, _) rest =>
      s!"({chunk}drop_of_slice ({chunk}codeL_of_checkFrameCode {name}Code)\n    {rest})"
  let helperSpecNames :=
    ", ".intercalate ((List.range helperSpecs.length).map (s!"helperCertSpec_{·}"))
  let witness := if proveWitness then "syscallWitness" else "hSys"
  let allocRodataLine :=
    "    fun _ _ _ _ _ => _root_.LeanSVM.Compiler.HostSafeCert.syscallRodataOk_of_checkAllocSyscalls\n" ++
    "      certAllocSyscalls certSpill"
  let allocHostLine :=
    "    fun _ _ hRic hSp hPriv _ invoke => _root_.LeanSVM.Compiler.CellCheck.hostSafe_of_alloc certHostAlloc\n" ++
    "      certFrameLayout certFrames certSpill\n" ++
    s!"      (entryParam := {entryParam}) certEntryParams certEntryEnv hRic hSp hPriv invoke"
  let (rodataHostLine, hostSafeLine) ←
    if allocates then
      pure (allocRodataLine, allocHostLine)
    else if usePure then
      pure
        ("    fun _ _ _ _ _ => .inl (" ++
          "_root_.LeanSVM.Compiler.HostSafeCert.syscallPreservesRodata_of_checkHostSafePure (by decide +kernel))",
         "    fun _ _ _ _ _ _ _ => _root_.LeanSVM.Compiler.HostSafeCert.hostSafe_of_checkHostSafePure " ++
         "(by decide +kernel)")
    else if useStatic then
      pure
        ("    fun _ _ _ hSp hRo => .inl (" ++
          "_root_.LeanSVM.Compiler.HostSafeCert.syscallPreservesRodata_of_checkHostSafeStatic\n" ++
          "      (fcert := frameCert) (ec := entryCertSpec.toFuncCert)\n" ++
          "      (hs := helperCertSpecs.map (·.toFuncCert)) (priv := fun _ => _root_.False)\n" ++
          "      (by decide +kernel) (by decide +kernel) (hSp ▸ by decide +kernel) (hSp ▸ by decide +kernel) hRo)",
         "    fun _ _ _ hSp _ _ _ => _root_.LeanSVM.Compiler.HostSafeCert.hostSafe_of_checkHostSafeStatic\n" ++
          "      (fcert := frameCert) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n" ++
          "      (by decide +kernel) (hSp ▸ by decide +kernel) (hSp ▸ by decide +kernel)")
    else if useMem then
      pure
        ("    fun _ _ _ hSp hRo => _root_.LeanSVM.Compiler.HostSafeCert.syscallRodataOk_of_checkHostSafeMem\n" ++
          "      certHostMem certFrameLayout (hSp ▸ by decide +kernel) (hSp ▸ by decide +kernel) hRo",
         "    fun _ _ hRic hSp hPriv _ _ => _root_.LeanSVM.Compiler.HostSafeCert.hostSafe_of_checkHostSafeMem\n" ++
          "      certHostMem certFrameLayout certFrames (by decide +kernel) certSpill\n" ++
          s!"      (entryParam := {entryParam}) certEntryParams certEntryEnv hRic hSp hPriv")
    else
      pure
        ("    fun x s hRic hSp hRo => .inl (_root_.LeanSVM.Compiler.HostSafeCert.syscallPreservesRodata_of_checkHostSafe\n" ++
          "      (fcert := frameCert) (by decide +kernel) (by decide +kernel) (hSp ▸ by decide +kernel)\n" ++
          s!"      (hSp ▸ by decide +kernel) hRo ({witness} x s hRic hSp))",
         "    fun x s hRic hSp _ _ _ => _root_.LeanSVM.Compiler.HostSafeCert.hostSafe_of_checkHostSafe\n" ++
          "      (fcert := frameCert) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n" ++
          s!"      (by decide +kernel) (hSp ▸ by decide +kernel) (hSp ▸ by decide +kernel) ({witness} x s hRic hSp)")
  -- The proofs that the certificate's fields ask for, one declaration each: Lean's time limit is per declaration.
  let witnessBinder := if premise then " (hSys : SyscallWitness)" else ""
  let witnessArg := if premise then " hSys" else ""
  let c := "_root_.LeanSVM.Compiler."
  let entryFc := "machReplay.entryReplay.fc"
  let helperFcs := "(machReplay.helperReplays.map (·.fc))"
  let spillPriv := s!"({c}StrictElfDischargeCursor.cursorSpillPriv optReplay.optProg frameCert machReplay x.initStackSp)"
  let inputAt :=
    s!"    ∀ (x : {c}LowerObservation.Input) (s : _root_.LeanSVM.SvmState),\n"
  let atEntry :=
    s!"      {c}ExecutionContract.RuntimeInputContract x s →\n" ++
    s!"      x.initStackSp = {c}ExecutionContract.sbpfInitStackSp →\n"
  let roBound := s!"      x.rodataBase.toNat + optReplay.optProg.rodata.size ≤ _root_.LeanSVM.Verify.STACK_MEM_LO.toNat →\n"
  let fieldTheorems :=
    "theorem certOptLink : optReplay.rawProg = lowerReplay.target := by kernel_rfl\n" ++
    "theorem certMachLink : machReplay.prog = optReplay.optProg := by kernel_rfl\n" ++
    s!"theorem certEntryParams : optReplay.optProg.entry.params = #[{entryParam}] := by kernel_rfl\n" ++
    "theorem certEntryEnv : spillCert.entry.summary.calleeEntry =\n" ++
    s!"    \{ entries := [({entryParam}, .inputPtr 0 0)] } := by kernel_rfl\n" ++
    (if allocates then
      s!"theorem certAllocSyscalls : {c}HostSafeCert.checkAllocSyscalls optReplay.optProg = true := by\n" ++
      "  decide +kernel\n" ++
      s!"theorem certHostAlloc : {c}HostSafeCert.checkHostSafeAlloc frameCert {entryFc}\n" ++
      s!"    {helperFcs} ({c}ExecutionContract.sbpfInitStackSp.toNat : Int) spillCert\n" ++
      "    optReplay.optProg = true := by decide +kernel\n" ++
      "theorem certCellRodata : rawProg.rodata = optReplay.optProg.rodata := by kernel_rfl\n"
    else
      "theorem certNoAlloc : lowerReplay.target.allocates = false := by decide +kernel\n") ++
    (if useMem then
      s!"theorem certHostMem : {c}HostSafeCert.checkHostSafeMem optReplay.optProg = true := by decide +kernel\n"
    else "") ++
    s!"theorem certSysRodata{witnessBinder} :\n" ++ inputAt ++ atEntry ++ roBound ++
    s!"      {c}SpillReachability.SyscallRodataOk spillCert optReplay.optProg x :=\n" ++
    rodataHostLine ++ "\n" ++
    s!"theorem certHostSafe{witnessBinder} :\n" ++ inputAt ++ atEntry ++
    s!"      x.privateRegion = {spillPriv} →\n" ++
    s!"      {c}RuntimeHostSafety.HostRespectsPrivate {spillPriv}\n" ++
    "        x.hostState.cpiHandler x.hostState.cpiReturnDataHandler →\n" ++
    s!"      {c}HostSafeCert.InvokeSafe optReplay.optProg {entryFc}\n        {helperFcs} x →\n" ++
    s!"      {c}RuntimeHostSafety.HostSafePriv optReplay.optProg {entryFc}\n" ++
    s!"        {helperFcs}\n        {spillPriv} x :=\n" ++
    hostSafeLine ++ "\n" ++
    "theorem certCellClean :\n" ++ inputAt ++
    s!"      (∃ specs ixLen, _root_.LeanSVM.Verify.ValidSerializedInput s x.ptr specs ixLen) →\n" ++
    "      x.ptr = _root_.LeanSVM.ACC_MEM_LO → x.initMem = s.mem →\n" ++
    s!"      {c}Proofs.loadBytes x.initMem {c}stackCell .b8 = 0 →\n" ++
    s!"      x.initStackSp = {c}ExecutionContract.sbpfInitStackSp →\n" ++
    s!"      {c}ProgramRefinement.RodataMirror x.initMem x.rodataBase optReplay.optProg.rodata →\n" ++ roBound ++
    s!"      {c}CellInvoke.CellCalls lowerReplay.target x →\n" ++
    s!"      {c}LowerStackCell.CellClean lowerReplay.target x :=\n" ++
    (if allocates then
      "    fun _ _ valid ptr memory zero spEq mirror bound calls =>\n" ++
      s!"      {c}CellCheck.cellClean_of_check (optProg := optReplay.optProg) rawCellCheck\n" ++
      "        valid ptr memory zero certCellRodata spEq mirror bound calls\n\n"
    else
      "    fun _ _ _ _ _ _ _ _ _ _ =>\n" ++
      s!"      {c}LowerStackCell.CellClean.of_no_alloc certNoAlloc\n\n")
  let header :=
    "/- Auto-generated facts-as-data `FullCursorReplayCertificate` for\n" ++
    s!"   `{entryDecl}`\n" ++
    s!"   ELF size: {res.elfBytes.size} B, SHA-256: {shaHex} -/\n" ++
    importLines targetMod allocates ++
    (if proveWitness then "import LeanSVM.Compiler.ReturnDataDischarge\n" else "") ++ "\n" ++
    "set_option autoImplicit false\n\n" ++
    "-- The kernel checks every theorem below and nothing here is run.\n" ++
    "noncomputable section\n\n" ++
    s!"namespace {modName}\n\n"
  let labelsFormatted := wrapLines 4 116 (collapseSpaces (reprStr labelRes.1))
  let encodeAt := "(if optProg.rodata.size > 0 then 8 else 0)\n    optProg.rodata.size"
  let encodeText := "_root_.LeanSVM.Compiler.ElfReplay.encodeList finalLabels " ++ encodeAt
  -- The pieces are encoded with a tree of the labels: `findLabelPc` walks them all, comparing names.
  let encodeTree := "_root_.LeanSVM.Compiler.ElfReplay.encodeListAt labelTree.find " ++ encodeAt
  let labelNames := labelRes.1.map fun p => (p.1.toList, p.2)
  let labelTree := ElfReplay.LabelTree.build (labelNames.map ElfReplay.LabelTree.entry) .leaf
  let labelData :=
    "def finalLabels : _root_.List (_root_.String × _root_.Nat) :=\n  " ++ labelsFormatted ++ "\n\n" ++
    "def labelNames : _root_.List (_root_.List _root_.Char × _root_.Nat) :=\n  data_term% " ++
    wrapLines 4 116 (collapseSpaces (reprStr labelNames)) ++ "\n\n" ++
    "def labelTree : _root_.LeanSVM.Compiler.ElfReplay.LabelTree :=\n  data_term% " ++
    wrapLines 4 116 (renderLabelTree labelTree) ++ "\n\n" ++
    "theorem labelTable : ∀ name pc, labelTree.find name = .ok pc →\n" ++
    "    _root_.LeanSVM.Compiler.ElfReplay.findLabelPc finalLabels name = .ok pc :=\n" ++
    "  _root_.LeanSVM.Compiler.ElfReplay.LabelTree.findLabelPc_of_tree finalLabels labelNames labelTree\n" ++
    "    (by decide +kernel) (by kernel_rfl)\n\n"
  let abi := LowerABIEndToEnd.buildABITables ctx
  let lowerText := renderLowerData ev.monoProg ev.lowerCert (abi.badBodyNodes.map (·.id))
  let progDefs :=
    "def monoRodata : _root_.LeanSVM.Compiler.LowerSemantics.MonoRodata :=\n" ++ renderMonoRodata ev.rodata ++ "\n\n" ++
    s!"def rawProg : _root_.LeanSVM.Compiler.Program :=\n{renderProgram res.rawProg}\n\n" ++
    s!"def optProg : _root_.LeanSVM.Compiler.Program :=\n{renderProgram res.optProg}\n\n" ++
    optFnText
  -- The rest of the data, which names the programs and the nodes.
  let ownDefs :=
    lowerText.mono ++ "\n\n" ++ lowerText.cert ++ "\n\n" ++
    "-- Precomputed facts-as-data (ZERO `computeRegFacts` / `computeNarrowFacts` in kernel)\n" ++
    s!"def entryCertSpec : _root_.LeanSVM.Compiler.MachineReplayFast.FuncCertSpec " ++
    s!":=\ndata_term% {renderFuncCertSpec entrySpec}\n\n" ++
    String.intercalate "\n" helperSpecDefs ++
    "def helperCertSpecs : _root_.List _root_.LeanSVM.Compiler.MachineReplayFast.FuncCertSpec :=\n" ++
      wrapLines 2 116 ("[" ++ String.intercalate ", "
        ((List.range helperSpecs.length).map fun i => s!"helperCertSpec_{i}") ++ "]") ++ "\n\n" ++
    renderWholeInsns res.insns ++
    "def frameCert : _root_.LeanSVM.Compiler.RuntimeFrameSafety.FrameLayoutCert :=\n" ++ fmtCompact 2
    (reprStr layout) ++ "\n\n"
  let spillData := renderSpillCert "spillCert" spillCert
  let (lowerPre, chunkThms, lowerPost, tableThms) := renderLowerChecks ctx abi
  let lowerChecks : List (String × String) :=
    [("lowerMono", "LowerSource.checkMonoProgram monoProg"),
     ("lowerCFG", "checkProgramCFG rawProg"),
     ("lowerCertProg", "OptimizeProofs.certifyLoweredProg rawProg"),
     ("lowerRodata", "checkRodataCert rawProg rawProg.rodataTables"),
     ("lowerKinds", "LowerABIEndToEnd.checkFunctionKinds rawProg"),
     ("lowerRoot", "LowerABIEndToEnd.checkRootBindingABI monoProg monoRodata rawProg lowerCert"),
     ("lowerLinks", "LowerHelperABI.checkNodeLinksABI ⟨monoProg, monoRodata, rawProg, lowerCert⟩"),
     ("lowerCoverage", "LowerProgramReplay.checkNodeCoverage lowerCert\n" ++
       "    (_root_.Option.none :: lowerHelperReplays.map (·.label?))")]
  let regText :=
    renderFactPart "reg" res.rawProg rf s!"{rc}RegFactsCert" s!"{rc}useReach" s!"{rc}checkFunc"
      s!"{rc}checkHelperEntry" "reg"
      (fun f => LowerRegFacts.useReach rf f)
      (fun f reach ur => LowerFactsReplay.blockSites rf f reach ur) s!"{rc}CallSite"
  let narrowText :=
    renderFactPart "narrow" res.rawProg nf s!"{nc}NarrowFactsCert" s!"{nc}useReachNarrow" s!"{nc}checkNarrowFunc"
      s!"{nc}checkHelperEntryNarrow" "narrow"
      (fun f => LowerNarrowMask.useReachNarrow nf f)
      (fun f reach ur => LowerFactsReplay.narrowBlockSites nf f reach ur) s!"{nc}NarrowCallSite"
  let cellData :=
    if allocates then
      s!"def normProg : _root_.LeanSVM.Compiler.Program :=\n{renderProgram norm}\n\n" ++
      renderCellFacts facts ++
      "def cellFrame : _root_.LeanSVM.Compiler.RuntimeFrameSafety.FrameLayoutCert :=\n" ++
      fmtCompact 2 (reprStr cellFrame) ++ "\n" ++
      renderSpillCert "cellSpill" cellSpill
    else ""
  let cellChecks : SpillText :=
    if allocates then
      let ec := "(_root_.LeanSVM.Compiler.CellCheck.noSpill normProg.entry)"
      let hs := "(normProg.helpers.toList.map _root_.LeanSVM.Compiler.CellCheck.noSpill)"
      renderSpillChecks "cellSpillCheck" "cellFrame" ec hs "cellSpill" "normProg" ec hs "normProg"
        cellFrame.maxDepth
        (SpillReachability.spillNodeInfo cellFrame (CellCheck.noSpill norm.entry)
          (norm.helpers.toList.map CellCheck.noSpill) sp cellSpill norm) cellSpill norm
    else ⟨"", [], ""⟩
  let certChecks : SpillText :=
    renderSpillChecks "certSpill" "frameCert" "entryCertSpec.toFuncCert" "(helperCertSpecs.map (·.toFuncCert))"
      "spillCert" "optProg" "machReplay.entryReplay.fc" "(machReplay.helperReplays.map (·.fc))" "optReplay.optProg"
      layout.maxDepth
      (SpillReachability.spillNodeInfo layout res.entryCert res.helperCerts sp spillCert res.optProg)
      spillCert res.optProg
  -- The text is encoded in pieces from literals: the kernel appends byte arrays a byte at a time, and one
  -- encoding of a whole program is deeper than its recursion bound.
  let mut pieces : Array (Nat × Nat) := #[]
  let mut pieceUnits : Array String := #[]
  let mut pc := 0
  let insns := res.insns.toList
  for k in List.range ((insns.length + textPieceInsns - 1) / textPieceInsns) do
    let xs := (insns.drop (k * textPieceInsns)).take textPieceInsns
    let (bytes, next) ← ElfReplay.encodeSegment labelRes.1 roBase res.optProg.rodata.size pc xs
    pieceUnits := pieceUnits.push <|
      s!"def pieceI_{k} : _root_.List _root_.LeanSVM.SBPF.Insn :=\n" ++ fmtCompact 2 (reprStr xs) ++ "\n\n" ++
      s!"def pieceB_{k} : _root_.List _root_.UInt8 :=\n" ++ fmtCompact 2 (reprStr bytes.data.toList) ++ "\n\n" ++
      s!"theorem pieceOk_{k} : {encodeText} {pc} pieceI_{k}\n    = .ok (pieceB_{k}, {next}) :=\n" ++
      "  _root_.LeanSVM.Compiler.ElfReplay.encodeList_of_encodeListAt labelTree.find finalLabels labelTable _ _ _ _ _\n" ++
      s!"    (show {encodeTree} {pc} pieceI_{k}\n      = .ok (pieceB_{k}, {next}) by kernel_rfl)\n"
    pieces := pieces.push (pc, next)
    pc := next
  let endPc := pc
  -- The pieces together: proofs about appended lists, with nothing to evaluate.
  let restDefs := "".intercalate ((List.range pieces.size).reverse.map fun k =>
    let start := (pieces[k]!).1
    let ok := s!"theorem textRestOk_{k} : {encodeText} {start} textRestI_{k}\n    = .ok (textRestB_{k}, {endPc}) :=\n"
    if k + 1 == pieces.size then
      s!"def textRestI_{k} := pieceI_{k}\ndef textRestB_{k} := pieceB_{k}\n" ++ ok ++ s!"  pieceOk_{k}\n\n"
    else
      s!"def textRestI_{k} := pieceI_{k} ++ textRestI_{k + 1}\ndef textRestB_{k} := pieceB_{k} ++ textRestB_{k + 1}\n" ++ ok ++
      s!"  _root_.LeanSVM.Compiler.ElfReplay.encodeList_append _ _ _ _ _ _ _ _ _ _ pieceOk_{k} textRestOk_{k + 1}\n\n")
  -- A goal on the replay's text chunk, turned into one on the number of bytes.
  let toLength := "  have h : elfReplay.textChunk = textWitness := _root_.rfl\n  rw [h, textSize, textLen]\n"
  -- The bytes of the ELF as a literal, and what is evaluated on them.
  let elfDefs :=
    renderByteDefs "elfBytes" res.elfBytes ++
    renderShaPieces "elfBytes" res.elfBytes ++
    "-- Each check is a declaration of its own: Lean's time limit is per declaration.\n" ++
    s!"theorem certSize : elfBytes.size = {res.elfBytes.size} := by\n" ++
    renderByteSize "elfBytes" res.elfBytes ++
    "theorem certHex : _root_.LeanSVM.Compiler.CertificateSHA256.toHex\n" ++
    "    (_root_.ByteArray.mk (_root_.LeanSVM.Verify.sha256StateToBytes shaTail.finalState).toArray) =\n" ++
    s!"    \"{shaHex}\" := by decide +kernel\n"
  let textWitnessDefs :=
    "def labelWitness : _root_.LeanSVM.Compiler.ElfReplay.LabelTableWitness :=\n" ++
    s!"  ⟨wholeInsns.toList, [], 0, finalLabels, {labelRes.2}, by decide +kernel⟩\n\n" ++
    restDefs ++
    "def textWitness : _root_.LeanSVM.Compiler.ElfReplay.TextChunkWitness labelWitness.finalLabels\n" ++
    "    (if optProg.rodata.size > 0 then 8 else 0) optProg.rodata.size :=\n" ++
    s!"  ⟨textRestI_0, 0, {endPc}, _root_.ByteArray.mk textRestB_0.toArray,\n" ++
    "   _root_.LeanSVM.Compiler.ElfReplay.encodeSegment_of_list _ _ _ _ _ _ _ textRestOk_0⟩\n\n" ++
    "theorem textSize : textWitness.bytes.size = textRestB_0.length := by\n" ++
    "  show (textRestB_0.toArray).size = _\n  rw [_root_.List.size_toArray]\n"
  let textLenThm := s!"theorem textLen : textRestB_0.length = {res.textBytes} := by decide +kernel\n"
  let elfFormThm :=
    "theorem elfForm : elfBytes = _root_.LeanSVM.Compiler.ElfReplay.elfHeaderPrefix optProg.rodata\n" ++
    "    textWitness.bytes.size ++ textWitness.bytes ++\n" ++
    "    _root_.LeanSVM.Compiler.ElfReplay.elfSectionSuffix optProg.rodata textWitness.bytes.size := by\n" ++
    "  rw [textSize, textLen]\n" ++
    "  apply _root_.LeanSVM.Compiler.CertChunk.byteArray_eq_of_toList\n" ++
    "  simp only [textWitness, _root_.ByteArray.data_append, _root_.Array.toList_append]\n" ++
    "  decide +kernel\n"
  let textInsnsThm :=
    "theorem textInsns : textWitness.insns = wholeInsns.toList :=\n" ++
    "  _root_.LeanSVM.Compiler.ElfReplay.eq_of_sameList _ _ (by decide +kernel)\n\n"
  let elfReplayDefs :=
    "def elfReplay : _root_.LeanSVM.Compiler.ElfReplay.ElfReplay wholeInsns optProg.rodata elfBytes :=\n" ++
    "  ⟨labelWitness, textWitness, (by kernel_rfl), (by kernel_rfl), (by kernel_rfl),\n" ++
    "   (by kernel_rfl), textInsns, elfForm⟩\n\n" ++
    -- Looking each call's target up by name costs calls times labels; the encoder has found them all.
    "theorem asmCallOffsets : _root_.LeanSVM.SBPF.AssembleBridge.callOffsetsFitInt32\n" ++
    "    (_root_.LeanSVM.SBPF.AssembleBridge.collectLabelsFrom wholeInsns.toList [] 0).1 wholeInsns.toList 0 = true :=\n" ++
    "  _root_.LeanSVM.Compiler.ElfReplay.callOffsetsFitInt32_of_replay elfReplay (by decide +kernel)\n" ++
    "theorem elfTextPos : 0 < elfReplay.textChunk.bytes.size := by\n" ++ toLength ++ "  all_goals decide\n" ++
    "theorem elfTextAlign : elfReplay.textChunk.bytes.size % 8 = 0 := by\n" ++
    toLength ++ "  all_goals decide\n" ++
    "theorem elfBound : optProg.rodata.size + elfReplay.textChunk.bytes.size + 512 < 2 ^ 64 := by\n" ++
    toLength ++ "  all_goals decide +kernel\n\n" ++
    "theorem elfReadback : _root_.LeanSVM.Compiler.verifyCertifiedElfBytes elfBytes\n" ++
    "    elfReplay.textChunk.bytes optProg.rodata = .ok () :=\n" ++
    "  _root_.LeanSVM.Compiler.ElfReplay.ElfReplay.readback_universal (insns := wholeInsns)\n" ++
    "    (ro := optProg.rodata) (elf := elfBytes) elfReplay elfTextPos elfTextAlign elfBound\n\n"
  let cellFields := if allocates then renderCellFields cellParam res.rawProg.helpers.size else ([], "")
  -- The checks of the lowering that need the data only.
  let lowerTheorem (name : String) : String :=
    let (_, stmt) := (lowerChecks.find? (·.1 == name)).getD ("", "")
    s!"theorem {name} : _root_.LeanSVM.Compiler.{stmt} = true := by decide +kernel\n"
  let lowerParts :=
    [("lowerMono", lowerTheorem "lowerMono"),
     -- `lowerCertProg` decides the check of `lowerCFG` among others: the second is read off the first.
     ("lowerCertProg", lowerTheorem "lowerCertProg" ++
       "theorem lowerCFG : _root_.LeanSVM.Compiler.checkProgramCFG rawProg = true :=\n" ++
       "  (_root_.LeanSVM.Compiler.OptimizeProofs.certifyLoweredProg_sound rawProg lowerCertProg).1\n"),
     ("lowerRest", lowerTheorem "lowerRodata" ++ lowerTheorem "lowerKinds" ++ lowerTheorem "lowerRoot"),
     ("machCFG",
       "theorem machCFG : _root_.LeanSVM.Compiler.checkProgramCFG optProg = true := by decide +kernel\n")]
  -- The functions of the cell check, in this many modules.
  let normModules := 8
  let normParts := (List.range normModules).filterMap fun k =>
    let mine := cellFields.1.zipIdx.filterMap fun (t, i) => if i % normModules == k then some t else none
    if mine.isEmpty then none else some (s!"cells{k}", "".intercalate mine)
  -- The parts of `lowerLinks` and of `lowerCoverage` that need the data only. The second is stated over the
  -- helpers' labels written out, which the declarations that have them are compared with in `rest`.
  let linkCtx := "({ source := monoProg, rodata := monoRodata, target := rawProg, cert := lowerCert } :\n" ++
    "    _root_.LeanSVM.Compiler.LowerCertificate.LowerCtx)"
  let lh := "_root_.LeanSVM.Compiler.LowerHelperABI."
  let coverageLabels := "[" ++ ",\n     ".intercalate ((List.range res.rawProg.helpers.size).map fun i =>
    s!"_root_.Option.some {reprStr res.rawProg.helpers[i]!.labelPrefix}") ++ "]"
  let linkParts :=
    [("links", s!"theorem lowerLinksEntry : " ++
       s!"_root_.Decidable.decide ({linkCtx}.cert.entry < {linkCtx}.cert.nodes.size) = true := by\n" ++
       "  decide +kernel\n" ++
     s!"theorem lowerLinksRodata : _root_.Decidable.decide (_root_.LeanSVM.Compiler.LowerCertificate.RodataBound " ++
       s!"{linkCtx}.rodata {linkCtx}.target) = true := by\n" ++
       "  decide +kernel\n" ++
     s!"theorem lowerLinksHelpers : " ++
       s!"{linkCtx}.cert.helpers.toList.all ({lh}checkHelperBinding {linkCtx}) = true := by\n" ++
       "  decide +kernel\n"),
     ("coverage", "theorem lowerCoverageLabels : " ++
       "_root_.LeanSVM.Compiler.LowerProgramReplay.checkNodeCoverage lowerCert\n" ++
       s!"    (_root_.Option.none :: {coverageLabels}) = true := by kernel_rfl\n")]
  let replayDefs :=
    regText.glue ++ narrowText.glue ++ lowerPost ++
    -- Named, so that the statement of `lowerCoverage` is the type of the field it fills: for a large
    -- program the elaborator does not finish comparing it with the list of labels written out.
    "def lowerHelperReplays : _root_.List (_root_.LeanSVM.Compiler.LowerProgramReplay.LowerFunctionReplay lowerCert\n" ++
    "    (_root_.LeanSVM.Compiler.LowerStackCell.checkCellNode checkedRegFacts.cert checkedNarrowFacts.cert\n" ++
    "      ⟨monoProg, monoRodata, rawProg, lowerCert⟩)) :=\n" ++
    "  [" ++ String.intercalate ",\n" helperLowerDefs ++ "]\n\n" ++
    "-- Each check is a declaration of its own: Lean's time limit is per declaration.\n" ++
    "theorem lowerLinks : _root_.LeanSVM.Compiler.LowerHelperABI.checkNodeLinksABI " ++
    "⟨monoProg, monoRodata, rawProg, lowerCert⟩ = true :=\n" ++
    "  _root_.LeanSVM.Compiler.LowerHelperABI.checkNodeLinksABI_of_parts _ lowerLinksEntry\n" ++
    "    (show lowerCert.nodes.toList.all _ = true by rw [nodes_eq_rest]; exact linksRest_0)\n" ++
    "    lowerLinksRodata lowerLinksHelpers\n" ++
    "theorem lowerHelperLabels : lowerHelperReplays.map (·.label?) =\n" ++
    s!"    {coverageLabels} := by kernel_rfl\n" ++
    "theorem lowerCoverage : _root_.LeanSVM.Compiler.LowerProgramReplay.checkNodeCoverage lowerCert\n" ++
    "    (_root_.Option.none :: lowerHelperReplays.map (·.label?)) = true := by\n" ++
    "  rw [lowerHelperLabels]; exact lowerCoverageLabels\n" ++
    "def lowerReplay : _root_.LeanSVM.Compiler.LowerProgramReplay.LowerProgramReplay :=\n" ++
    "  ⟨monoProg, monoRodata, rawProg, lowerCert, checkedRegFacts, checkedNarrowFacts,\n" ++
    "   " ++ ",\n   ".intercalate ((lowerChecks.take 7).map (·.1)) ++ ",\n" ++
    "   ⟨_root_.Option.none, _root_.LeanSVM.Compiler.CertChunk.funcNodes_all lowerNodesOk⟩,\n" ++
    "   lowerHelperReplays, (by kernel_rfl), lowerCoverage⟩\n\n" ++
    optCertText ++
    entryOpt.2 ++ "".intercalate (helperOpt.map (·.2)) ++
    -- The two arrays are equal, so no `Decidable` run: the elaborator does not finish on a large program.
    "theorem optPruned : _root_.LeanSVM.Compiler.OptimizeReplay.checkPrunedHelpers optProg.helpers\n" ++
    "    (_root_.LeanSVM.Compiler.removeDeadHelpers\n" ++
    "      { rawProg with entry := optProg.entry, helpers := optCert.optHelpers }).helpers = true :=\n" ++
    "  _root_.LeanSVM.Compiler.OptimizeReplay.checkPrunedHelpers_of_eq (by kernel_rfl)\n" ++
    "def optReplay : _root_.LeanSVM.Compiler.OptimizeReplay.OptProgramReplay :=\n" ++
    "  ⟨rawProg, optProg, optCert, optEntry,\n" ++
    "   [" ++ ", ".intercalate ((List.range helperOpt.length).map (s!"optHelper_{·}")) ++ "],\n" ++
    "   (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl),\n" ++
    "   (by kernel_rfl), (by kernel_rfl), optPruned, (by kernel_rfl)⟩\n\n" ++
    machChains ++
    "theorem machWhole : wholeInsns = _root_.LeanSVM.Compiler.CertifiedEmission.certifiedInsns optProg\n" ++
    "    entryCertSpec.toFuncCert\n" ++
    "    [" ++ ", ".intercalate ((List.range helperSpecs.length).map (s!"helperCertSpec_{·}.toFuncCert")) ++
    "] :=\n" ++
    "  _root_.LeanSVM.Compiler.CertChunk.certifiedInsns_of_slices entryCertSpec\n" ++
    "    [" ++ helperSpecNames ++ "] (by kernel_rfl) (by kernel_rfl)\n" ++
    "    " ++ wholeSlices ++ "\n\n" ++
    "def machReplay : _root_.LeanSVM.Compiler.MachineReplay.MachineReplay :=\n" ++
    "  ⟨optProg, wholeInsns,\n" ++
    "   machEntry,\n" ++
    "   [" ++ ", ".intercalate ((List.range helperSpecs.length).map (s!"machHelper_{·}")) ++ "],\n" ++
    "   machCFG, (by kernel_rfl), (by kernel_rfl),\n" ++
    "   (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), " ++
    s!"{hChainProof},\n" ++
    "   machWhole⟩\n\n" ++
    "theorem certFrameLayout : _root_.LeanSVM.Compiler.RuntimeFrameSafety.checkFrameLayout frameCert\n" ++
    "    optReplay.optProg = true := by decide +kernel\n" ++
    "theorem certFrames : _root_.LeanSVM.Compiler.RuntimeFrameSafety.checkCertFrames frameCert\n" ++
    "    machReplay.entryReplay.fc (machReplay.helperReplays.map (·.fc)) = true := by decide +kernel\n" ++
    cellChecks.compose ++
    cellFields.2 ++
    certChecks.compose ++
    (if useWitness then
      (if proveWitness then "/-- Run-time pointer facts for the syscalls of this program, proved below. -/\n" else
      "/-- UNPROVED premise: run-time pointer facts for `sol_sha256`, `sol_set_return_data` and\n" ++
      "    `sol_invoke_signed_c`. `--kernel-proof` refuses programs that need it. -/\n") ++
      "def SyscallWitness : Prop :=\n" ++
      "  ∀ (x : _root_.LeanSVM.Compiler.LowerObservation.Input) (s : _root_.LeanSVM.SvmState),\n" ++
      "    _root_.LeanSVM.Compiler.ExecutionContract.RuntimeInputContract x s →\n" ++
      "    x.initStackSp = _root_.LeanSVM.Compiler.ExecutionContract.sbpfInitStackSp →\n" ++
      "    _root_.LeanSVM.Compiler.HostSafeCert.HostSyscallExtraWitness optProg machReplay.entryReplay.fc\n" ++
      "      (machReplay.helperReplays.map (·.fc))\n" ++
      "      (_root_.LeanSVM.Compiler.StrictElfDischargeCursor.cursorSpillPriv optProg frameCert " ++
      "machReplay x.initStackSp) x\n\n" ++
      (if proveWitness then
        "theorem syscallWitness : SyscallWitness := fun x s hRic hSp => by\n" ++
        "  rw [hSp]\n" ++
        s!"  exact _root_.LeanSVM.Compiler.ReturnDataDischarge.{witnessRule.getD ""} (by decide +kernel)\n" ++
        "    (by decide +kernel) (by decide +kernel) hRic.ptrEq\n\n"
      else "")
    else "") ++
    fieldTheorems ++
    (if premise then "def fullCert (hSys : SyscallWitness) : " else "def fullCert : ") ++
    "_root_.LeanSVM.Compiler.StrictElfDischargeCursor.FullCursorReplayCertificate :=\n" ++
    "  let dig := _root_.ByteArray.mk (_root_.LeanSVM.Verify.sha256StateToBytes shaTail.finalState).toArray\n" ++
    "  { lowerReplay := lowerReplay,\n" ++
    "    optReplay := optReplay,\n" ++
    "    hOptLink := certOptLink,\n" ++
    "    machineReplay := machReplay,\n" ++
    "    hMachLink := certMachLink,\n" ++
    "    elfBytes := elfBytes,\n" ++
    "    elfReplay := elfReplay,\n" ++
    "    hReadback := elfReadback,\n" ++
    "    elfSha256 := dig,\n" ++
    "    shaTrace := shaTrace,\n" ++
    s!"    expectedSize := {res.elfBytes.size},\n" ++
    s!"    expectedSha256Hex := {reprStr shaHex},\n" ++
    "    hSize := certSize,\n" ++
    "    hHex := certHex,\n" ++
    "    frame := frameCert,\n" ++
    "    hFrameLayout := certFrameLayout,\n" ++
    "    hCertFrames := certFrames,\n" ++
    "    spillCert := spillCert,\n" ++
    "    hSpillProgFrame := certSpill,\n" ++
    s!"    entryParam := {entryParam},\n" ++
    "    hSpillEntryParams := certEntryParams,\n" ++
    "    hSpillEntryEnv := certEntryEnv,\n" ++
    s!"    sysRodataOk := certSysRodata{witnessArg},\n" ++
    s!"    hostSafe := certHostSafe{witnessArg},\n" ++
    "    cellClean := certCellClean }\n\n" ++
    (if premise then "" else
      "theorem certAsm : fullCert.checkAsmBridge = true := by\n" ++
      "  have h : fullCert.machineReplay.whole = wholeInsns := _root_.rfl\n" ++
      "  simp only [_root_.LeanSVM.Compiler.StrictElfDischargeCursor.FullCursorReplayCertificate.checkAsmBridge,\n" ++
      "    h, asmLabels, asmCallOffsets, _root_.Bool.true_and, _root_.Bool.and_true]\n" ++
      "  decide +kernel\n\n") ++
    (if premise then
      "/-- `checkAsmBridge` spelled out without `hSys`, so the kernel can decide it. -/\n" ++
      "theorem asmChecks :\n" ++
      "    (_root_.LeanSVM.SBPF.AssembleBridge.uniqueLabels\n" ++
      "        (_root_.LeanSVM.SBPF.AssembleBridge.labelNames machReplay.whole.toList) &&\n" ++
      "      machReplay.whole.toList.all _root_.LeanSVM.SBPF.RawDecoder.insnRegsFit4 &&\n" ++
      "      _root_.LeanSVM.SBPF.AssembleBridge.callOffsetsFitInt32\n" ++
      "        (_root_.LeanSVM.SBPF.AssembleBridge.collectLabelsFrom machReplay.whole.toList [] 0).1\n" ++
      "        machReplay.whole.toList 0 &&\n" ++
      "      _root_.LeanSVM.SBPF.AssembleBridge.noSyscallCollision machReplay.whole &&\n" ++
      "      decide ((if optReplay.optProg.rodata.size > 0 then (8 : _root_.UInt64) else 0).toNat +\n" ++
      "        optReplay.optProg.rodata.size ≤ _root_.LeanSVM.Verify.STACK_MEM_LO.toNat)) = true := by\n" ++
      "  have h : machReplay.whole = wholeInsns := _root_.rfl\n" ++
      "  simp only [h, asmLabels, asmCallOffsets, _root_.Bool.true_and, _root_.Bool.and_true]\n" ++
      "  decide +kernel\n\n"
    else "") ++
    -- The older statement is not written for a program that calls others.
    (if HostSafeCert.programUsesSyscall res.optProg "sol_invoke_signed_c" then "" else
    "/-- Auditor-facing `ChainRefines`. Its premises are exactly the binders below. -/\n" ++
    "theorem chainRefines_of_tcb\n" ++
    (if premise then "    (hSys : SyscallWitness)\n" else "") ++
    s!"    (hTcb : _root_.LeanSVM.Compiler.StrictElfDischargeCursor.NamedFrontendTcb {certRef} " ++
    s!"_root_.{entryDecl})\n" ++
    "    (never : ∀ (x : _root_.LeanSVM.Compiler.LowerObservation.Input) (s : _root_.LeanSVM.SvmState),\n" ++
    "      _root_.LeanSVM.Compiler.ExecutionContract.RuntimeInputContract x s →\n" ++
    "      x.initStackSp = _root_.LeanSVM.Compiler.ExecutionContract.sbpfInitStackSp →\n" ++
    s!"      ¬ _root_.LeanSVM.Compiler.LowerSemantics.SourceRefuses {certRef}.lowerReplay.monoProg\n" ++
    s!"        {certRef}.lowerReplay.rodata x) :\n" ++
    s!"    _root_.LeanSVM.Svm.ChainRefines {certRef}.elfBytes {certRef}.elfReplay.textChunk.bytes\n" ++
    s!"      {certRef}.optReplay.optProg.rodata\n" ++
    s!"      (if {certRef}.optReplay.optProg.rodata.size > 0 then 8 else 0)\n" ++
    s!"      (fun cpi => cpi = _root_.LeanSVM.defaultCpiHandler)\n" ++
    s!"      _root_.{entryDecl} :={if premise then " by" else ""}\n" ++
    (if premise then
      s!"  have hAsm : {certRef}.checkAsmBridge = true := asmChecks\n" ++
      s!"  exact {certRef}.toChainRefines_defaultCpi _root_.{entryDecl} hAsm (by decide +kernel) hTcb never\n\n"
    else s!"  {certRef}.toChainRefines_defaultCpi _root_.{entryDecl} certAsm (by decide +kernel) hTcb never\n\n")) ++
    DataLenBounds.renderReadBoundsSection res.optProg ++
    s!"end {modName}\n"
  -- The chunk modules place each function's labels by this.
  let asmLabels :=
    "-- That no label occurs twice is checked on numbers: comparing the names takes the kernel time and\n" ++
    "-- memory that grow with the square of their count.\n" ++
    "theorem asmLabels : _root_.LeanSVM.SBPF.AssembleBridge.uniqueLabels\n" ++
    "    (_root_.LeanSVM.SBPF.AssembleBridge.labelNames wholeInsns.toList) = true :=\n" ++
    "  _root_.LeanSVM.SBPF.AssembleBridge.uniqueLabels_of_allFresh _ (by decide +kernel)\n\n"
  let base := ownDefs ++ asmLabels ++ cellChecks.data ++ certChecks.data ++ regText.whole ++ narrowText.whole ++
    lowerPre
  let numbered (stem : String) (needs : List String) (texts : List String) :=
    texts.zipIdx.map fun (t, i) => (s!"{stem}{i}", needs, t)
  let nodeParts := numbered "nodes" ["src", "vars"] (packData nodeModuleBytes lowerText.blocks)
  let data : List (String × List String × String) :=
    [("labels", [], labelData), ("src", [], lowerText.src), ("programs", [], progDefs), ("vars", [], lowerText.vars)] ++
    nodeParts ++
    [("jpMasks", nodeParts.map (·.1), lowerText.masks)] ++
    [("spill", [], spillData), ("cell", ["programs"], cellData)] ++
    numbered "regFacts" ["programs"] (packData factModuleBytes regText.data) ++
    numbered "narrowFacts" ["programs"] (packData factModuleBytes narrowText.data)
  let late : List (String × List String × String) :=
    [("mach", [], entryMach.2 ++
        "def machEntry : _root_.LeanSVM.Compiler.MachineReplay.FunctionReplay :=\n" ++
        "  entryCertSpec.toFunctionReplay optProg wholeInsns optProg.entry 0 machEntryFast\n\n" ++
        "".intercalate helperMachList ++ machSizes),
     ("text", [], textWitnessDefs),
     ("textLen", ["text"], textLenThm),
     ("elfForm", ["textLen"], elfFormThm),
     ("textInsns", ["text"], textInsnsThm),
     ("elf", ["elfForm", "textInsns"], elfReplayDefs)] ++
    factParts "reg" regText ++ factParts "narrow" narrowText
  return { header, data := data.filter (!·.2.2.isEmpty), base,
           chunks := chunkThms ++ machThms,
           side := elfDefs :: pieceUnits.toList ++ cellChecks.units ++ certChecks.units ++ tableThms ++
             regText.units ++ narrowText.units,
           apart := lowerParts ++ linkParts ++ normParts,
           late,
           steps := stepUnits,
           rest := replayDefs }

/-- `renderCursorCertParts` as one self-contained module. -/
def renderCursorCertModule (modName targetMod entryDecl : String) (res : CertifiedCompileResult) :
    Except String String :=
  CertParts.whole <$> renderCursorCertParts modName targetMod entryDecl res

/-- Write the generated facts-as-data `FullCursorReplayCertificate` Lean module to `outPath`. -/
def writeCursorCertModule (outPath : System.FilePath) (modName targetMod entryDecl : String)
    (res : CertifiedCompileResult) : IO (Except String Unit) := do
  match renderCursorCertModule modName targetMod entryDecl res with
  | .error e => return .error e
  | .ok src =>
    if let some parent := outPath.parent then
      IO.FS.createDirAll parent
    IO.FS.writeFile outPath src
    return .ok ()

end LeanSVM.Compiler.CertDump
