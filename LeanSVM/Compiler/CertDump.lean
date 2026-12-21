/-
  LeanSVM.Compiler.CertDump (`lean-svm#127` R4/R5/CLI):
  Emits a ready-to-compile, facts-as-data Lean 4 `FullCursorReplayCertificate` module for
  strictly certified `lean-svm` entrypoints whose syscalls fall within the automatically
  discharged Tier 1 (`checkHostSafePure`: 0-syscall / `sol_log_64_` / `sol_log_compute_units_`)
  or Tier 2 (`checkHostSafeStatic`: adding frame-local `sol_get_clock_sysvar` /
  `sol_get_rent_sysvar`) subsets. Targets using Tier 3 dynamic-pointer syscalls (`sol_sha256`,
  `sol_set_return_data`, `sol_invoke_signed_c`) fail closed and require a custom
  `HostSyscallExtraWitness`.

  All dataflow facts (`RegFactsCert`, `NarrowFactsCert`) are computed OFFLINE during dump and
  validated (along with cursor bundle, frame layout, cert frames, spill frame, assembler bridge,
  and host-safety checks) BEFORE writing any Lean file. Emitted code checks facts via
  `CheckedRegFacts.ofParts` / `CheckedNarrowFacts.ofParts` (ZERO `computeRegFacts` or
  `computeNarrowFacts` in the kernel), host safety via `HostSafeCert`, machine replay via
  `MachineReplayFast.FuncCertSpec`, ELF readback via `ElfReplay.readback_universal`, and
  `ChainRefines` via `toChainRefines_defaultCpi`.
-/
import LeanSVM.Compiler.DataLenBoundsCertify
import LeanSVM.Compiler.CertifyBase
import LeanSVM.Compiler.ReplayLayout
import LeanSVM.Compiler.SpillCertSynth
import LeanSVM.Compiler.MachineReplayFast
import LeanSVM.Compiler.HostSafeCert
import LeanSVM.Compiler.StrictElfDischargeCursor

set_option autoImplicit false

namespace LeanSVM.Compiler.CertDump

open LeanSVM SBPF Verify Compiler LowerSource LowerCertificate LowerReachEndToEnd
open MachineReplayFast HostSafeCert StrictElfDischargeCursor

private def shortenPrefixes (s : String) : String :=
  let reps : List (String × String) := [
    ("LeanSVM.Compiler.LowerSource.MonoCode.", "."),
    ("LeanSVM.Compiler.LowerSource.MonoRhs.", "."),
    ("LeanSVM.Compiler.LowerSource.MonoAtom.", "."),
    ("LeanSVM.Compiler.LowerSource.MonoLit.", "."),
    ("LeanSVM.Compiler.Stmt.", "."),
    ("LeanSVM.Compiler.Term.", "."),
    ("LeanSVM.Compiler.BinOp.", "."),
    ("LeanSVM.Compiler.CmpOp.", "."),
    ("LeanSVM.Compiler.Loc.", "."),
    ("LeanSVM.Compiler.LowerCertificate.LowerRule.", "."),
    ("LeanSVM.Compiler.OptStep.", "."),
    ("LeanSVM.Compiler.OptStepCert.", "."),
    ("LeanSVM.Compiler.SpillVal.", "."),
    ("LeanSVM.Compiler.SpillAddr.", "."),
    ("LeanSVM.Compiler.LowerRegFacts.RegFact.", "."),
    ("LeanSVM.Compiler.LowerNarrowMask.NarrowFact.", "."),
    ("LeanSVM.SBPF.Insn.", "."),
    ("LeanSVM.SBPF.AluOp.", "."),
    ("LeanSVM.SBPF.JmpCond.", "."),
    ("LeanSVM.SBPF.MemSize.", ".")
  ]
  reps.foldl (fun acc (a, b) => acc.replace a b) s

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
  let rec goLines (depth : Nat) (out : List String) : List String → List String
    | [] => out
    | seg :: rest =>
      let ind := spaces (baseCol + 2 * depth)
      let tokens := seg.splitOn ", "
      let rec goTok (cur : String) (acc : List String) : List String → List String
        | [] => if cur.isEmpty then acc else acc ++ [cur]
        | t :: ts =>
          let piece := if ts.isEmpty then t else t ++ ","
          if cur.isEmpty then
            if ind.length + piece.length ≤ maxCol then goTok (ind ++ piece) acc ts
            else goTok "" (acc ++ breakLongToken ind maxCol piece) ts
          else if cur.length + 1 + piece.length ≤ maxCol then
            goTok (cur ++ " " ++ piece) acc ts
          else if ind.length + piece.length ≤ maxCol then
            goTok (ind ++ piece) (acc ++ [cur]) ts
          else
            goTok "" (acc ++ [cur] ++ breakLongToken ind maxCol piece) ts
      let opens := seg.toList.count '{'
      let closes := seg.toList.count '}'
      let nextDepth := (depth + opens) - closes
      goLines nextDepth (out ++ goTok "" [] tokens) rest
  String.intercalate "\n" (goLines 0 [] rawLines)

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

private partial def findMonoPath (target : MonoCode) : MonoCode → Option (List Nat)
  | c =>
    if reprStr c == reprStr target then some []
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

private def renderNodeCode (decls : List MonoDecl) (c : MonoCode) : String :=
  let rec go (idx : Nat) : List MonoDecl → String
    | [] => "(" ++ collapseSpaces (shortenPrefixes (reprStr c)) ++ ")"
    | d :: rest =>
      match findMonoPath c d.body with
      | some p => s!"(subCode (monoProg.decls[{idx}]!).body {reprStr p})"
      | none => go (idx + 1) rest
  go 0 decls

private def renderByteArray (baseCol : Nat) (ba : ByteArray) : String :=
  let bytes := ba.data.toList.map fun b => toString b.toNat
  wrapLines baseCol 116 ("ByteArray.mk #[" ++ String.intercalate ", " bytes ++ "]")

private def renderMonoRodata (ro : LowerSemantics.MonoRodata) : String :=
  let items := ro.map fun (addr, ba) =>
    let bytes := ba.data.toList.map fun b => toString b.toNat
    s!"({addr.toNat}, ByteArray.mk #[" ++ String.intercalate ", " bytes ++ "])"
  wrapLines 2 116 ("[" ++ String.intercalate ", " items ++ "]")

private def renderProgram (p : Program) : String :=
  "{\n" ++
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

private def renderLowerNode (decls : List MonoDecl) (n : LowerNode) : String :=
  let raw :=
    s!"⟨{n.id}, {renderNodeCode decls n.srcCode}, {renderIRLoc n.irLoc}, {renderVarMap n.varMap}, " ++
    s!"{reprStr n.jpMap}, {reprStr n.callDepth?}, {shortenPrefixes (reprStr n.rule)}, " ++
    s!"{reprStr n.succs}, {renderKontMode n.kont}⟩"
  wrapLines 2 116 raw

private def renderHelperBinding (h : HelperBinding) : String :=
  s!"⟨{reprStr h.declName}, {reprStr h.helperLabel}, {h.entryNode}⟩"

private def renderLowerCert (decls : List MonoDecl) (c : LowerCert) : String :=
  let ns := c.nodes.toList.map (renderLowerNode decls)
  let hs := c.helpers.toList.map renderHelperBinding
  let hsStr :=
    if hs.isEmpty then "#[]"
    else "\n" ++ wrapLines 4 116 ("#[" ++ String.intercalate ", " hs ++ "]")
  s!"⟨#[\n{String.intercalate ",\n" ns}\n], {c.entry}, {hsStr}⟩"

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

/-- Synthesize a `CursorReplayBundle`, starting from `ReplayLayout.inferCursor` and falling back
    to forward frontier, constant, and live-stack-pointer propagation when the program uses
    `rawStackAlloc` (e.g., Tier 2 `sol_get_clock_sysvar` / `sol_get_rent_sysvar` buffers). -/
private def inferCursorAuto (rf : LowerRegFacts.RegFactsCert) (ctx : LowerCtx)
    (layout : RuntimeFrameSafety.FrameLayoutCert) : CursorReplayBundle := Id.run do
  let base := ReplayLayout.inferCursor ctx layout
  if LowerReachEndToEnd.checkCursorReplayBundleWith rf base ctx then
    return base
  let nCount := ctx.cert.nodes.size
  let mut deltas : Array UInt64 := Array.replicate nCount 0
  let mut consts : Array (List (MonoVar × UInt64)) := Array.replicate nCount []
  let mut stackWraps : Array (List MonoVar) := Array.replicate nCount []
  let mut stackPtrs : Array (List MonoVar) := Array.replicate nCount []
  let mut visited : Array Bool := Array.replicate nCount false
  if ctx.cert.entry < nCount then
    visited := visited.set! ctx.cert.entry true
  for _ in [:nCount + 2] do
    let mut changed := false
    for i in [:nCount] do
      if visited[i]! then
        if let some node := ctx.cert.nodes[i]? then
          let curD := deltas[i]!
          let curC := consts[i]!
          let curW := stackWraps[i]!
          let curP := stackPtrs[i]!
          let (nextD, nextC, nextW, nextP) :
              UInt64 × List (MonoVar × UInt64) × List MonoVar × List MonoVar :=
            match node.srcCode with
            | .letBind dst (.atom (.lit (.uint64 w))) _ =>
              (curD, (dst, w) :: curC.filter fun p => p.1 != dst,
               curW.filter (· != dst), curP.filter (· != dst))
            | .letBind dst (.proj 0 src) _ =>
              let p' := if curW.contains src then dst :: curP.filter (· != dst) else curP.filter (· != dst)
              (curD, curC.filter fun p => p.1 != dst, curW.filter (· != dst), p')
            | .letBind dst (.app fn args) _ =>
              if fn == `LeanSVM.rawStackAlloc then
                let w? : Option UInt64 := match args.head? with
                  | some (.lit (.uint64 w)) => some w
                  | some (.var v) => curC.lookup v
                  | _ => none
                let d' := match w? with
                  | some w => curD - LowerStackAlloc.sourceAlign8 w
                  | none => curD
                (d', curC.filter fun p => p.1 != dst,
                 dst :: curW.filter (· != dst), curP.filter (· != dst))
              else if (fn == `UInt64.add || fn == `UInt64.sub) then
                let isStack := match args.head? with
                  | some (.var v) => curP.contains v
                  | _ => false
                let p' := if isStack then dst :: curP.filter (· != dst) else curP.filter (· != dst)
                (curD, curC.filter fun p => p.1 != dst, curW.filter (· != dst), p')
              else
                (curD, curC.filter fun p => p.1 != dst,
                 curW.filter (· != dst), curP.filter (· != dst))
            | .letBind dst _ _ =>
              (curD, curC.filter fun p => p.1 != dst,
               curW.filter (· != dst), curP.filter (· != dst))
            | .jp _ _ _ _ => (curD, curC, curW, curP)
            | .cases scrut alts _ =>
              let p' := if curW.contains scrut then
                match alts.find? (fun a => a.1 == 0) with
                | some (_, ptrV :: _, _) => ptrV :: curP.filter (· != ptrV)
                | _ => curP
              else curP
              (curD, [], curW, p')
            | _ => (curD, [], curW, curP)
          for j in node.succs do
            if j < nCount then
              if !visited[j]! then
                visited := visited.set! j true
                deltas := deltas.set! j nextD
                consts := consts.set! j nextC
                stackWraps := stackWraps.set! j nextW
                stackPtrs := stackPtrs.set! j nextP
                changed := true
    if !changed then break
  let allocNodes := (Array.range nCount).map fun i =>
    let retD? := match ctx.cert.nodes[i]? with
      | some n => n.irLoc.helperLabel?.map fun _ => deltas[i]!
      | none => none
    LowerReachAlloc.NodeFrontier.mk deltas[i]! retD?
  let constEntries : List (Nat × MonoVar × UInt64) :=
    (List.range nCount).flatMap fun i => consts[i]!.map fun p => (i, p.1, p.2)
  let maxBump := deltas.foldl (fun acc d =>
    if d == 0 then acc else max acc ((0 - d).toNat)) 0
  let mut accLoads : List Nat := []
  let mut stackLoads : List Nat := []
  for n in ctx.cert.nodes.toList do
    match n.srcCode with
    | .letBind _ (.app fn args) _ =>
      if (LowerSemantics.loadOps.lookup fn).isSome then
        let isStack := match args.head? with
          | some (.var v) => (stackPtrs[n.id]?.getD []).contains v
          | _ => false
        if isStack then stackLoads := stackLoads ++ [n.id]
        else accLoads := accLoads ++ [n.id]
    | _ => pure ()
  let cand : CursorReplayBundle :=
    { frame := layout,
      alloc := { nodes := allocNodes, constU64 := constEntries },
      clock := { buf1Off := -56, buf2Off := -96, maxSrcBump := maxBump, minSpillBase := layout.maxFrameBytes },
      loads := {
        allowedLoadNodes := accLoads, allowedShaNodes := [], extraSyscallSyms := [],
        allowedStackLoadNodes := stackLoads, allowedStackShaNodes := [] } }
  return cand

/-- Emit a self-contained, facts-as-data Lean 4 `FullCursorReplayCertificate` module for `res`.
    Validates Lean identifiers and every synthesized cursor/layout/spill/facts/host/assembler
    certificate BEFORE returning `.ok` (fail-closed). -/
def renderCursorCertModule (modName targetMod entryDecl : String) (res : CertifiedCompileResult) :
    Except String String := do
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
  let bundle := inferCursorAuto rf ctx layout
  let sp : Int := (ExecutionContract.sbpfInitStackSp.toNat : Int)
  let spillCert := SpillCertSynth.synthSpillProgCert res.optProg sp layout.maxDepth true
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
  unless LowerReachEndToEnd.checkCursorReplayBundleWith rf bundle ctx do
    throw "renderCursorCertModule: synthesized CursorReplayBundle failed checkCursorReplayBundleWith"
  unless RuntimeFrameSafety.checkFrameLayout bundle.frame res.optProg do
    throw "renderCursorCertModule: synthesized FrameLayoutCert failed checkFrameLayout"
  unless RuntimeFrameSafety.checkCertFrames bundle.frame res.entryCert res.helperCerts do
    throw "renderCursorCertModule: synthesized cert frames failed checkCertFrames"
  unless SpillReachability.checkSpillProgFrame bundle.frame res.entryCert res.helperCerts sp
      spillCert res.optProg do
    throw "renderCursorCertModule: synthesized SpillProgCert failed checkSpillProgFrame"
  unless res.optProg.entry.params == #[entryParam] do
    throw "renderCursorCertModule: entry function does not have single pointer parameter"
  unless usePure || (useStatic && checkCertAllocMatch res.optProg res.entryCert res.helperCerts) do
    throw ("renderCursorCertModule: target uses Tier 3 dynamic-pointer syscalls or failed " ++
      "checkCertAllocMatch (requires custom HostSyscallExtraWitness)")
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
    s!"  ⟨some {reprStr lbl}, by decide +kernel⟩"
  let helperRegParts := (List.range res.rawProg.helpers.size).map fun i =>
    s!"  ⟨rawProg.helpers[{i}]!, by decide +kernel, by decide +kernel⟩"
  let helperOptDefs := (List.range res.optCert.helperTraces.length).map fun i =>
    s!"  FunctionOptReplay.ofTrace rawProg.helpers[{i}]! optCert.optHelpers[{i}]!\n" ++
    s!"    optCert.helperTraces[{i}]! (by decide +kernel) (by decide +kernel)"
  let helperSpecDefs := (List.range helperSpecs.length).map fun i =>
    s!"def helperCertSpec_{i} : FuncCertSpec :=\n{renderFuncCertSpec helperSpecs[i]!}\n"
  let offsetRewrites (i : Nat) : String :=
    let prev := (List.range i).map fun k =>
      s!"show optProg.helpers[{k}]! = helperCertSpec_{k}.toFuncCert.func from rfl,\n" ++
      s!"         helperCertSpec_{k}.code_eq_codeL"
    let base :=
      "FuncCertSpec.toFunctionReplay, MachineReplayFast.mkFunctionReplayOfFast,\n" ++
      "         show optProg.entry = entryCertSpec.toFuncCert.func from rfl,\n" ++
      "         entryCertSpec.code_eq_codeL"
    if prev.isEmpty then base else base ++ ",\n         " ++ String.intercalate ",\n         " prev
  let hChainProof :=
    if helperSpecs.isEmpty then "trivial"
    else
      let rec mkChain (i : Nat) : List Nat → String
        | [] => "trivial"
        | _ :: rest =>
          let rwList := offsetRewrites i
          s!"⟨rfl, rfl, rfl,\n" ++
          s!"       by simp only [{rwList}]\n" ++
          s!"          decide +kernel,\n" ++
          s!"       by simp only [{rwList}]\n" ++
          s!"          decide +kernel,\n" ++
          s!"       {mkChain (i + 1) rest}⟩"
      mkChain 0 hOffs
  let helperFuncList :=
    wrapLines 10 116 ("[" ++ String.intercalate ", "
      ((List.range helperSpecs.length).map fun i => s!"helperCertSpec_{i}.toFuncCert.func") ++ "]")
  let helperCodeEqs :=
    (List.range helperSpecs.length).map fun i => s!"        helperCertSpec_{i}.code_eq_codeL"
  let hWholeExtra :=
    if helperSpecs.isEmpty then ""
    else
      ",\n        List.map, List.zip, List.zipWith, List.foldl,\n" ++
      "        show optProg.helpers.toList =\n" ++ helperFuncList ++ "\n        from rfl,\n" ++
      String.intercalate ",\n" helperCodeEqs
  let helperMachList := (List.range helperSpecs.length).map fun i =>
    s!"  helperCertSpec_{i}.toFunctionReplay optProg wholeInsns optProg.helpers[{i}]!\n" ++
    s!"    {hOffs[i]!} (by decide +kernel)"
  let (rodataHostLine, hostSafeLine) ←
    if usePure then
      pure
        ("    fun _ _ _ _ _ => HostSafeCert.syscallPreservesRodata_of_checkHostSafePure (by decide)",
         "    fun _ _ _ _ _ _ => HostSafeCert.hostSafe_of_checkHostSafePure (by decide)")
    else if useStatic then
      pure
        ("    fun _ _ _ hSp hRo => HostSafeCert.syscallPreservesRodata_of_checkHostSafeStatic\n" ++
          "      (fcert := cursorBundle.frame) (ec := entryCertSpec.toFuncCert)\n" ++
          "      (hs := helperCertSpecs.map (·.toFuncCert)) (priv := fun _ => False)\n" ++
          "      (by decide) (by decide) (hSp ▸ by decide) (hSp ▸ by decide) hRo",
         "    fun _ _ _ hSp _ _ => HostSafeCert.hostSafe_of_checkHostSafeStatic\n" ++
          "      (fcert := cursorBundle.frame) (by decide) (by decide) (by decide)\n" ++
          "      (by decide) (hSp ▸ by decide) (hSp ▸ by decide)")
    else
      .error ("renderCursorCertModule: target uses Tier 3 dynamic-pointer syscalls " ++
        "(sol_sha256 / sol_set_return_data / sol_invoke_signed_c) requiring custom HostSyscallExtraWitness")
  let header :=
    "/- Auto-generated facts-as-data `FullCursorReplayCertificate` for\n" ++
    s!"   `{entryDecl}`\n" ++
    s!"   ELF size: {res.elfBytes.size} B, SHA-256: {shaHex} -/\n" ++
    s!"import {targetMod}\n" ++
    "import LeanSVM.Compiler.StrictElfDischargeCursor\n" ++
    "import LeanSVM.Compiler.MachineReplayFast\n" ++
    "import LeanSVM.Compiler.DataLenBoundsCertify\n\n" ++
    "set_option autoImplicit false\n\n" ++
    s!"namespace {modName}\n\n" ++
    "open LeanSVM SBPF Verify Compiler LowerSource LowerSemantics LowerCertificate LowerProgramReplay\n" ++
    "open LowerFactsReplay OptimizeReplay CertifiedEmission MachineReplay MachineReplayFast ElfReplay\n" ++
    "open CertificateSHA256 CertificateSHA256Chunks LowerReachEndToEnd SpillReachability\n" ++
    "open StrictElfDischargeCursor HostSafeCert\n\n"
  let dataDefs :=
    "private def subCode : MonoCode → List Nat → MonoCode\n" ++
    "  | c, [] => c\n" ++
    "  | .letBind _ _ body, 0 :: ps => subCode body ps\n" ++
    "  | .jp _ _ jb _, 0 :: ps => subCode jb ps\n" ++
    "  | .jp _ _ _ body, 1 :: ps => subCode body ps\n" ++
    "  | .cases _ alts _, (k + 1) :: ps =>\n" ++
    "    match alts[k]? with | some (_, _, b) => subCode b ps | none => .unreach\n" ++
    "  | .cases _ _ (some d), 0 :: ps => subCode d ps\n" ++
    "  | _, _ => .unreach\n\n" ++
    "def monoProg : MonoProgram :=\n" ++ fmtCompact 2 (reprStr ev.monoProg) ++ "\n\n" ++
    "def monoRodata : MonoRodata :=\n" ++ renderMonoRodata ev.rodata ++ "\n\n" ++
    s!"def rawProg : Program :=\n{renderProgram res.rawProg}\n\n" ++
    s!"def optProg : Program :=\n{renderProgram res.optProg}\n\n" ++
    s!"def lowerCert : LowerCert :=\n  {renderLowerCert ev.monoProg.decls ev.lowerCert}\n\n" ++
    "-- Precomputed facts-as-data (ZERO `computeRegFacts` / `computeNarrowFacts` in kernel)\n" ++
    "def regFactsCert : LowerRegFacts.RegFactsCert :=\n" ++ fmtCompact 2 (reprStr rf) ++ "\n\n" ++
    "def narrowFactsCert : LowerNarrowMask.NarrowFactsCert :=\n" ++ fmtCompact 2 (reprStr nf) ++ "\n\n" ++
    "def optCert : OptimizeProofs.OptProgramCert :=\n" ++ fmtCompact 2 (reprStr res.optCert) ++ "\n\n" ++
    s!"def entryCertSpec : FuncCertSpec :=\n{renderFuncCertSpec entrySpec}\n\n" ++
    String.intercalate "\n" helperSpecDefs ++
    "def helperCertSpecs : List FuncCertSpec :=\n" ++
      wrapLines 2 116 ("[" ++ String.intercalate ", "
        ((List.range helperSpecs.length).map fun i => s!"helperCertSpec_{i}") ++ "]") ++ "\n\n" ++
    "def wholeInsns : Array Insn :=\n" ++ fmtCompact 2 (reprStr res.insns) ++ "\n\n" ++
    "def cursorBundle : CursorReplayBundle :=\n" ++ fmtCompact 2 (reprStr bundle) ++ "\n\n" ++
    "def spillCert : SpillProgCert :=\n" ++ fmtCompact 2 (reprStr spillCert) ++ "\n\n"
  let labelsFormatted := wrapLines 4 116 (collapseSpaces (reprStr labelRes.1))
  let replayDefs :=
    "def checkedRegFacts : CheckedRegFacts rawProg :=\n" ++
    "  CheckedRegFacts.ofParts rawProg regFactsCert (by decide +kernel) (by decide +kernel)\n" ++
    "    [" ++ String.intercalate ",\n" helperRegParts ++ "] rfl\n\n" ++
    "def checkedNarrowFacts : CheckedNarrowFacts rawProg :=\n" ++
    "  CheckedNarrowFacts.ofParts rawProg narrowFactsCert (by decide +kernel) (by decide +kernel)\n" ++
    "    [" ++ String.intercalate ",\n" helperRegParts ++ "] rfl\n\n" ++
    "def lowerReplay : LowerProgramReplay .cursorScratch :=\n" ++
    "  ⟨monoProg, monoRodata, rawProg, lowerCert, checkedRegFacts, checkedNarrowFacts,\n" ++
    "   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,\n" ++
    "   by decide +kernel, by decide +kernel, by decide +kernel,\n" ++
    "   ⟨none, by decide +kernel⟩,\n" ++
    "   [" ++ String.intercalate ",\n" helperLowerDefs ++ "], rfl, by decide +kernel⟩\n\n" ++
    "def optReplay : OptProgramReplay :=\n" ++
    "  ⟨rawProg, optProg, optCert,\n" ++
    "   FunctionOptReplay.ofTrace rawProg.entry optProg.entry optCert.entryTrace\n" ++
    "     (by decide +kernel) (by decide +kernel),\n" ++
    "   [" ++ String.intercalate ",\n" helperOptDefs ++ "],\n" ++
    "   rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, rfl⟩\n\n" ++
    "def machReplay : MachineReplay :=\n" ++
    "  ⟨optProg, wholeInsns,\n" ++
    "   entryCertSpec.toFunctionReplay optProg wholeInsns optProg.entry 0 (by decide +kernel),\n" ++
    "   [" ++ String.intercalate ",\n" helperMachList ++ "],\n" ++
    s!"   by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl, {hChainProof},\n" ++
    "   by simp only [certifiedInsns, FuncCertSpec.toFunctionReplay,\n" ++
    "        MachineReplayFast.mkFunctionReplayOfFast,\n" ++
    "        show optProg.entry = entryCertSpec.toFuncCert.func from rfl,\n" ++
    "        entryCertSpec.code_eq_codeL" ++ hWholeExtra ++ "]\n" ++
    "      decide +kernel⟩\n\n" ++
    "def labelWitness : LabelTableWitness :=\n" ++
    "  ⟨wholeInsns.toList, [], 0,\n" ++ labelsFormatted ++ s!",\n   {labelRes.2}, by decide +kernel⟩\n\n" ++
    "def textWitness : TextChunkWitness labelWitness.finalLabels\n" ++
    "    (if optProg.rodata.size > 0 then 8 else 0) optProg.rodata.size :=\n" ++
    s!"  ⟨wholeInsns.toList, 0, {labelRes.2},\n" ++
    "   match encodeSegment labelWitness.finalLabels (if optProg.rodata.size > 0 then 8 else 0)\n" ++
    "       optProg.rodata.size 0 wholeInsns.toList with\n" ++
    "   | .ok (b, _) => b | .error _ => ByteArray.empty, rfl⟩\n\n" ++
    "def elfBytes : ByteArray :=\n" ++
    "  ElfReplay.elfHeaderPrefix optProg.rodata textWitness.bytes.size ++ textWitness.bytes ++\n" ++
    "    ElfReplay.elfSectionSuffix optProg.rodata textWitness.bytes.size\n\n" ++
    "def elfReplay : ElfReplay wholeInsns optProg.rodata elfBytes :=\n" ++
    "  ⟨labelWitness, textWitness, rfl, rfl, rfl, rfl, rfl, rfl⟩\n\n" ++
    "def shaChunk : SHA256Chunk :=\n" ++
    "  ⟨Verify.sha256Pad elfBytes.data.toList, (elfBytes.data.toList.length + 72) / 64,\n" ++
    "   Verify.sha256InitState,\n" ++
    "   Verify.sha256CompressBlocks _ (Verify.sha256Pad elfBytes.data.toList) Verify.sha256InitState,\n" ++
    "   sha256Pad_length _, rfl⟩\n\n" ++
    "def fullCert : FullCursorReplayCertificate :=\n" ++
    "  let dig := ByteArray.mk (Verify.sha256StateToBytes shaChunk.finalState).toArray\n" ++
    "  { lowerReplay := lowerReplay,\n" ++
    "    optReplay := optReplay,\n" ++
    "    hOptLink := rfl,\n" ++
    "    machineReplay := machReplay,\n" ++
    "    hMachLink := rfl,\n" ++
    "    elfBytes := elfBytes,\n" ++
    "    elfReplay := elfReplay,\n" ++
    "    hReadback := elfReplay.readback_universal (by decide +kernel) (by decide +kernel) (by decide +kernel),\n" ++
    "    elfSha256 := dig,\n" ++
    "    shaTrace := ⟨shaChunk, rfl, rfl, rfl⟩,\n" ++
    s!"    expectedSize := {res.elfBytes.size},\n" ++
    s!"    expectedSha256Hex := {reprStr shaHex},\n" ++
    "    hSize := by decide +kernel,\n" ++
    "    hHex := by decide +kernel,\n" ++
    "    cursorBundle := cursorBundle,\n" ++
    "    hCursorBundle := by decide +kernel,\n" ++
    "    hFrameLayout := by decide +kernel,\n" ++
    "    hCertFrames := by decide +kernel,\n" ++
    "    spillCert := spillCert,\n" ++
    "    hSpillProgFrame := by decide +kernel,\n" ++
    s!"    entryParam := {entryParam},\n" ++
    "    hSpillEntryParams := rfl,\n" ++
    "    hSpillEntryEnv := rfl,\n" ++
    "    syscallPreservesRodata :=\n" ++ rodataHostLine ++ ",\n" ++
    "    hostSafe :=\n" ++ hostSafeLine ++ " }\n\n" ++
    "/-- Auditor-facing `ChainRefines` theorem parameterized ONLY by `NamedFrontendTcb`. -/\n" ++
    "theorem chainRefines_of_tcb\n" ++
    s!"    (hTcb : NamedFrontendTcb fullCert {entryDecl}) :\n" ++
    "    LeanSVM.Svm.ChainRefines fullCert.elfBytes fullCert.elfReplay.textChunk.bytes\n" ++
    "      fullCert.optReplay.optProg.rodata\n" ++
    "      (if fullCert.optReplay.optProg.rodata.size > 0 then 8 else 0)\n" ++
    s!"      (fun cpi => cpi = defaultCpiHandler)\n" ++
    s!"      {entryDecl} :=\n" ++
    s!"  fullCert.toChainRefines_defaultCpi {entryDecl} (by decide +kernel) hTcb\n\n" ++
    DataLenBounds.renderReadBoundsSection res.optProg ++
    s!"end {modName}\n"
  return header ++ dataDefs ++ replayDefs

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
