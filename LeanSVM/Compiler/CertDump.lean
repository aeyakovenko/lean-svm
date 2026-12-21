/-
  LeanSVM.Compiler.CertDump (`lean-svm#127` R4/R5/CLI):
  Emits a ready-to-compile, facts-as-data Lean 4 `FullCursorReplayCertificate` module for ANY
  strictly certified `lean-svm` entrypoint (such as `Percolator.Matcher`).

  All dataflow facts (`RegFactsCert`, `NarrowFactsCert`) are computed OFFLINE during dump and
  checked in the kernel via `CheckedRegFacts.ofParts` / `CheckedNarrowFacts.ofParts` (ZERO
  `computeRegFacts` or `computeNarrowFacts` in the emitted Lean file). Host safety is discharged
  via `HostSafeCert`, machine replay via `MachineReplayFast.FuncCertSpec`, ELF readback via
  `ElfReplay.readback_universal`, and `ChainRefines` via `toChainRefines_defaultCpi`.
-/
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
            goTok (ind ++ piece) acc ts
          else if cur.length + 1 + piece.length ≤ maxCol then
            goTok (cur ++ " " ++ piece) acc ts
          else
            goTok (ind ++ piece) (acc ++ [cur]) ts
      let opens := seg.toList.count '{'
      let closes := seg.toList.count '}'
      let nextDepth := (depth + opens) - closes
      goLines nextDepth (out ++ goTok "" [] tokens) rest
  String.intercalate "\n" (goLines 0 [] rawLines)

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

private def renderByteArray (ba : ByteArray) : String :=
  let bytes := ba.data.toList.map fun b => toString b.toNat
  "ByteArray.mk #[" ++ String.intercalate ", " bytes ++ "]"

private def renderMonoRodata (ro : LowerSemantics.MonoRodata) : String :=
  let items := ro.map fun (addr, ba) => s!"({addr.toNat}, {renderByteArray ba})"
  "[" ++ String.intercalate ", " items ++ "]"

private def renderProgram (p : Program) : String :=
  "{\n" ++
  "  entry :=\n" ++ fmtCompact 4 (reprStr p.entry) ++ ",\n" ++
  "  helpers :=\n" ++ fmtCompact 4 (reprStr p.helpers) ++ ",\n" ++
  "  rodata := " ++ renderByteArray p.rodata ++ ",\n" ++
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
  s!"⟨#[\n{String.intercalate ",\n" ns}\n], {c.entry}, #[" ++
  String.intercalate ", " hs ++ "]⟩"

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

/-- Emit a self-contained, facts-as-data Lean 4 `FullCursorReplayCertificate` module for `res`. -/
def renderCursorCertModule (modName targetMod entryDecl : String) (res : CertifiedCompileResult) :
    Except String String := do
  let some ev := res.lowerEvidence?
    | .error "renderCursorCertModule: missing lowering evidence"
  let ctx : LowerCtx := ⟨ev.monoProg, ev.rodata, res.rawProg, ev.lowerCert⟩
  let layout := ReplayLayout.inferFrame res.rawProg
  let bundle := ReplayLayout.inferCursor ctx layout
  let sp : Int := (ExecutionContract.sbpfInitStackSp.toNat : Int)
  let spillCert := SpillCertSynth.synthSpillProgCert res.optProg sp layout.maxDepth true
  let rf := LowerRegFacts.computeRegFacts res.rawProg
  let nf := LowerNarrowMask.computeNarrowFacts res.rawProg
  let entrySpec := FuncCertSpec.ofFuncCert res.entryCert
  let helperSpecs := res.helperCerts.map FuncCertSpec.ofFuncCert
  let hOffs := helperOffsets entrySpec helperSpecs
  let elfSha := CertificateSHA256.sha256 res.elfBytes
  let shaHex := CertificateSHA256.toHex elfSha
  let usePure := checkHostSafePure res.optProg
  let useStatic := checkHostSafeStatic res.optProg
  let entryParam : VReg := res.optProg.entry.params[0]?.getD 0
  let labelRes := SBPF.AssembleBridge.collectLabelsFrom res.insns.toList [] 0
  let helperLowerDefs := (List.range res.rawProg.helpers.size).map fun i =>
    let lbl := res.rawProg.helpers[i]!.labelPrefix
    s!"  ⟨some {reprStr lbl}, by decide +kernel⟩"
  let helperRegParts := (List.range res.rawProg.helpers.size).map fun i =>
    s!"  ⟨rawProg.helpers[{i}]!, by decide +kernel, by decide +kernel⟩"
  let helperOptDefs := (List.range res.optCert.helperTraces.length).map fun i =>
    s!"  FunctionOptReplay.ofTrace rawProg.helpers[{i}]! optCert.optHelpers[{i}]! " ++
      s!"optCert.helperTraces[{i}]! (by decide +kernel) (by decide +kernel)"
  let helperSpecDefs := (List.range helperSpecs.length).map fun i =>
    s!"def helperCertSpec_{i} : FuncCertSpec :=\n{renderFuncCertSpec helperSpecs[i]!}\n"
  let hChainProof :=
    if helperSpecs.isEmpty then "trivial"
    else
      let rec mkChain (i : Nat) : List Nat → String
        | [] => "trivial"
        | _ :: rest =>
          s!"⟨rfl, rfl, by\n" ++
          s!"       simp only [FuncCertSpec.toFunctionReplay, MachineReplayFast.mkFunctionReplayOfFast,\n" ++
          s!"         show optProg.helpers[{i}]! = helperCertSpec_{i}.toFuncCert.func from rfl,\n" ++
          s!"         helperCertSpec_{i}.code_eq_codeL]\n" ++
          s!"       decide +kernel, {mkChain (i + 1) rest}⟩"
      mkChain 0 hOffs
  let hWholeRewrites :=
    (List.range helperSpecs.length).map fun i =>
      s!"show optProg.helpers[{i}]! = helperCertSpec_{i}.toFuncCert.func from rfl, helperCertSpec_{i}.code_eq_codeL"
  let hWholeExtra := if hWholeRewrites.isEmpty then "" else ", " ++ String.intercalate ", " hWholeRewrites
  let helperMachList := (List.range helperSpecs.length).map fun i =>
    s!"  helperCertSpec_{i}.toFunctionReplay optProg wholeInsns optProg.helpers[{i}]! " ++
      s!"{hOffs[i]!} (by decide +kernel)"
  let (rodataHostLine, hostSafeLine) ←
    if usePure then
      pure
        ("  fun _ _ _ _ _ => HostSafeCert.syscallPreservesRodata_of_checkHostSafePure (by decide)",
         "  fun _ _ _ _ _ _ => HostSafeCert.hostSafe_of_checkHostSafePure (by decide)")
    else if useStatic then
      pure
        ("  fun x _ _ hSp hRo => HostSafeCert.syscallPreservesRodata_of_checkHostSafeStatic " ++
          "(ec := entryCertSpec.toFuncCert) (hs := helperCertSpecs.map (·.toFuncCert)) " ++
          "(priv := fun _ => False) (by decide) (by decide) (hSp ▸ by decide) (hSp ▸ by decide) hRo",
         "  fun _ _ _ hSp _ _ => HostSafeCert.hostSafe_of_checkHostSafeStatic " ++
          "(by decide) (by decide) (by decide) (by decide) (hSp ▸ by decide) (hSp ▸ by decide)")
    else
      .error "renderCursorCertModule: target uses dynamic-pointer syscalls requiring custom HostSyscallExtraWitness"
  let header :=
    s!"/- Auto-generated facts-as-data `FullCursorReplayCertificate` for `{entryDecl}`\n" ++
    s!"   ELF size: {res.elfBytes.size} B, SHA-256: {shaHex} -/\n" ++
    s!"import {targetMod}\n" ++
    "import LeanSVM.Compiler.StrictElfDischargeCursor\n" ++
    "import LeanSVM.Compiler.MachineReplayFast\n\n" ++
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
    s!"def monoRodata : MonoRodata :=\n  {renderMonoRodata ev.rodata}\n\n" ++
    s!"def rawProg : Program :=\n{renderProgram res.rawProg}\n\n" ++
    s!"def optProg : Program :=\n{renderProgram res.optProg}\n\n" ++
    s!"def lowerCert : LowerCert :=\n  {renderLowerCert ev.monoProg.decls ev.lowerCert}\n\n" ++
    "-- Precomputed facts-as-data (ZERO `computeRegFacts` / `computeNarrowFacts` in kernel)\n" ++
    "def regFactsCert : LowerRegFacts.RegFactsCert :=\n" ++ fmtCompact 2 (reprStr rf) ++ "\n\n" ++
    "def narrowFactsCert : LowerNarrowMask.NarrowFactsCert :=\n" ++ fmtCompact 2 (reprStr nf) ++ "\n\n" ++
    "def optCert : OptimizeProofs.OptProgramCert :=\n" ++ fmtCompact 2 (reprStr res.optCert) ++ "\n\n" ++
    s!"def entryCertSpec : FuncCertSpec :=\n{renderFuncCertSpec entrySpec}\n\n" ++
    String.intercalate "\n" helperSpecDefs ++
    "def helperCertSpecs : List FuncCertSpec := [" ++
      String.intercalate ", " ((List.range helperSpecs.length).map fun i => s!"helperCertSpec_{i}") ++ "]\n\n" ++
    "def wholeInsns : Array Insn :=\n" ++ fmtCompact 2 (reprStr res.insns) ++ "\n\n" ++
    "def cursorBundle : CursorReplayBundle :=\n" ++ fmtCompact 2 (reprStr bundle) ++ "\n\n" ++
    "def spillCert : SpillProgCert :=\n" ++ fmtCompact 2 (reprStr spillCert) ++ "\n\n"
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
    s!"def labelWitness : LabelTableWitness :=\n" ++
    s!"  ⟨wholeInsns.toList, [], 0, {reprStr labelRes.1}, {labelRes.2}, by decide +kernel⟩\n\n" ++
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
    s!"/-- Auditor-facing `ChainRefines` theorem parameterized ONLY by `NamedFrontendTcb`. -/\n" ++
    s!"theorem chainRefines_of_tcb (hTcb : NamedFrontendTcb fullCert {entryDecl}) :\n" ++
    "    LeanSVM.Svm.ChainRefines fullCert.elfBytes fullCert.elfReplay.textChunk.bytes\n" ++
    "      fullCert.optReplay.optProg.rodata (if fullCert.optReplay.optProg.rodata.size > 0 then 8 else 0)\n" ++
    s!"      (fun cpi => cpi = defaultCpiHandler) {entryDecl} :=\n" ++
    s!"  fullCert.toChainRefines_defaultCpi {entryDecl} (by decide +kernel) hTcb\n\n" ++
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
