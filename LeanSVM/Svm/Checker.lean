import Lean
import LeanSVM.Compiler.ReplacedCode
import LeanSVM.Svm.ArgumentsExt

/-!
# LeanSVM.Svm.Checker

Reusable CI audit-surface checker (`#audit_check <ProgPrefix> [extraAllowedMod, ...]` and
`#audit_report <ProgPrefix> [extraAllowedMod, ...]`) enforcing the 5 audit-boundary rules
(`lean-svm#124` / `percolator-lean#247`):
1. Directory import rules (`<Prog>.Impl.*` and `<Prog>.Audit.*`, including current module).
2. Reach walk from `<Prog>.Audit.*` and `<Prog>.Audit.AllPromises` (including proofs inside defs).
3. `<Prog>.Proofs.audit_complete : <Prog>.Audit.AllPromises`, Audit provenance, standard axioms,
   and in-closure kernel re-check of `<Prog>.Proofs.*` declarations reached by `audit_complete`.
4. Strict 1-to-1 distinct non-trivial existential witness bijection over `AllPromises` conjuncts.
5. Exact code-line surface report (`AUDIT_SURFACE[<ProgPrefix>]`) with strict source/range checks.

**Mandatory CI kernel-replay gate (`lean-svm#130`):** Because Lean does not re-check imported
`.olean` proof terms on load and kernel-check bypass options can forge an arbitrary proof term
in an upstream module without introducing custom axioms, CI MUST run
`lake env leanchecker --fresh <CheckModule>` (in addition to `#audit_check` and
`scripts/verify_gate.py`) to replay the entire transitive dependency closure through a fresh
Lean 4 kernel. That takes one constant per name, so CI MUST also run `scripts/check_copies.lean` on the
same module (`lean-svm#289`). `scripts/check-kernel.sh` runs both.
-/

set_option autoImplicit false

open Lean Elab Command Meta

namespace LeanSVM.Svm.Checker
open LeanSVM.Compiler (replacedCode? replacement? isAutoInductCtorIdx)

private def nameParts (n : Name) : List String :=
  n.components.map fun c => match c with
    | .str _ s => s
    | _ => ""

private def isPrefixParts : List String → List String → Bool
  | [], _ => true
  | x :: xs, y :: ys => x == y && isPrefixParts xs ys
  | _ :: _, [] => false

private def isUnder (pfx m : Name) : Bool :=
  isPrefixParts (nameParts pfx) (nameParts m)

private def subDirOf (pfx m : Name) : Option String :=
  let pp := nameParts pfx
  let mp := nameParts m
  if isPrefixParts pp mp then (mp.drop pp.length).head? else none

private def isCoreMod (m : Name) : Bool :=
  match nameParts m with
  | s :: _ => ["Init", "Lean", "Std"].contains s
  | [] => false

/-- Exact minimal statement/DSL/world modules behind `LeanSVM.Program`
    (counted honestly in `SvmAud` with `thmValues = false`, never `Hygiene` or proof-only
    automation modules). -/
def svmDeclSurfaceMods : List Name :=
  [ `LeanSVM.Svm.WitnessKit,
    `LeanSVM.Svm.AccountsMacro,
    `LeanSVM.RecordAction,
    `LeanSVM.Verify.Memory,
    `LeanSVM.Verify.Layout,
    `LeanSVM.Verify.Specs,
    `LeanSVM.Verify.HandlerScaffolding,
    `LeanSVM.Verify.TypedAccounts,
    `LeanSVM.Verify.TypedArray,
    `LeanSVM.Verify.TypedArrayExt,
    `LeanSVM.Verify.TypedTrail,
    `LeanSVM.Verify.AccountRegion,
    `LeanSVM.Verify.ChainExt,
    `LeanSVM.Verify.CommitLift,
    `LeanSVM.Verify.DoStep,
    `LeanSVM.Verify.MessageLayer,
    `LeanSVM.Verify.Transaction,
    `LeanSVM.Verify.PromiseWords,
    `LeanSVM.Verify.PromiseHistory,
    `LeanSVM.Verify.PromiseSyntax,
    `LeanSVM.Verify.Arguments,
    `LeanSVM.Verify.TokenWords,
    `LeanSVM.Verify.HandlerForm,
    `LeanSVM.Verify.HandlerClosesForm,
    `LeanSVM.Verify.AskHandlerForm,
    `LeanSVM.Verify.SignedHandlerForm,
    `LeanSVM.Verify.SignedClosesForm,
    `LeanSVM.Verify.DslCreateStep,
    `LeanSVM.Verify.CreateHandlerForm,
    `LeanSVM.Verify.PassedWalk,
    `LeanSVM.Verify.PassedWalkCommand,
    `LeanSVM.Verify.StepHandler,
    `LeanSVM.Verify.VerifiedHandler,
    `LeanSVM.Verify.VerifiedCpiHandler,
    `LeanSVM.Verify.DslArith,
    `LeanSVM.Verify.DslEvent,
    `LeanSVM.Verify.DslLoop,
    `LeanSVM.Verify.DslMultiWrite,
    `LeanSVM.Verify.DslBranch,
    `LeanSVM.Verify.DslCpiEffect,
    `LeanSVM.Verify.DslLifecycle,
    `LeanSVM.Verify.DslGenericEntry,
    `LeanSVM.Verify.DslLedger,
    `LeanSVM.Verify.DslLedgerExt,
    `LeanSVM.Verify.DslPdaAndDelta,
    `LeanSVM.Verify.DslPdaSeeds,
    `LeanSVM.Verify.DslPdaGate,
    `LeanSVM.Verify.DslPdaCanonical,
    `LeanSVM.Verify.DslPdaStoredBump,
    `LeanSVM.Verify.DslPdaExt,
    `LeanSVM.Verify.DslPdaSigner,
    `LeanSVM.Verify.DslSplForwardCore,
    `LeanSVM.Verify.DslSplForwardBridge,
    `LeanSVM.Verify.DslSplForwardCall,
    `LeanSVM.Verify.DslSubWordAndSize,
    `LeanSVM.Verify.DslPubkeyQuery,
    `LeanSVM.Verify.DslWritesExt,
    `LeanSVM.Verify.TypedMath,
    `LeanSVM.Verify.DslFeeds,
    `LeanSVM.Verify.DslFeedsChainlink,
    `LeanSVM.Verify.DslCpiBind,
    `LeanSVM.Verify.DslBoundCpiCore,
    `LeanSVM.Verify.DslCallSigner,
    `LeanSVM.Verify.DslBoundCpiInvoke,
    `LeanSVM.Verify.CallSizes,
    `LeanSVM.Verify.DslBoundCpiExt,
    `LeanSVM.Verify.DslIxSysvar,
    `LeanSVM.Verify.DslIxOpt,
    `LeanSVM.Verify.DslArithU128Core,
    `LeanSVM.Verify.DslArithU128,
    `LeanSVM.Verify.DslPostStage,
    `LeanSVM.Verify.DslStageRunKit,
    `LeanSVM.Verify.Simd0460,
    `LeanSVM.Verify.Simd0460Bridge,
    `LeanSVM.Verify.Query,
    `LeanSVM.Verify.QueryUpdate,
    `LeanSVM.Verify.QueryShared,
    `LeanSVM.Verify.QueryTrailing,
    `LeanSVM.Verify.OfferCall,
    `LeanSVM.Verify.HandlerContract,
    `LeanSVM.Verify.HandlerStore,
    `LeanSVM.Verify.World,
    `LeanSVM.Verify.TypedStruct,
    `LeanSVM.Verify.TypedRecordForm,
    `LeanSVM.Verify.TypedCodec,
    `LeanSVM.Verify.TypedProgramCore,
    `LeanSVM.Verify.Cpi,
    `LeanSVM.Verify.ConstructiveChainAutoCore,
    `LeanSVM.Verify.ConstructiveChainAuto ]

/-- Exact SDK modules allowed in `<Prog>.Impl.*`. `LeanSVM.Types` (zero external imports:
    `Ptr`, `AccountView`, `Err.*`) is audited directly so handlers using `AccountSpec`
    defaults and `Err.*` pass Rule 2 while counting honestly in `SvmAud`. -/
private def svmImplMods : List Name :=
  [`LeanSVM.Svm.Spec, `LeanSVM.Program, `LeanSVM.Types] ++ svmDeclSurfaceMods

/-- Exact SDK modules allowed in `<Prog>.Audit.*`. -/
private def svmAuditedMods : List Name :=
  [`LeanSVM.Svm.Spec, `LeanSVM.Program, `LeanSVM.Svm.Chain, `LeanSVM.Types] ++
    svmDeclSurfaceMods

/-- Exact SDK runtime modules reachable ONLY from deployed program (`extraAllowed`) modules, except for `callRecord`
    (never directly importable by `<Prog>.Audit.*` or `<Prog>.Impl.*`). Every reached
    declaration in these modules is counted honestly in `SvmAud`. -/
private def svmProgramRuntimeMods : List Name :=
  [ `LeanSVM.Verify.QueryByte,
    `LeanSVM.Verify.DispatchRows,
    `LeanSVM.Verify.PassedWalkRun,
    `LeanSVM.Verify.Apart,
    `LeanSVM.Verify.OfferCallRun,
    `LeanSVM.Verify.StepLoop,
    `LeanSVM.CPI,
    `LeanSVM.Ed25519,
    `LeanSVM.Input,
    `LeanSVM.Math,
    `LeanSVM.Runtime,
    `LeanSVM.Sha256,
    `LeanSVM.Token2022 ]

/-- Exact SDK modules treated as opaque proof-body boundaries during reach walk.
    `LeanSVM.Svm.Chain` is intentionally excluded here (handled as an intra-module walk in
    `walkReach`) so referencing `ChainRefines` walks into `ChainExecSpec`, `RawOutcome`,
    `serializeTxWithRodata`, and `overlayRodata` and counts them honestly in `SvmAud`. -/
private def svmOpaqueBoundaryMods : List Name :=
  [`LeanSVM.Program] ++ svmDeclSurfaceMods

private def isSvmAuditedMod (m : Name) : Bool :=
  svmAuditedMods.contains m

private def isSvmProgramRuntimeMod (m : Name) : Bool :=
  svmProgramRuntimeMods.contains m

private def isSvmOpaqueBoundary (m : Name) : Bool :=
  svmOpaqueBoundaryMods.contains m

private def hasVerifySegment (n : Name) : Bool :=
  (nameParts n).contains "Verify"

private def isSafeExtraMod (pfx m : Name) : Bool :=
  subDirOf pfx m != some "Proofs" && !(nameParts m).contains "Proofs" &&
    !hasVerifySegment m && !isUnder `LeanSVM.Svm.Checker m && !isUnder `LeanSVM.CPI m

/-- True when `m` is an explicitly listed deployed-program `extraAllowed` module outside
    `<pfx>.Audit.*`, `<pfx>.Impl.*`, and forbidden proof/verify/checker/CPI namespaces. -/
private def isDeployedExtraMod (pfx : Name) (extraAllowed : List Name) (m : Name) : Bool :=
  extraAllowed.contains m && isSafeExtraMod pfx m &&
    subDirOf pfx m != some "Audit" && subDirOf pfx m != some "Impl"

/-- Whether the module `m` is held to the rules for `Impl`: it is in `<pfx>.Impl`, or it is one of the `shared` modules,
    which several programs use (their records, for example). -/
private def isImplMod (pfx : Name) (shared : List Name) (m : Name) : Bool :=
  subDirOf pfx m == some "Impl" || shared.contains m

def isAllowedImport (pfx : Name) (dir : String) (imp : Name)
    (extraAllowed shared : List Name := []) : Bool :=
  if isCoreMod imp then true
  else
    let extraOk := isDeployedExtraMod pfx extraAllowed imp
    match dir with
    | "Impl" =>
      extraOk || svmImplMods.contains imp || isImplMod pfx shared imp
    | "Audit" =>
      extraOk || svmAuditedMods.contains imp ||
        subDirOf pfx imp == some "Impl" || subDirOf pfx imp == some "Audit"
    | _ => false

private def isAllowedReachMod (pfx m : Name) (extraAllowed shared : List Name := []) : Bool :=
  isCoreMod m || isSvmAuditedMod m ||
    isDeployedExtraMod pfx extraAllowed m ||
    isImplMod pfx shared m || subDirOf pfx m == some "Audit"

private def isForbiddenLocalConst (pfx d : Name) : Bool :=
  let u := (privateToUserName? d).getD d
  subDirOf pfx u == some "Proofs" || hasVerifySegment u

private def isForbiddenExtraTransitiveMod (pfx m : Name) : Bool :=
  subDirOf pfx m == some "Proofs" || (nameParts m).contains "Proofs" ||
    isUnder `LeanSVM.Svm.Checker m ||
    (hasVerifySegment m && !svmDeclSurfaceMods.contains m && !isSvmProgramRuntimeMod m)

private def directImportsOf (env : Environment) (m : Name) : Array Import :=
  if m == env.mainModule then env.header.imports
  else match env.getModuleIdx? m with
    | some idx => env.header.moduleData[idx.toNat]!.imports
    | none => #[]

private partial def checkExtraAllowedTransitive (env : Environment) (pfx root : Name) :
    List String := Id.run do
  let mut errs : Array String := #[]
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut stack : List Name := [root]
  while true do
    match stack with
    | [] => break
    | cur :: rest =>
      stack := rest
      for imp in directImportsOf env cur do
        let m := imp.module
        if seen.contains m then continue
        seen := seen.insert m
        if isCoreMod m || isSvmAuditedMod m then
          continue
        else if isForbiddenExtraTransitiveMod pfx m then
          errs := errs.push
            s!"IMPORT RULE [{pfx}]: extra allowed module {root} transitively imports forbidden module {m}"
        else
          stack := m :: stack
  return errs.toList

private def checkModImports (pfx m : Name) (dir : String) (imps : Array Import)
    (extraAllowed shared : List Name := []) : List String :=
  imps.toList.filterMap fun imp =>
    if isAllowedImport pfx dir imp.module extraAllowed shared then none
    else some s!"IMPORT RULE [{pfx}]: {m} imports forbidden module {imp.module}"

private def findSrcPath (m : Name) : IO (Option System.FilePath) := do
  let rel := String.intercalate "/" (m.components.map toString) ++ ".lean"
  let p1 : System.FilePath := System.FilePath.mk rel
  if ← p1.pathExists then return some p1
  let p2 : System.FilePath := System.FilePath.mk (".lake/packages/lean-svm/" ++ rel)
  if ← p2.pathExists then return some p2
  return none

/-- Scan one line for non-comment code tokens, threading nested `/- ... -/` block-comment depth
    and multiline string-literal state across lines. -/
private partial def scanCodeLine :
    Nat → Bool → Bool → Bool → List Char → Nat × Bool × Bool
  | depth, hasCode, inStr, _, [] => (depth, inStr, hasCode)
  | depth + 1, hasCode, _, _, '/' :: '-' :: rest =>
    scanCodeLine (depth + 2) hasCode false false rest
  | depth + 1, hasCode, _, _, '-' :: '/' :: rest =>
    scanCodeLine depth hasCode false false rest
  | depth + 1, hasCode, _, _, _ :: rest =>
    scanCodeLine (depth + 1) hasCode false false rest
  | 0, hasCode, true, true, _ :: rest =>
    scanCodeLine 0 hasCode true false rest
  | 0, hasCode, true, false, '\\' :: rest =>
    scanCodeLine 0 hasCode true true rest
  | 0, hasCode, true, false, '"' :: rest =>
    scanCodeLine 0 hasCode false false rest
  | 0, hasCode, true, false, _ :: rest =>
    scanCodeLine 0 hasCode true false rest
  | 0, hasCode, false, _, '-' :: '-' :: _ =>
    (0, false, hasCode)
  | 0, hasCode, false, _, '/' :: '-' :: rest =>
    scanCodeLine 1 hasCode false false rest
  | 0, _, false, _, '\'' :: '\\' :: _ :: '\'' :: rest =>
    scanCodeLine 0 true false false rest
  | 0, _, false, _, '\'' :: _ :: '\'' :: rest =>
    scanCodeLine 0 true false false rest
  | 0, _, false, _, '"' :: rest =>
    scanCodeLine 0 true true false rest
  | 0, hasCode, false, _, c :: rest =>
    scanCodeLine 0 (hasCode || !c.isWhitespace) false false rest

/-- Per-line code mask: true iff the line contains at least one non-whitespace token outside
    line comments (`--`), nested block comments (`/- ... -/`), and blank lines, threading
    multiline string literals across line boundaries. -/
def codeMask (src : String) : Array Bool := Id.run do
  let mut out := #[]
  let mut depth : Nat := 0
  let mut inStr : Bool := false
  for l in src.splitOn "\n" do
    let (nextDepth, nextInStr, hasCode) := scanCodeLine depth inStr inStr false l.toList
    depth := nextDepth
    inStr := nextInStr
    out := out.push hasCode
  return out

def countCode (mask : Array Bool) : Nat :=
  mask.foldl (fun n b => if b then n + 1 else n) 0

private def modOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map fun i => env.header.moduleNames[i.toNat]!

/-- Check that constant `n` originates strictly from a `<pfx>.Audit.*` module (or current module
    when the current module is `<pfx>.Audit.*`). Single-file in-memory tests may opt into
    namespace-based fallback via `allowInMemory = true`. -/
def isAuditOrigin (env : Environment) (pfx n : Name) (allowInMemory : Bool := false) : Bool :=
  match modOf env n with
  | some m => subDirOf pfx m == some "Audit"
  | none =>
    if subDirOf pfx env.mainModule == some "Audit" then true
    else allowInMemory && subDirOf pfx ((privateToUserName? n).getD n) == some "Audit"

private def declSubDir (env : Environment) (pfx n : Name) : Option String :=
  match modOf env n with
  | some m => subDirOf pfx m
  | none =>
    let u := (privateToUserName? n).getD n
    subDirOf pfx u

private def isUnderEnv (env : Environment) (pfx n : Name) : Bool :=
  match modOf env n with
  | some m => isUnder pfx m
  | none => isUnder pfx ((privateToUserName? n).getD n)

/-- Calls of another program that do not check it first, and the creation of an account without the check of its
    address. A program uses the checked `run` of the declared token calls and `Handler.createEntry`.
    The unchecked parts are public because the handlers and proofs need them.
    The refusal works on the constants in the source. It does not find the body of such a call in an unrolled
    entry, where the name is gone. That is fine if the source goes through the checked call. -/
private def uncheckedCalls : List Name :=
  [ `LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.send,
    `LeanSVM.Verify.CreateCall.run ]

/-- What gives a `PdaSigner` without a check. A program gets a signer only from an address check (`Handler.entryPda`,
    `Handler.signedEntry`), so its own code must name neither of these. The constructor is private,
    but `by constructor` still finds it. `PdaGate.signer` is for theorems: on made-up inputs it gives a signer for any
    stored bump. -/
private def buildsSigner (d : Name) : Bool :=
  privateToUserName? d == some `LeanSVM.Verify.DslPdaExt.PdaSigner.mk ||
    d == `LeanSVM.Verify.DslPdaExt.PdaGate.signer

/-- What a promise may name of `LeanSVM.Runtime`: the type of one call in a history (`TxEntry.ours`), and which program,
    accounts and data the call had. They are data. Only an `Audit` declaration of the program may name them. All other
    constants of the module follow the usual rules, so a promise reaches neither the function that builds this record
    from memory (`cpiCallOf`) nor the state of a run (`SvmState.cpiCalls`). -/
private def callRecord : List Name :=
  [ `LeanSVM.CpiCall,
    `LeanSVM.CpiCall.program,
    `LeanSVM.CpiCall.accounts,
    `LeanSVM.CpiCall.data ]

/-- The type of a step and its `do` notation. `Impl` may name them, because the last field of a `Handler`, `after`, is a
    step. They alone neither read nor write anything. -/
private def stepNames : List Name :=
  [ `LeanSVM.SolanaM,
    `LeanSVM.SolanaM.instMonad ]

/-- The steps of the SDK that `Impl` may name: the calls that a handler declares, and the `after` of another handler.
    What they do is in the declaration of the call. All other steps of the SDK (`storePubkeyAt`, `Writes.emit`, ..)
    could write what no field of the handler shows. A program that needs one names it in a deployed module. -/
private def declaredSteps : List Name :=
  [ `LeanSVM.Verify.Handler.after,
    `LeanSVM.Verify.Handler.after._default,
    `LeanSVM.Verify.DslBoundCpiExt.BoundCpiSpecExt.toAfter,
    `LeanSVM.Verify.DslBoundCpiExt.BoundCpiSpecExt.toAfterSigned,
    `LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run,
    `LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.after,
    `LeanSVM.Verify.VerifiedCpiHandler.splAfter,
    `LeanSVM.Verify.StepHandler.Loop.after ]

/-- Whether something of type `e` is a step, or a function that gives one. Looks through `abbrev`. -/
private def givesStep (env : Environment) (e : Expr) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    match e with
    | .forallE _ _ b _ | .lam _ _ b _ | .letE _ _ _ b _ | .mdata _ b => givesStep env b fuel
    | _ =>
      match e.getAppFn.constName? with
      | some `LeanSVM.SolanaM | some `LeanSVM.SvmStep => true
      | some head =>
        match env.find? head with
        | some (.defnInfo d) => d.hints matches .abbrev && givesStep env d.value fuel
        | _ => false
      | none => false

/-- A step of the SDK that `Impl` may not name. -/
private def isHiddenStep (env : Environment) (d : Name) : Bool :=
  !declaredSteps.contains d &&
    match env.find? d with
    | some (.thmInfo _) | none => false
    | some ci => givesStep env ci.type 64

/-- The part of a `Handler` without `after`. The SDK and proofs use it. A program declares a `Handler`. -/
private def isHandlerPart (d : Name) : Bool :=
  d == `LeanSVM.Verify.DslMultiWrite.VerifiedHandlerN

/-- What no program may name, wherever it stands: not in `Impl`, and not in a deployed module. -/
private def neverInProgram (d : Name) : Bool :=
  uncheckedCalls.contains d || buildsSigner d || isHandlerPart d

/-- Walk all constants reachable from `roots`. For non-theorems (`defnInfo`, `opaqueInfo`,
    `inductInfo`, etc.) this walks BOTH type and value (catching proofs hidden inside
    definitions). For theorems it walks `t.type` unless `thmValues = true`. -/
partial def walkReach (env : Environment) (pfx : Name) (roots : List Name)
    (thmValues : Bool) (extraAllowed shared : List Name := []) : NameSet × List (Name × Name) := Id.run do
  let mut seen : NameSet := {}
  -- Names from `callRecord` and `stepNames`. Kept apart from `seen`, so that a deployed module that uses them is
  -- still walked in full.
  let mut named : List Name := []
  let mut stack := roots
  let mut bad := []
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | continue
      let deps := match ci with
        | .thmInfo t => if thmValues then ci.getUsedConstantsAsSet else t.type.getUsedConstantsAsSet
        | _ => ci.getUsedConstantsAsSet
      let inChainMod := modOf env n == some `LeanSVM.Svm.Chain
      let inExtraOrRuntime := match modOf env n with
        | some nm => isDeployedExtraMod pfx extraAllowed nm || isSvmProgramRuntimeMod nm
        | none => false
      let dir := if inExtraOrRuntime then none
        else subDirOf pfx ((modOf env n).getD ((privateToUserName? n).getD n))
      let fromAudit := dir == some "Audit"
      let fromImpl := dir == some "Impl" || (modOf env n).any shared.contains
      let fromSdk := (modOf env n).any fun m => isSvmAuditedMod m || isSvmProgramRuntimeMod m
      for d in deps.toList do
        match modOf env d with
        | some m =>
          if isCoreMod m then pure ()
          else if neverInProgram d && !(isHandlerPart d && fromSdk) then bad := (n, d) :: bad
          else if fromImpl && stepNames.contains d then named := d :: named
          else if fromImpl && isSvmAuditedMod m && isHiddenStep env d then bad := (n, d) :: bad
          else if fromAudit && m == `LeanSVM.Runtime && callRecord.contains d then named := d :: named
          else if inChainMod then
            if m == `LeanSVM.Svm.Chain then stack := d :: stack
            else if isSvmAuditedMod m then seen := seen.insert d
            else pure ()
          else if isSvmOpaqueBoundary m then seen := seen.insert d
          else if isAllowedReachMod pfx m extraAllowed shared then stack := d :: stack
          else if inExtraOrRuntime && isSvmProgramRuntimeMod m then stack := d :: stack
          else bad := (n, d) :: bad
        | none =>
          if isForbiddenLocalConst pfx d then bad := (n, d) :: bad
          else stack := d :: stack
  return (named.foldl (fun all d => all.insert d) seen, bad)

/-- Walk proof-body reachability (`thmValues = true`) restricted to constants under `pfx`
    (used for `DEAD PROOFS` diagnostics from `<pfx>.Proofs.audit_complete`). -/
private partial def walkProofReach (env : Environment) (pfx : Name)
    (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | continue
      for d in ci.getUsedConstantsAsSet.toList do
        if !seen.contains d && isUnderEnv env pfx d then
          stack := d :: stack
  return seen

private partial def rangeOf (n : Name) : CommandElabM (Option (Nat × Nat)) := do
  match ← findDeclarationRanges? n with
  | some r => return some (r.range.pos.line, r.range.endPos.line)
  | none =>
    let u := (privateToUserName? n).getD n
    if u != n then
      if let some r ← findDeclarationRanges? u then
        return some (r.range.pos.line, r.range.endPos.line)
    if n.getPrefix.isAnonymous then return none
    else rangeOf n.getPrefix

private partial def stripForalls : Expr → Expr
  | .forallE _ _ b _ => stripForalls b
  | .letE _ _ _ b _ => stripForalls b
  | .mdata _ e => stripForalls e
  | e => e

private partial def splitAnd (e : Expr) : List Expr :=
  let e' := e.consumeMData
  if e'.isAppOfArity ``And 2 then
    splitAnd e'.appFn!.appArg! ++ splitAnd e'.appArg!
  else
    [e']

private def splitAndHeads (conjuncts : List Expr) : List Name × List String :=
  conjuncts.foldr (fun c (hs, bads) =>
    match (stripForalls c).getAppFn.consumeMData with
    | .const n _ => (n :: hs, bads)
    | other => (hs, s!"unrecognized conjunct head `{other}`" :: bads)) ([], [])

private inductive LitVal where
  | bool (b : Bool)
  | int (i : Int)
  deriving BEq

private def isCanonicalOfNatInst (ty inst : Expr) : Bool :=
  let inst := inst.consumeMData
  if ty.isConstOf ``Nat then inst.isAppOfArity ``instOfNatNat 1
  else if ty.isConstOf ``Int then inst.isAppOfArity ``instOfNat 1
  else if ty.isConstOf ``UInt8 then inst.isAppOfArity ``UInt8.instOfNat 1
  else if ty.isConstOf ``UInt16 then inst.isAppOfArity ``UInt16.instOfNat 1
  else if ty.isConstOf ``UInt32 then inst.isAppOfArity ``UInt32.instOfNat 1
  else if ty.isConstOf ``UInt64 then inst.isAppOfArity ``UInt64.instOfNat 1
  else false

private partial def decodeNatLit (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | _ =>
    if e.isAppOfArity ``Nat.succ 1 then
      (decodeNatLit e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 then
      let ty := e.appFn!.appFn!.appArg!.consumeMData
      let inst := e.appArg!
      if ty.isConstOf ``Nat && isCanonicalOfNatInst ty inst then
        decodeNatLit e.appFn!.appArg!
      else none
    else none

private def uintMod? (ty : Expr) : Option Nat :=
  let ty := ty.consumeMData
  if ty.isConstOf ``UInt8 then some (2 ^ 8)
  else if ty.isConstOf ``UInt16 then some (2 ^ 16)
  else if ty.isConstOf ``UInt32 then some (2 ^ 32)
  else if ty.isConstOf ``UInt64 then some (2 ^ 64)
  else none

private def unwrapBitVecFin? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.ofFin 2 then
    let fin := e.appArg!.consumeMData
    if fin.isAppOfArity ``Fin.mk 3 then some fin.appFn!.appArg! else none
  else none

private partial def decodeLitVal (e : Expr) : Option LitVal :=
  let e := e.consumeMData
  match e with
  | .lit (.natVal n) => some (.int (Int.ofNat n))
  | .const ``Bool.true _ => some (.bool true)
  | .const ``Bool.false _ => some (.bool false)
  | .const ``Nat.zero _ => some (.int 0)
  | _ =>
    if e.isAppOfArity ``Nat.succ 1 then
      (decodeNatLit e.appArg!).map fun n => .int (Int.ofNat (n + 1))
    else if e.isAppOfArity ``OfNat.ofNat 3 then
      let ty := e.appFn!.appFn!.appArg!.consumeMData
      let raw := e.appFn!.appArg!
      let inst := e.appArg!
      if !isCanonicalOfNatInst ty inst then
        none
      else if ty.isConstOf ``Nat || ty.isConstOf ``Int then
        (decodeNatLit raw).map fun n => .int (Int.ofNat n)
      else if let some m := uintMod? ty then
        (decodeNatLit raw).map fun n => .int (Int.ofNat (n % m))
      else none
    else if e.isAppOfArity ``Int.ofNat 1 then
      (decodeNatLit e.appArg!).map fun n => .int (Int.ofNat n)
    else if e.isAppOfArity ``Int.negSucc 1 then
      (decodeNatLit e.appArg!).map fun n => .int (Int.negSucc n)
    else if e.isAppOfArity ``Neg.neg 3 then
      let ty := e.appFn!.appFn!.appArg!.consumeMData
      let inst := e.appFn!.appArg!.consumeMData
      if ty.isConstOf ``Int && inst.isConstOf ``Int.instNegInt then
        match decodeLitVal e.appArg! with
        | some (.int k) => some (.int (-k))
        | _ => none
      else none
    else if e.isAppOfArity ``UInt8.ofBitVec 1 || e.isAppOfArity ``UInt16.ofBitVec 1 ||
            e.isAppOfArity ``UInt32.ofBitVec 1 || e.isAppOfArity ``UInt64.ofBitVec 1 then
      match unwrapBitVecFin? e.appArg! with
      | some nExpr => (decodeNatLit nExpr).map fun n => .int (Int.ofNat n)
      | none => none
    else none

private def normSimpleExpr (e : Expr) (fuel : Nat := 16) : Expr :=
  match fuel with
  | 0 => e
  | fuel + 1 =>
    let e := e.consumeMData
    match e with
    | .letE _ _ val body _ =>
      normSimpleExpr (body.instantiate1 val) fuel
    | _ =>
      let e' := e.headBeta.consumeMData
      if e' != e then
        normSimpleExpr e' fuel
      else if e.isAppOfArity ``id 2 then
        normSimpleExpr e.appArg! fuel
      else if e.isAppOfArity ``Nat.add 2 then
        let a := normSimpleExpr e.appFn!.appArg! fuel
        let b := normSimpleExpr e.appArg! fuel
        if decodeNatLit a == some 0 then b
        else if decodeNatLit b == some 0 then a
        else mkApp2 e.appFn!.appFn! a b
      else if e.isAppOfArity ``HAdd.hAdd 6 then
        let args := e.getAppArgs
        let ty1 := args[0]!.consumeMData
        let ty2 := args[1]!.consumeMData
        let ty3 := args[2]!.consumeMData
        let inst := args[3]!.consumeMData
        if ty1.isConstOf ``Nat && ty2.isConstOf ``Nat && ty3.isConstOf ``Nat &&
           inst.isAppOfArity ``instHAdd 2 && inst.appArg!.consumeMData.isConstOf ``instAddNat then
          let a := normSimpleExpr args[4]! fuel
          let b := normSimpleExpr args[5]! fuel
          if decodeNatLit a == some 0 then b
          else if decodeNatLit b == some 0 then a
          else mkApp2 e.appFn!.appFn! a b
        else e
      else e

private def isCanonicalOrderInst (isLt : Bool) (ty inst : Expr) : Bool :=
  let ty := ty.consumeMData
  let inst := inst.consumeMData
  if isLt then
    (ty.isConstOf ``Nat && inst.isConstOf ``instLTNat) ||
    (ty.isConstOf ``Int && inst.isConstOf ``Int.instLTInt) ||
    (ty.isConstOf ``UInt8 && inst.isConstOf ``instLTUInt8) ||
    (ty.isConstOf ``UInt16 && inst.isConstOf ``instLTUInt16) ||
    (ty.isConstOf ``UInt32 && inst.isConstOf ``instLTUInt32) ||
    (ty.isConstOf ``UInt64 && inst.isConstOf ``instLTUInt64)
  else
    (ty.isConstOf ``Nat && inst.isConstOf ``instLENat) ||
    (ty.isConstOf ``Int && inst.isConstOf ``Int.instLEInt) ||
    (ty.isConstOf ``UInt8 && inst.isConstOf ``instLEUInt8) ||
    (ty.isConstOf ``UInt16 && inst.isConstOf ``instLEUInt16) ||
    (ty.isConstOf ``UInt32 && inst.isConstOf ``instLEUInt32) ||
    (ty.isConstOf ``UInt64 && inst.isConstOf ``instLEUInt64)

private def extractLeArgs? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``LE.le 4 then
    some (e.appFn!.appArg!, e.appArg!)
  else if e.isAppOfArity ``GE.ge 4 then
    some (e.appArg!, e.appFn!.appArg!)
  else if e.isAppOfArity ``Nat.le 2 || e.isAppOfArity ``Int.le 2 ||
          e.isAppOfArity ``UInt8.le 2 || e.isAppOfArity ``UInt16.le 2 ||
          e.isAppOfArity ``UInt32.le 2 || e.isAppOfArity ``UInt64.le 2 then
    some (e.appFn!.appArg!, e.appArg!)
  else if e.isAppOfArity ``BitVec.ule 3 || e.isAppOfArity ``BitVec.sle 3 then
    some (e.appFn!.appArg!, e.appArg!)
  else none

private def isContradictoryLitOrder (e : Expr) : Bool :=
  let e := e.consumeMData
  let checkLt (a b : Expr) : Bool :=
    match decodeLitVal (normSimpleExpr a), decodeLitVal (normSimpleExpr b) with
    | some (.int va), some (.int vb) => va >= vb
    | _, _ => false
  let checkLe (a b : Expr) : Bool :=
    match decodeLitVal (normSimpleExpr a), decodeLitVal (normSimpleExpr b) with
    | some (.int va), some (.int vb) => va > vb
    | _, _ => false
  if e.isAppOfArity ``LT.lt 4 then
    let args := e.getAppArgs
    isCanonicalOrderInst true args[0]! args[1]! && checkLt args[2]! args[3]!
  else if e.isAppOfArity ``GT.gt 4 then
    let args := e.getAppArgs
    isCanonicalOrderInst true args[0]! args[1]! && checkLt args[3]! args[2]!
  else if e.isAppOfArity ``LE.le 4 then
    let args := e.getAppArgs
    isCanonicalOrderInst false args[0]! args[1]! && checkLe args[2]! args[3]!
  else if e.isAppOfArity ``GE.ge 4 then
    let args := e.getAppArgs
    isCanonicalOrderInst false args[0]! args[1]! && checkLe args[3]! args[2]!
  else if e.isAppOfArity ``Nat.lt 2 || e.isAppOfArity ``Int.lt 2 then
    checkLt e.appFn!.appArg! e.appArg!
  else if e.isAppOfArity ``Nat.le 2 || e.isAppOfArity ``Int.le 2 then
    checkLe e.appFn!.appArg! e.appArg!
  else false

private def isReflexiveEq (e : Expr) : Bool :=
  let e := e.consumeMData
  if e.isAppOfArity ``Eq 3 then
    normSimpleExpr e.appFn!.appArg! == normSimpleExpr e.appArg!
  else false

private def isReflexiveNe (e : Expr) : Bool :=
  let e := e.consumeMData
  if e.isAppOfArity ``Ne 3 then
    normSimpleExpr e.appFn!.appArg! == normSimpleExpr e.appArg!
  else if e.isAppOfArity ``Not 1 then
    isReflexiveEq (normSimpleExpr e.appArg!)
  else match e with
    | .forallE _ dom body _ =>
      (normSimpleExpr body).consumeMData.isConstOf ``False && isReflexiveEq (normSimpleExpr dom)
    | _ => false

private def isContradictoryLitEq (eqE : Expr) : Bool :=
  let a := normSimpleExpr eqE.appFn!.appArg!
  let b := normSimpleExpr eqE.appArg!
  match decodeLitVal a, decodeLitVal b with
  | some va, some vb => va != vb
  | _, _ => false

private def hasContradictoryAndEqs (cs : List Expr) : Bool := Id.run do
  let mut seen : Array (Expr × LitVal) := #[]
  for c in cs do
    let c' := (normSimpleExpr c).consumeMData
    if c'.isAppOfArity ``Eq 3 then
      let a := normSimpleExpr c'.appFn!.appArg!
      let b := normSimpleExpr c'.appArg!
      let pair? : Option (Expr × LitVal) :=
        match decodeLitVal a, decodeLitVal b with
        | none, some vb => some (a, vb)
        | some va, none => some (b, va)
        | _, _ => none
      if let some (lhs, v) := pair? then
        for (prevLhs, prevV) in seen do
          if prevLhs == lhs && prevV != v then
            return true
        seen := seen.push (lhs, v)
  return false

private def isAlwaysVacuousHyp (kind : String) : Bool :=
  kind == "False" || kind == "reflexive disequality"

private partial def vacuousHypKind? (dom : Expr) (fuel : Nat := 8) : MetaM (Option String) := do
  let checkOnce (d : Expr) (f : Nat) : MetaM (Option String) := do
    if d.isConstOf ``False then
      return some "False"
    if isReflexiveNe d then
      return some "reflexive disequality"
    if d.isAppOfArity ``Eq 3 then
      if isContradictoryLitEq d then
        return some "contradictory equality"
    if isContradictoryLitOrder d then
      return some "contradictory inequality"
    if d.isAppOfArity ``And 2 then
      let cs := splitAnd d
      if f > 0 then
        for c in cs do
          if let some k ← vacuousHypKind? c (f - 1) then
            return some k
      if hasContradictoryAndEqs cs then
        return some "contradictory conjunction"
    return none
  let d := (normSimpleExpr dom).consumeMData
  if let some k ← checkOnce d fuel then
    return some k
  let d' := (← whnf d).consumeMData
  if d' != d then
    return ← checkOnce d' fuel
  return none

/-- Detect vacuous antecedents (`False → ...`, `(0 = 1) → ...`, `true = false → ...`, `x ≠ x → ...`,
    `(1 < 0) → ...`, `(a = 1 ∧ a = 2) → ...`) along the outermost `∀` telescope of a promise
    conjunct, unfolding promise `def` heads (never treating `¬ (0 = 1)` as vacuous). -/
private partial def vacuousAntecedentKind? (e : Expr) (fuel : Nat := 16) : MetaM (Option String) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Ne 3 then
    return none
  if e.isAppOfArity ``Not 1 then
    if let some k ← vacuousHypKind? e.appArg! then
      if isAlwaysVacuousHyp k then
        return some k
    return none
  match e with
  | .forallE n dom body bi =>
    if !(normSimpleExpr body).consumeMData.isConstOf ``False then
      if let some kind ← vacuousHypKind? dom then
        return some kind
    else if let some kind ← vacuousHypKind? dom then
      if isAlwaysVacuousHyp kind then
        return some kind
    withLocalDecl n bi dom fun x =>
      vacuousAntecedentKind? (body.instantiate1 x) fuel
  | .letE n ty val body _ =>
    if fuel > 0 then
      vacuousAntecedentKind? (body.instantiate1 (normSimpleExpr val fuel)) (fuel - 1)
    else
      withLetDecl n ty val fun x =>
        vacuousAntecedentKind? (body.instantiate1 x) fuel
  | _ =>
    if fuel == 0 then
      return none
    match ← unfoldDefinition? e with
    | some e' => vacuousAntecedentKind? e'.headBeta (fuel - 1)
    | none => return none

private def checkExistsApp (e : Expr) (k : Expr → MetaM Bool) : MetaM Bool := do
  let α := e.appFn!.appArg!
  let α' ← whnf α
  if α'.consumeMData.isConstOf ``False then
    return false
  let p := e.appArg!
  withLocalDeclD `x α fun x =>
    k (mkApp p x)

private partial def checkExistsBody (e : Expr) (inForall : Bool := false) : MetaM Bool := do
  let raw := e.consumeMData
  if let some (a, b) := extractLeArgs? raw then
    if normSimpleExpr a == normSimpleExpr b then
      return false
  let e ← whnf raw
  let e := e.consumeMData
  if e.isConstOf ``True then
    return false
  if !inForall && e.isConstOf ``False then
    return false
  if e.isAppOfArity ``Exists 2 then
    checkExistsApp e (checkExistsBody · false)
  else if e.isAppOfArity ``And 2 then
    return (← checkExistsBody e.appFn!.appArg! inForall) &&
      (← checkExistsBody e.appArg! inForall)
  else if e.isAppOfArity ``Or 2 then
    return (← checkExistsBody e.appFn!.appArg! inForall) &&
      (← checkExistsBody e.appArg! inForall)
  else if e.isAppOfArity ``Eq 3 then
    let a := normSimpleExpr e.appFn!.appArg!
    let b := normSimpleExpr e.appArg!
    return a != b
  else if let some (a, b) := extractLeArgs? e then
    return normSimpleExpr a != normSimpleExpr b
  else if let .forallE n dom body bi := e then
    let dom' ← whnf dom
    if dom'.consumeMData.isConstOf ``False then
      return false
    if !(normSimpleExpr body).consumeMData.isConstOf ``False then
      if (← vacuousHypKind? dom).isSome then
        return false
    else if let some k ← vacuousHypKind? dom then
      if isAlwaysVacuousHyp k then
        return false
    withLocalDecl n bi dom fun x =>
      checkExistsBody (body.instantiate1 x) true
  else
    return true

/-- Verify that a witness proposition has outermost `Exists` or `LeanSVM.Svm.Witnessed`
    (or `And` of such witnesses) with no trivial `True`, bare `False`, or vacuous `→` wrappers. -/
private partial def isOuterExistential (e : Expr) : MetaM Bool := do
  let raw := e.consumeMData
  if raw.isAppOfArity `LeanSVM.Svm.Witnessed 4 then
    let args := raw.getAppArgs
    let α := args[0]!
    let α' ← whnf α
    if α'.consumeMData.isConstOf ``False then
      return false
    return ← withLocalDeclD `x α fun x => do
      let preOk ← checkExistsBody (mkApp args[1]! x) false
      let postOk ← checkExistsBody (mkApp args[2]! x) false
      let extraOk ← checkExistsBody (mkApp args[3]! x) false
      return preOk && postOk && extraOk
  let e ← whnf raw
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then
    return (← isOuterExistential e.appFn!.appArg!) && (← isOuterExistential e.appArg!)
  else if e.isAppOfArity ``Exists 2 then
    checkExistsApp e (checkExistsBody · false)
  else
    return false

private def checkWitnessBody (env : Environment) (w : Name) : MetaM Bool := do
  match env.find? w with
  | some (.defnInfo d) => isOuterExistential d.value
  | _ => return false

/-- Unfold user definitions, `let`-bindings, and beta redexes around `e` until reaching
    `LeanSVM.Svm.Witnessed` (or plain `Exists`), collecting `(α, Pre, Post)` triples across
    top-level `And` conjuncts. Returns `none` if fuel runs out before resolution (fail-closed). -/
private partial def extractWitnessedArgs (env : Environment) (e : Expr) (fuel : Nat := 16) :
    Option (List (Expr × Expr × Expr)) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let e := e.consumeMData
    match e with
    | .letE _ _ val body _ =>
      extractWitnessedArgs env (body.instantiate1 val) fuel'
    | _ =>
      let e' := e.headBeta.consumeMData
      if e' != e then
        extractWitnessedArgs env e' fuel'
      else if e.isAppOfArity `LeanSVM.Svm.Witnessed 4 then
        let args := e.getAppArgs
        some [(args[0]!, args[1]!, args[2]!)]
      else if e.isAppOfArity ``And 2 then
        match extractWitnessedArgs env e.appFn!.appArg! fuel',
              extractWitnessedArgs env e.appArg! fuel' with
        | some l, some r => some (l ++ r)
        | _, _ => none
      else if e.isAppOfArity ``Exists 2 then
        some []
      else
        match e.getAppFn.consumeMData with
        | .letE _ _ val body _ =>
          extractWitnessedArgs env (mkAppN (body.instantiate1 val) e.getAppArgs) fuel'
        | .const fn lvls =>
          if fn == `LeanSVM.Svm.Witnessed then none
          else match env.find? fn with
          | some (.defnInfo d) =>
            let unfolded := (d.value.instantiateLevelParams d.levelParams lvls).beta e.getAppArgs
            extractWitnessedArgs env unfolded fuel'
          | _ => some []
        | _ => none

private partial def mkAndArrows (pre post : Expr) : MetaM (Expr × Bool) := do
  let pre' := (← whnf pre.headBeta).consumeMData
  if pre'.isAppOfArity ``And 2 then
    let (rest, _) ← mkAndArrows pre'.appArg! post
    let (res, _) ← mkAndArrows pre'.appFn!.appArg! rest
    return (res, true)
  else
    return (← mkArrow pre' post, false)

private partial def withCurriedProd (α : Expr) (fvars : Array Expr)
    (k : Array Expr → Expr → MetaM Bool) : MetaM Bool := do
  let α' ← whnf α
  let α' := α'.consumeMData
  if α'.isAppOfArity ``Prod 2 then
    let aTy := α'.appFn!.appArg!
    let bTy := α'.appArg!
    withCurriedProd aTy fvars fun fvars1 aVal =>
      withCurriedProd bTy fvars1 fun fvars2 bVal => do
        let pair ← mkAppM ``Prod.mk #[aVal, bVal]
        k fvars2 pair
  else
    withLocalDeclD `x α fun x => k (fvars.push x) x

private def checkPrePostMatch (fvars : Array Expr) (arg Pre Post pExpr : Expr) : MetaM Bool := do
  let preE := Pre.beta #[arg]
  let postE := Post.beta #[arg]
  let exp1 ← mkForallFVars fvars (← mkArrow preE postE)
  if ← isDefEq exp1 pExpr then
    return true
  let (andArrow, wasAnd) ← mkAndArrows preE postE
  if !wasAnd then
    return false
  let exp2 ← mkForallFVars fvars andArrow
  isDefEq exp2 pExpr

/-- Verify that `Witnessed α Pre Post Extra` semantically matches its paired promise `pExpr`,
    either directly (`∀ x : α, Pre x → Post x`) or curried over `Prod` / `And`. -/
private def witnessedMatchesPromise (α Pre Post pExpr : Expr) : MetaM Bool := do
  let directOk ← withLocalDeclD `x α fun x =>
    checkPrePostMatch #[x] x Pre Post pExpr
  if directOk then
    return true
  if !(← whnf α).consumeMData.isAppOfArity ``Prod 2 then
    return false
  withCurriedProd α #[] fun fvars pair =>
    checkPrePostMatch fvars pair Pre Post pExpr

private def checkWitnessedPairing (env : Environment) (pExpr : Expr) (w : Name) : MetaM Bool := do
  match env.find? w with
  | some (.defnInfo d) =>
    match extractWitnessedArgs env d.value with
    | none => return false
    | some wits =>
      for (α, Pre, Post) in wits do
        unless ← witnessedMatchesPromise α Pre Post pExpr do
          return false
      return true
  | _ => return true

private partial def hasLeadingForall : Expr → Bool
  | .forallE _ _ _ _ => true
  | .letE _ _ _ b _ => hasLeadingForall b
  | .mdata _ e => hasLeadingForall e
  | _ => false

private def lastSeg (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => n.toString

private def appendNameAfter (n : Name) (suf : String) : Name :=
  match n with
  | .str pre s => .str pre (s ++ suf)
  | _ => n

private def isWitnessName (s : String) : Bool :=
  s.endsWith "NV" || s.endsWith "Witness"

private partial def decodeStringLit (e : Expr) : MetaM (Option String) := do
  let e ← whnf e
  match e.consumeMData with
  | .lit (.strVal s) => return some s
  | _ => return none

private partial def decodeNameExpr (e : Expr) : MetaM (Option Name) := do
  let e ← whnf e
  let e := e.consumeMData
  if e.isConstOf ``Name.anonymous then
    return some .anonymous
  else if e.isAppOfArity ``Name.str 2 then
    let some pre ← decodeNameExpr e.appFn!.appArg! | return none
    let some seg ← decodeStringLit e.appArg! | return none
    return some (.str pre seg)
  else if e.isAppOfArity ``Name.num 2 then
    let some pre ← decodeNameExpr e.appFn!.appArg! | return none
    let n ← whnf e.appArg!
    match n.consumeMData with
    | .lit (.natVal k) => return some (.num pre k)
    | _ => return none
  else
    return none

private partial def decodeNamePairList (e : Expr) : MetaM (Option (List (Name × Name))) := do
  let e ← whnf e
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then
    return some []
  else if e.isAppOfArity ``List.cons 3 then
    let hd ← whnf e.appFn!.appArg!
    let hd := hd.consumeMData
    if hd.isAppOfArity ``Prod.mk 4 then
      let some p ← decodeNameExpr hd.appFn!.appArg! | return none
      let some w ← decodeNameExpr hd.appArg! | return none
      let some rest ← decodeNamePairList e.appArg! | return none
      return some ((p, w) :: rest)
    else
      return none
  else
    return none

private def fmtRatio (num den : Nat) : String :=
  if den == 0 then "n/a"
  else
    let scaled := (num * 100 + den / 2) / den
    let whole := scaled / 100
    let frac := scaled % 100
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{whole}.{fracStr}x"

/-- Validate declaration spans `(a, b)` against module code masks and count unique audited code
    lines. Emits explicit `SURFACE RULE` errors if a mask is missing or any span is out of range
    (`a == 0 || b == 0 || a > b || b > mask.size`). -/
def sumAuditedRanges (pfx : Name) (masks : Std.HashMap Name (Array Bool))
    (ranges : List (Name × Name × Nat × Nat)) : Nat × List String := Id.run do
  let mut errs : Array String := #[]
  let mut missingMasks : NameSet := {}
  let mut svmLines : Std.HashMap Name (Std.HashSet Nat) := {}
  for (n, m, a, b) in ranges do
    match masks.get? m with
    | none =>
      unless missingMasks.contains m do
        missingMasks := missingMasks.insert m
        errs := errs.push s!"SURFACE RULE [{pfx}]: missing code mask for audited module {m}"
    | some mask =>
      if a == 0 || b == 0 || a > b || b > mask.size then
        errs := errs.push
          s!"SURFACE RULE [{pfx}]: out-of-range span ({a}, {b}) for {n} in {m} (lines={mask.size})"
      else
        let mut s := svmLines.getD m {}
        for l in [a:b+1] do
          s := s.insert l
        svmLines := svmLines.insert m s
  let mut svmAud : Nat := 0
  for (m, s) in svmLines.toList do
    if let some mask := masks.get? m then
      for l in s.toList do
        if l == 0 || l > mask.size then
          errs := errs.push
            s!"SURFACE RULE [{pfx}]: out-of-range line {l} in {m} (lines={mask.size})"
        else if mask[l - 1]! then
          svmAud := svmAud + 1
  return (svmAud, errs.toList)

private def autoDeclSuffixes : List String :=
  ["inj", "injEq", "sizeOf_spec", "ctorIdx", "ctorElim", "ctorElimType", "toCtorIdx",
   "eq_def", "below", "ibelow", "brecOn", "binductionOn", "casesOn", "recOn",
   "ndrec", "ndrecOn", "noConfusion", "noConfusionType", "mk", "default"]

private def isUserDecl (env : Environment) (instNames : PHashMap Name Meta.InstanceEntry) (n : Name)
    (ci : ConstantInfo) : Bool :=
  match ci with
  | .ctorInfo _ | .recInfo _ | .quotInfo _ => false
  | _ =>
    let u := (privateToUserName? n).getD n
    if u.isInternalDetail then false
    else if isAuxRecursor env n || isNoConfusion env n || isRecCore env n ||
            isMatcherCore env n || env.isConstructor n || env.isProjectionFn n then false
    else if autoDeclSuffixes.contains (lastSeg u) then false
    else if lastSeg u == "splitter" &&
            (isMatcherCore env n.getPrefix || isMatcherCore env u.getPrefix) then false
    else !instNames.contains n

private def dedupNames (ns : List Name) : List Name :=
  (ns.foldl (init := ((#[] : Array Name), ({} : Std.HashSet Name))) fun (out, seen) n =>
    if seen.contains n then (out, seen) else (out.push n, seen.insert n)).1.toList

/-- The SDK: everything under `LeanSVM` that is not the program itself (the fixtures of the checker are under it). -/
private def isSdkMod (pfx m : Name) : Bool :=
  isUnder `LeanSVM m && !isUnder pfx m

/-- Whether a command that declares a structure made `n` as well, like the accessors of `svm_struct`: `n` stands under
    the name of the structure and at the same place in the file. Nobody wrote these. If a handler uses one, the walk
    from the handler finds it. -/
private def madeByStructure (env : Environment) (n : Name) : CommandElabM Bool := do
  let place (n : Name) := return (← findDeclarationRanges? n).map (·.range)
  let rec go (p : Name) (own : Option DeclarationRange) : CommandElabM Bool := do
    match p with
    | .str q _ | .num q _ =>
      let here ← place q
      if isStructure env q && here.isSome then return own.isNone || own == here
      go q own
    | .anonymous => return false
  go n (← place n)

/-- Why `n` can run as something else than theorems say about it (see `LeanSVM/Compiler/ReplacedCode.lean`). A program
    has no use for any of this, so also a proved `@[csimp]` equation is refused. What Lean makes itself for an
    enumeration (`ctorIdx`) and for recursion is fine. -/
private def notAsWritten? (env : Environment) (n : Name) (ci : ConstantInfo) : Option String :=
  if let some why := replacedCode? env n then some s!"it uses {why}"
  else if isExtern env n then some "its code is foreign, not Lean"
  else if (getInitFnNameFor? env n).isSome || isIOUnitInitFn env n then some "`initialize` sets it"
  else if (replacement? ci).isSome then some "with `@[csimp]` this equation replaces code"
  else if ci matches .opaqueInfo _ then some "it is `partial` or `opaque`"
  else if ci.isUnsafe && !isAutoInductCtorIdx env n.getPrefix n then some "it is not a safe definition"
  else none

/-- The rules for the code of the program `pfx`: its `Impl` modules and its deployed modules (`extraAllowed`). What is
    said here about `Impl` holds for the `shared` modules too.
    1. `Impl` imports only what it may, and a deployed module only the SDK, `Impl` and other deployed modules. The entry
       of a program is unrolled, and then the names of its handlers are gone. The import still shows their module.
    2. No declaration of `Impl` reaches a forbidden constant (`walkReach`), `Audit` or `Proofs`, whatever its name is.
       Only what `madeByStructure` is left out. The same for `entries`.
    3. No declaration of a deployed module names what no program may name (`neverInProgram`).
    4. Every declaration of both runs as it is written (`notAsWritten?`), theorems and generated ones included.
       Modules of the SDK are not the program: they may have proved `@[csimp]` equations.
    `#impl_check` and `#audit_check` both use this. -/
private def implErrors (env : Environment) (pfx : Name) (entries extraAllowed : List Name)
    (shared : List Name := []) : CommandElabM (List String) := do
  let mut errs : Array String := #[]
  let inImpl (n : Name) : Bool := declSubDir env pfx n == some "Impl" || (modOf env n).any shared.contains
  for m in extraAllowed do
    if !isSafeExtraMod pfx m then
      errs := errs.push s!"IMPORT RULE [{pfx}]: extra allowed module {m} is forbidden (Proofs/Verify/Checker)"
    else
      for e in checkExtraAllowedTransitive env pfx m do errs := errs.push e
      for imp in directImportsOf env m do
        let i := imp.module
        unless isCoreMod i || isSdkMod pfx i || isImplMod pfx shared i ||
            isDeployedExtraMod pfx extraAllowed i do
          errs := errs.push s!"IMPORT RULE [{pfx}]: deployed module {m} imports {i}, which is not on the list"
  for m in env.mainModule :: env.header.moduleNames.toList do
    if isImplMod pfx shared m then
      for e in checkModImports pfx m "Impl" (directImportsOf env m) extraAllowed shared do errs := errs.push e
  let (impl, named) := env.constants.fold (init := ([], [])) fun (roots, named) n ci =>
    if ci matches .thmInfo _ then (roots, named)
    else if inImpl n then (n :: roots, named)
    else if (modOf env n).any (isDeployedExtraMod pfx extraAllowed) then
      (roots, (ci.getUsedConstantsAsSet.toList.filter neverInProgram).map ((n, ·)) ++ named)
    else (roots, named)
  let ours (n : Name) : Bool :=
    inImpl n ||
      (modOf env n).any fun m => isDeployedExtraMod pfx extraAllowed m && !isSdkMod pfx m
  errs := env.constants.fold (init := errs) fun errs n ci =>
    match if ours n then notAsWritten? env n ci else none with
    | some why => errs.push s!"CODE RULE [{pfx}]: {n} does not run as written: {why}"
    | none => errs
  let roots ← impl.filterM fun n => return !(← madeByStructure env n)
  let (reach, reached) := walkReach env pfx (entries ++ roots) false extraAllowed shared
  let bad := (reached ++ named).eraseDups
  for (a, b) in bad do
    errs := errs.push s!"REACH RULE [{pfx}]: {a} reaches forbidden constant {b}"
  for n in reach.toList do
    if declSubDir env pfx n == some "Audit" then
      errs := errs.push s!"REACH RULE [{pfx}]: the program reaches {n}, which is in Audit"
  return errs.toList

/-- What `#impl_check` asks in addition, so that no code of the program is overlooked: there is something in `Impl`, the
    entry is in a deployed module, and every module of the program is in `Impl`, `Audit`, `Proofs` or `Abi`, or is
    listed as deployed or shared. A shared module is imported, is not one of the SDK, and is in one list only. -/
private def coverErrors (env : Environment) (pfx entry : Name) (extraAllowed shared : List Name)
    (allowInMemory : Bool) : List String := Id.run do
  let mut errs : Array String := #[]
  let some_ := env.constants.fold (init := false) fun found n _ => found || declSubDir env pfx n == some "Impl"
  unless some_ do errs := errs.push s!"COVER RULE [{pfx}]: no declaration under {pfx}.Impl"
  match env.find? entry, modOf env entry with
  | none, _ => errs := errs.push s!"COVER RULE [{pfx}]: there is no {entry}"
  | some _, some m =>
    unless isDeployedExtraMod pfx extraAllowed m do
      errs := errs.push s!"COVER RULE [{pfx}]: the entry {entry} is in {m}, which is not listed as deployed"
  | some _, none =>
    unless allowInMemory do errs := errs.push s!"COVER RULE [{pfx}]: the entry {entry} is not in an imported module"
  for m in extraAllowed do
    unless env.header.moduleNames.contains m do
      errs := errs.push s!"COVER RULE [{pfx}]: the deployed module {m} is not imported"
  for m in shared do
    unless env.header.moduleNames.contains m do
      errs := errs.push s!"COVER RULE [{pfx}]: the shared module {m} is not imported"
    if isSdkMod pfx m || extraAllowed.contains m || !isSafeExtraMod pfx m || (nameParts m).contains "Audit" then
      errs := errs.push s!"COVER RULE [{pfx}]: {m} cannot be a shared module"
  for m in env.header.moduleNames do
    if isUnder pfx m && !isDeployedExtraMod pfx extraAllowed m && !shared.contains m then
      unless (subDirOf pfx m).any ["Impl", "Audit", "Proofs", "Abi"].contains do
        errs := errs.push s!"COVER RULE [{pfx}]: {m} is neither in Impl, Audit, Proofs or Abi nor listed"
  return errs.toList

/-- All errors of `#impl_check`. -/
def collectImplErrors (pfx entry : Name) (extraAllowed : List Name) (shared : List Name := [])
    (allowInMemory : Bool := false) : CommandElabM (List String) := do
  let env ← getEnv
  -- An entry outside of the listed modules is an error of its own.
  let entries := if (modOf env entry).any (isDeployedExtraMod pfx extraAllowed) then [entry] else []
  return (coverErrors env pfx entry extraAllowed shared allowInMemory ++
    (← implErrors env pfx entries extraAllowed shared)).eraseDups

/-- Lines of code of a module, without comments and blank lines. -/
private def codeLines (m : Name) : IO (Option Nat) := do
  let some path ← findSrcPath m | return none
  return some (countCode (codeMask (← IO.FS.readFile path)))

private def filterDeadDecls (decls : Array Name) (reached : NameSet)
    (exclude : NameSet := {}) : Array Name :=
  let dead := decls.foldl (init := #[]) fun acc n =>
    if !exclude.contains n && !reached.contains n then
      acc.push ((privateToUserName? n).getD n)
    else acc
  dead.qsort fun a b => a.toString < b.toString

/-- Re-verify every theorem/definition/opaque under `pfx` reachable from `audit_complete` through
    the Lean 4 kernel (`Kernel.check` + `Kernel.isDefEq`), catching in-program forged declarations
    added with kernel typechecking disabled (`lean-svm#130`). CI must still pair this with
    `scripts/check-kernel.sh <CheckModule>` to replay the full transitive `.olean` closure. -/
private def checkProofClosureKernel (env : Environment) (pfx : Name)
    (proofReach : NameSet) : List String := Id.run do
  let mut errs : Array String := #[]
  for n in proofReach.toList do
    let some ci := env.find? n | continue
    let some val := ci.value? (allowOpaque := true) | continue
    let lvls := ci.levelParams.map fun _ => Level.zero
    let ty := ci.type.instantiateLevelParams ci.levelParams lvls
    let val' := val.instantiateLevelParams ci.levelParams lvls
    match Kernel.check env {} ty with
    | .error _ =>
      errs := errs.push s!"KERNEL RULE [{pfx}]: {n} type failed kernel typecheck"
    | .ok _ =>
      match Kernel.check env {} val' with
      | .error _ =>
        errs := errs.push s!"KERNEL RULE [{pfx}]: {n} value failed kernel typecheck"
      | .ok inf =>
        match Kernel.isDefEq env {} inf ty with
        | .ok true => pure ()
        | .ok false =>
          errs := errs.push
            s!"KERNEL RULE [{pfx}]: {n} value type does not match declared type"
        | .error _ =>
          errs := errs.push
            s!"KERNEL RULE [{pfx}]: {n} kernel definitional equality check failed"
  return errs.toList

private def collectModRanges (env : Environment) (pfx : Name) (reach : NameSet)
    (pred : Name → Bool) : CommandElabM (List (Name × Name × Nat × Nat) × List String) := do
  let mut ranges : Array (Name × Name × Nat × Nat) := #[]
  let mut errs : Array String := #[]
  for n in reach.toList do
    if let some m := modOf env n then
      if pred m then
        match ← rangeOf n with
        | some (a, b) => ranges := ranges.push (n, m, a, b)
        | none =>
          errs := errs.push
            s!"SURFACE RULE [{pfx}]: missing declaration range for reachable {n} in {m}"
  return (ranges.toList, errs.toList)

/-- Optional strict gate (`lean-svm#128` `#32`): when enabled, flags any non-handler `<pfx>.Impl.*`
    definition transitively referenced by `<pfx>.Audit.*` (`AUDIT_VOCAB RULE`). Off by default
    for backward compatibility (`ImplInAudit=<N>` is always reported in `AUDIT_SURFACE[...]`). -/
register_option leanSvm.checker.strictAuditImports : Bool := {
  defValue := false
  descr := "Flag non-handler Impl definitions transitively referenced by Audit (lean-svm#128 #32)."
}

/-- Handler / step return-type heads recognized as executable program handlers in `<pfx>.Impl.*`
    (excluded from non-handler `ImplInAudit` vocabulary accounting). -/
private def handlerReturnHeads : List Name :=
  [ `LeanSVM.Verify.Handler,
    `LeanSVM.Verify.DslMultiWrite.VerifiedHandlerN,
    `LeanSVM.Verify.DslMultiWrite.UpdateN,
    `LeanSVM.SolanaM,
    `LeanSVM.SvmStep,
    `LeanSVM.Svm.Step ]

/-- Explicit attribute marking an executable handler / entry-root boundary for `ImplInAudit`
    accounting (`lean-svm#171`). -/
initialize svmHandlerAttr : TagAttribute ←
  registerTagAttribute `svm_handler
    "Mark an executable handler or entry-root boundary for #audit_check."

private def stripBinders : Expr → Expr
  | .forallE _ _ b _ => stripBinders b
  | .letE _ _ _ b _ => stripBinders b
  | .lam _ _ b _ => stripBinders b
  | .mdata _ e => stripBinders e
  | e => e

private def isStepResultExpr (e : Expr) : Bool :=
  let cs := e.getUsedConstantsAsSet
  cs.contains `LeanSVM.Svm.Db || cs.contains `LeanSVM.Verify.Chain || cs.contains `LeanSVM.SvmStep

private def isHandlerReturnExpr (env : Environment) (e : Expr) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    let ret := stripBinders e
    match ret.getAppFn.constName? with
    | some head =>
      if handlerReturnHeads.contains head then true
      else
        match env.find? head with
        | some (.defnInfo d) =>
          match d.hints with
          | .abbrev => isHandlerReturnExpr env d.value fuel
          | _ => false
        | _ => false
    | none => false

private def isStepOrHandlerReturn (env : Environment) (e : Expr) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    let ret := stripBinders e
    match ret.getAppFn.constName? with
    | some head =>
      if handlerReturnHeads.contains head then true
      else if head == ``Except then
        let args := ret.getAppArgs
        args.size >= 2 && isStepResultExpr args[1]!
      else
        match env.find? head with
        | some (.defnInfo d) =>
          match d.hints with
          | .abbrev => isStepOrHandlerReturn env d.value fuel
          | _ => false
        | _ => false
    | none => false

private def isEntryRootName (n : Name) : Bool :=
  let seg := lastSeg ((privateToUserName? n).getD n)
  seg == "dispatch" || seg == "entrypoint"

private def stripAppMData (e : Expr) : Expr × Array Expr :=
  let rec go (cur : Expr) (acc : List Expr) : Expr × Array Expr :=
    match cur with
    | .mdata _ inner => go inner acc
    | .app f a => go f (a :: acc)
    | head => (head, acc.toArray)
  go e []

private def isReachStepHead (n : Name) : Bool :=
  n == `LeanSVM.Svm.Reach || n == `LeanSVM.Svm.Step

private partial def scanReachPrgExpr (e : Expr) (inPrg outsidePrg : NameSet) :
    NameSet × NameSet :=
  let (fn, args) := stripAppMData e
  let fn := fn.consumeMData
  if args.isEmpty then
    match fn with
    | .const n _ => (inPrg, outsidePrg.insert n)
    | .lam _ d b _ | .forallE _ d b _ =>
      let (ip1, op1) := scanReachPrgExpr d inPrg outsidePrg
      scanReachPrgExpr b ip1 op1
    | .letE _ t v b _ =>
      let (ip1, op1) := scanReachPrgExpr t inPrg outsidePrg
      let (ip2, op2) := scanReachPrgExpr v ip1 op1
      scanReachPrgExpr b ip2 op2
    | .proj _ _ s => scanReachPrgExpr s inPrg outsidePrg
    | _ => (inPrg, outsidePrg)
  else
    match fn with
    | .const head _ =>
      if args.size >= 3 && isReachStepHead head then
        let (prgFn, prgArgs) := stripAppMData args[2]!
        let prgFn := prgFn.consumeMData
        let (ip1, op1) := match prgFn with
          | .const prgName _ => (inPrg.insert prgName, outsidePrg)
          | _ => scanReachPrgExpr prgFn inPrg outsidePrg
        let (ip2, op2) := prgArgs.foldl (init := (ip1, op1))
          fun (ip, op) a => scanReachPrgExpr a ip op
        Id.run do
          let mut ip := ip2
          let mut op := op2
          for i in [0:args.size] do
            if i != 2 then
              (ip, op) := scanReachPrgExpr args[i]! ip op
          return (ip, op)
      else
        let (ip0, op0) := (inPrg, outsidePrg.insert head)
        args.foldl (init := (ip0, op0)) fun (ip, op) a => scanReachPrgExpr a ip op
    | _ =>
      let (ip0, op0) := scanReachPrgExpr fn inPrg outsidePrg
      args.foldl (init := (ip0, op0)) fun (ip, op) a => scanReachPrgExpr a ip op

private partial def collectSoleReachPrgs (env : Environment) (pfx : Name)
    (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut inPrg : NameSet := {}
  let mut outsidePrg : NameSet := {}
  let mut stack := roots
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | continue
      (inPrg, outsidePrg) := scanReachPrgExpr ci.type inPrg outsidePrg
      let deps := match ci with
        | .thmInfo t => t.type.getUsedConstantsAsSet
        | _ => ci.getUsedConstantsAsSet
      match ci with
      | .thmInfo _ => pure ()
      | _ =>
        if let some val := ci.value? (allowOpaque := true) then
          (inPrg, outsidePrg) := scanReachPrgExpr val inPrg outsidePrg
      for d in deps.toList do
        if !seen.contains d && declSubDir env pfx d == some "Audit" then
          stack := d :: stack
  let mut sole : NameSet := {}
  for n in inPrg.toList do
    if !outsidePrg.contains n then
      sole := sole.insert n
  return sole

/-- True when `n` is a declared executable handler / step entry-root boundary (DSL handler struct,
    `@[svm_handler]`-tagged decl, `dispatch`/`entrypoint` step root, or sole `Reach`/`Step`
    program argument in `Audit`). Arbitrary `Except _ Db` helpers are NOT handlers (`#171`). -/
private def isHandlerDecl (env : Environment) (soleReachPrgs : NameSet) (n : Name) : Bool :=
  if svmHandlerAttr.hasTag env n then true
  else
    match env.find? n with
    | some (.defnInfo d) =>
      isHandlerReturnExpr env d.type 8 ||
        ((isEntryRootName n || soleReachPrgs.contains n) && isStepOrHandlerReturn env d.type 8)
    | _ => false

/-- Collect non-handler user definitions under `<pfx>.Impl.*` transitively referenced by
    `<pfx>.Audit.*` (`roots`), including transitively through `extraAllowed` deployed-program
    modules. Stops at declared executable handlers so handler bodies are not miscounted as leaked
    Audit vocabulary. -/
partial def walkImplInAudit (env : Environment) (pfx : Name)
    (instNames : PHashMap Name InstanceEntry) (roots : List Name)
    (extraAllowed : List Name := []) : NameSet := Id.run do
  let soleReachPrgs := collectSoleReachPrgs env pfx roots
  let mut seen : NameSet := {}
  let mut vocab : NameSet := {}
  let mut stack := roots
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | continue
      let deps := match ci with
        | .thmInfo t => t.type.getUsedConstantsAsSet
        | _ => ci.getUsedConstantsAsSet
      for d in deps.toList do
        match declSubDir env pfx d with
        | some "Audit" =>
          if !seen.contains d then stack := d :: stack
        | some "Impl" =>
          if !isHandlerDecl env soleReachPrgs d then
            if let some dci := env.find? d then
              if isUserDecl env instNames d dci then
                vocab := vocab.insert d
            if !seen.contains d then stack := d :: stack
        | _ =>
          let m := (modOf env d).getD env.mainModule
          if isDeployedExtraMod pfx extraAllowed m && !isHandlerDecl env soleReachPrgs d then
            if !seen.contains d then stack := d :: stack
  return vocab

/-- Structured output of `collectAuditReport` for CI reporting and programmatic testing. -/
structure AuditReport where
  errors : List String
  deadImpl : Array Name
  deadProofs : Array Name
  implInAuditDecls : Array Name
  implLoc : Nat
  progImplLoc : Nat
  auditLoc : Nat
  implInAuditLoc : Nat
  svmAudLoc : Nat
  proofsLoc : Nat
  abiLoc : Nat
  numPromises : Nat
  numWitnesses : Nat
  summary : String

/-- Option to treat unreachable `Impl/` declarations (`DEAD IMPL`) as hard checker errors. -/
register_option leanSvm.checker.strictDeadImpl : Bool := {
  defValue := false
  descr := "Treat unreachable Impl declarations (DEAD IMPL) as hard errors in #audit_check"
}

/-- The reads of `ByteArray` that a promise can name. -/
private def byteReads : List Name :=
  [`LeanSVM.Verify.byteArrayRead, `LeanSVM.Verify.byteArrayReadU16, `LeanSVM.Verify.byteArrayReadU32,
    `LeanSVM.Verify.byteArrayReadU64, `LeanSVM.Verify.byteArrayReadPubkey]

/-- A declaration of `Audit` must not read the instruction data at a literal offset of a call that declares its
`arguments` (`lean-svm#246`): it names the field. Byte 0, the opcode, may be read where no field is. This looks for
`byteArrayRead.. d.ix n` as written. It is a rule about what the page says, not a proof that no byte is read. -/
private def argumentErrors (env : Environment) (pfx : Name) (auditConsts : Array Name) :
    CommandElabM (Array String) := do
  let calls := Svm.Arguments.callExt.getState env
  if calls.isEmpty then return #[]
  let made := Svm.Arguments.madeExt.getState env
  let found ← IO.mkRef (#[] : Array String)
  for n in auditConsts do
    if made.contains n then continue
    let some ci := env.find? n | continue
    let exprs := ci.type :: (match ci with | .defnInfo d => [d.value] | _ => [])
    liftTermElabM do
      for e in exprs do
        Meta.forEachExpr (← Meta.zetaReduce e) fun s => do
          unless s.getAppNumArgs == 2 && byteReads.any s.getAppFn.isConstOf do return
          let data := s.appFn!.appArg!
          unless data.isAppOf `LeanSVM.Verify.Attempt.ix do return
          let some off := s.appArg!.nat? <|> s.appArg!.rawNatLit? | return
          let some call := (← Meta.inferType data.appArg!).getAppFn.constName? | return
          let some fields := calls.find? call | return
          let what ← match fields.find? fun f => f.off ≤ off && off < f.off + f.bytes with
            | none =>
              if off == 0 then return
              pure "where no argument is declared"
            | some f =>
              let within := off - f.off
              let element := if f.count == 0 then "" else s!" {within / f.kind.width}"
              if within % f.kind.width == 0 then
                pure s!"which is the argument `{f.name}`: write `d.{f.name}{element}`"
              else pure s!"which is inside the argument `{f.name}`"
          found.modify (·.push s!"ARGUMENT RULE [{pfx}]: {n} reads d.ix at offset {off}, {what}")
  return (← found.get).toList.eraseDups.toArray

/-- Collect all audit-surface rule violations and exact surface counts for `pfx`. -/
def collectAuditReport (pfx : Name) (allowInMemory : Bool := false)
    (extraAllowed : List Name := []) (failOnDeadImpl : Bool := false)
    (forbidAuditImportImpl : Bool := false) :
    CommandElabM AuditReport := do
  let env ← getEnv
  let mut errs : Array String := #[]
  let mods := env.header.moduleNames
  -- (1) Directory import rules (all imported modules AND the current module)
  errs := errs ++ (← implErrors env pfx [] extraAllowed).toArray
  for m in env.mainModule :: mods.toList do
    if subDirOf pfx m == some "Audit" then
      for e in checkModImports pfx m "Audit" (directImportsOf env m) extraAllowed do
        errs := errs.push e
  -- (2) Reach walk from `<pfx>.Audit.*`, explicitly rooted at `<pfx>.Audit.AllPromises`
  --     (`thmValues = false` for surface counting + strict def-body/Verify/Proofs leak check)
  --     Collect `Audit`, `Impl`, and `Proofs` declarations in a single `env.constants.fold` pass.
  let completeName := pfx ++ `Proofs ++ `audit_complete
  let allName := pfx ++ `Audit ++ `AllPromises
  let regName := pfx ++ `Audit ++ `promiseWitnesses
  let instNames := (Meta.instanceExtension.getState env).instanceNames
  let (auditConsts, implUserDecls, proofUserDecls) :=
    env.constants.fold (init := (#[], #[], #[])) fun (auds, impls, prfs) n ci =>
      match declSubDir env pfx n with
      | some "Audit" => (auds.push n, impls, prfs)
      | some "Impl" =>
        if isUserDecl env instNames n ci then (auds, impls.push n, prfs) else (auds, impls, prfs)
      | some "Proofs" =>
        if isUserDecl env instNames n ci then (auds, impls, prfs.push n) else (auds, impls, prfs)
      | _ => (auds, impls, prfs)
  let allDefOpt : Option DefinitionVal :=
    match env.find? allName with
    | some (.defnInfo d) => some d
    | _ => none
  let allConjuncts : List Expr :=
    match allDefOpt with
    | some d => splitAnd d.value
    | none => []
  let (allHeads, allBadHeads) := splitAndHeads allConjuncts
  let allPromiseRoots : List Name :=
    match env.find? allName with
    | some (.defnInfo _) => allName :: allHeads
    | some _ => [allName]
    | none => []
  let reachRoots := dedupNames (auditConsts.toList ++ allPromiseRoots)
  if reachRoots.isEmpty then
    errs := errs.push s!"REACH RULE [{pfx}]: no declarations found under {pfx}.Audit.*"
  errs := errs ++ (← argumentErrors env pfx auditConsts)
  let (reach, badReach) := walkReach env pfx reachRoots false extraAllowed
  for (a, b) in badReach do
    let err := s!"REACH RULE [{pfx}]: {a} reaches forbidden constant {b}"
    unless errs.contains err do errs := errs.push err
  -- Non-handler `Impl/` vocabulary transitively referenced by `Audit/` (`lean-svm#128` `#32`)
  let implInAuditSet := walkImplInAudit env pfx instNames reachRoots extraAllowed
  let implInAuditDecls :=
    implInAuditSet.toList.toArray.qsort (fun a b => a.toString < b.toString)
  let strictVocab := forbidAuditImportImpl || leanSvm.checker.strictAuditImports.get (← getOptions)
  if strictVocab then
    for n in implInAuditDecls do
      errs := errs.push
        s!"AUDIT_VOCAB RULE [{pfx}]: Audit references non-handler Impl definition {n}"
  -- Dead-decl diagnostics (`DEAD IMPL` from Audit reach, `DEAD PROOFS` from `audit_complete`)
  let made := Svm.Arguments.madeExt.getState env
  let deadImpl := filterDeadDecls (implUserDecls.filter (!made.contains ·)) reach
  let failDead := failOnDeadImpl || (← getOptions).getBool `leanSvm.checker.strictDeadImpl false
  if failDead && !deadImpl.isEmpty then
    errs := errs.push s!"DEAD IMPL RULE [{pfx}]: unreachable Impl declarations {deadImpl}"
  let proofReach : NameSet :=
    if env.contains completeName then walkProofReach env pfx [completeName] else {}
  let deadProofs :=
    if env.contains completeName then
      filterDeadDecls proofUserDecls proofReach (({} : NameSet).insert completeName)
    else #[]
  -- (3) `AllPromises` provenance, `audit_complete` existence/type, kernel check, and axioms
  match env.find? allName with
  | none => errs := errs.push s!"AXIOM RULE [{pfx}]: missing {allName}"
  | some _ =>
    unless isAuditOrigin env pfx allName allowInMemory do
      let orig := match modOf env allName with
        | some m => toString m
        | none => s!"current module {env.mainModule}"
      errs := errs.push
        s!"PROVENANCE RULE [{pfx}]: {allName} originates in {orig}, outside {pfx}.Audit.*"
  match env.find? completeName, env.find? allName with
  | none, _ => errs := errs.push s!"AXIOM RULE [{pfx}]: missing {completeName}"
  | _, none => pure ()
  | some ciComp, some _ =>
    let tyOk ← liftTermElabM (isDefEq ciComp.type (mkConst allName))
    unless tyOk do
      errs := errs.push s!"AXIOM RULE [{pfx}]: {completeName} does not have type {allName}"
    let axs ← liftCoreM (collectAxioms completeName)
    let okAx := [``propext, ``Classical.choice, ``Quot.sound]
    let badAx := axs.toList.filter fun a => !okAx.contains a
    unless badAx.isEmpty do
      errs := errs.push s!"AXIOM RULE [{pfx}]: {completeName} uses forbidden axioms {badAx}"
    for kErr in checkProofClosureKernel env pfx proofReach do
      errs := errs.push kErr
  -- (4) Strict 1-to-1 witness-per-promise bijection and non-trivial existential witness check
  let mut numPromises := 0
  let mut numWitnesses := 0
  match allDefOpt with
  | some _ =>
    for bh in allBadHeads do
      errs := errs.push s!"WITNESS RULE [{pfx}]: {allName} has {bh}"
    for c in allConjuncts do
      if let some kind ← liftTermElabM (vacuousAntecedentKind? c) then
        errs := errs.push
          s!"WITNESS RULE [{pfx}]: conjunct in {allName} has vacuous {kind} hypothesis"
    let mut headSet : Std.HashSet Name := {}
    for h in allHeads do
      if headSet.contains h then
        errs := errs.push
          s!"WITNESS RULE [{pfx}]: duplicate conjunct `{h}` in {allName}"
      headSet := headSet.insert h
    let conjMap : Std.HashMap Name Expr :=
      allConjuncts.foldl (init := {}) fun m c =>
        match (stripForalls c).getAppFn.consumeMData with
        | .const h _ => m.insert h c
        | _ => m
    let mut paired : List (Name × Name) := []
    let mut witSet : Std.HashSet Name := {}
    match env.find? regName with
    | some (.defnInfo rd) =>
      unless isAuditOrigin env pfx regName allowInMemory do
        errs := errs.push
          s!"PROVENANCE RULE [{pfx}]: {regName} originates outside {pfx}.Audit.*"
      let pairsOpt ← liftTermElabM (decodeNamePairList rd.value)
      match pairsOpt with
      | none =>
        errs := errs.push
          s!"WITNESS RULE [{pfx}]: {regName} must be a literal List (Name × Name)"
      | some pairs =>
        if pairs.isEmpty then
          errs := errs.push s!"WITNESS RULE [{pfx}]: {regName} is empty"
        let mut seenProms : Std.HashSet Name := {}
        for (p, w) in pairs do
          unless subDirOf pfx p == some "Audit" do
            errs := errs.push
              s!"WITNESS RULE [{pfx}]: registered promise `{p}` must live under {pfx}.Audit.*"
          unless subDirOf pfx w == some "Audit" do
            errs := errs.push
              s!"WITNESS RULE [{pfx}]: registered witness `{w}` must live under {pfx}.Audit.*"
          unless headSet.contains p do
            errs := errs.push
              s!"WITNESS RULE [{pfx}]: registered promise `{p}` is not in {allName}"
          unless headSet.contains w do
            errs := errs.push
              s!"WITNESS RULE [{pfx}]: registered witness `{w}` is not in {allName}"
          if w == p then
            errs := errs.push
              s!"WITNESS RULE [{pfx}]: promise `{p}` cannot serve as its own witness"
          if seenProms.contains p then
            errs := errs.push
              s!"WITNESS RULE [{pfx}]: duplicate promise `{p}` in {regName}"
          if witSet.contains w then
            errs := errs.push
              s!"WITNESS RULE [{pfx}]: witness `{w}` is shared by multiple promises in {regName}"
          if seenProms.contains w || witSet.contains p then
            errs := errs.push
              s!"WITNESS RULE [{pfx}]: promise/witness overlap on `{p}` / `{w}` in {regName}"
          seenProms := seenProms.insert p
          witSet := witSet.insert w
          paired := (p, w) :: paired
        for h in dedupNames allHeads do
          unless witSet.contains h || seenProms.contains h do
            errs := errs.push
              s!"WITNESS RULE [{pfx}]: conjunct `{h}` in {allName} is not covered by {regName}"
        numPromises := seenProms.size
        numWitnesses := witSet.size
    | some _ =>
      errs := errs.push s!"WITNESS RULE [{pfx}]: {regName} must be a definition"
    | none =>
      let wits := allHeads.filter fun n => isWitnessName (lastSeg n)
      let proms := allHeads.filter fun n => !isWitnessName (lastSeg n)
      if proms.isEmpty then
        errs := errs.push s!"WITNESS RULE [{pfx}]: {allName} contains 0 promise conjuncts"
      let witPool : Std.HashSet Name := wits.foldl (fun s w => s.insert w) {}
      let mut seenProms : Std.HashSet Name := {}
      for p in proms do
        if seenProms.contains p then continue
        seenProms := seenProms.insert p
        unless subDirOf pfx p == some "Audit" do
          errs := errs.push
            s!"WITNESS RULE [{pfx}]: promise `{p}` in {allName} must live under {pfx}.Audit.*"
        let candNV := appendNameAfter p "NV"
        let candWit := appendNameAfter p "Witness"
        let matchedWit? : Option Name :=
          if witPool.contains candNV && !witSet.contains candNV then some candNV
          else if witPool.contains candWit && !witSet.contains candWit then some candWit
          else none
        match matchedWit? with
        | some w =>
          unless subDirOf pfx w == some "Audit" do
            errs := errs.push
              s!"WITNESS RULE [{pfx}]: witness `{w}` in {allName} must live under {pfx}.Audit.*"
          witSet := witSet.insert w
          paired := (p, w) :: paired
        | none =>
          errs := errs.push
            s!"WITNESS RULE [{pfx}]: promise `{p}` in {allName} lacks distinct `{candNV}` or `{candWit}`"
      for w in dedupNames wits do
        unless witSet.contains w do
          errs := errs.push
            s!"WITNESS RULE [{pfx}]: unmatched or surplus witness `{w}` in {allName}"
      numPromises := seenProms.size
      numWitnesses := witSet.size
    for w in dedupNames (paired.map Prod.snd) do
      let ok ← liftTermElabM (checkWitnessBody env w)
      unless ok do
        errs := errs.push
          s!"WITNESS RULE [{pfx}]: witness {w} has trivial/non-existential body"
    for (p, w) in paired.reverse do
      if let some pExpr := conjMap.get? p then
        let matchOk ← liftTermElabM (checkWitnessedPairing env pExpr w)
        unless matchOk do
          errs := errs.push
            (s!"WITNESS RULE [{pfx}]: Witnessed witness `{w}` Pre/Post does not match " ++
              s!"paired promise `{p}` (expected `∀ x, Pre x → Post x`)")
    for c in allConjuncts do
      match (stripForalls c).getAppFn.consumeMData with
      | .const h _ =>
        if witSet.contains h && hasLeadingForall c then
          errs := errs.push
            s!"WITNESS RULE [{pfx}]: witness `{h}` in {allName} cannot be wrapped in ∀/→"
      | _ => pure ()
  | none =>
    errs := errs.push
      s!"WITNESS RULE [{pfx}]: {allName} must be a definition bundling promises and witnesses"
  -- (5) Surface report table (strict source file and declaration range accounting)
  let safeExtra : Std.HashSet Name :=
    extraAllowed.foldl (fun s m =>
      if isDeployedExtraMod pfx extraAllowed m && !isSvmAuditedMod m then
        s.insert m
      else s) {}
  let mut perDir : Std.HashMap String Nat := {}
  let mut masks : Std.HashMap Name (Array Bool) := {}
  let isSvmCountedMod (m : Name) : Bool :=
    isSvmAuditedMod m || (isSvmProgramRuntimeMod m && !safeExtra.contains m)
  let isTrackedMod (m : Name) : Bool :=
    isSvmCountedMod m || safeExtra.contains m ||
      match subDirOf pfx m with
      | some d => ["Impl", "Audit", "Proofs", "Abi"].contains d
      | none => false
  let allTrackedMods :=
    let imported := mods.toList.filter isTrackedMod
    if isTrackedMod env.mainModule && !imported.contains env.mainModule then
      env.mainModule :: imported
    else imported
  for m in allTrackedMods do
    if let some fp ← findSrcPath m then
      let src ← IO.FS.readFile fp
      let mask := codeMask src
      masks := masks.insert m mask
      if let some d := subDirOf pfx m then
        perDir := perDir.insert d (perDir.getD d 0 + countCode mask)
    else
      unless allowInMemory && m == env.mainModule do
        errs := errs.push s!"SURFACE RULE [{pfx}]: source file not found for module {m}"
  let (svmRanges, svmRangeErrs) ← collectModRanges env pfx reach isSvmCountedMod
  for e in svmRangeErrs do errs := errs.push e
  let (svmAud, svmSumErrs) := sumAuditedRanges pfx masks svmRanges
  for e in svmSumErrs do errs := errs.push e
  let (progImplRanges, progRangeErrs) ← collectModRanges env pfx reach (safeExtra.contains ·)
  for e in progRangeErrs do errs := errs.push e
  let (progImplLoc, progSumErrs) := sumAuditedRanges pfx masks progImplRanges
  for e in progSumErrs do errs := errs.push e
  -- Exact code-line count of non-handler `Impl/` vocabulary referenced by `Audit/` (`ImplInAudit`)
  if allowInMemory && !implInAuditDecls.isEmpty && !masks.contains env.mainModule then
    if let some fp ← findSrcPath env.mainModule then
      let src ← IO.FS.readFile fp
      masks := masks.insert env.mainModule (codeMask src)
  let mut implAudRanges : Array (Name × Name × Nat × Nat) := #[]
  for n in implInAuditDecls do
    match modOf env n with
    | some m =>
      if subDirOf pfx m == some "Impl" then
        match ← rangeOf n with
        | some (a, b) => implAudRanges := implAudRanges.push (n, m, a, b)
        | none =>
          errs := errs.push
            s!"SURFACE RULE [{pfx}]: missing declaration range for reachable {n} in {m}"
    | none =>
      if allowInMemory && masks.contains env.mainModule then
        if let some (a, b) ← rangeOf n then
          implAudRanges := implAudRanges.push (n, env.mainModule, a, b)
  let (implInAuditLoc, implAudSumErrs) := sumAuditedRanges pfx masks implAudRanges.toList
  for e in implAudSumErrs do errs := errs.push e
  let implLoc := perDir.getD "Impl" 0
  let audLoc := perDir.getD "Audit" 0
  let proofsLoc := perDir.getD "Proofs" 0
  let abiLoc := perDir.getD "Abi" 0
  let effImpl := implLoc + progImplLoc
  let effAud := audLoc + implInAuditLoc
  let r1 := fmtRatio effAud effImpl
  let r2 := fmtRatio (effImpl + effAud) effImpl
  let summary :=
    s!"AUDIT_SURFACE[{pfx}]: Impl={implLoc} ProgImpl={progImplLoc} Audit={audLoc} " ++
    s!"ImplInAudit={implInAuditLoc} SvmAud={svmAud} Proofs={proofsLoc} Abi={abiLoc} " ++
    s!"Audit/Impl={r1} (Impl+Audit)/Impl={r2} promises={numPromises}/{numWitnesses}"
  return {
    errors := errs.toList
    deadImpl := deadImpl
    deadProofs := deadProofs
    implInAuditDecls := implInAuditDecls
    implLoc := implLoc
    progImplLoc := progImplLoc
    auditLoc := audLoc
    implInAuditLoc := implInAuditLoc
    svmAudLoc := svmAud
    proofsLoc := proofsLoc
    abiLoc := abiLoc
    numPromises := numPromises
    numWitnesses := numWitnesses
    summary := summary
  }

/-- Collect audit-surface rule error messages for `pfx` (used by `runAudit` and tests). -/
def collectAuditErrors (pfx : Name) (allowInMemory : Bool := false)
    (extraAllowed : List Name := []) (failOnDeadImpl : Bool := false)
    (forbidAuditImportImpl : Bool := false) :
    CommandElabM (List String) := do
  return (← collectAuditReport pfx allowInMemory extraAllowed failOnDeadImpl forbidAuditImportImpl).errors

/-- Run all 5 audit-surface checks for program namespace prefix `pfx`. -/
def runAudit (pfx : Name) (strict : Bool) (extraAllowed : List Name := [])
    (failOnDeadImpl : Bool := false) : CommandElabM Unit := do
  let rep ← collectAuditReport pfx false extraAllowed failOnDeadImpl
  let report := fun (msg : String) => if strict then logError msg else logWarning msg
  for err in rep.errors do
    report err
  unless rep.deadImpl.isEmpty do
    logInfo s!"DEAD IMPL [{pfx}]: {rep.deadImpl}"
  unless rep.deadProofs.isEmpty do
    logInfo s!"DEAD PROOFS [{pfx}]: {rep.deadProofs}"
  logInfo rep.summary

elab "#audit_check " pfx:ident : command =>
  runAudit pfx.getId true [] false

elab "#audit_check " pfx:ident " [" mods:ident,* "]" : command =>
  runAudit pfx.getId true (mods.getElems.toList.map (·.getId)) false

elab "#audit_check_strict " pfx:ident : command =>
  runAudit pfx.getId true [] true

elab "#audit_check_strict " pfx:ident " [" mods:ident,* "]" : command =>
  runAudit pfx.getId true (mods.getElems.toList.map (·.getId)) true

elab "#audit_report " pfx:ident : command =>
  runAudit pfx.getId false [] false

elab "#audit_report " pfx:ident " [" mods:ident,* "]" : command =>
  runAudit pfx.getId false (mods.getElems.toList.map (·.getId)) false

/-- Check the code of the program `pfx`, without its promises. -/
def runImplCheck (pfx entry : Name) (extraAllowed shared : List Name) : CommandElabM Unit := do
  for err in ← collectImplErrors pfx entry extraAllowed shared do logError err
  let mut total := 0
  let mut lines := ""
  for m in extraAllowed do
    match ← codeLines m with
    | some n =>
      total := total + n
      lines := lines ++ s!"\n  {m}: {n}"
    | none => logError s!"SURFACE RULE [{pfx}]: source file not found for module {m}"
  logInfo s!"IMPL_CHECK[{pfx}]: lines of code in the deployed modules, which can hold any step: {total}{lines}"

/-- `#impl_check Prog Prog.Program.entry [Prog.Program, ..]`: no declaration of `Prog.Impl` hides a step. In `Impl` a
handler may only make the calls that it declares. The deployed modules, in brackets, may hold any code. The command
prints their size, because a reader has to read them by hand: keep them to the entries and the shared compiled copies.
Modules that several programs use, like their records, come after `shared`: `#impl_check Prog Prog.Program.entry
[Prog.Program] shared [Records]`. They are held to the same rules as `Impl`.
It says nothing about the promises of the program. That is `#audit_check`, which includes this check of the code. -/
elab "#impl_check " pfx:ident entry:ident " [" mods:ident,* "]" : command =>
  runImplCheck pfx.getId entry.getId (mods.getElems.toList.map (·.getId)) []

/-- `#impl_check` with modules that several programs use. -/
elab "#impl_check " pfx:ident entry:ident " [" mods:ident,* "]" &" shared " "[" more:ident,* "]" : command =>
  runImplCheck pfx.getId entry.getId (mods.getElems.toList.map (·.getId)) (more.getElems.toList.map (·.getId))

end LeanSVM.Svm.Checker
